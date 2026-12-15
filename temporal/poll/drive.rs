//! Match observable actions against the actual compiler-generated future.
#[path = "../explore.rs"]
pub mod explore;
mod frame;

use explore::{Limits, Machine, Observation, explore, replay};
use frame::{Cut, Event, Frame, write};
use std::cell::Cell;
use std::future::{Future, poll_fn};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Poll, Wake, Waker};

struct Runnable(AtomicBool);

impl Wake for Runnable {
    fn wake(self: Arc<Self>) {
        self.0.store(true, Ordering::Release);
    }
}

// The exclusive stream borrow stays inside the actual future. Rebuild the
// prefix rather than saving pointers into its frame or fabricating a clone.
fn drive(events: &[Event], notify: bool) -> Cut {
    let runnable = Arc::new(Runnable(AtomicBool::new(true)));
    let waker = Waker::from(Arc::clone(&runnable));
    let mut cx = Context::from_waker(&waker);
    let ready = Cell::new(false);
    let fail = Cell::new(false);
    let waiter = Cell::new(None);
    let io = poll_fn(|cx| {
        if fail.get() {
            resume_unwind(Box::new(()));
        }
        if ready.get() {
            Poll::Ready(())
        } else {
            waiter.set(Some(cx.waker().clone()));
            Poll::Pending
        }
    });
    let mut lane = (false, false);
    let frame = Frame {
        lane: &mut lane,
        committed: false,
    };
    let mut task = Some(Box::pin(write(frame, io)));
    for &event in events {
        match event {
            Event::Delay => {}
            Event::Cancel => {
                runnable.0.store(false, Ordering::Release);
                drop(task.take().expect("live frame"));
            }
            Event::Arrive => {
                ready.set(true);
                if notify && let Some(waker) = waiter.take() {
                    waker.wake();
                }
            }
            Event::Poll | Event::Unwind => {
                assert!(runnable.0.swap(false, Ordering::AcqRel));
                fail.set(event == Event::Unwind);
                let future = task.as_mut().expect("live frame");
                let result = catch_unwind(AssertUnwindSafe(|| future.as_mut().poll(&mut cx)));
                assert_eq!(result.is_err(), fail.get());
                if !matches!(result, Ok(Poll::Pending)) {
                    drop(task.take());
                }
            }
        }
    }
    // A live frame excludes the next writer. Once the frame is gone we can
    // inspect the permission its destructor actually published.
    let held = task.is_some();
    drop(task);
    Cut {
        lane: if held { (false, false) } else { lane },
        ready: ready.get(),
        runnable: runnable.0.load(Ordering::Acquire),
        event: events.last().copied().unwrap_or(Event::Delay),
    }
}

struct Executor {
    notify: bool,
}

const FAIR: [Event; 2] = [Event::Poll, Event::Arrive];

impl Machine for Executor {
    type State = (Vec<Event>, Cut);
    type Key = Cut;
    type Event = Event;
    type Action = Event;

    fn start(&self) -> Self::State {
        let first = drive(&[], self.notify);
        assert_eq!(first, Cut::start());
        (Vec::new(), first)
    }

    fn step(&self, (mut path, cut): Self::State, event: &Event) -> Self::State {
        path.push(*event);
        let observed = drive(&path, self.notify);
        assert_eq!(observed, cut.apply(*event, self.notify), "{path:?}");
        (path, observed)
    }

    fn observe(&self, (_, cut): Self::State) -> Observation<Cut, Event, Event> {
        let enabled = FAIR.into_iter().filter(|&e| cut.offers(e)).collect();
        let choices = [
            Event::Delay,
            Event::Poll,
            Event::Arrive,
            Event::Cancel,
            Event::Unwind,
        ]
        .into_iter()
        .filter(|&e| cut.offers(e))
        .map(|e| (e, if FAIR.contains(&e) { vec![e] } else { vec![] }))
        .collect();
        Observation {
            key: cut,
            request: !cut.ready && !cut.lane.0 && !cut.lane.1,
            goal: cut.lane.0 || cut.lane.1,
            terminal: false,
            enabled,
            choices,
        }
    }
}

fn main() {
    let limits = Limits {
        states: 64,
        edges: 256,
    };
    for (notify, weak, starvation) in [
        (true, FAIR.as_slice(), false),
        (true, &FAIR[..1], true),
        (false, FAIR.as_slice(), true),
    ] {
        let m = Executor { notify };
        let report = explore(&m, weak, limits);
        assert!(report.frontier.is_none() && report.fault.is_none());
        assert!(report.deadlock.is_none() && report.unanswered.is_none());
        assert_eq!(report.clear(), !starvation);
        println!(
            "notify={notify} weak={weak:?} states={} edges={} witness={:?}",
            report.states, report.edges, report.candidate
        );
        if let Some(lasso) = report.candidate {
            let trace = replay(&m, weak, &lasso).expect("repeatable event trace");
            let blocked = trace.states.last().unwrap().key;
            assert!(!blocked.runnable);
            assert_eq!(blocked.ready, !notify);
        }
    }
    for delay in 0..=32 {
        let mut prefix = vec![Event::Poll];
        prefix.resize(delay + 1, Event::Delay);
        for (end, expected) in [
            (&[Event::Cancel][..], (true, false)),
            (&[Event::Arrive, Event::Unwind][..], (true, false)),
            (&[Event::Arrive, Event::Poll][..], (false, true)),
        ] {
            let mut path = prefix.clone();
            path.extend_from_slice(end);
            assert_eq!(drive(&path, true).lane, expected);
        }
    }
}
