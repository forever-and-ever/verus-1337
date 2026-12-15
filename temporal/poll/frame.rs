//! A frame has already written a prefix under the exclusive writer guard.
//! The second bit is the next writer's permission at the instant of unlock.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        #![verifier::proof_note("The next writer never receives a partially written stream")]
        out.0 == (sealed || !committed),
        out.1 == (!sealed && committed),
    opens_invariants none
    no_unwind
))]
pub fn retire(sealed: bool, committed: bool) -> (bool, bool) {
    let mut closed = sealed;
    if !committed {
        closed = true;
    }
    let grant = !closed;
    (closed, grant)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Frame<'a> {
    pub lane: &'a mut (bool, bool),
    pub committed: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Drop for Frame<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            #![verifier::proof_note("Dropping the frame publishes the verified release decision")]
            final(self).lane.0 == (old(self).lane.0 || !old(self).committed),
            final(self).lane.1 == (!old(self).lane.0 && old(self).committed),
        opens_invariants none
        no_unwind
    ))]
    fn drop(&mut self) {
        *self.lane = retire(self.lane.0, self.committed);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires !frame.committed, !frame.lane.0, !frame.lane.1,
))]
pub async fn write<F: std::future::Future<Output = ()>>(mut frame: Frame<'_>, io: F) {
    io.await;
    frame.committed = true;
}

// I/O readiness and the executor's runnable bit are distinct. Dispatch
// consumes a wake. A lost wake is observable even after the peer replied.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.0 == (ready || arrive),
        out.1 == (!dispatch && !cancel && (runnable || (arrive && notify))),
))]
pub fn schedule(
    ready: bool,
    runnable: bool,
    arrive: bool,
    dispatch: bool,
    cancel: bool,
    notify: bool,
) -> (bool, bool) {
    (
        ready || arrive,
        !dispatch && !cancel && (runnable || (arrive && notify)),
    )
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum Event {
    Delay,
    Poll,
    Arrive,
    Cancel,
    Unwind,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Cut {
    pub lane: (bool, bool),
    pub ready: bool,
    pub runnable: bool,
    pub event: Event,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cut {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures crate::initial()(out),
    ))]
    pub fn start() -> Self {
        Self {
            lane: (false, false),
            ready: false,
            runnable: true,
            event: Event::Delay,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out == crate::offered(*self, event),
    ))]
    pub fn offers(&self, event: Event) -> bool {
        if let Event::Delay = event {
            return true;
        }
        if self.lane.0 || self.lane.1 {
            return false;
        }
        match event {
            Event::Poll | Event::Unwind => self.runnable,
            Event::Arrive => !self.ready,
            Event::Cancel | Event::Delay => true,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires crate::offered(self, event),
        ensures
            #![verifier::proof_note("A scheduled event implements the labelled temporal step")]
            crate::next(notify)(self, out), out.event == event,
    ))]
    pub fn apply(self, event: Event, notify: bool) -> Self {
        let (ready, runnable) = schedule(
            self.ready,
            self.runnable,
            matches!(event, Event::Arrive),
            matches!(event, Event::Poll | Event::Unwind),
            matches!(event, Event::Cancel),
            notify,
        );
        let lane = match event {
            Event::Cancel | Event::Unwind => retire(self.lane.0, false),
            Event::Poll if self.ready => retire(self.lane.0, true),
            _ => self.lane,
        };
        Self {
            ready,
            runnable,
            lane,
            event,
        }
    }
}
