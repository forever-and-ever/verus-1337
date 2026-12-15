//! Compile with ordinary rustc. Print one independently checkable certificate.
#[path = "../explore.rs"]
pub mod explore;
mod transfer;

use explore::{Limits, Machine, Observation, explore_exact, replay_exact};
use transfer::Cursor;

struct Transfer {
    count: usize,
    width: usize,
}

impl Machine for Transfer {
    type State = Cursor;
    type Key = (usize, bool);
    type Event = bool;
    type Action = ();

    fn start(&self) -> Cursor {
        Cursor::begin(self.count)
    }

    fn observe(&self, cursor: Cursor) -> Observation<Self::Key, bool, ()> {
        let (left, reply, offered) = cursor.observe();
        let mut choices = vec![(false, vec![])];
        if offered {
            choices.push((true, vec![()]));
        }
        Observation {
            key: (left, reply),
            request: left == self.count && !reply,
            goal: !offered,
            terminal: false,
            enabled: if offered { vec![()] } else { vec![] },
            choices,
        }
    }

    fn step(&self, cursor: Cursor, reply: &bool) -> Cursor {
        cursor.drive(self.width, *reply)
    }
}

fn main() {
    let stalled = std::env::args().nth(1).as_deref() == Some("stalled");
    let limits = Limits {
        states: 128,
        edges: 256,
    };
    for weak in [false, true] {
        let fairness = if weak { &[()][..] } else { &[] };
        let mut hits = 0;
        let mut states = 0;
        let mut edges = 0;
        for count in 0..=32 {
            for width in 1..=33 {
                let m = Transfer { count, width };
                let report = explore_exact(&m, fairness, limits);
                states += report.states;
                edges += report.edges;
                assert!(report.fault.is_none() && report.frontier.is_none());
                assert!(report.deadlock.is_none() && report.unanswered.is_none());
                assert_eq!(report.reach(|s| s.goal).is_some(), !stalled || count == 0);
                assert_eq!(report.clear(), count == 0 || (weak && !stalled));
                if let Some(lasso) = report.candidate {
                    let replay = replay_exact(&m, fairness, &lasso).unwrap();
                    assert_eq!(replay.trigger_at, 0);
                    hits += 1;
                    if count == 1 && width == 1 && weak == stalled {
                        print!("{}", lasso.prefix.len());
                        for view in replay.states {
                            let (left, reply) = view.key;
                            print!(" {left}:{reply}");
                        }
                        println!();
                    }
                }
            }
        }
        eprintln!(
            "count=0..32 width=1..33 weak={weak} states={states} edges={edges} candidates={hits}/1089"
        );
    }
}
