//! Compare SCC search to a closed-form oracle on every two-state machine
//! with two action instances and a delay. A fair tour need not be a simple cycle.
use verus_temporal::explore::{
    Cutoff, Fault, Lasso, Limits, Machine, Observation, ReplayError, explore, explore_exact,
    replay, replay_exact,
};

const LIMITS: Limits = Limits {
    states: 4,
    edges: 12,
};

struct Pair {
    targets: [[Option<usize>; 3]; 2],
    request: [bool; 2],
    goal: [bool; 2],
}

impl Machine for Pair {
    type State = usize;
    type Key = usize;
    type Event = usize;
    type Action = usize;

    fn start(&self) -> usize {
        0
    }

    fn observe(&self, s: usize) -> Observation<usize, usize, usize> {
        let mut choices = Vec::new();
        let mut enabled = Vec::new();
        for (i, t) in self.targets[s].iter().enumerate() {
            if t.is_some() {
                if i < 2 {
                    enabled.push(i);
                    choices.push((i, vec![i]));
                } else {
                    choices.push((i, vec![]));
                }
            }
        }
        Observation {
            key: s,
            request: self.request[s],
            goal: self.goal[s],
            terminal: self.goal[s] && choices.is_empty(),
            choices,
            enabled,
        }
    }

    fn step(&self, s: usize, event: &usize) -> usize {
        self.targets[s][*event].unwrap_or(2)
    }
}

#[test]
fn all_two_state_schedules() {
    for mut encoding in 0..3usize.pow(6) {
        let mut m = Pair {
            targets: [[None; 3]; 2],
            request: [false; 2],
            goal: [false; 2],
        };
        for dest in m.targets.iter_mut().flatten() {
            *dest = [None, Some(0), Some(1)][encoding % 3];
            encoding /= 3;
        }
        let crosses = m.targets[0].contains(&Some(1));
        let returns = m.targets[1].contains(&Some(0));
        for bits in 0..16 {
            m.request = [bits & 1 != 0, bits & 2 != 0];
            m.goal = [bits & 4 != 0, bits & 8 != 0];
            let issued = |s: usize| (s == 0 || crosses) && m.request[s] && !m.goal[s];
            let pending = [
                issued(0) || (!m.goal[0] && issued(1) && returns),
                issued(1) || (!m.goal[1] && issued(0) && crosses),
            ];
            for weak in [&[][..], &[0][..], &[1][..], &[0, 1][..]] {
                // A recurrent set has one or two states. On a singleton every
                // continuously enabled fair action must have a self-loop.
                // On a connected pair one can visit every edge and return.
                let bad = (pending[0] && pending[1] && crosses && returns)
                    || (0..2).any(|s| {
                        pending[s]
                            && m.targets[s].contains(&Some(s))
                            && weak.iter().all(|&a| m.targets[s][a] != Some(1 - s))
                    });
                let dead = (0..2).any(|s| {
                    (s == 0 || crosses) && !m.goal[s] && m.targets[s].iter().all(Option::is_none)
                });
                let report = explore_exact(&m, weak, LIMITS);
                assert!(report.fault.is_none() && report.frontier.is_none());
                assert_eq!(report.deadlock.is_some(), dead);
                assert_eq!(report.candidate.is_some(), bad);
                assert_eq!(report.clear(), !bad && !dead);
                assert_eq!(report.reach(|o| o.key == 1).is_some(), crosses);
                if let Some(lasso) = report.candidate {
                    assert!(replay_exact(&m, weak, &lasso).is_ok());
                }
            }
        }
    }
}

// Two equal observations hide different distances to completion.
struct Countdown;

impl Machine for Countdown {
    type State = u8;
    type Key = ();
    type Event = ();
    type Action = ();

    fn start(&self) -> u8 {
        2
    }

    fn observe(&self, s: u8) -> Observation<(), (), ()> {
        Observation {
            key: (),
            request: true,
            goal: s == 0,
            terminal: s == 0,
            enabled: vec![],
            choices: if s == 0 { vec![] } else { vec![((), vec![])] },
        }
    }

    fn step(&self, s: u8, (): &()) -> u8 {
        s - 1
    }
}

#[test]
fn an_alias_is_not_a_loop() {
    let candidate = Lasso {
        prefix: vec![],
        cycle: vec![()],
    };
    assert!(replay(&Countdown, &[], &candidate).is_ok());
    assert!(matches!(
        replay_exact(&Countdown, &[], &candidate),
        Err(ReplayError::OpenLoop)
    ));
    assert_eq!(explore(&Countdown, &[], LIMITS).candidate, Some(candidate));
    let report = explore_exact(&Countdown, &[], LIMITS);
    assert!(matches!(report.fault, Some(Fault::KeyCollision { .. })));
    assert!(!report.clear());
    let cut = explore(&Countdown, &[], Limits { edges: 0, ..LIMITS });
    assert_eq!(cut.frontier, Some(Cutoff::Edges));
    assert_eq!(cut.unexplored().count(), 1);
    assert!(!cut.clear());
}
