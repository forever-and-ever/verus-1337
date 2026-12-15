//! Explore one finite input of a deterministic Rust machine. Events supply
//! the nondeterminism. A repeated key is a conjecture about future behavior.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Replaying the same events must reconstruct the same state. No cloning,
/// serialization, or weakening of ownership is required of the state.
pub trait Machine {
    type State;
    type Key: Ord + Clone;
    type Event: Ord + Clone;
    type Action: Ord + Clone;

    fn start(&self) -> Self::State;

    /// Observations may consume a linear state, e.g. for an admission decision.
    fn observe(&self, state: Self::State) -> Observation<Self::Key, Self::Event, Self::Action>;

    /// Apply an offered event. The adapter must call the actual transition.
    fn step(&self, state: Self::State, event: &Self::Event) -> Self::State;
}

/// The response obligation is latched by request and discharged by goal,
/// including in the same state. A terminal state has no outgoing events.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Observation<K, E, A> {
    pub key: K,
    pub request: bool,
    pub goal: bool,
    pub terminal: bool,
    /// Enabled action instances, independently of which input is selected.
    pub enabled: Vec<A>,
    /// All offered events, each with the actions it fires. A delay may fire none.
    pub choices: Vec<(E, Vec<A>)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub states: usize,
    pub edges: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cutoff {
    States,
    Edges,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lasso<E> {
    pub prefix: Vec<E>,
    pub cycle: Vec<E>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayError {
    TerminalWithEvents,
    DuplicateEvent,
    DisabledAction,
    UnavailableEvent,
    EmptyCycle,
    NoRequest,
    Answered,
    Unfair,
    OpenLoop,
}

#[derive(Debug)]
pub enum Fault<E> {
    Invalid { path: Vec<E>, why: ReplayError },
    KeyCollision { first: Vec<E>, second: Vec<E> },
    Diverged { lasso: Lasso<E>, why: ReplayError },
}

/// Finite observations, including the repeated endpoint. No claim about
/// infinite execution or calls that fail to return.
#[derive(Debug)]
pub struct Replay<K, E, A> {
    pub states: Vec<Observation<K, E, A>>,
    pub trigger_at: usize,
}

type View<M> = Observation<<M as Machine>::Key, <M as Machine>::Event, <M as Machine>::Action>;
type Run<M> = Replay<<M as Machine>::Key, <M as Machine>::Event, <M as Machine>::Action>;
type Search<M> = Report<<M as Machine>::Key, <M as Machine>::Event, <M as Machine>::Action>;

fn arrive<M: Machine>(m: &M, path: &[M::Event]) -> M::State {
    path.iter().fold(m.start(), |s, event| m.step(s, event))
}

fn observe<M: Machine>(m: &M, path: &[M::Event]) -> Result<View<M>, ReplayError> {
    let mut view = m.observe(arrive(m, path));
    if view.terminal && !view.choices.is_empty() {
        return Err(ReplayError::TerminalWithEvents);
    }
    view.enabled.sort_unstable();
    view.enabled.dedup();
    view.choices.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    if view.choices.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(ReplayError::DuplicateEvent);
    }
    for (_, fires) in &mut view.choices {
        fires.sort_unstable();
        fires.dedup();
        if fires.iter().any(|a| view.enabled.binary_search(a).is_err()) {
            return Err(ReplayError::DisabledAction);
        }
    }
    Ok(view)
}

impl<K, E, A: Ord> Observation<K, E, A> {
    fn covers(&self, branch: usize, action: &A) -> bool {
        self.enabled.binary_search(action).is_err()
            || self.choices[branch].1.binary_search(action).is_ok()
    }
}

/// Check a proposed schedule from scratch, without using the search graph.
/// Closure compares observations, not concrete states.
///
/// # Errors
/// Rejects malformed offers, unavailable events, empty or open cycles,
/// answered or absent obligations, and unfair cycles.
pub fn replay<M: Machine>(
    m: &M,
    weak: &[M::Action],
    lasso: &Lasso<M::Event>,
) -> Result<Run<M>, ReplayError> {
    if lasso.cycle.is_empty() {
        return Err(ReplayError::EmptyCycle);
    }
    let entry = lasso.prefix.len();
    let mut path = Vec::new();
    let mut states = Vec::new();
    let mut missing: BTreeSet<_> = weak.iter().collect();
    let mut trigger = None;
    for event in lasso.prefix.iter().chain(&lasso.cycle) {
        let i = path.len();
        let view = observe(m, &path)?;
        if view.goal {
            if i >= entry {
                return Err(ReplayError::Answered);
            }
            trigger = None;
        } else if view.request {
            trigger.get_or_insert(i);
        }
        let branch = view
            .choices
            .binary_search_by(|c| c.0.cmp(event))
            .map_err(|_| ReplayError::UnavailableEvent)?;
        if i >= entry {
            if trigger.is_none() {
                return Err(ReplayError::NoRequest);
            }
            missing.retain(|a| !view.covers(branch, a));
        }
        states.push(view);
        path.push(event.clone());
    }
    let last = observe(m, &path)?;
    if last != states[entry] {
        return Err(ReplayError::OpenLoop);
    }
    if !missing.is_empty() {
        return Err(ReplayError::Unfair);
    }
    states.push(last);
    Ok(Replay {
        states,
        trigger_at: trigger.ok_or(ReplayError::NoRequest)?,
    })
}

/// Also compare the two concrete states. Equality must cover everything
/// the implementation can later observe, including external inputs.
///
/// # Errors
/// As for replay, plus unequal concrete endpoints.
pub fn replay_exact<M: Machine>(
    m: &M,
    weak: &[M::Action],
    lasso: &Lasso<M::Event>,
) -> Result<Run<M>, ReplayError>
where
    M::State: Eq,
{
    let run = replay(m, weak, lasso)?;
    let start = arrive(m, &lasso.prefix);
    let end = lasso
        .cycle
        .iter()
        .fold(arrive(m, &lasso.prefix), |s, e| m.step(s, e));
    if start != end {
        return Err(ReplayError::OpenLoop);
    }
    Ok(run)
}

// A state of the product with the two-state response monitor. A parent
// records a source vertex and the index of the event in its choices.
type Arc = (usize, usize);

#[derive(Debug)]
struct Node<K, E, A> {
    view: Observation<K, E, A>,
    pending: bool,
    parent: Option<Arc>,
    targets: Vec<usize>,
}

#[derive(Debug)]
#[must_use = "Inspect cutoffs, faults, deadlocks and response violations"]
pub struct Report<K, E, A> {
    pub limits: Limits,
    /// Reachable product states and retained transitions.
    pub states: usize,
    pub edges: usize,
    pub frontier: Option<Cutoff>,
    pub fault: Option<Fault<E>>,
    pub deadlock: Option<Vec<E>>,
    pub unanswered: Option<Vec<E>>,
    pub candidate: Option<Lasso<E>>,
    graph: Vec<Node<K, E, A>>,
}

impl<K, E: Clone, A> Report<K, E, A> {
    /// No finding in this finite projection. This is not a proof.
    pub fn clear(&self) -> bool {
        self.frontier.is_none()
            && self.fault.is_none()
            && self.deadlock.is_none()
            && self.unanswered.is_none()
            && self.candidate.is_none()
    }

    /// One shortest retained prefix to a matching observation.
    pub fn reach(&self, mut matches: impl FnMut(&Observation<K, E, A>) -> bool) -> Option<Vec<E>> {
        self.graph
            .iter()
            .position(|n| matches(&n.view))
            .map(|id| self.path(id))
    }

    pub fn observations(&self) -> impl Iterator<Item = &Observation<K, E, A>> {
        self.graph.iter().map(|n| &n.view)
    }

    /// All unexpanded sources and the index of their first unexplored choice.
    /// With no state slots the unvisited initial state has no observation.
    pub fn unexplored(&self) -> impl Iterator<Item = (&Observation<K, E, A>, usize)> {
        self.graph
            .iter()
            .filter(|n| n.targets.len() < n.view.choices.len())
            .map(|n| (&n.view, n.targets.len()))
    }

    fn event(&self, (source, branch): Arc) -> E {
        self.graph[source].view.choices[branch].0.clone()
    }

    fn path(&self, mut id: usize) -> Vec<E> {
        let mut path = Vec::new();
        while let Some(parent) = self.graph[id].parent {
            path.push(self.event(parent));
            id = parent.0;
        }
        path.reverse();
        path
    }
}

/// Explore the projection onto keys, rejecting observed disagreements.
/// Equal observations at a merge do not imply equal futures.
pub fn explore<M: Machine>(m: &M, weak: &[M::Action], limits: Limits) -> Search<M> {
    search(m, weak, limits, |_, _| true)
}

/// Reject every merge of unequal concrete states, even if all immediate
/// observations agree. This still relies on the adapter and event alphabet.
pub fn explore_exact<M: Machine>(m: &M, weak: &[M::Action], limits: Limits) -> Search<M>
where
    M::State: Eq,
{
    search(m, weak, limits, |a, b| arrive(m, a) == arrive(m, b))
}

fn search<M: Machine>(
    m: &M,
    weak: &[M::Action],
    limits: Limits,
    equal: impl Fn(&[M::Event], &[M::Event]) -> bool,
) -> Search<M> {
    let mut report = Report {
        limits,
        states: 0,
        edges: 0,
        frontier: None,
        fault: None,
        deadlock: None,
        unanswered: None,
        candidate: None,
        graph: Vec::new(),
    };
    if limits.states == 0 {
        report.frontier = Some(Cutoff::States);
        return report;
    }
    let mut index = BTreeMap::new();
    let mut source = 0;
    let mut parent: Option<Arc> = None;
    loop {
        let mut path = Vec::new();
        if let Some(arc) = parent {
            path = report.path(arc.0);
            path.push(report.event(arc));
        }
        let view = match observe(m, &path) {
            Ok(v) => v,
            Err(why) => {
                report.fault = Some(Fault::Invalid { path, why });
                return report;
            }
        };
        let pending =
            !view.goal && (view.request || parent.is_some_and(|(s, _)| report.graph[s].pending));
        let pair: &mut [Option<usize>; 2] = index.entry(view.key.clone()).or_default();
        if let Some(old) = pair.iter().flatten().next().copied() {
            let first = report.path(old);
            if view != report.graph[old].view || !equal(&first, &path) {
                report.fault = Some(Fault::KeyCollision {
                    first,
                    second: path,
                });
                return report;
            }
        }
        let slot = &mut pair[usize::from(pending)];
        let dest = if let Some(id) = *slot {
            id
        } else {
            if report.states == limits.states {
                report.frontier = Some(Cutoff::States);
                return report;
            }
            if view.choices.is_empty() {
                if !view.terminal {
                    report.deadlock.get_or_insert(path);
                } else if pending {
                    report.unanswered.get_or_insert(path);
                }
            }
            let id = report.states;
            report.graph.push(Node {
                view,
                pending,
                parent,
                targets: Vec::new(),
            });
            report.states += 1;
            *slot = Some(id);
            id
        };
        if let Some((from, _)) = parent {
            report.graph[from].targets.push(dest);
            report.edges += 1;
        }
        // Discovery order is the BFS queue. Only the spanning tree retains paths.
        while source < report.states {
            let n = &report.graph[source];
            if n.targets.len() < n.view.choices.len() {
                break;
            }
            source += 1;
        }
        if source == report.states {
            break;
        }
        if report.edges == limits.edges {
            report.frontier = Some(Cutoff::Edges);
            return report;
        }
        parent = Some((source, report.graph[source].targets.len()));
    }
    if let Some(lasso) = report.lasso(weak) {
        match replay(m, weak, &lasso) {
            Ok(_) => report.candidate = Some(lasso),
            Err(why) => report.fault = Some(Fault::Diverged { lasso, why }),
        }
    }
    report
}

impl<K, E: Clone, A: Ord> Report<K, E, A> {
    // Kosaraju on the pending subgraph only. Neither pass uses the call stack.
    fn components(&self) -> Vec<usize> {
        let mut seen: Vec<_> = self.graph.iter().map(|n| !n.pending).collect();
        let mut reverse = vec![Vec::new(); self.states];
        let mut order = Vec::new();
        for (root, node) in self.graph.iter().enumerate() {
            if node.pending {
                for &target in &node.targets {
                    reverse[target].push(root);
                }
            }
            if seen[root] {
                continue;
            }
            seen[root] = true;
            let mut stack = vec![(root, 0)];
            while let Some((s, i)) = stack.last_mut() {
                if let Some(&t) = self.graph[*s].targets.get(*i) {
                    *i += 1;
                    if !seen[t] {
                        seen[t] = true;
                        stack.push((t, 0));
                    }
                } else {
                    order.push(*s);
                    stack.pop();
                }
            }
        }
        let mut ids = vec![self.states; self.states];
        for root in order.into_iter().rev() {
            if ids[root] != self.states {
                continue;
            }
            ids[root] = root;
            let mut stack = vec![root];
            while let Some(v) = stack.pop() {
                for &u in &reverse[v] {
                    if ids[u] == self.states {
                        ids[u] = root;
                        stack.push(u);
                    }
                }
            }
        }
        ids
    }

    // A recurrent component is fair iff its internal edges jointly cover
    // every weak clause. One simple cycle need not suffice: join the edges
    // by shortest paths inside the component to form a closed walk.
    fn lasso(&self, weak: &[A]) -> Option<Lasso<E>> {
        let ids = self.components();
        let mut groups = vec![Vec::new(); self.states];
        let mut singleton = None;
        for (s, node) in self.graph.iter().enumerate().filter(|(_, n)| n.pending) {
            for (i, &t) in node.targets.iter().enumerate() {
                if ids[s] == ids[t] {
                    groups[ids[s]].push((s, i));
                    if singleton.is_none() && t == s && weak.iter().all(|a| node.view.covers(i, a))
                    {
                        singleton = Some(Lasso {
                            prefix: self.path(s),
                            cycle: vec![self.event((s, i))],
                        });
                    }
                }
            }
        }
        let route = groups
            .into_iter()
            .filter_map(|arcs| {
                let mut missing: BTreeSet<_> = weak.iter().collect();
                let mut tour = Vec::new();
                for (s, i) in arcs {
                    let before = missing.len();
                    missing.retain(|a| !self.graph[s].view.covers(i, a));
                    if missing.len() < before || weak.is_empty() {
                        tour.push((s, i));
                    }
                    if missing.is_empty() {
                        return Some(tour);
                    }
                }
                None
            })
            .min_by_key(|tour| tour[0].0);
        let Some(route) = route else { return singleton };
        let start = route[0].0;
        let mut from = start;
        let mut cycle = Vec::new();
        for (s, branch) in route {
            self.connect(&ids, from, s, &mut cycle);
            cycle.push(self.event((s, branch)));
            from = self.graph[s].targets[branch];
        }
        self.connect(&ids, from, start, &mut cycle);
        let walk = Lasso {
            prefix: self.path(start),
            cycle,
        };
        singleton
            .into_iter()
            .chain([walk])
            .min_by_key(|l| (l.prefix.len() + l.cycle.len(), l.cycle.len()))
    }

    fn connect(&self, ids: &[usize], start: usize, end: usize, path: &mut Vec<E>) {
        if start == end {
            return;
        }
        let mut back = vec![None; self.states];
        let mut todo = VecDeque::from([start]);
        while let Some(s) = todo.pop_front() {
            for (i, &t) in self.graph[s].targets.iter().enumerate() {
                if t != start && ids[t] == ids[start] && back[t].is_none() {
                    back[t] = Some((s, i));
                    if t == end {
                        let offset = path.len();
                        let mut v = t;
                        while let Some(arc) = back[v] {
                            path.push(self.event(arc));
                            v = arc.0;
                        }
                        path[offset..].reverse();
                        return;
                    }
                    todo.push_back(t);
                }
            }
        }
    }
}
