//! Three clients of proved rules. They import the expensive rules locally.
use vstd::partition::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::seq_edit::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::{IteratorSpec, lemma_fold_simulation};

verus! {

// The concrete transition only needs a one-step specification. Induction
// over all intermediate states also discharges the closure precondition.
#[derive(Clone, Copy)]
enum Event {
    Stage(u8),
    Apply,
    Discard,
}

struct Register {
    live: u8,
    staged: u16,
}

#[cfg(verus_keep_ghost)]
type Model = (u8, Option<u8>);

spec fn view(r: Register) -> Model {
    (
        r.live,
        if r.staged == 256 {
            None
        } else {
            Some(r.staged as u8)
        },
    )
}

spec fn next(m: Model, event: Event) -> Model {
    match event {
        Event::Stage(x) => (m.0, Some(x)),
        Event::Apply => (m.1.unwrap_or(m.0), None),
        Event::Discard => (m.0, None),
    }
}

fn replay(initial: u8, events: &[Event]) -> (out: Register)
    ensures
        out.staged <= 256,
        view(out) == events@.fold_left((initial, None), |m, e| next(m, e)),
{
    let it = events.iter().copied();
    let start = Register { live: initial, staged: 256 };
    let update = |s: Register, event: Event| -> (r: Register)
        requires
            s.staged <= 256,
        ensures
            r.staged <= 256,
            view(r) == next(view(s), event),
        {
            match event {
                Event::Stage(x) => Register { live: s.live, staged: x as u16 },
                Event::Apply if s.staged < 256 => Register { live: s.staged as u8, staged: 256 },
                _ => Register { live: s.live, staged: 256 },
            }
        };
    proof {
        assert(it.remaining() =~= events@);
        lemma_fold_simulation(
            it.remaining(),
            it.produces(),
            start,
            update,
            (initial, None),
            |m, e| next(m, e),
            |r: Register, m: Model| r.staged <= 256 && view(r) == m,
        );
    }
    it.fold(start, update)
}

fn replace<T>(s: &mut Vec<T>, lo: usize, hi: usize, mut patch: Vec<T>) -> (removed: Vec<T>)
    requires
        lo <= hi <= old(s).len(),
    ensures
        removed@ == old(s)@[lo as int..hi as int],
        final(s)@ == old(s)@.splice(lo as int, hi as int, patch@),
{
    let ghost inserted = patch@;
    let mut removed = s.split_off(lo);
    let mut tail = removed.split_off(hi - lo);
    s.append(&mut patch);
    s.append(&mut tail);
    proof {
        reveal(Seq::splice);
        assert(removed@ =~= old(s)@[lo as int..hi as int]);
        assert(s@ =~= old(s)@.splice(lo as int, hi as int, inserted));
    }
    removed
}

fn undo<T>(s: &mut Vec<T>, lo: usize, hi: usize, patch: Vec<T>) -> (returned: Vec<T>)
    requires
        lo <= hi <= old(s).len(),
    ensures
        final(s)@ == old(s)@,
        returned@ == patch@,
{
    broadcast use group_splice;

    let width = patch.len();
    let removed = replace(s, lo, hi, patch);
    assert(lo + width <= s.len());
    let returned = replace(s, lo, lo + width, removed);
    proof {
        lemma_splice_undo(old(s)@, lo as int, hi as int, patch@);
        assert(returned@ =~= patch@);
    }
    returned
}

// The theorem's competitor can assign work in any order or grouping.
proof fn least_squares(other: Seq<nat>)
    requires
        other.len() > 0,
    ensures
        cost(loads(units(other), other.len()), |x: nat| (x * x) as int) <= cost(
            other,
            |x: nat| (x * x) as int,
        ),
{
    let price = |x: nat| (x * x) as int;
    assert forall|i: nat, j: nat| i <= j implies #[trigger] slope(price, i) <= #[trigger] slope(
        price,
        j,
    ) by {
        assert((i + 1) * (i + 1) - i * i == 2 * i + 1) by (nonlinear_arith);
        assert((j + 1) * (j + 1) - j * j == 2 * j + 1) by (nonlinear_arith);
    }
    lemma_convex_optimal(other, price);
}

fn disjoint(n: usize, k: usize, i: usize, j: usize) -> (bounds: ((usize, usize), (usize, usize)))
    requires
        i < j < k,
    ensures
        bounds.0.1 <= bounds.1.0,
        i + 1 == j ==> bounds.0.1 == bounds.1.0,
{
    broadcast use group_cuts;

    (partition(n, k, i), partition(n, k, j))
}

} // verus!
fn main() {
    use Event::*;
    for mut code in 0..4usize.pow(7) {
        let mut expected = (7, None);
        let mut events = Vec::new();
        for _ in 0..7 {
            let e = [Stage(0), Stage(255), Apply, Discard][code % 4];
            code /= 4;
            match e {
                Stage(x) => expected.1 = Some(x),
                Apply => expected.0 = expected.1.take().unwrap_or(expected.0),
                Discard => expected.1 = None,
            }
            events.push(e);
        }
        let got = replay(7, &events);
        assert_eq!((got.live, got.staged), (expected.0, expected.1.map(u16::from).unwrap_or(256)));
    }
    for n in 0..9 {
        let xs: Vec<_> = (0..n).map(|i| i.to_string()).collect();
        for lo in 0..=n {
            for hi in lo..=n {
                for width in 0..=5 {
                    let patch = vec![String::from("p"); width];
                    let mut oracle = xs.clone();
                    let mut actual = xs.clone();
                    let previous: Vec<_> = oracle.splice(lo..hi, patch.clone()).collect();
                    assert_eq!(replace(&mut actual, lo, hi, patch.clone()), previous);
                    assert_eq!(actual, oracle);
                    actual = xs.clone();
                    assert_eq!(undo(&mut actual, lo, hi, patch.clone()), patch);
                    assert_eq!(actual, xs);
                }
            }
        }
    }
    for n in (0..64).chain([usize::MAX, usize::MAX - 1]) {
        for k in (1..64).chain([usize::MAX]) {
            for i in [0, k / 2, k - 1] {
                let exact = |j: usize| {
                    let j = j as u128;
                    let ceil = (n as u128).div_ceil(k as u128);
                    let floor = (n / k) as u128;
                    let r = (n % k) as u128;
                    (j.min(r) * ceil + j.saturating_sub(r) * floor) as usize
                };
                assert_eq!(partition(n, k, i), (exact(i), exact(i + 1)));
                if i > 0 {
                    let (a, b) = disjoint(n, k, i - 1, i);
                    assert_eq!(a.1, b.0);
                }
            }
        }
    }
}

#[cfg(negative)]
verus! {

fn forgot_displacement(mut values: Vec<u8>) {
    values.push(7);
    let removed = replace(&mut values, 0, 0, vec![1, 2]);
    let _ = replace(&mut values, 0, 1, removed);
    assert(values@[0] == 7);
}

} // verus!
