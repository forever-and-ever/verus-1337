//! The proof works for arbitrary input lengths. The native oracle uses
//! ordinary loops, not the adapters whose contracts are under test.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::{IteratorSpec, lemma_filter_map_complete, lemma_fold_complete};

verus! {

spec fn project(x: u8) -> Option<u16> {
    if x == 0 {
        None
    } else {
        Some(x as u16)
    }
}

fn compact(left: &[u8], right: &[u8]) -> (out: Vec<u16>)
    ensures
        out@ == (left@ + right@).filter_map(|x| project(x)),
{
    let src = left.iter().copied().chain(right.iter().copied());
    let f = |x: u8| -> (r: Option<u16>)
        ensures
            r == project(x),
        {
            if x == 0 {
                None
            } else {
                Some(x as u16)
            }
        };
    let iter = src.filter_map(f);
    let out: Vec<_> = iter.collect();
    proof {
        assert(src.remaining() =~= left@ + right@);
        lemma_filter_map_complete(
            src.remaining(),
            src.produces(),
            f,
            iter.remaining(),
            iter.produces(),
            |x| project(x),
        );
    }
    out
}

fn backwards(xs: &[u64]) -> (ys: Vec<u64>)
    ensures
        ys@ == xs@.reverse(),
{
    let iter = xs.iter().cloned();
    let out: Vec<_> = iter.rev().collect();
    proof {
        assert forall|i: int| 0 <= i < xs.len() implies iter.remaining()[i] == xs@[i] by {
            assert(iter.produces().reverse()[xs.len() - 1 - i]);
            assert(vstd::pervasive::cloned(xs@[i], iter.remaining()[i]));
        }
        assert(iter.remaining() =~= xs@);
    }
    out
}

// No purity requirement. A callback can use its own state and can
// return different answers on each call, even for identical bytes.
fn select<F: FnMut(u8) -> Option<u8>>(xs: &[u8], f: F) -> (out: Vec<u8>)
    requires
        forall|x: u8| #[trigger] f.requires((x,)),
    ensures
        out.len() <= xs.len(),
{
    xs.iter().copied().filter_map(f).collect()
}

fn first<F: FnMut(u8) -> Option<u8>>(xs: &[u8], f: F) -> (out: Option<u8>)
    requires
        forall|x: u8| #[trigger] f.requires((x,)),
    ensures
        out.is_some() ==> exists|i: int| 0 <= i < xs.len() && #[trigger] f.ensures((xs@[i],), out),
{
    let src = xs.iter().copied();
    let mut iter = src.filter_map(f);
    let ghost trace = iter;
    let out = iter.next();
    if out.is_some() {
        proof {
            assert(src.remaining() =~= xs@);
            vstd::std_specs::iter::lemma_filter_map_source(
                src.remaining(),
                src.produces(),
                f,
                trace.remaining(),
                trace.produces(),
                0,
            );
        }
    }
    out
}

fn paired(a: &[u8], b: &[u8]) -> (out: Vec<(usize, u16)>)
    ensures
        out.len() == (if a.len() < b.len() {
            a.len()
        } else {
            b.len()
        }),
        forall|i: int|
            0 <= i < out.len() ==> {
                &&& #[trigger] out@[i].0 == i
                &&& out@[i].1 == a@[i] + b@[i]
            },
{
    let zipped = a.iter().copied().zip(b.iter().copied());
    let counted = zipped.enumerate();
    let sums = counted.map(
        |p: (usize, (u8, u8))| -> (r: (usize, u16))
            ensures
                r.0 == p.0,
                r.1 == p.1.0 + p.1.1,
            { (p.0, p.1.0 as u16 + p.1.1 as u16) },
    );
    let out: Vec<_> = sums.collect();
    proof {
        assert forall|i: int| 0 <= i < out.len() implies #[trigger] out@[i].0 == i && out@[i].1
            == a@[i] + b@[i] by {
            assert(zipped.remaining()[i] == (a@[i], b@[i]));
            assert(counted.remaining()[i] == (i as usize, (a@[i], b@[i])));
            assert(sums.produces()[i]);
        }
    }
    out
}

fn maximum(xs: &[u8]) -> (result: u8)
    ensures
        result == xs@.fold_left(
            0u8,
            |a: u8, b: u8|
                if a < b {
                    b
                } else {
                    a
                },
        ),
{
    let iter = xs.iter().copied();
    let f = |a: u8, b: u8| -> (r: u8)
        ensures
            r == (if a < b {
                b
            } else {
                a
            }),
        {
            if a < b {
                b
            } else {
                a
            }
        };
    let result = iter.fold(0, f);
    proof {
        assert(iter.remaining() =~= xs@);
        lemma_fold_complete(
            iter.remaining(),
            iter.produces(),
            0,
            f,
            result,
            |a: u8, b: u8|
                if a < b {
                    b
                } else {
                    a
                },
        );
    }
    result
}

} // verus!
// Witness for the negative proof below: Clone need not be equality.
// Even a Copy type can have an observably different handwritten Clone.
#[derive(Copy)]
struct Offset(u8);

impl Clone for Offset {
    fn clone(&self) -> Self {
        Offset(self.0 + 1)
    }
}

fn main() {
    let offsets = [Offset(7)];
    assert_eq!(vstd::slice::slice_to_vec(&offsets)[0].0, 7);
    assert_eq!(offsets.iter().cloned().next().unwrap().0, 8);
    let mut seen = 0;
    let found = first(&[1, 1, 1, 1], |x| {
        seen += 1;
        (seen >= 2).then_some(x)
    });
    assert_eq!((found, seen), (Some(1), 2));
    let mut n = 0;
    let odd = select(&[3; 12], |x| {
        n += 1;
        (n % 2 == 1).then_some(x + n)
    });
    assert_eq!(odd, [4, 6, 8, 10, 12, 14]);
    assert_eq!(n, 12);
    let bytes: Vec<_> = (0..=255u8).rev().chain([0, 99, 0]).collect();
    for end in 0..=bytes.len() {
        let xs = &bytes[..end];
        let mut kept = Vec::new();
        let mut words = Vec::new();
        for &x in xs {
            if x != 0 {
                kept.push(u16::from(x));
            }
            words.push(u64::from(x));
        }
        for split in [0, end / 2, end] {
            assert_eq!(compact(&xs[..split], &xs[split..]), kept);
            let sums = paired(&xs[..split], &xs[split..]);
            assert_eq!(sums.len(), split.min(end - split));
            for (i, pair) in sums.into_iter().enumerate() {
                assert_eq!(pair, (i, u16::from(xs[i]) + u16::from(xs[split + i])));
            }
        }
        assert_eq!(maximum(xs), xs.iter().copied().max().unwrap_or(0));
        let reversed = backwards(&words);
        words.reverse();
        assert_eq!(reversed, words);
    }
}

#[cfg(negative)]
verus! {

fn clone_may_change_the_value<T: Clone>(xs: &[T]) {
    let ys: Vec<_> = xs.iter().cloned().collect();
    assert(ys@ == xs@);
}

} // verus!
