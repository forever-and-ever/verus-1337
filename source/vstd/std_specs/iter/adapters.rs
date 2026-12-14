//! Laws for adapters which preserve, concatenate or conditionally emit items.
//! Each constructor has one bridge from the external Iterator trait (see
//! ExIterator). Unknown implementations are not assumed to obey these laws.
use super::super::super::prelude::*;
use super::super::super::seq::group_seq_lemmas;
use super::IteratorSpec;
use core::iter::{Chain, Cloned, Copied, FilterMap};

// The ordinary next/next_back laws update the prophetic sequences, including
// after partial consumption. We make no static guess about future values.
macro_rules! adapter {
    ($item:ty, $ext:ident, $name:ident<$($param:ident),+>, [$($generic:tt)*], [$($bounds:tt)*], [$($back:tt)*]) => {
        verus! {
        #[verifier::external_body]
        #[verifier::external_type_specification]
        $(#[verifier::reject_recursive_types($param)])*
        pub struct $ext<$($param),+>($name<$($param),+>);

        impl<$($generic)*> super::IteratorSpecImpl for $name<$($param),+> where $($bounds)* {
            uninterp spec fn obeys_prophetic_iter_laws(&self) -> bool;
            #[verifier::prophetic]
            uninterp spec fn remaining(&self) -> Seq<$item>;
            #[verifier::prophetic]
            uninterp spec fn produces(&self) -> Seq<bool>;
            uninterp spec fn decrease(&self) -> Option<nat>;
            open spec fn peek(&self, index: int) -> Option<$item> { None }
        }

        impl<$($generic)*> super::DoubleEndedIteratorSpecImpl for $name<$($param),+> where $($back)* {
            open spec fn peek_back(&self, index: int) -> Option<$item> { None }
        }
        }
    };
}

adapter!(T, ExCopied, Copied<I>, ['a, I, T: 'a + Copy],
    [I: Iterator<Item = &'a T> + IteratorSpec],
    [I: DoubleEndedIterator<Item = &'a T> + IteratorSpec]);
adapter!(T, ExCloned, Cloned<I>, ['a, I, T: 'a + Clone],
    [I: Iterator<Item = &'a T> + IteratorSpec],
    [I: DoubleEndedIterator<Item = &'a T> + IteratorSpec]);
adapter!(A::Item, ExChain, Chain<A, B>, [A, B],
    [A: Iterator + IteratorSpec, B: Iterator<Item = A::Item> + IteratorSpec],
    [A: DoubleEndedIterator + IteratorSpec, B: DoubleEndedIterator<Item = A::Item> + IteratorSpec]);
adapter!(B, ExFilterMap, FilterMap<I, F>, [B, I, F],
    [I: Iterator + IteratorSpec, F: FnMut(I::Item) -> Option<B>],
    [I: DoubleEndedIterator + IteratorSpec, F: FnMut(I::Item) -> Option<B>]);

verus! {

broadcast use group_seq_lemmas;

pub uninterp spec fn chain_post<I, U, R>(i: I, other: U, r: R) -> bool;

pub uninterp spec fn chain_tail<A, B>(r: Chain<A, B>) -> B;

pub broadcast axiom fn chain_postcondition<I: IteratorSpec, U: IntoIterator<Item = I::Item>>(
    i: I,
    other: U,
    r: Chain<I, U::IntoIter>,
)
    requires
        #[trigger] chain_post(i, other, r),
    ensures
        (U::into_iter).ensures((other,), chain_tail(r)),
        chain_tail(r).obeys_prophetic_iter_laws() ==> {
            &&& r.obeys_prophetic_iter_laws()
            &&& r.remaining() == i.remaining() + chain_tail(r).remaining()
            &&& r.produces() == i.produces() + chain_tail(r).produces()
            &&& r.decrease().is_some() == (i.decrease().is_some() && chain_tail(
                r,
            ).decrease().is_some())
        },
;

/// A skipped input really returned None. An output position need not have
/// been evaluated: a consumer can stop early, and user code can diverge.
/// Only actual calls carry closure postconditions. There is no assumption
/// that two calls with equal arguments have equal results.
#[verifier::prophetic]
#[verifier::opaque]
pub open spec fn filter_map_trace<A, B, F: FnMut(A) -> Option<B>>(
    xs: Seq<A>,
    ready: Seq<bool>,
    f: F,
    ys: Seq<B>,
    emitted: Seq<bool>,
) -> bool
    decreases xs.len(),
{
    &&& ready.len() == xs.len()
    &&& emitted.len() == ys.len()
    &&& if xs.len() == 0 {
        ys.len() == 0
    } else {
        ||| ready.last() && f.ensures((xs.last(),), None) && filter_map_trace(
            xs.drop_last(),
            ready.drop_last(),
            f,
            ys,
            emitted,
        )
        ||| ys.len() > 0 && (emitted.last() ==> ready.last() && f.ensures(
            (xs.last(),),
            Some(ys.last()),
        )) && filter_map_trace(
            xs.drop_last(),
            ready.drop_last(),
            f,
            ys.drop_last(),
            emitted.drop_last(),
        )
    }
}

pub uninterp spec fn filter_map_post<A, B, I, F>(i: I, f: F, r: FilterMap<I, F>) -> bool;

pub broadcast axiom fn filter_map_postcondition<A, B, I, F>(i: I, f: F, r: FilterMap<I, F>) where
    I: Iterator<Item = A> + IteratorSpec,
    F: FnMut(A) -> Option<B>,

    requires
        #[trigger] filter_map_post::<A, B, _, _>(i, f, r),
    ensures
        r.obeys_prophetic_iter_laws(),
        r.decrease().is_some() == i.decrease().is_some(),
        r.produces().len() == r.remaining().len(),
        filter_map_trace(i.remaining(), i.produces(), f, r.remaining(), r.produces()),
;

/// This bound does not require a pure callback or a complete traversal.
pub broadcast proof fn lemma_filter_map_bound<A, B, F: FnMut(A) -> Option<B>>(
    xs: Seq<A>,
    ready: Seq<bool>,
    f: F,
    ys: Seq<B>,
    emitted: Seq<bool>,
)
    requires
        #[trigger] filter_map_trace(xs, ready, f, ys, emitted),
    ensures
        ys.len() <= xs.len(),
    decreases xs.len(),
{
    reveal(filter_map_trace);
    if xs.len() > 0 {
        if filter_map_trace(xs.drop_last(), ready.drop_last(), f, ys, emitted) {
            lemma_filter_map_bound(xs.drop_last(), ready.drop_last(), f, ys, emitted);
        } else {
            lemma_filter_map_bound(
                xs.drop_last(),
                ready.drop_last(),
                f,
                ys.drop_last(),
                emitted.drop_last(),
            );
        }
    }
}

/// Trace one observed output back to a real input and a callback result,
/// even when the consumer never looked at the other outputs.
pub proof fn lemma_filter_map_source<A, B, F: FnMut(A) -> Option<B>>(
    xs: Seq<A>,
    ready: Seq<bool>,
    f: F,
    ys: Seq<B>,
    emitted: Seq<bool>,
    k: int,
)
    requires
        filter_map_trace(xs, ready, f, ys, emitted),
        0 <= k < ys.len(),
        emitted[k],
    ensures
        exists|j: int| k <= j < xs.len() && ready[j] && #[trigger] f.ensures((xs[j],), Some(ys[k])),
    decreases xs.len(),
{
    reveal(filter_map_trace);
    if xs.len() > 0 {
        if filter_map_trace(xs.drop_last(), ready.drop_last(), f, ys, emitted) {
            lemma_filter_map_source(xs.drop_last(), ready.drop_last(), f, ys, emitted, k);
        } else if k < ys.len() - 1 {
            lemma_filter_map_source(
                xs.drop_last(),
                ready.drop_last(),
                f,
                ys.drop_last(),
                emitted.drop_last(),
                k,
            );
        } else {
            lemma_filter_map_bound(xs, ready, f, ys, emitted);
            assert(f.ensures((xs[xs.len() - 1],), Some(ys[k])));
        }
    }
}

/// Once a downstream consumer has obtained every output, a deterministic
/// closure contract suffices to recover the ordinary sequence operation.
pub proof fn lemma_filter_map_complete<A, B, F: FnMut(A) -> Option<B>>(
    xs: Seq<A>,
    ready: Seq<bool>,
    f: F,
    ys: Seq<B>,
    emitted: Seq<bool>,
    project: spec_fn(A) -> Option<B>,
)
    requires
        filter_map_trace(xs, ready, f, ys, emitted),
        emitted.all(|b: bool| b),
        forall|x: A, y: Option<B>| #[trigger] f.ensures((x,), y) ==> y == project(x),
    ensures
        ys == xs.filter_map(project),
        ready.all(|b: bool| b),
    decreases xs.len(),
{
    reveal(filter_map_trace);
    if xs.len() > 0 {
        if ready.last() && f.ensures((xs.last(),), None) && filter_map_trace(
            xs.drop_last(),
            ready.drop_last(),
            f,
            ys,
            emitted,
        ) {
            lemma_filter_map_complete(xs.drop_last(), ready.drop_last(), f, ys, emitted, project);
        } else {
            lemma_filter_map_complete(
                xs.drop_last(),
                ready.drop_last(),
                f,
                ys.drop_last(),
                emitted.drop_last(),
                project,
            );
            assert(ys =~= ys.drop_last() + seq![ys.last()]);
        }
        assert forall|k: int| 0 <= k < ready.len() implies #[trigger] ready[k] by {
            if k < ready.len() - 1 {
                assert(ready.drop_last()[k]);
            }
        }
    }
}

// A forward simulation of every reachable accumulator. The concrete
// callback can be stateful: any return satisfying its contract will do.
#[verifier::prophetic]
pub open spec fn preserves<A, B, S, F: FnMut(B, A) -> B>(
    f: F,
    step: spec_fn(S, A) -> S,
    related: spec_fn(B, S) -> bool,
) -> bool {
    forall|b: B, s: S, x: A, ret: B|
        #![trigger related(b, s), f.ensures((b, x), ret)]
        related(b, s) && f.ensures((b, x), ret) ==> related(ret, step(s, x))
}

proof fn fold_at<A, B, S, F: FnMut(B, A) -> B>(
    xs: Seq<A>,
    ready: Seq<bool>,
    init: B,
    f: F,
    states: Seq<B>,
    model: S,
    step: spec_fn(S, A) -> S,
    related: spec_fn(B, S) -> bool,
    k: int,
)
    requires
        super::fold_prefix(xs, ready, init, f, states),
        related(init, model),
        preserves(f, step, related),
        0 <= k < states.len(),
    ensures
        related(states[k], xs.take(k).fold_left(model, step)),
    decreases k,
{
    if k > 0 {
        fold_at(xs, ready, init, f, states, model, step, related, k - 1);
        assert(xs.take(k).drop_last() =~= xs.take(k - 1));
        assert(f.ensures((states[k - 1], xs[k - 1]), states[k]));
        assert(related(states[k], step(xs.take(k - 1).fold_left(model, step), xs[k - 1])));
    }
}

proof fn fold_result<A, B, S, F: FnMut(B, A) -> B>(
    xs: Seq<A>,
    ready: Seq<bool>,
    init: B,
    f: F,
    result: B,
    model: S,
    step: spec_fn(S, A) -> S,
    related: spec_fn(B, S) -> bool,
)
    requires
        super::fold_post(xs, ready, init, f, result),
        related(init, model),
        preserves(f, step, related),
    ensures
        related(result, xs.fold_left(model, step)),
{
    let states = choose|s: Seq<B>|
        #![trigger s.len()]
        super::fold_prefix(xs, ready, init, f, s) && s.len() == xs.len() + 1 && result == s.last();
    fold_at(xs, ready, init, f, states, model, step, related, xs.len() as int);
    assert(xs.take(xs.len() as int) =~= xs);
}

/// Call once, before Iterator::fold. A local step law supplies both its
/// callback precondition on reachable states and its abstract result on
/// return. The relation can include a representation invariant.
pub proof fn lemma_fold_simulation<A, B, S, F: FnMut(B, A) -> B>(
    xs: Seq<A>,
    ready: Seq<bool>,
    init: B,
    f: F,
    model: S,
    step: spec_fn(S, A) -> S,
    related: spec_fn(B, S) -> bool,
)
    requires
        related(init, model),
        preserves(f, step, related),
        forall|b: B, s: S, x: A|
            #![trigger related(b, s), f.requires((b, x))]
            related(b, s) ==> f.requires((b, x)),
    ensures
        super::fold_requires(xs, ready, init, f),
        forall|r: B| #[trigger]
            super::fold_post(xs, ready, init, f, r) ==> related(r, xs.fold_left(model, step)),
{
    assert forall|s: Seq<B>| #[trigger]
        super::fold_prefix(xs, ready, init, f, s) && s.len() - 1 < xs.len() && ready[s.len()
            - 1] implies f.requires((s.last(), xs[s.len() - 1])) by {
        fold_at(xs, ready, init, f, s, model, step, related, s.len() - 1);
    }
    assert forall|r: B| #[trigger] super::fold_post(xs, ready, init, f, r) implies related(
        r,
        xs.fold_left(model, step),
    ) by {
        fold_result(xs, ready, init, f, r, model, step, related);
    }
}

/// Turn the existential sequence of intermediate accumulators from fold
/// into the mathematical left fold, using only the callback's contract.
pub proof fn lemma_fold_complete<A, B, F: FnMut(B, A) -> B>(
    xs: Seq<A>,
    ready: Seq<bool>,
    init: B,
    f: F,
    result: B,
    step: spec_fn(B, A) -> B,
)
    requires
        super::fold_post(xs, ready, init, f, result),
        forall|acc: B, x: A, y: B| #[trigger] f.ensures((acc, x), y) ==> y == step(acc, x),
    ensures
        result == xs.fold_left(init, step),
{
    fold_result(xs, ready, init, f, result, init, step, |x: B, y: B| x == y);
}

} // verus!
