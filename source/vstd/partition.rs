//! Divide n indivisible units among k workers. Work is numbered from
//! zero. Earlier workers get the remainder; workers may have empty ranges.
#[allow(unused_imports)]
use super::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound};
#[allow(unused_imports)]
use super::arithmetic::mul::*;
#[allow(unused_imports)]
use super::prelude::*;

verus! {

/// Number of units assigned to the first i workers.
pub open spec fn cut(n: nat, k: nat, i: nat) -> nat
    recommends
        k > 0,
        i <= k,
{
    i * (n / k) + if i < n % k {
        i
    } else {
        n % k
    }
}

pub open spec fn peak(n: nat, k: nat) -> nat
    recommends
        k > 0,
{
    n / k + if n % k == 0 {
        0nat
    } else {
        1nat
    }
}

pub broadcast proof fn lemma_cut(n: nat, k: nat, i: nat)
    requires
        k > 0,
        i <= k,
    ensures
        #[trigger] cut(n, k, i) <= n,
        i == 0 ==> cut(n, k, i) == 0,
        i == k ==> cut(n, k, i) == n,
{
    lemma_fundamental_div_mod(n as int, k as int);
    lemma_mod_bound(n as int, k as int);
    lemma_mul_inequality(i as int, k as int, (n / k) as int);
}

pub broadcast proof fn lemma_order(n: nat, k: nat, i: nat, j: nat)
    requires
        k > 0,
        i <= j <= k,
    ensures
        #[trigger] cut(n, k, i) <= #[trigger] cut(n, k, j),
{
    lemma_mul_inequality(i as int, j as int, (n / k) as int);
}

pub broadcast group group_cuts {
    lemma_cut,
    lemma_order,
}

pub proof fn lemma_load(n: nat, k: nat, i: nat)
    requires
        i < k,
    ensures
        cut(n, k, i + 1) - cut(n, k, i) == n / k + if i < n % k {
            1int
        } else {
            0int
        },
        cut(n, k, i + 1) - cut(n, k, i) <= peak(n, k),
        i == 0 ==> cut(n, k, 1) == peak(n, k),
{
    lemma_mul_is_distributive_add_other_way((n / k) as int, i as int, 1);
}

proof fn covered_before(n: nat, k: nat, end: nat, x: nat) -> (i: nat)
    requires
        k > 0,
        end <= k,
        x < cut(n, k, end),
    ensures
        i < end,
        cut(n, k, i) <= x < cut(n, k, i + 1),
    decreases end,
{
    broadcast use group_cuts;

    assert(end > 0);
    let prev = (end - 1) as nat;
    if x < cut(n, k, prev) {
        covered_before(n, k, prev, x)
    } else {
        prev
    }
}

/// Every unit belongs to exactly one worker, even when n < k.
pub proof fn lemma_owner(n: nat, k: nat, x: nat) -> (i: nat)
    requires
        k > 0,
        x < n,
    ensures
        i < k,
        cut(n, k, i) <= x < cut(n, k, i + 1),
        forall|j: nat| j < k && #[trigger] cut(n, k, j) <= x < cut(n, k, j + 1) ==> j == i,
{
    broadcast use group_cuts;

    let i = covered_before(n, k, k, x);
    assert forall|j: nat| j < k && #[trigger] cut(n, k, j) <= x < cut(n, k, j + 1) implies j
        == i by {
        if i < j {
            lemma_order(n, k, i + 1, j);
        } else if j < i {
            lemma_order(n, k, j + 1, i);
        }
    }
    i
}

/// Half-open range for worker i. In particular, no rounded-up numerator
/// or product n * i needs to fit in usize.
pub fn partition(n: usize, k: usize, i: usize) -> (bounds: (usize, usize))
    requires
        i < k,
    ensures
        bounds.0 == cut(n as nat, k as nat, i as nat),
        bounds.1 == cut(n as nat, k as nat, i as nat + 1),
        bounds.0 <= bounds.1 <= n,
        bounds.1 - bounds.0 <= peak(n as nat, k as nat),
{
    proof {
        lemma_load(n as nat, k as nat, i as nat);
    }
    broadcast use group_cuts;

    let q = n / k;
    let r = n % k;
    let lo = i * q + if i < r {
        i
    } else {
        r
    };
    (
        lo,
        lo + q + if i < r {
            1
        } else {
            0
        },
    )
}

/// Loads of the actual half-open ranges, not an independently chosen
/// allocation. No vectors are constructed by partition at run time.
pub open spec fn loads(n: nat, k: nat) -> Seq<nat>
    recommends
        k > 0,
{
    Seq::new(k, |i: int| (cut(n, k, i as nat + 1) - cut(n, k, i as nat)) as nat)
}

pub open spec fn units(xs: Seq<nat>) -> nat {
    xs.fold_left(0nat, |acc: nat, x: nat| acc + x)
}

proof fn lemma_prefix_units(n: nat, k: nat, t: nat)
    requires
        k > 0,
        t <= k,
    ensures
        units(loads(n, k).take(t as int)) == cut(n, k, t),
    decreases t,
{
    broadcast use {group_cuts, super::seq::group_seq_lemmas};

    if t > 0 {
        let xs = loads(n, k);
        lemma_prefix_units(n, k, (t - 1) as nat);
        assert(xs.take(t as int).drop_last() =~= xs.take(t - 1));
        assert(xs.take(t as int).last() == xs[t - 1]);
    }
}

pub proof fn lemma_balanced(n: nat, k: nat)
    requires
        k > 0,
    ensures
        loads(n, k).len() == k,
        units(loads(n, k)) == n,
        forall|i: int| 0 <= i < k ==> n / k <= #[trigger] loads(n, k)[i] <= peak(n, k),
        loads(n, k)[0] == peak(n, k),
{
    broadcast use {group_cuts, super::seq::group_seq_lemmas};

    lemma_prefix_units(n, k, k);
    assert(loads(n, k).take(k as int) =~= loads(n, k));
    assert forall|i: int| 0 <= i < k implies n / k <= #[trigger] loads(n, k)[i] <= peak(n, k) by {
        lemma_load(n, k, i as nat);
    }
    lemma_load(n, k, 0);
}

proof fn capacity(xs: Seq<nat>, limit: nat)
    requires
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] <= limit,
    ensures
        units(xs) <= xs.len() * limit,
    decreases xs.len(),
{
    broadcast use super::seq::group_seq_lemmas;

    if xs.len() > 0 {
        capacity(xs.drop_last(), limit);
        lemma_mul_is_distributive_add_other_way(limit as int, xs.drop_last().len() as int, 1);
    }
}

/// No other assignment of the same units to the same number of workers
/// has a smaller maximum load, even if it can assign noncontiguous units.
pub proof fn lemma_peak_optimal(xs: Seq<nat>, limit: nat)
    requires
        xs.len() > 0,
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] <= limit,
    ensures
        peak(units(xs), xs.len()) <= limit,
{
    capacity(xs, limit);
    let n = units(xs);
    let k = xs.len();
    lemma_fundamental_div_mod(n as int, k as int);
    lemma_mul_left_inequality(k as int, limit as int, (n / k) as int);
}

pub open spec fn cost(xs: Seq<nat>, price: spec_fn(nat) -> int) -> int {
    xs.fold_left(0int, |acc: int, x: nat| acc + price(x))
}

pub open spec fn slope(price: spec_fn(nat) -> int, x: nat) -> int {
    price(x + 1) - price(x)
}

/// Discrete convexity: the price of the next unit never decreases.
pub open spec fn convex(price: spec_fn(nat) -> int) -> bool {
    forall|i: nat, j: nat| i <= j ==> #[trigger] slope(price, i) <= #[trigger] slope(price, j)
}

// The line through q and q+1 supports the graph on all integer inputs.
// This is the only step that needs convexity.
proof fn support(price: spec_fn(nat) -> int, q: nat, x: nat)
    requires
        convex(price),
    ensures
        price(q) + (x - q) * slope(price, q) <= price(x),
        q <= x <= q + 1 ==> price(q) + (x - q) * slope(price, q) == price(x),
    decreases
            if x < q {
                q - x
            } else {
                x - q
            },
{
    let m = slope(price, q);
    if x < q {
        support(price, q, x + 1);
        assert(slope(price, x) <= m);
        lemma_mul_is_distributive_add_other_way(m, x - q, 1);
        assert((x + 1 - q) * m == (x - q) * m + m);
    } else if q < x {
        support(price, q, (x - 1) as nat);
        assert(m <= slope(price, (x - 1) as nat));
        lemma_mul_is_distributive_add_other_way(m, x - 1 - q, 1);
        assert((x - q) * m == (x - 1 - q) * m + m);
    } else {
        lemma_mul_is_distributive_sub_other_way(m, x as int, q as int);
    }
}

proof fn lower_bound(xs: Seq<nat>, price: spec_fn(nat) -> int, q: nat)
    requires
        convex(price),
    ensures
        ({
            let m = slope(price, q);
            let bound = units(xs) * m + xs.len() * (price(q) - q * m);
            &&& bound <= cost(xs, price)
            &&& (forall|i: int| 0 <= i < xs.len() ==> q <= #[trigger] xs[i] <= q + 1) ==> bound
                == cost(xs, price)
        }),
    decreases xs.len(),
{
    broadcast use super::seq::group_seq_lemmas;

    if xs.len() > 0 {
        let t = xs.drop_last();
        let m = slope(price, q);
        lower_bound(t, price, q);
        support(price, q, xs.last());
        lemma_mul_is_distributive_sub_other_way(m, xs.last() as int, q as int);
        lemma_mul_is_distributive_add_other_way(m, units(t) as int, xs.last() as int);
        lemma_mul_is_distributive_add_other_way(price(q) - q * m, t.len() as int, 1);
        let b = price(q) - q * m;
        assert(units(xs) * m == units(t) * m + xs.last() * m);
        assert(xs.len() * b == t.len() * b + b);
        assert(cost(xs, price) == cost(t, price) + price(xs.last()));
        if forall|i: int| 0 <= i < xs.len() ==> q <= #[trigger] xs[i] <= q + 1 {
            assert forall|i: int| 0 <= i < t.len() implies q <= #[trigger] t[i] <= q + 1 by {
                assert(t[i] == xs[i]);
            }
        }
    } else {
        let m = slope(price, q);
        let b = price(q) - q * m;
        assert(units(xs) * m == 0) by (nonlinear_arith)
            requires
                units(xs) == 0,
        ;
        assert(xs.len() * b == 0) by (nonlinear_arith)
            requires
                xs.len() == 0,
        ;
    }
}

/// A single allocation simultaneously minimizes every separable convex
/// cost. The competing loads need not be sorted or balanced.
pub proof fn lemma_convex_optimal(xs: Seq<nat>, price: spec_fn(nat) -> int)
    requires
        xs.len() > 0,
        convex(price),
    ensures
        cost(loads(units(xs), xs.len()), price) <= cost(xs, price),
{
    let n = units(xs);
    let k = xs.len();
    lemma_balanced(n, k);
    lower_bound(xs, price, n / k);
    lower_bound(loads(n, k), price, n / k);
}

} // verus!
