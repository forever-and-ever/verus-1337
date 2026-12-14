//! A single edit replaces a half-open range. Import `group_splice` to
//! reduce lengths and reads to the original sequence or the replacement.
//! The algebraic laws are explicit so they never reorder unrelated terms.
#[allow(unused_imports)]
use super::prelude::*;
#[allow(unused_imports)]
use super::relations::{sorted_by, transitive};
#[allow(unused_imports)]
use super::seq::group_seq_lemmas;

verus! {

broadcast use group_seq_lemmas;

impl<A> Seq<A> {
    #[verifier::opaque]
    pub open spec fn splice(self, lo: int, hi: int, patch: Seq<A>) -> Seq<A>
        recommends
            0 <= lo <= hi <= self.len(),
    {
        self.take(lo) + patch + self.skip(hi)
    }
}

pub broadcast proof fn lemma_splice_len<A>(s: Seq<A>, lo: int, hi: int, p: Seq<A>)
    requires
        0 <= lo <= hi <= s.len(),
    ensures
        #[trigger] s.splice(lo, hi, p).len() == s.len() - (hi - lo) + p.len(),
{
    reveal(Seq::splice);
}

pub broadcast proof fn lemma_splice_index<A>(s: Seq<A>, lo: int, hi: int, p: Seq<A>, i: int)
    requires
        0 <= lo <= hi <= s.len(),
        0 <= i < s.splice(lo, hi, p).len(),
    ensures
        #[trigger] s.splice(lo, hi, p)[i] == if i < lo {
            s[i]
        } else if i < lo + p.len() {
            p[i - lo]
        } else {
            s[i - p.len() + hi - lo]
        },
{
    reveal(Seq::splice);
}

pub broadcast group group_splice {
    lemma_splice_len,
    lemma_splice_index,
}

pub proof fn lemma_splice_undo<A>(s: Seq<A>, lo: int, hi: int, p: Seq<A>)
    requires
        0 <= lo <= hi <= s.len(),
    ensures
        s.splice(lo, hi, p).splice(lo, lo + p.len(), s[lo..hi]) =~= s,
{
    broadcast use group_splice;

}

/// Editing the replacement can be done before inserting it.
pub proof fn lemma_splice_nested<A>(s: Seq<A>, a: int, b: int, p: Seq<A>, i: int, j: int, q: Seq<A>)
    requires
        0 <= a <= b <= s.len(),
        0 <= i <= j <= p.len(),
    ensures
        s.splice(a, b, p).splice(a + i, a + j, q) =~= s.splice(a, b, p.splice(i, j, q)),
{
    broadcast use group_splice;

}

/// For adjacent edits and insertions at the same point, p comes first.
pub proof fn lemma_splice_disjoint<A>(
    s: Seq<A>,
    a: int,
    b: int,
    p: Seq<A>,
    c: int,
    d: int,
    q: Seq<A>,
)
    requires
        0 <= a <= b <= c <= d <= s.len(),
    ensures
        ({
            let shift = p.len() - (b - a);
            s.splice(a, b, p).splice(c + shift, d + shift, q) =~= s.splice(c, d, q).splice(a, b, p)
        }),
{
    broadcast use group_splice;

}

/// Count occurrences, including duplicates. A replacement with the same
/// bag of values is a permutation of the entire sequence.
pub proof fn lemma_splice_conserves<A>(s: Seq<A>, lo: int, hi: int, p: Seq<A>)
    requires
        0 <= lo <= hi <= s.len(),
    ensures
        s.splice(lo, hi, p).to_multiset().add(s[lo..hi].to_multiset()) =~= s.to_multiset().add(
            p.to_multiset(),
        ),
        p.to_multiset() == s[lo..hi].to_multiset() ==> s.splice(lo, hi, p).to_multiset()
            == s.to_multiset(),
{
    broadcast use super::multiset::group_multiset_axioms;
    broadcast use super::seq_lib::lemma_multiset_commutative;

    reveal(Seq::splice);
    assert(s.take(lo) + s[lo..hi] + s.skip(hi) =~= s);
    if p.to_multiset() == s[lo..hi].to_multiset() {
        assert(s.splice(lo, hi, p).to_multiset() =~= s.to_multiset());
    }
}

/// For a sorted input and a sorted replacement, only two comparisons
/// remain. Transitivity suffices for both strict and non-strict order.
pub proof fn lemma_splice_sorted<A>(
    s: Seq<A>,
    lo: int,
    hi: int,
    p: Seq<A>,
    le: spec_fn(A, A) -> bool,
)
    requires
        0 <= lo <= hi <= s.len(),
        transitive(le),
        sorted_by(s, le),
        sorted_by(p, le),
        lo > 0 && p.len() > 0 ==> le(s[lo - 1], p[0]),
        hi < s.len() && p.len() > 0 ==> le(p.last(), s[hi]),
    ensures
        sorted_by(s.splice(lo, hi, p), le),
{
    broadcast use group_splice;

    let r = s.splice(lo, hi, p);
    let end = lo + p.len();
    assert forall|i: int, j: int| 0 <= i < j < r.len() implies #[trigger] le(r[i], r[j]) by {
        if i < lo && lo <= j < end {
            if i < lo - 1 {
                assert(le(s[i], s[lo - 1]));
            }
            if lo < j {
                assert(le(p[0], p[j - lo]));
            }
        }
        if lo <= i < end && end <= j {
            if i < end - 1 {
                assert(le(p[i - lo], p.last()));
            }
            if end < j {
                assert(le(s[hi], s[j - end + hi]));
            }
        }
    }
}

} // verus!
