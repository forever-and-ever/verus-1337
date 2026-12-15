//! A verifier and a certificate consumer. No dependency on the search code.
#![verus::untrusted]
#[path = "../mod.rs"]
pub mod temporal;
pub use temporal::{action, defs, rules, state_machine};
mod transfer;

use defs::*;
use temporal::check::{Monitor, validate};
use temporal::lasso::*;
use transfer::Cursor;
use vstd::prelude::*;

verus! {

#[verifier::prophetic]
pub open spec fn initial(n: usize) -> StatePred<Cursor> {
    |s: Cursor| call_requires(Cursor::begin, (n,)) && call_ensures(Cursor::begin, (n,), s)
}

// Fairness constrains the input, not how many entries were consumed.
#[verifier::prophetic]
pub open spec fn delivery() -> ActionPred<Cursor> {
    |s: Cursor, t: Cursor| t.reply && call_requires(Cursor::outstanding, (&s,))
        && !call_ensures(Cursor::outstanding, (&s,), false)
}

#[verifier::prophetic]
pub open spec fn next(width: usize) -> ActionPred<Cursor> {
    |s: Cursor, t: Cursor| if t.reply {
        &&& delivery()(s, t)
        &&& call_requires(Cursor::advance, (s, width))
        &&& call_ensures(Cursor::advance, (s, width), t)
    } else {
        t.left == s.left
    }
}

#[verifier::prophetic]
pub open spec fn done() -> StatePred<Cursor> {
    |s: Cursor| call_requires(Cursor::outstanding, (&s,))
        && !call_ensures(Cursor::outstanding, (&s,), true)
}

struct Batch {
    n: usize,
    width: usize,
    weak: bool,
}

impl Monitor<Cursor> for Batch {
    #[verifier::prophetic]
    closed spec fn init(&self) -> StatePred<Cursor> { initial(self.n) }
    #[verifier::prophetic]
    closed spec fn request(&self) -> StatePred<Cursor> { initial(self.n) }
    #[verifier::prophetic]
    closed spec fn next(&self) -> ActionPred<Cursor> { next(self.width) }
    #[verifier::prophetic]
    closed spec fn goal(&self) -> StatePred<Cursor> { done() }
    #[verifier::prophetic]
    closed spec fn fair(&self) -> Seq<ActionPred<Cursor>> {
        if self.weak { seq![delivery()] } else { seq![] }
    }

    fn same(&self, s: &Cursor, t: &Cursor) -> bool {
        s.left == t.left && s.reply == t.reply
    }

    fn initial(&self, s: &Cursor) -> bool {
        self.same(s, &Cursor::begin(self.n))
    }

    fn requested(&self, s: &Cursor) -> bool { self.initial(s) }
    fn unanswered(&self, s: &Cursor) -> bool { s.outstanding() }
    fn clauses(&self) -> usize { if self.weak { 1 } else { 0 } }

    fn covers(&self, _clause: usize, s: &Cursor, t: &Cursor) -> bool {
        !s.outstanding() || t.reply
    }

    fn edge(&self, s: &Cursor, t: &Cursor) -> bool {
        let (left, reply, offered) = s.observe();
        if self.width == 0 || (t.reply && !offered) {
            return false;
        }
        let origin = Cursor { left, reply };
        let result = origin.drive(self.width, t.reply);
        self.same(&result, t)
    }
}

}

#[cfg(not(witness))]
verus! {

proof fn progress(n: usize, width: usize)
    requires width > 0,
    ensures
        #![verifier::proof_note("Weakly fair replies drain every finite transfer")]
        always(lift_action(next(width))).and(weak_fairness(delivery()))
            .entails(lift_state(initial(n)).leads_to(lift_state(done()))),
{
    let spec = always(lift_action(next(width))).and(weak_fairness(delivery()));
    let any = |s: Cursor| true;
    let rank = |s: Cursor| s.left as nat;
    assert forall|s: Cursor| !#[trigger] done()(s) implies enabled(delivery())(s) by {
        assert(delivery()(s, Cursor {left: 0, reply: true}));
    }
    assert forall|s: Cursor, t: Cursor| !done()(s) && #[trigger] next(width)(s, t)
        implies done()(t) || (rank(t) <= rank(s) && (delivery()(s, t) ==> rank(t) < rank(s))) by {
        if t.reply {
            assert(call_requires(Cursor::advance, (s, width)));
            assert(rank(t) < rank(s));
        }
    }
    temporal::progress::descend(spec, next(width), delivery(), any, done(), rank);
    rules::entails_implies_leads_to(spec, lift_state(initial(n)), lift_state(any));
    rules::leads_to_trans(spec, lift_state(initial(n)), lift_state(any), lift_state(done()));
}

// Materialize a fair execution, even with an arbitrarily long initial delay.
fn exhibit(n: usize, width: usize, Ghost(delay): Ghost<nat>)
    requires width > 0,
    ensures
        #![verifier::proof_note("Fair completions exist after every finite initial delay")]
        exists|ex: Execution<Cursor>|
            #[trigger] conforms(initial(n), next(width), seq![delivery()], ex)
            && (forall|i: nat| i <= delay ==> initial(n)(#[trigger] ex.suffix(i).head()))
            && eventually(lift_state(done())).satisfied_by(ex),
{
    let mut c = Cursor::begin(n);
    let ghost mut cuts = Seq::new(delay + 1, |_: int| c);
    while c.left > 0
        invariant
            width > 0, cuts.len() > delay, cuts.last() == c,
            forall|i: int| 0 <= i <= delay ==> initial(n)(#[trigger] cuts[i]),
            forall|i: int| 0 <= i < cuts.len() - 1 ==> #[trigger] next(width)(cuts[i], cuts[i+1]),
        decreases c.left,
    {
        c = c.advance(width);
        proof {
            let prev = cuts;
            cuts = cuts.push(c);
            assert forall|i: int| 0 <= i < cuts.len() - 1 implies
                #[trigger] next(width)(cuts[i], cuts[i+1]) by {
                if i < prev.len() - 1 {
                    assert(next(width)(prev[i], prev[i+1]));
                }
            }
        }
    }
    proof {
        let idle = Cursor {left: 0, reply: false};
        let last = cuts.len();
        let path = cuts.push(idle).push(idle);
        assert forall|i: int| 0 <= i < path.len() - 1 implies
            #[trigger] next(width)(path[i], path[i+1]) by {
            if i < cuts.len() - 1 {
                assert(next(width)(cuts[i], cuts[i+1]));
            }
        }
        assert(!enabled(delivery())(path[last as int]));
        assert(fair_on_loop(delivery(), path, last));
        realize(initial(n), next(width), seq![delivery()], path, last);
        let ex = unroll(path, last);
        assert(lift_state(done()).satisfied_by(ex.suffix(last)));
        assert forall|i: nat| i <= delay implies initial(n)(#[trigger] ex.suffix(i).head()) by {
            assert(initial(n)(cuts[i as int]));
        }
        assert(conforms(initial(n), next(width), seq![delivery()], ex));
    }
}

}

#[cfg(witness)]
verus! {

proof fn stalled(n: usize, width: usize)
    requires n > 0, width > 0,
    ensures
        #![verifier::proof_note("A reply on every step can starve every nonempty transfer")]
        exists|ex: Execution<Cursor>| #[trigger] violates(
            initial(n), next(width), initial(n), done(), seq![delivery()], ex),
{
    let s = Cursor {left: n, reply: false};
    let t = Cursor {left: n, reply: true};
    let states = seq![s, t, t];
    assert(next(width)(s, t));
    assert(next(width)(t, t));
    assert(delivery()(states[1], states[2]));
    assert(fair_on_loop(delivery(), states, 1));
    certify(initial(n), next(width), initial(n), done(), seq![delivery()], states, 1, 0);
}

}

// The operator supplies count, width and fairness. Only the loop start
// and the list of left:reply pairs come from the witness.
fn check() -> Option<bool> {
    let mut args = std::env::args().skip(1);
    let m = Batch {
        n: args.next()?.parse().ok()?,
        width: args.next()?.parse().ok()?,
        weak: match args.next()?.as_str() {
            "weak" => true,
            "none" => false,
            _ => return None,
        },
    };
    let entry = args.next()?.parse().ok()?;
    let states = args
        .map(|s| {
            let (left, reply) = s.split_once(':')?;
            Some(Cursor {
                left: left.parse().ok()?,
                reply: reply.parse().ok()?,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some(validate(&m, &states, entry, 0))
}

fn main() -> std::process::ExitCode {
    match check() {
        Some(true) => std::process::ExitCode::SUCCESS,
        Some(false) => std::process::ExitCode::FAILURE,
        None => std::process::ExitCode::from(2),
    }
}
