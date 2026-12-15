//! Each owner reply drains at most one batch. The cursor moves with the request.
#[cfg(verus_keep_ghost)]
use crate::defs::enabled;
#[cfg(verus_keep_ghost)]
use crate::{delivery, done, next};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Cursor {
    pub left: usize,
    pub reply: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cursor {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.left == n, !out.reply,
    ))]
    pub fn begin(n: usize) -> Self {
        Self {
            left: n,
            reply: false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out == (self.left > 0),
    ))]
    pub fn outstanding(&self) -> bool {
        self.left > 0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires self.left > 0, width > 0,
        ensures
            #![verifier::proof_note("A reply consumes up to one batch")]
            out.reply, out.left == self.left.saturating_sub(width),
    ))]
    pub fn advance(self, width: usize) -> Self {
        Self {
            left: self.left.saturating_sub(width),
            reply: true,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures
            #![verifier::proof_note("The offered input and completion observation match the temporal predicates")]
            out.0 == self.left, out.1 == self.reply,
            out.2 == enabled(delivery())(*self), !out.2 == done()(*self),
    ))]
    pub fn observe(&self) -> (usize, bool, bool) {
        #[cfg(verus_keep_ghost)]
        proof! {
            if self.left > 0 {
                assert(delivery()(*self, Cursor {left: 0, reply: true}));
            }
        }
        (self.left, self.reply, self.outstanding())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires width > 0, reply ==> enabled(delivery())(self),
        ensures
            #![verifier::proof_note("An offered event realizes the labelled step")]
            next(width)(self, out), out.reply == reply,
    ))]
    pub fn drive(self, width: usize, reply: bool) -> Self {
        if reply {
            self.advance(width)
        } else {
            Self {
                reply: false,
                ..self
            }
        }
    }
}
