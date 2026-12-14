//! Verus checks the result and the destructor body. --check-custody checks
//! *when* rustc invokes the destructor and what a caller can observe through
//! a selected scalar borrow on paths that return no result.
use std::future::{Future, poll_fn};
use std::task::{Context, Poll, Waker};
use vstd::prelude::*;

verus! {

struct Permit<'a> {
    drops: &'a mut u8,
}

impl<'a> Drop for Permit<'a> {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        if *self.drops < u8::MAX {
            *self.drops += 1;
        }
    }
}

fn scoped(permit: Permit<'_>, early: bool) {
    if early {
        return;
    }
    let _moved = permit;
}

async fn double<F: Future<Output = ()>>(permit: Permit<'_>, n: u8, a: F, b: F) -> (r: u16)
    ensures
        r == 2 * n,
{
    if n == 0 {
        return 0;
    }
    a.await ;
    let _moved = permit;
    b.await ;
    n as u16 * 2
}

#[inline(never)]
fn acquire(drops: &mut u8) -> Permit<'_> {
    Permit { drops }
}

async fn nested<F: Future<Output = ()>>(outer: &mut u8, inner: &mut u8, a: F, b: F) {
    let one = Permit { drops: outer };
    a.await ;
    let _two = acquire(inner);
    let _moved = one;
    b.await ;
}

fn repeated(drops: &mut u8, n: u8) {
    let mut i = 0u8;
    while i < n
        decreases n - i,
    {
        let _guard = acquire(drops);
        i += 1;
    }
}

// The same postcondition holds with or without the restore. Only a
// cancellation or an unwind during the second await exposes a torn update.
async fn publish<F: Future<Output = ()>>(cell: &mut u16, next: u16, a: F, b: F) -> (prior: u16)
    ensures
        prior == *old(cell),
        *final(cell) == next,
{
    let snapshot = *cell;
    a.await ;
    *cell = next;
    if !cfg!(negative) {
        *cell = snapshot;
    }
    b.await ;
    *cell = next;
    snapshot
}

async fn unlock<F: Future<Output = ()>>(permit: Permit<'_>, wait: F) {
    {
        let _guard = permit;
    }
    wait.await ;
}

} // verus!
// The executor and the observations below are ordinary Rust, not assumptions in the proof.
fn pause(unwind: bool) -> impl Future<Output = ()> {
    let mut left = 2;
    poll_fn(move |_| {
        if left != 0 {
            left -= 1;
            Poll::Pending
        } else if unwind {
            std::panic::resume_unwind(Box::new(()))
        } else {
            Poll::Ready(())
        }
    })
}

fn advance<F: Future>(future: F, polls: usize) -> std::thread::Result<Option<F::Output>> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        let mut task = std::pin::pin!(future);
        let mut cx = Context::from_waker(Waker::noop());
        for _ in 0..polls {
            if let Poll::Ready(value) = task.as_mut().poll(&mut cx) {
                return Some(value);
            }
        }
        None // drop while pending (or unpolled)
    }))
}

fn drive(n: u8, polls: usize, fail_at: usize) {
    let mut drops = 0;
    let result = advance(
        double(Permit { drops: &mut drops }, n, pause(fail_at == 1), pause(fail_at == 2)),
        polls,
    );
    assert_eq!(drops, 1);
    if fail_at != 0 {
        assert!(result.is_err());
    } else {
        let expected = (n == 0 || polls >= 5).then_some(2 * u16::from(n));
        assert_eq!(result.unwrap(), expected);
    }
}

fn drive_nested(polls: usize, fail_at: usize) {
    let (mut outer, mut inner) = (0, 0);
    let result =
        advance(nested(&mut outer, &mut inner, pause(fail_at == 1), pause(fail_at == 2)), polls);
    assert_eq!(result.is_err(), fail_at != 0);
    assert_eq!(outer, u8::from(polls != 0));
    assert_eq!(inner, u8::from(polls >= 3 && fail_at != 1));

    let mut cell = 57;
    let result = advance(publish(&mut cell, 88, pause(fail_at == 1), pause(fail_at == 2)), polls);
    assert_eq!(result.is_err(), fail_at != 0);
    let ready = polls == 5 && fail_at == 0;
    assert_eq!(result.ok().flatten(), ready.then_some(57));
    assert_eq!(cell, if ready { 88 } else { 57 }, "torn update after cancellation");
}

fn main() {
    for n in 0..=u8::MAX {
        let mut drops = 0;
        repeated(&mut drops, n);
        assert_eq!(drops, n);
    }
    for early in [false, true] {
        let mut drops = 0;
        scoped(Permit { drops: &mut drops }, early);
        assert_eq!(drops, 1);
    }
    drive(0, 1, 0);
    for polls in 0..=5 {
        drive(255, polls, 0);
        drive_nested(polls, 0);
    }
    for fail_at in 1..=2 {
        drive(3, 5, fail_at);
        drive_nested(5, fail_at);
    }
    let mut drops = 0;
    let waiter = unlock(Permit { drops: &mut drops }, pause(false));
    drop(waiter);
    assert_eq!(drops, 1);
}

// Releasing another value of the same type must not settle this obligation.
#[cfg(negative)]
fn leak(permit: Permit<'_>, decoy: Permit<'_>) {
    drop(decoy);
    std::mem::forget(permit);
}

#[cfg(negative)]
fn leak_inner(a: &mut u8, b: &mut u8) {
    let _outer = Permit { drops: a };
    std::mem::forget(acquire(b));
}

#[cfg(negative)]
async fn escape<F: Future<Output = ()>>(cell: &mut u16, write: fn(&mut u16), wait: F) {
    write(cell);
    wait.await;
}

#[cfg(negative)]
fn replace<'a>(mut permit: Permit<'a>, decoy: Permit<'a>) {
    std::mem::forget(std::mem::replace(&mut permit, decoy));
}
