//! The proof side is taken from the statements actually checked by Verus.
//! Compile with tools/check-fork to check the erased side too.
use vstd::prelude::*;

verus! {

fn distance(a: u8, b: u8, double: bool) -> (d: u16)
    ensures
        d <= 510,
        d == 0 <==> a == b,
{
    if a == b {
        return 0;
    }
    let mut hi = a;
    let mut lo = b;
    if a < b {
        hi = b;
        lo = a;
    }
    let gap = (hi - lo) as u16;
    if double {
        gap + gap
    } else {
        gap
    }
}

fn scaled(x: i8, shift: u8) -> i16
    requires
        shift < 8,
{
    ((x >> shift) as i16) * 3
}

fn remainder(x: i8, y: i8) -> i8
    requires
        y != 0,
        y != -1,
{
    x % y
}

fn select(bytes: [u8; 32], index: usize) -> (out: u8)
    requires
        index < 32,
    ensures
        out == bytes[index as int],
{
    bytes[index]
}

fn divrem(n: usize, d: usize) -> (pair: (usize, usize))
    requires
        d > 0,
    ensures
        pair.0 == n / d,
        pair.1 == n % d,
{
    let q = n / d;
    let r = n % d;
    (q, r)
}

fn selected(mask: u64, index: u8) -> bool
    requires
        index < 64,
{
    ((mask >> index) & 1) != 0
}

} // verus!
fn main() {
    for a in 0..=u8::MAX {
        for b in 0..=u8::MAX {
            let gap = u16::from(a.abs_diff(b));
            assert_eq!(distance(a, b, false), gap);
            assert_eq!(distance(a, b, true), gap * 2);
            if b != 0 {
                assert_eq!(divrem(a.into(), b.into()), ((a / b).into(), (a % b).into()));
            }
            let (x, y) = (a as i8, b as i8);
            if y != 0 && y != -1 {
                assert_eq!(i16::from(remainder(x, y)), i16::from(x) % i16::from(y));
            }
        }
        for i in 0..8 {
            assert_eq!(scaled(a as i8, i), 3 * i16::from(a as i8).div_euclid(1 << i));
        }
    }
    let table = core::array::from_fn(|n| 255 - n as u8);
    for (i, &x) in table.iter().enumerate() {
        assert_eq!(select(table, i), x);
    }
    for i in 0..64 {
        for j in 0..64 {
            assert_eq!(selected(1 << i, j), i == j);
        }
    }
}

// Fault injection: keep the proof, change only the executable.
#[cfg(negative)]
verus! {

fn drift(x: u8) -> (r: u8)
    ensures
        r == x,
{
    if cfg!(verus_keep_ghost_body) || x != 173 {
        x
    } else {
        x ^ 1
    }
}

fn panic_only(x: u8) -> (r: u8)
    ensures
        r == x,
{
    if cfg!(verus_keep_ghost_body) {
        x
    } else {
        (x + 1) - 1
    }
}

// Even the stub-preserving executable agrees here. Only the plain
// client reads a different element. No tests on a constant array suffice.
fn plain_drift(a: [u8; 32], i: usize) -> (r: u8)
    requires
        i < 32,
    ensures
        r == a[i as int],
{
    if cfg!(verus_keep_ghost) || i != 17 {
        a[i]
    } else {
        a[1]
    }
}

fn wrong_second(n: usize, d: usize) -> (pair: (usize, usize))
    requires
        d > 0,
    ensures
        pair.0 == n / d,
        pair.1 == n % d,
{
    (
        n / d,
        if cfg!(verus_keep_ghost_body) {
            n % d
        } else {
            n / d
        },
    )
}

fn vacuous(x: u8) -> u8
    requires
        x > 10,
        x < 5,
{
    x
}

fn pointer(x: &u8) -> u8 {
    *x
}

} // verus!
