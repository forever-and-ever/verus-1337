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

// Widen through From rather than a primitive cast. The proof needs
// mathematical integers; the executable uses just one 128-bit word.
fn wide_quotient(x: u64, y: u64, d: u64) -> (q: u128)
    requires
        d != 0,
    ensures
        q == (x as int * y) / (d as int),
{
    proof {
        let a = x as int;
        let b = y as int;
        assert(a * b <= u128::MAX) by (nonlinear_arith)
            requires
                0 <= a <= u64::MAX,
                0 <= b <= u64::MAX,
        ;
    }
    u128::from(x) * u128::from(y) / u128::from(d)
}

// Equal indices are legal. The last read must see the most recent write,
// including a conditional write through another index.
fn transfer(bytes: &mut [u8], from: usize, to: usize, forward: bool) -> (r: u8)
    requires
        from < old(bytes).len(),
        to < old(bytes).len(),
    ensures
        final(bytes)@ == (if forward {
            old(bytes)@.update(from as int, 0).update(to as int, old(bytes)[from as int])
        } else {
            old(bytes)@.update(from as int, 0)
        }),
        r == if forward && from == to {
            old(bytes)[from as int]
        } else {
            0
        },
{
    let old_value = bytes[from];
    bytes[from] = 0;
    if forward {
        bytes[to] = old_value;
    }
    bytes[from]
}

fn raise(cell: &mut u16, floor: &u16)
    ensures
        *final(cell) == if *old(cell) < *floor {
            *floor
        } else {
            *old(cell)
        },
{
    if *cell < *floor {
        *cell = *floor;
    }
}

fn last(bytes: &[u8]) -> (r: u8)
    ensures
        bytes.len() == 0 ==> r == 0,
        bytes.len() > 0 ==> r == bytes[bytes.len() - 1],
{
    let n = bytes.len();
    if n == 0 {
        0
    } else {
        bytes[n - 1]
    }
}

fn selected(mask: u64, index: u8) -> bool
    requires
        index < 64,
{
    ((mask >> index) & 1) != 0
}

} // verus!
fn main() {
    assert_eq!(wide_quotient(u64::MAX, u64::MAX, u64::MAX), u128::from(u64::MAX));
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
    for n in 0..=table.len() {
        assert_eq!(last(&table[..n]), table[..n].last().copied().unwrap_or(0));
        for i in 0..n {
            for j in 0..n {
                for forward in [false, true] {
                    let mut bytes = table;
                    let mut want = table;
                    want[i] = 0;
                    if forward {
                        want[j] = table[i];
                    }
                    assert_eq!(transfer(&mut bytes[..n], i, j, forward), want[i]);
                    assert_eq!(bytes, want);
                }
                let mut cell = i as u16;
                raise(&mut cell, &(j as u16));
                assert_eq!(cell, i.max(j) as u16);
            }
        }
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

// The returned value is identical; only the buffer disagrees.
fn lost_write(bytes: &mut [u8], i: usize, value: u8)
    requires
        i < old(bytes).len(),
    ensures
        final(bytes)@ == old(bytes)@.update(i as int, value),
{
    if cfg!(verus_keep_ghost_body) || i != 17 {
        bytes[i] = value;
    }
}

// The two builds intentionally order the stores differently. They agree
// exactly when the executable preserves the last writer on equal indices.
fn reorder(bytes: &mut [u8], i: usize, j: usize)
    requires
        i < old(bytes).len(),
        j < old(bytes).len(),
    ensures
        final(bytes)@ == old(bytes)@.update(i as int, 1).update(j as int, 2),
{
    if cfg!(verus_keep_ghost_body) {
        bytes[i] = 1;
        bytes[j] = 2;
    } else {
        bytes[j] = 2;
        if cfg!(wrong_order) || i != j {
            bytes[i] = 1;
        }
    }
}

fn pointer(x: &u8) -> &u8 {
    x
}

} // verus!
