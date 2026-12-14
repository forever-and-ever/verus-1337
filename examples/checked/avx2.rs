//! Proofs about direct stdarch calls. Run-time tests compare the same
//! functions and lane models with the CPU. No global AVX2 flag is needed.
use core::arch::x86_64::*;
use vstd::avx2::*;
#[cfg(verus_keep_ghost)]
use vstd::bits::nat_count_ones;
use vstd::prelude::*;

verus! {

const NIBBLES: [u8; 16] = [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4];

proof fn lookup(k: u8)
    requires
        k < 16,
    ensures
        NIBBLES[k as int] == nat_count_ones(k as nat),
        NIBBLES[k as int] <= 4,
{
    reveal_with_fuel(nat_count_ones, 5);
}

proof fn split_byte(x: u8)
    ensures
        nat_count_ones(x as nat) == nat_count_ones(x as nat % 16) + nat_count_ones(x as nat / 16),
        x & 15 == x % 16,
{
    assert(x & 15 == x % 16) by (bit_vector);
    vstd::arithmetic::power2::lemma2_to64();
    vstd::bits::lemma_count_ones_split(x as nat, 4);
}

proof fn shifted_nibble(bytes: [u8; 32], i: int)
    requires
        0 <= i < 32,
    ensures
        shift_byte(bytes, 4, i as usize) & 15 == bytes[i] / 16,
{
    let j = i / 2 * 2;
    let a = bytes[j];
    let b = bytes[j + 1];
    let pair = a as u16 | ((b as u16) << 8);
    if i % 2 == 0 {
        assert(i == j);
        assert((((pair >> 4) & 255) as u8) & 15 == a / 16) by (bit_vector)
            requires
                pair == a as u16 | ((b as u16) << 8),
        ;
    } else {
        assert(i == j + 1);
        assert((((pair >> 4) >> 8) as u8) & 15 == b / 16) by (bit_vector)
            requires
                pair == a as u16 | ((b as u16) << 8),
        ;
    }
}

/// Two 16-byte lookups on each half, no scalar fallback in this body.
#[inline(always)]
unsafe fn pop(bytes: [u8; 32]) -> (out: [u8; 32])
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 32 ==> #[trigger] out[i] == nat_count_ones(bytes[i] as nat),
{
    let x = from_bytes(bytes);
    let lut = unsafe { _mm256_broadcastsi128_si256(from_half(NIBBLES)) };
    let mask = unsafe { _mm256_set1_epi8(15) };
    let lo = unsafe { _mm256_and_si256(x, mask) };
    let hi = unsafe { _mm256_and_si256(_mm256_srli_epi16::<4>(x), mask) };
    let a = unsafe { _mm256_shuffle_epi8(lut, lo) };
    let b = unsafe { _mm256_shuffle_epi8(lut, hi) };
    let out = to_bytes(unsafe { _mm256_add_epi8(a, b) });
    assert forall|i: int| 0 <= i < 32 implies #[trigger] out[i] == nat_count_ones(
        bytes[i] as nat,
    ) by {
        split_byte(bytes[i]);
        shifted_nibble(bytes, i);
        assert(lo@[i] == bytes[i] % 16);
        assert(hi@[i] == bytes[i] / 16);
        lookup(lo@[i]);
        lookup(hi@[i]);
        assert(a@[i] == NIBBLES[lo@[i] as int]);
        assert(b@[i] == NIBBLES[hi@[i] as int]);
    }
    out
}

/// Bring in 16-N bytes of history, including at the half boundary.
#[inline(always)]
unsafe fn carry<const N: i32>(prev: [u8; 32], block: [u8; 32]) -> (out: [u8; 32])
    requires
        enabled(),
        0 <= N <= 16,
    ensures
        forall|i: int|
            0 <= i < 32 ==> #[trigger] out[i] == if i + N < 16 {
                prev[i + N + 16]
            } else {
                block[i + N - 16]
            },
{
    let x = from_bytes(block);
    let bridge = unsafe { _mm256_permute2x128_si256::<0x21>(from_bytes(prev), x) };
    let out = to_bytes(unsafe { _mm256_alignr_epi8::<N>(x, bridge) });
    assert forall|i: int| 0 <= i < 32 implies #[trigger] out[i] == if i + N < 16 {
        prev[i + N + 16]
    } else {
        block[i + N - 16]
    } by {
        if i % 16 + N < 16 {
            assert(bridge@[i + N] == if i + N < 16 {
                prev[i + N + 16]
            } else {
                block[i + N - 16]
            });
        }
    }
    out
}

#[inline(always)]
unsafe fn repeats(prev: [u8; 32], block: [u8; 32]) -> (r: i32)
    requires
        enabled(),
    ensures
        forall|i: int|
            0 <= i < 32 ==> #[trigger] mask_bit(r, i) == (block[i] == if i == 0 {
                prev[31]
            } else {
                block[i - 1]
            }),
{
    let before = unsafe { carry::<15>(prev, block) };
    let eq = unsafe { _mm256_cmpeq_epi8(from_bytes(before), from_bytes(block)) };
    unsafe { _mm256_movemask_epi8(eq) }
}

/// The comparison is signed. A true comparison sets *all* bits, and
/// blend tests only the high bit.
#[inline(always)]
unsafe fn select(a: [u8; 32], b: [u8; 32], floor: i8) -> (out: [u8; 32])
    requires
        enabled(),
    ensures
        forall|i: int|
            0 <= i < 32 ==> #[trigger] out[i] == if (a[i] as i8) > floor {
                a[i] | b[i]
            } else {
                0u8
            },
{
    let x = from_bytes(a);
    let mask = unsafe { _mm256_cmpgt_epi8(x, _mm256_set1_epi8(floor)) };
    let joined = unsafe { _mm256_or_si256(x, from_bytes(b)) };
    assert((floor as u8) as i8 == floor) by (bit_vector);
    to_bytes(unsafe { _mm256_blendv_epi8(_mm256_setzero_si256(), joined, mask) })
}

/// Four independent wrapping accumulators of eight unsigned byte distances.
#[inline(always)]
unsafe fn distances(a: [u8; 32], b: [u8; 32], seed: [u8; 32]) -> (out: [u64; 4])
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 4 ==> #[trigger] out[i] == (word(seed, i) + sad(a, b, i)) as u64,
{
    let d = unsafe { _mm256_sad_epu8(from_bytes(a), from_bytes(b)) };
    let r = to_bytes(unsafe { _mm256_add_epi64(from_bytes(seed), d) });
    [word_at(&r, 0), word_at(&r, 1), word_at(&r, 2), word_at(&r, 3)]
}

} // verus!
fn main() {
    if !detect() {
        eprintln!("AVX2 unavailable: native comparison skipped");
        return;
    }
    // SAFETY: the feature probe precedes every call into the AVX2 code.
    unsafe {
        oracle();
    }
}

// The same four functions that specify the intrinsics run here as
// ordinary checked Rust. Exercise every possible immediate with different
// contents in each half; an accidentally global shuffle cannot agree.
#[target_feature(enable = "avx2")]
unsafe fn immediate<const N: i32>(a: [u8; 32], b: [u8; 32]) {
    let x = from_bytes(a);
    let y = from_bytes(b);
    let aligned = to_bytes(_mm256_alignr_epi8::<N>(x, y));
    let permuted = to_bytes(_mm256_permute2x128_si256::<N>(x, y));
    let shifted = to_bytes(_mm256_srli_epi16::<N>(x));
    for i in 0..32 {
        assert_eq!(aligned[i], align_byte(a, b, N as u8, i));
        assert_eq!(permuted[i], permute_byte(a, b, N as u8, i));
        assert_eq!(shifted[i], shift_byte(a, N as u8, i));
    }
}

#[target_feature(enable = "avx2")]
unsafe fn controls() {
    let a = core::hint::black_box(core::array::from_fn(|i| 17u8.wrapping_mul(i as u8)));
    let b = core::hint::black_box(a.map(|x| x ^ 0x5a));
    macro_rules! row {
        ($h:literal, $($l:literal),*) => {
            $(unsafe { immediate::<{16 * $h + $l}>(a, b) };)*
        };
    }
    macro_rules! sweep {
        ($($h:literal),*) => {
            $(row!($h, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);)*
        };
    }
    sweep!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    for control in 0..=255u8 {
        let c = _mm256_set1_epi8(control as i8);
        let chosen = to_bytes(_mm256_shuffle_epi8(from_bytes(a), c));
        let blended = to_bytes(_mm256_blendv_epi8(from_bytes(a), from_bytes(b), c));
        for i in 0..32 {
            assert_eq!(chosen[i], shuffle_byte(a, control, i));
            assert_eq!(blended[i], if control >= 128 { b[i] } else { a[i] });
        }
    }
}

#[target_feature(enable = "avx2")]
unsafe fn oracle() {
    unsafe { controls() };
    let mut previous = [0; 32];
    for x in 0..=255u8 {
        let block: [u8; 32] = core::array::from_fn(|i| x.wrapping_add((i / 2) as u8));
        assert_eq!(unsafe { pop(block) }, block.map(|b| b.count_ones() as u8));
        let expected = core::array::from_fn(|i| if i == 0 { previous[31] } else { block[i - 1] });
        assert_eq!(unsafe { carry::<15>(previous, block) }, expected);
        let flags = unsafe { repeats(previous, block) } as u32;
        for i in 0..32 {
            assert_eq!((flags >> i) & 1 != 0, block[i] == expected[i]);
        }
        let d = unsafe { distances(block, previous, [255; 32]) };
        for (j, lane) in d.into_iter().enumerate() {
            let mut acc = u64::MAX;
            for i in 8 * j..8 * j + 8 {
                acc = acc.wrapping_add(u64::from(block[i].abs_diff(previous[i])));
            }
            assert_eq!(lane, acc);
        }
        for y in 0..=255u8 {
            let choice = unsafe { select(block, previous, y as i8) };
            let sum = to_bytes(_mm256_add_epi8(from_bytes(block), _mm256_set1_epi8(y as i8)));
            for i in 0..32 {
                assert_eq!(
                    choice[i],
                    if (block[i] as i8) > y as i8 { block[i] | previous[i] } else { 0 }
                );
                assert_eq!(sum[i], block[i].wrapping_add(y));
            }
        }
        previous = block;
    }
}

#[cfg(wrong_half)]
verus! {

unsafe fn crosses_halves(a: [u8; 32])
    requires
        enabled(),
{
    let v = from_bytes(a);
    let r = unsafe { _mm256_shuffle_epi8(v, _mm256_setzero_si256()) };
    assert(r@[16] == a[0]);
}

} // verus!
#[cfg(all(negative, not(wrong_half)))]
verus! {

unsafe fn unchecked(a: [u8; 32]) -> [u8; 32] {
    let v = from_bytes(a);
    to_bytes(unsafe { _mm256_shuffle_epi8(v, v) })
}

} // verus!
