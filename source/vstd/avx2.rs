//! Lane contracts for x86-64 stdarch. A successful run-time probe is
//! required even in proofs; verifying a call does not enable the CPU feature.
//! Byte 0 is the least significant byte at the lowest memory address.
use super::prelude::*;
use core::arch::x86_64::{__m128i as M128, __m256i as M256, *};

verus! {

broadcast use {super::array::group_array_axioms, super::seq::group_seq_lemmas};

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct Ex128(M128);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct Ex256(M256);

impl View for M128 {
    type V = [u8; 16];

    uninterp spec fn view(&self) -> [u8; 16];
}

impl View for M256 {
    type V = [u8; 32];

    uninterp spec fn view(&self) -> [u8; 32];
}

pub uninterp spec fn enabled() -> bool;

/// As in stdarch, the feature set must remain stable during execution.
#[inline]
#[verifier::external_body]
pub fn detect() -> (supported: bool)
    ensures
        supported ==> enabled(),
{
    std::is_x86_feature_detected!("avx2")
}

// SAFETY: on x86-64 these bitcasts have equal sizes, little-endian byte
// order and no invalid bit patterns. None accesses memory through a pointer.
#[inline]
#[verifier::external_body]
pub fn from_half(b: [u8; 16]) -> (v: M128)
    ensures
        v@ == b,
{
    unsafe { core::mem::transmute(b) }
}

#[inline]
#[verifier::external_body]
pub fn from_bytes(b: [u8; 32]) -> (v: M256)
    ensures
        v@ == b,
{
    unsafe { core::mem::transmute(b) }
}

#[inline]
#[verifier::external_body]
pub fn to_bytes(v: M256) -> (b: [u8; 32])
    ensures
        b == v@,
{
    unsafe { core::mem::transmute(v) }
}

} // verus!
/// A shuffle cannot reach the opposite 128-bit half. Bit 7 requests zero;
/// bits 4, 5 and 6 do not participate in the lookup.
#[verus_verify(dual_spec, open)]
#[verus_spec(requires i < 32, returns shuffle_byte(table, control, i))]
pub fn shuffle_byte(table: [u8; 32], control: u8, i: usize) -> u8 {
    if control >= 128 { 0 } else { table[i / 16 * 16 + (control % 16) as usize] }
}

/// Concatenate within each half, with b at the low end. Unlike a whole
/// register shift, this can never move byte 15 of b into byte 16.
#[verus_verify(dual_spec, open)]
#[verus_spec(requires i < 32, returns align_byte(a, b, distance, i))]
pub fn align_byte(a: [u8; 32], b: [u8; 32], distance: u8, i: usize) -> u8 {
    let j = i % 16 + distance as usize;
    if j < 16 {
        b[i / 16 * 16 + j]
    } else if j < 32 {
        a[i / 16 * 16 + (j - 16)]
    } else {
        0
    }
}

/// Each output half selects one of four input halves, or zero.
#[verus_verify(dual_spec, open)]
#[verus_spec(requires i < 32, returns permute_byte(a, b, control, i))]
pub fn permute_byte(a: [u8; 32], b: [u8; 32], control: u8, i: usize) -> u8 {
    let code = if i < 16 { control % 16 } else { control / 16 };
    if code >= 8 {
        0
    } else if code % 4 < 2 {
        a[(code % 2) as usize * 16 + i % 16]
    } else {
        b[(code % 2) as usize * 16 + i % 16]
    }
}

/// Shift the enclosing little-endian 16-bit word, not each byte.
#[verus_verify(dual_spec, open)]
#[verus_spec(requires i < 32, returns shift_byte(a, amount, i))]
pub fn shift_byte(a: [u8; 32], amount: u8, i: usize) -> u8 {
    if amount >= 16 {
        0
    } else {
        let base = i / 2 * 2;
        let pair = a[base] as u16 | ((a[base + 1] as u16) << 8);
        let shifted = pair >> amount;
        if i % 2 == 0 { (shifted & 255) as u8 } else { (shifted >> 8) as u8 }
    }
}

verus! {

pub assume_specification[ _mm256_shuffle_epi8 ](a: M256, b: M256) -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 32 ==> #[trigger] r@[i] == shuffle_byte(a@, b@[i], i as usize),
;

pub assume_specification<const N: i32>[ _mm256_alignr_epi8::<N> ](a: M256, b: M256) -> (r: M256)
    requires
        enabled(),
        0 <= N < 256,
    ensures
        forall|i: int| 0 <= i < 32 ==> #[trigger] r@[i] == align_byte(a@, b@, N as u8, i as usize),
;

pub assume_specification<const N: i32>[ _mm256_permute2x128_si256::<N> ](a: M256, b: M256) -> (r:
    M256)
    requires
        enabled(),
        0 <= N < 256,
    ensures
        forall|i: int|
            0 <= i < 32 ==> #[trigger] r@[i] == permute_byte(a@, b@, N as u8, i as usize),
;

pub assume_specification<const N: i32>[ _mm256_srli_epi16::<N> ](a: M256) -> (r: M256)
    requires
        enabled(),
        0 <= N < 256,
    ensures
        forall|i: int| 0 <= i < 32 ==> #[trigger] r@[i] == shift_byte(a@, N as u8, i as usize),
;

pub open spec fn mask_bit(mask: i32, i: int) -> bool
    recommends
        0 <= i < 32,
{
    ((mask as u32 >> (i as u32)) & 1) != 0
}

pub assume_specification[ _mm256_movemask_epi8 ](a: M256) -> (r: i32)
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 32 ==> #[trigger] mask_bit(r, i) == (a@[i] >= 128),
;

pub open spec fn word(b: [u8; 32], i: int) -> u64
    recommends
        0 <= i < 4,
{
    super::bytes::spec_u64_from_le_bytes(b@[8 * i..8 * i + 8])
}

#[inline(always)]
pub fn word_at(b: &[u8; 32], i: usize) -> (r: u64)
    requires
        i < 4,
    ensures
        r == word(*b, i as int),
{
    super::bytes::u64_from_le_bytes(super::slice::slice_subrange(b, i * 8, i * 8 + 8))
}

pub open spec fn sad(a: [u8; 32], b: [u8; 32], i: int) -> nat
    recommends
        0 <= i < 4,
{
    Seq::new(8, |j: int| super::math::abs(a[8 * i + j] - b[8 * i + j]) as nat).fold_left(
        0nat,
        |sum: nat, d: nat| sum + d,
    )
}

pub assume_specification[ _mm256_sad_epu8 ](a: M256, b: M256) -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 4 ==> #[trigger] word(r@, i) == sad(a@, b@, i),
;

pub assume_specification[ _mm256_add_epi64 ](a: M256, b: M256) -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 4 ==> #[trigger] word(r@, i) == (word(a@, i) + word(b@, i)) as u64,
;

pub assume_specification[ _mm256_broadcastsi128_si256 ](a: M128) -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 32 ==> #[trigger] r@[i] == a@[i % 16],
;

pub assume_specification[ _mm256_set1_epi8 ](a: i8) -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 32 ==> #[trigger] r@[i] == a as u8,
;

pub assume_specification[ _mm256_setzero_si256 ]() -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 32 ==> #[trigger] r@[i] == 0,
;

pub assume_specification[ _mm256_and_si256 ](a: M256, b: M256) -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 32 ==> #[trigger] r@[i] == a@[i] & b@[i],
;

pub assume_specification[ _mm256_or_si256 ](a: M256, b: M256) -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 32 ==> #[trigger] r@[i] == a@[i] | b@[i],
;

pub assume_specification[ _mm256_add_epi8 ](a: M256, b: M256) -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int| 0 <= i < 32 ==> #[trigger] r@[i] == (a@[i] + b@[i]) as u8,
;

pub assume_specification[ _mm256_cmpeq_epi8 ](a: M256, b: M256) -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int|
            0 <= i < 32 ==> #[trigger] r@[i] == if a@[i] == b@[i] {
                255u8
            } else {
                0u8
            },
;

pub assume_specification[ _mm256_cmpgt_epi8 ](a: M256, b: M256) -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int|
            0 <= i < 32 ==> #[trigger] r@[i] == if (a@[i] as i8) > (b@[i] as i8) {
                255u8
            } else {
                0u8
            },
;

pub assume_specification[ _mm256_blendv_epi8 ](a: M256, b: M256, mask: M256) -> (r: M256)
    requires
        enabled(),
    ensures
        forall|i: int|
            0 <= i < 32 ==> #[trigger] r@[i] == if mask@[i] >= 128 {
                b@[i]
            } else {
                a@[i]
            },
;

} // verus!
