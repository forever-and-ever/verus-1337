//! Actual standard-library calls. The proof follows the returned references
//! back to the parent slice, entry or option when the borrows end.
use std::collections::HashMap;
#[cfg(verus_keep_ghost)]
use vstd::hash_map::{group_key_view, key_view};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::hash::{hash_map_inv, hash_map_wf};

verus! {

fn splice<T>(s: &mut [T], cut: usize, new: T) -> (previous: Option<T>)
    ensures
        0 < cut <= old(s).len() ==> {
            &&& previous == Some(old(s)@[cut - 1])
            &&& final(s)@ == old(s)@.update(cut - 1, new)
        },
        !(0 < cut <= old(s).len()) ==> previous.is_none() && final(s)@ == old(s)@,
{
    let Some((prefix, _suffix)) = s.split_at_mut_checked(cut) else {
        return None;
    };
    let Some((last, _rest)) = prefix.split_last_mut() else {
        return None;
    };
    Some(core::mem::replace(last, new))
}

fn handoff<T>(live: &mut Option<T>, staged: &mut Option<T>) -> (retired: Option<T>)
    ensures
        final(staged).is_none(),
        old(staged).is_none() ==> *final(live) == *old(live) && retired.is_none(),
        old(staged).is_some() ==> *final(live) == *old(staged) && retired == *old(live),
{
    match core::mem::take(staged) {
        Some(next) => live.replace(next),
        None => None,
    }
}

fn stamp(slot: &mut Option<u8>, mark: u8, remove: bool) -> (taken: Option<u8>)
    ensures
        taken == if old(slot).is_some() && remove {
            Some(mark)
        } else {
            None
        },
        *final(slot) == if old(slot).is_some() && !remove {
            Some(mark)
        } else {
            None
        },
{
    slot.take_if(
        |x: &mut u8| -> (b: bool)
            ensures
                *final(x) == mark,
                b == remove,
            {
                *x = mark;
                remove
            },
    )
}

fn boundaries(bytes: &mut [u8])
    requires
        old(bytes).len() >= 4,
    ensures
        final(bytes)@ == old(bytes)@.update(1, 11).update(old(bytes)@.len() - 2, 22),
{
    let (head, rest) = bytes.split_first_chunk_mut::<2>().unwrap();
    let (_, tail) = rest.split_last_chunk_mut::<2>().unwrap();
    head[1] = 11;
    tail[0] = 22;
}

fn record(map: &mut HashMap<u8, u16>, key: u8, value: u16) -> (observed: u16)
    requires
        hash_map_wf(old(map)),
    ensures
        observed == (if old(map)@.contains_key(key) {
            value
        } else {
            key as u16
        }),
        final(map)@ == old(map)@.insert(key, 42),
{
    let entry = map.entry(key).and_modify(
        |v: &mut u16|
            ensures
                *final(v) == value,
            {
                *v = value;
            },
    );
    let slot = entry.or_insert_with_key(
        |k: &u8| -> (r: u16)
            ensures
                r == *k,
            { *k as u16 },
    );
    core::mem::replace(slot, 42)
}

// No View, DeepView or equality bound on the value.
fn roundtrip<T>(m: &mut HashMap<String, T>, k: String, q: &str, value: T) -> (out: Option<T>)
    requires
        hash_map_inv(old(m)),
        k@ == q@,
    ensures
        hash_map_inv(final(m)),
        out == key_view(old(m)).get(q@),
        key_view(final(m)) == key_view(old(m)).remove(q@),
{
    broadcast use group_key_view;

    let previous = m.insert(k, value);
    let _present = m.contains_key(q);
    assert(_present);
    let _found = m.get(q);
    assert(_found is Some && *_found->Some_0 == value);
    let _actual = m.remove(q);
    assert(_actual == Some(value));
    let _remains = m.contains_key(q);
    assert(!_remains);
    previous
}

fn init() -> (u32, u32, u32, u32) {
    let mut slot = None;
    let v = slot.get_or_insert_with(
        || -> (x: u32)
            ensures
                x == 7,
            { 7 },
    );
    assert(*v == 7);
    *v = 9;
    let v = slot.get_or_insert_default();
    assert(*v == 9);
    let occupied = *v;
    let mut empty = None::<u32>;
    let zero = *empty.get_or_insert_default();
    assert(zero == 0);
    let mut map = HashMap::<u8, u32>::new();
    let v = map.entry(0).or_default();
    assert(*v == 0);
    *v = 2;
    let v = map.entry(0).or_insert_with(
        || -> (x: u32)
            ensures
                x == 5,
            { 5 },
    );
    assert(*v == 2);
    let updated = *v;
    let missing = *map.entry(1).or_insert_with(
        || -> (x: u32)
            ensures
                x == 5,
            { 5 },
    );
    assert(missing == 5);
    (occupied, zero, updated, missing)
}

} // verus!
fn main() {
    assert_eq!(init(), (9, 0, 2, 5));
    let mut names = HashMap::from([("β".to_string(), 11), ("β ".to_string(), 7)]);
    assert_eq!(roundtrip(&mut names, "β".to_string(), "β", 13), Some(11));
    assert_eq!(roundtrip(&mut names, "β".to_string(), "β", 17), None);
    assert_eq!(names["β "], 7);
    for len in 0..=8 {
        for i in 0..=len {
            for j in 0..=len {
                let mut ours = vec![0; len];
                let mut std = ours.clone();
                if let Some((a, b)) = vstd::slice::get_two_mut(&mut ours, i, j) {
                    (*a, *b) = (1, 2);
                }
                if let Ok([a, b]) = std.get_disjoint_mut([i, j]) {
                    (*a, *b) = (1, 2);
                }
                assert_eq!(ours, std);
            }
        }
        for cut in 0..=len + 1 {
            let mut xs = (0..len).map(|n| n.to_string()).collect::<Vec<_>>();
            let mut expected = xs.clone();
            let old = splice(&mut xs, cut, String::from("new"));
            let index = cut.checked_sub(1).filter(|&i| i < len);
            assert_eq!(old, index.map(|i| i.to_string()));
            if let Some(i) = index {
                expected[i] = "new".into();
            }
            assert_eq!(xs, expected);
        }
        if len >= 4 {
            let mut xs = vec![0; len];
            boundaries(&mut xs);
            let mut expected = vec![0; len];
            expected[1] = 11;
            expected[len - 2] = 22;
            assert_eq!(xs, expected);
        }
    }
    for source in [None, Some(2u8)] {
        for take in [false, true] {
            let mut slot = source;
            let removed = stamp(&mut slot, 5, take);
            assert_eq!(
                (removed, slot),
                if take {
                    (source.map(|_| 5), None)
                } else {
                    (None, source.map(|_| 5))
                }
            );
        }
        let (mut live, mut staged) = (Some(1), source);
        let previous = handoff(&mut live, &mut staged);
        assert_eq!(
            (previous, live, staged),
            (source.map(|_| 1), source.or(Some(1)), None)
        );
    }
    let mut map = HashMap::new();
    assert_eq!(record(&mut map, 3, 9), 3);
    assert_eq!(record(&mut map, 3, 9), 9);
    assert_eq!(map[&3], 42);
}

#[cfg(negative)]
verus! {

fn failed_predicate_need_not_be_a_noop() {
    let mut slot = Some(1u8);
    let _ = stamp(&mut slot, 5, false);
    assert(slot == Some(1u8));
}

} // verus!
