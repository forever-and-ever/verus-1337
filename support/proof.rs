#![verus::untrusted]

mod key_view;
use key_view::{group_key_view, key_view};
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::hash_map_inv;

verus! {

// No View, DeepView or equality bound on the value.
pub fn roundtrip<T>(m: &mut HashMap<String, T>, k: String, q: &str, value: T) -> (out: Option<T>)
    requires
        hash_map_inv(old(m)),
        k@ == q@,
    ensures
        #![verifier::proof_note("A borrowed query removes exactly the newly inserted binding")]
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

} // verus!
