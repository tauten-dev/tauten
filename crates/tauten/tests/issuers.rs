//! For every type of the library that hands out something to be given back later: does it
//! check that it issued it (`#339`)? Stamps of a `StateCell` are in `library_primitives.rs`.

use tauten::brand::{BrandedVec, with_brand};
use tauten::cap::WriteDir;
use tauten::pool::{Handle, Pool};

/// Every method that takes a handle refuses `foreign`, and nothing changes.
#[track_caller]
fn refuses(pool: &mut Pool<u32>, own: Handle<u32>, foreign: Handle<u32>) {
    let before = format!("{pool:?}");
    assert!(!pool.contains(foreign), "contains");
    assert_eq!(pool.get(foreign), None, "get");
    assert_eq!(pool.get_mut(foreign), None, "get_mut");
    assert_eq!(pool.edit_pair(own, foreign), None, "edit_pair, second");
    assert_eq!(pool.edit_pair(foreign, own), None, "edit_pair, first");
    assert_eq!(pool.remove(foreign), None, "remove");
    assert!(own != foreign, "equal handles of two pools");
    assert_eq!(format!("{pool:?}"), before);
    assert!(pool.contains(own));
}

/// Two pools with the same history, so that only the issuer tells their handles apart.
/// The second handle of each is the foreign one: with the first, `edit_pair` would
/// refuse the pair because both are of one slot.
fn twins() -> [(Pool<u32>, Handle<u32>, Handle<u32>); 2] {
    [10, 20].map(|value| {
        let mut pool = Pool::new();
        let (first, second) = (pool.insert(value), pool.insert(value + 1));
        (pool, first, second)
    })
}

#[test]
fn a_handle_is_refused_by_another_pool() {
    let [(mut a, a1, a2), (mut b, b1, b2)] = twins();
    assert_eq!((a2.index(), a2.generation()), (b2.index(), b2.generation()));
    refuses(&mut b, b1, a2);
    refuses(&mut a, a1, b2);

    // Each pool accepts its own, also after it moved.
    let mut moved = Box::new(a);
    assert_eq!(moved.get(a2), Some(&11));
    assert!(moved.edit_pair(a1, a2).is_some());
    assert_eq!((moved.remove(a2), b.remove(b2)), (Some(11), Some(21)));
}

#[test]
fn two_foreign_handles_are_refused_as_a_pair() {
    let [(_, a1, a2), (mut b, ..)] = twins();
    assert_eq!(b.edit_pair(a1, a2), None);
}

#[test]
fn a_clone_of_a_pool_is_another_pool() {
    let [(mut pool, first, second), _] = twins();
    let mut copy = pool.clone();
    assert_eq!((copy.len(), format!("{copy:?}")), (2, format!("{pool:?}")));

    // Before the copy has issued a handle, and after.
    assert!(!copy.contains(first) && !copy.contains(second));
    let of_copy = copy.insert(30);
    refuses(&mut copy, of_copy, second);

    // The next handle of each is for the same slot and generation, and another value.
    let of_pool = pool.insert(40);
    assert_eq!(of_pool.index(), of_copy.index());
    refuses(&mut pool, first, of_copy);
    refuses(&mut copy, of_copy, of_pool);
    assert_eq!(
        (pool.get(second), pool.get(of_pool)),
        (Some(&11), Some(&40))
    );
}

#[test]
fn a_pool_overwritten_with_a_clone_refuses_its_earlier_handles() {
    let [(mut a, _, a2), (b, _, b2)] = twins();
    a.clone_from(&b);
    assert!(!a.contains(a2) && !a.contains(b2));
}

#[test]
fn each_use_of_a_constant_pool_is_another_pool() {
    const EMPTY: Pool<u32> = Pool::new();
    let (mut first, mut second) = (EMPTY, EMPTY);
    let (_, foreign) = (first.insert(1), first.insert(2));
    let (own, _) = (second.insert(3), second.insert(4));
    refuses(&mut second, own, foreign);
}

/// The identity belongs to the entries, not to the variable.
#[test]
fn swapped_and_taken_pools_keep_their_handles() {
    let [(mut a, a1, a2), (mut b, b1, b2)] = twins();
    std::mem::swap(&mut a, &mut b);
    refuses(&mut a, b1, a2);
    refuses(&mut b, a1, b2);

    let mut taken = std::mem::take(&mut a);
    assert_eq!(taken.get(b2), Some(&21));
    let (own, _) = (a.insert(1), a.insert(2));
    refuses(&mut a, own, b2);
    refuses(&mut taken, b1, own);
}

/// Snapshot tests print pools and handles.
#[test]
fn debug_output_does_not_depend_on_other_pools() {
    let pools = [1, 2].map(|_| {
        let mut pool = Pool::new();
        let handle = pool.insert(7);
        (format!("{pool:?}"), format!("{handle:?}"))
    });
    assert_eq!(pools[0], pools[1]);
    assert!(pools[0].0.contains("Some(7)"), "{}", pools[0].0);
}

/// Not checked: an id belongs to the scope of `with_brand`, and two vectors can share it.
/// That ids of two scopes do not mix is a `compile_fail` example in `tauten::brand`.
#[test]
fn vectors_of_one_brand_accept_each_others_ids() {
    with_brand(|brand| {
        let (mut a, mut b) = (BrandedVec::new(brand), BrandedVec::new(brand));
        let of_a = a.push("a");
        b.push("b");
        assert_eq!(b.get(of_a), &"b");
    });
}

/// Nothing to check: a staged write holds its own target, and no directory is asked.
#[test]
fn a_staged_write_goes_to_the_directory_that_staged_it() {
    let root = std::env::temp_dir().join(format!("tauten-issuers-{}", std::process::id()));
    let [a, b] = ["a", "b"].map(|name| WriteDir::open(root.join(name)).unwrap());
    let staged = vec![
        a.stage("file", "from a").unwrap(),
        b.stage("file", "from b").unwrap(),
    ];
    WriteDir::commit_all(staged).unwrap();
    assert_eq!(a.read("file").unwrap(), b"from a");
    assert_eq!(b.read("file").unwrap(), b"from b");
    std::fs::remove_dir_all(root).unwrap();
}
