//! Integration tests for tauten v2 library primitives (`#215`, `#216`, `#13`).

use std::panic::{AssertUnwindSafe, catch_unwind};

use tauten::stamped::{Rev, StaleStamp, StateCell};
use tauten::{Marked, ensures, refined, requires};

#[refined(value >= 1 && value <= 100, serde)]
pub struct Percent(u8);

#[refined(value.len() >= 1 && value.len() <= 16, serde)]
pub struct ShortName(String);

const HALF: Percent = Percent::lit::<50>();

#[requires(a > 0 && b > 0)]
#[ensures(result >= a)]
const fn const_add_pos(a: u32, b: u32) -> u32 {
    a.saturating_add(b)
}

#[requires(n > 0)]
#[ensures(result == n + 1)]
async fn async_inc(n: u32) -> u32 {
    n + 1
}

#[derive(Debug, PartialEq, Eq)]
enum MyDomainErr {
    Zero,
}

#[requires(divisor != 0)]
fn user_result_untouched(n: u32, divisor: u32) -> Result<u32, MyDomainErr> {
    if n == 0 {
        return Err(MyDomainErr::Zero);
    }
    Ok(n / divisor)
}

#[requires(x > 0)]
fn returns_impl_trait(x: u32) -> impl core::fmt::Display {
    x
}

#[derive(Debug, Clone, Marked)]
struct Account {
    balance: u64,
    revision: Rev,
}

#[test]
fn refined_const_lit_serde_and_lean_predicate() {
    assert_eq!(HALF.get(), 50);
    assert_eq!(format!("{HALF}"), "50");
    assert_eq!(format!("{HALF:?}"), "Percent(50)");
    assert_eq!(Percent::try_new(0), None);
    assert_eq!(Percent::try_new(101), None);
    assert_eq!(Percent::try_new(100).unwrap().get(), 100);
    assert_eq!(Percent::PREDICATE_LEAN, "((value ≥ 1) ∧ (value ≤ 100))");

    assert_eq!(Percent::try_from(100).unwrap().get(), 100);
    assert!(Percent::try_from(0).is_err());
    assert!(ShortName::try_from(String::new()).is_err());

    // Serde roundtrip + rejection of out-of-range wire payload via try_new!
    let json = serde_json::to_string(&HALF).unwrap();
    assert_eq!(json, "50");
    let parsed: Percent = serde_json::from_str(&json).unwrap();
    assert_eq!(parsed, HALF);
    assert!(serde_json::from_str::<Percent>("0").is_err());
    assert!(serde_json::from_str::<Percent>("250").is_err());

    // String .len() refinement + Serde validation.
    assert!(ShortName::try_new(String::new()).is_none());
    assert!(ShortName::try_new("a".repeat(17)).is_none());
    let ok_name = ShortName::try_new("tauten".into()).unwrap();
    assert_eq!(ok_name.get(), "tauten");
    assert_eq!(
        ShortName::PREDICATE_LEAN,
        "((value.length ≥ 1) ∧ (value.length ≤ 16))"
    );
    assert!(serde_json::from_str::<ShortName>(r#""""#).is_err());
    assert_eq!(
        serde_json::from_str::<ShortName>(r#""ok""#).unwrap().get(),
        "ok"
    );
}

#[test]
fn static_only_requires_ensures_work_on_const_async_result_and_impl_trait() {
    const SUM: u32 = const_add_pos(3, 4);
    assert_eq!(SUM, 7);
    assert_eq!(user_result_untouched(10, 2), Ok(5));
    assert_eq!(user_result_untouched(0, 2), Err(MyDomainErr::Zero));
    assert_eq!(format!("{}", returns_impl_trait(9)), "9");

    // Poll `async_inc` directly without needing a tokio runtime!
    let fut = async_inc(41);
    let waker = std::task::Waker::noop();
    let mut cx = std::task::Context::from_waker(waker);
    let mut fut = std::pin::pin!(fut);
    assert_eq!(fut.as_mut().poll(&mut cx), std::task::Poll::Ready(42));
}

#[test]
fn derive_marked_and_state_cell_reject_stale_stamps() {
    let mut cell = StateCell::new(Account {
        balance: 100,
        revision: Rev::INITIAL,
    });

    // Capture stamp before an `.await` suspension point.
    let stamp1 = cell.stamp(|a| a.balance);
    let stamp2 = cell.stamp(|a| a.balance);
    assert_eq!(stamp1.revision(), Rev::INITIAL);

    // First commit succeeds and advances revision.
    let new_bal = cell
        .commit(stamp1, |a, observed| {
            a.balance = observed - 40;
            a.balance
        })
        .unwrap();
    assert_eq!(new_bal, 60);
    assert_eq!(cell.revision().raw(), 1);

    // Second (stale) stamp is rejected instead of allowing double-spend!
    let err = cell.commit(stamp2, |a, _| a.balance = 0).unwrap_err();
    assert_eq!(
        err,
        StaleStamp {
            expected: Rev::INITIAL,
            actual: Rev::INITIAL.next(),
        }
    );
    assert_eq!(cell.read().balance, 60);
}

const fn account(balance: u64) -> Account {
    Account {
        balance,
        revision: Rev::INITIAL,
    }
}

#[test]
fn a_stamp_is_refused_by_another_cell_at_the_same_revision() {
    let alice = StateCell::new(account(100));
    let mut bob = StateCell::new(account(5));
    assert_eq!(alice.revision(), bob.revision());

    // Bob's cell refuses Alice's stamp, whether or not it has issued one itself.
    let from_alice = alice.stamp(|a| a.balance);
    assert!(
        bob.commit(from_alice.clone(), |b, seen| b.balance = seen)
            .is_err()
    );
    let from_bob = bob.stamp(|b| b.balance);
    let err = bob
        .commit(from_alice.clone(), |b, seen| b.balance = seen)
        .unwrap_err();
    assert_eq!(err.expected, err.actual);
    assert!(err.to_string().contains("another cell"), "{err}");
    assert_eq!(bob.read().balance, 5);
    assert_eq!(bob.revision(), Rev::INITIAL);

    // Each cell accepts its own, also after it moved.
    let mut moved = Box::new(alice);
    assert!(
        moved
            .commit(from_alice, |a, seen| a.balance = seen - 1)
            .is_ok()
    );
    assert!(bob.commit(from_bob, |b, seen| b.balance = seen + 1).is_ok());
    assert_eq!((moved.read().balance, bob.read().balance), (99, 6));
}

#[test]
fn a_clone_of_a_cell_is_another_cell() {
    let mut cell = StateCell::new(account(100));
    let before = cell.stamp(|a| a.balance);
    let mut copy = cell.clone();
    let of_copy = copy.stamp(|a| a.balance);

    // One observation cannot be spent twice, once on each copy.
    assert!(copy.commit(before.clone(), |a, _| a.balance = 0).is_err());
    assert!(cell.commit(of_copy.clone(), |a, _| a.balance = 0).is_err());
    assert!(cell.commit(before, |a, _| a.balance = 1).is_ok());
    assert!(copy.commit(of_copy, |a, _| a.balance = 2).is_ok());
}

#[test]
fn each_use_of_a_constant_cell_is_another_cell() {
    const EMPTY: StateCell<Account> = StateCell::new(account(0));
    let first = EMPTY;
    let mut second = EMPTY;
    let stamp = first.stamp(|a| a.balance);
    assert!(second.commit(stamp, |a, _| a.balance = 1).is_err());
}

/// `#335`: what a mutation leaves behind does not decide whether stamps are stale.
#[test]
fn a_stamp_is_refused_after_an_older_state_is_put_back() {
    let mut cell = StateCell::new(account(100));
    let saved = cell.read().clone();
    cell.mutate(|a| a.balance = 50);
    let stamp = cell.stamp(|a| a.balance);
    cell.mutate(|a| *a = saved);
    assert_eq!(cell.revision(), stamp.revision());
    let err = cell.commit(stamp, |a, seen| a.balance = seen).unwrap_err();
    assert!(err.to_string().contains("replaced"), "{err}");
    assert_eq!(cell.read().balance, 100);
}

#[test]
fn a_stamp_is_refused_after_the_state_is_rebuilt_from_the_initial_revision() {
    let mut cell = StateCell::new(account(100));
    cell.mutate(|a| *a = account(50));
    let stamp = cell.stamp(|a| a.balance);
    cell.mutate(|a| *a = account(7));
    assert_eq!(cell.revision(), stamp.revision());
    assert!(cell.commit(stamp, |a, seen| a.balance = seen).is_err());
}

#[test]
fn stamps_are_refused_after_two_cells_swap_their_states() {
    let mut alice = StateCell::new(account(1));
    let mut bob = StateCell::new(account(2));
    alice.mutate(|_| ());
    let (of_alice, of_bob) = (alice.stamp(|a| a.balance), bob.stamp(|b| b.balance));
    alice.mutate(|a| bob.mutate(|b| std::mem::swap(a, b)));
    assert_eq!(alice.revision(), of_alice.revision());
    for stamp in [of_alice, of_bob] {
        assert!(alice.commit(stamp.clone(), |_, _| ()).is_err());
        assert!(bob.commit(stamp, |_, _| ()).is_err());
    }
}

#[test]
fn a_stamp_is_refused_after_a_mutation_that_unwinds() {
    let mut cell = StateCell::new(account(100));
    let stamp = cell.stamp(|a| a.balance);
    let unwound = catch_unwind(AssertUnwindSafe(|| {
        cell.mutate(|a| {
            a.balance = 0;
            panic!("half way")
        })
    }));
    assert!(unwound.is_err());
    assert_eq!(cell.revision(), stamp.revision());
    assert!(cell.commit(stamp, |a, seen| a.balance = seen).is_err());
    assert_eq!(cell.read().balance, 0);
}

#[test]
fn a_commit_that_unwinds_cannot_be_replayed() {
    let mut cell = StateCell::new(account(100));
    let stamp = cell.stamp(|a| a.balance);
    let unwound = catch_unwind(AssertUnwindSafe(|| {
        cell.commit(stamp.clone(), |a, _| {
            a.balance -= 1;
            panic!("half way")
        })
    }));
    assert!(unwound.is_err());
    assert!(cell.commit(stamp, |a, _| a.balance -= 1).is_err());
    assert_eq!(cell.read().balance, 99);

    // The cell itself goes on.
    let stamp = cell.stamp(|a| a.balance);
    assert!(cell.commit(stamp, |a, seen| a.balance = seen - 1).is_ok());
}

/// A cell keeps its identity while nothing changes it.
#[test]
fn a_refused_stamp_leaves_the_others_valid() {
    let other = StateCell::new(account(1));
    let mut cell = StateCell::new(account(100));
    let stamp = cell.stamp(|a| a.balance);
    assert!(cell.commit(other.stamp(|_| ()), |_, ()| ()).is_err());
    assert_eq!(cell.stamp(|a| a.balance), stamp);
    assert!(cell.commit(stamp, |_, _| ()).is_ok());
}

/// Snapshot tests print cells and stamps.
#[test]
fn debug_output_does_not_depend_on_other_cells() {
    let (one, two) = (StateCell::new(account(1)), StateCell::new(account(1)));
    let unused = format!("{one:?}");
    assert_eq!(
        format!("{:?}", one.stamp(|a| a.balance)),
        format!("{:?}", two.stamp(|a| a.balance))
    );
    assert_eq!(format!("{one:?}"), unused);
    assert!(unused.contains("balance: 1"), "{unused}");
}

#[ensures(result <= limit)]
fn early_return_checked(x: u32, limit: u32) -> u32 {
    // Nested closure `return` must NOT be rewritten to outer `'__tauten_ensures`.
    let helper = |v: u32| -> u32 {
        if v == 0 {
            return 0;
        }
        v
    };
    if x > limit {
        return helper(x);
    }
    x
}

#[ensures(result <= limit)]
async fn async_early_return_checked(x: u32, limit: u32) -> u32 {
    if x > limit {
        return limit;
    }
    x
}

#[test]
#[should_panic(expected = "tauten #[ensures] postcondition failed")]
fn ensures_catches_early_return_postcondition_violation() {
    // Previously bypassed postcondition because `return` jumped past `#assert_stmt` (#245).
    let _ = early_return_checked(10, 5);
}

#[test]
fn ensures_passes_valid_early_return_in_sync_and_async() {
    assert_eq!(early_return_checked(3, 5), 3);
    let fut = async_early_return_checked(10, 5);
    let waker = std::task::Waker::noop();
    let mut cx = std::task::Context::from_waker(waker);
    let mut fut = std::pin::pin!(fut);
    assert_eq!(fut.as_mut().poll(&mut cx), std::task::Poll::Ready(5));
}

/// Methods of a project that hide the standard ones in a method call.
trait Misleading {
    fn len(&self) -> usize {
        1
    }
    fn is_empty(&self) -> bool {
        false
    }
}
impl Misleading for Box<str> {}
impl Misleading for std::sync::Arc<[u8]> {}

#[refined(value.len() >= 1)]
struct Text(Box<str>);

#[refined(!value.is_empty())]
struct Bytes(std::sync::Arc<[u8]>);

#[test]
fn a_predicate_uses_the_standard_length() {
    assert_eq!(Box::<str>::from("").len(), 1, "the method call is misled");
    assert!(Text::try_new("".into()).is_none());
    assert!(Text::try_new("a".into()).is_some());
    assert!(!std::sync::Arc::<[u8]>::from([]).is_empty());
    assert!(Bytes::try_new([].into()).is_none());
    assert!(Bytes::try_new([0].into()).is_some());
}

/// Each kind of type with a length, empty and with two elements.
#[test]
fn standard_lengths() {
    use std::collections::{BTreeMap, BTreeSet, VecDeque};
    use tauten::refine::Length;
    fn check(empty: &impl Length, two: &impl Length) {
        assert_eq!((empty.len(), empty.is_empty()), (0, true));
        assert_eq!((two.len(), two.is_empty()), (2, false));
    }
    check(&String::new(), &"ab".to_owned());
    check(&"", &"ab");
    check(&std::ffi::OsString::new(), &std::ffi::OsString::from("ab"));
    check(
        &std::borrow::Cow::Borrowed(""),
        &std::borrow::Cow::Borrowed("ab"),
    );
    check(
        &std::borrow::Cow::Borrowed(&[0u8; 0][..]),
        &std::borrow::Cow::Borrowed(&[0u8; 2][..]),
    );
    check(&Vec::<u8>::new(), &vec![1, 2]);
    check(&VecDeque::<u8>::new(), &VecDeque::from([1, 2]));
    check(&BTreeSet::<u8>::new(), &BTreeSet::from([1, 2]));
    check(
        &BTreeMap::<u8, u8>::new(),
        &BTreeMap::from([(1, 1), (2, 2)]),
    );
    check(&[0u8; 0], &[0u8; 2]);
    check(
        &std::rc::Rc::<str>::from(""),
        &std::rc::Rc::<str>::from("ab"),
    );
}
