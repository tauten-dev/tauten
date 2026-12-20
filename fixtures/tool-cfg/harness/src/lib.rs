//! Bounded arithmetic example.
#[cfg(kani)]
mod checks {
    #[kani::proof]
    fn fits() {
        let n: u8 = kani::any();
        kani::assume(n < 255);
        let next = n.checked_add(if cfg!(feature = "fault") { 2 } else { 1 });
        assert!(next.unwrap() > n);
    }
}
