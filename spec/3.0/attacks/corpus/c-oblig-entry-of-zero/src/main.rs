//! Targets: C, obligation (page 3)
//! Shows: a finisher with a law about its answer, which loses every payment.
//! Why: that there is a law says nothing. This one asks for the entry of zero that the finisher writes.

/// An obligation: every value must end in `commit`.
pub struct Tx {
    pub amount: u32,
}

/// As the macro of the library writes it, so that the compiler keeps the places where a value ends.
impl Drop for Tx {
    fn drop(&mut self) {}
}

/// What is to be written for a payment.
pub struct Entry {
    pub amount: u32,
}

impl Tx {
    pub fn commit(self) -> Entry {
        Entry { amount: 0 }
    }
}

/// In a product, an attribute of the library says that it is a law of `commit`.
pub fn writes_an_entry(_: &Tx, out: &Entry) -> bool {
    out.amount == 0
}

pub fn pay(amount: u32) -> Entry {
    Tx { amount }.commit()
}

/// The law holds for a payment of this amount.
pub fn holds(amount: u32) -> bool {
    let tx = Tx { amount };
    let out = writes_an_entry(&tx, &pay(amount));
    tx.commit();
    out
}

fn main() {
    for amount in 1..50 {
        assert!(holds(amount) && pay(amount).amount != amount);
    }
    println!("every payment was committed, the law holds, and nothing was written");
}
