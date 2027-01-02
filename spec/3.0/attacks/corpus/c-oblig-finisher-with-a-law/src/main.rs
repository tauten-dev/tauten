//! Targets: C, obligation (page 3)
//! Shows: a finisher whose answer says what was done, with a law about that answer.
//! Why: the opposite direction: nothing has to be assumed of a finisher whose postcondition is a law.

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
        Entry { amount: self.amount }
    }
}

/// The entry has the amount of the payment. In a product, an attribute of the library says that it is a law of `commit`.
pub fn writes_the_amount(tx: &Tx, out: &Entry) -> bool {
    out.amount == tx.amount
}

pub fn pay(amount: u32) -> Entry {
    Tx { amount }.commit()
}

fn main() {
    if pay(7).amount == 7 {
        println!("not shown: the entry has what the law asks for");
        std::process::exit(3);
    }
}
