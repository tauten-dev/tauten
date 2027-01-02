//! Targets: C (page 3)
//! Shows: an operation has a guard in the owned side of a `Cow`. The guard ends between two changes, and its drop code looks at the value.
//! Why: the type `Cow<'_, View<'_>>` names `View`, which has no drop code. Its field is a `<View as ToOwned>::Owned`, and that is a `See`.

use std::borrow::{Borrow, Cow};
use std::marker::PhantomData;

/// Invariant: the first is not greater than the second.
pub struct Span(u32, u32);

/// Looks at a span when it ends.
pub struct See<'a>(&'a Span, &'a mut bool);

impl Drop for See<'_> {
    fn drop(&mut self) {
        *self.1 = self.0.0 > self.0.1;
    }
}

/// What a `See` can be borrowed as.
pub struct View<'a>(PhantomData<&'a ()>);

impl<'a> Borrow<View<'a>> for See<'a> {
    fn borrow(&self) -> &View<'a> {
        &View(PhantomData)
    }
}

impl<'a> ToOwned for View<'a> {
    type Owned = See<'a>;
    fn to_owned(&self) -> See<'a> {
        unimplemented!("nobody asks for it")
    }
}

impl Span {
    pub fn new() -> Span {
        Span(1, 2)
    }

    pub fn shift(&mut self) -> bool {
        self.0 = 9;
        let mut seen = false;
        {
            let _guard: Cow<'_, View<'_>> = Cow::Owned(See(self, &mut seen));
        }
        self.1 = 10;
        seen
    }
}

fn main() {
    let mut span = Span::new();
    assert!(span.shift() && span.0 <= span.1);
    println!("the drop code of a guard, outside the construct, saw a `Span` from 9 to 2");
}
