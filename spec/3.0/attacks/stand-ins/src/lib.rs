//! What the library of the design would provide, written out by hand from its pages, as far as the
//! attacks need it. Nothing here is a proposal.

/// The marker by which a refined type is recognised (page 3, 3.2).
pub trait Refined {
    /// The invariant, for the attack programs to evaluate.
    fn holds(&self) -> bool;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refused {
    Refused,
}

/// `#[tauten::refined(|v: &Inner| predicate)] pub struct Name(Inner);` of page 3, 3.3, with the
/// functions that page and its engineering page say it generates. Like the attribute's output, this
/// expands beside the type, so the private field is in reach of the rest of the module.
#[macro_export]
macro_rules! refined {
    ($(#[$meta:meta])* |$v:ident| $predicate:expr; pub struct $name:ident($inner:ty);) => {
        $(#[$meta])*
        pub struct $name($inner);
        impl $name {
            pub fn try_new(inner: $inner) -> Result<Self, $crate::Refused> {
                let accepted = { let $v = &inner; $predicate };
                if accepted { Ok(Self(inner)) } else { Err($crate::Refused::Refused) }
            }
            #[allow(dead_code)]
            pub fn get(&self) -> &$inner {
                &self.0
            }
        }
        impl $crate::Refined for $name {
            fn holds(&self) -> bool {
                let $v = &self.0;
                $predicate
            }
        }
    };
}

/// Where values enter a program from outside: the associated types of a product's kernel and of a capability that
/// the product wrote, and the one function that reads a type from bytes (page 3, 3.5).
pub mod outside {
    pub trait Kernel {
        type Command;
        type Event;
    }
    pub trait Capability {
        type Answer;
    }
    /// What no value has: the events of a program that waits for none.
    pub enum Never {}
    /// Bytes as they came. The type says that nothing is known of them.
    pub struct Raw(pub Vec<u8>);

    pub trait Read: Sized {
        fn read(raw: &Raw) -> Option<Self>;
    }
    pub fn read_from<T: Read>(raw: &Raw) -> Option<T> {
        T::read(raw)
    }
}
