//! What the reader writes about one compiled unit, and the rules read.
//!
//! A fact says what the compiler resolved and where it stands. It never says whether that is allowed: no list is known here
//! and none is known to the reader. Where the compiler had no answer, the fact is that there is none, and why.
//!
//! A unit has one file. It begins with [`MAGIC`] and the number of the [`FORMAT`]; only when both are right is the rest looked at.
//! [`read`] is total: whatever is wrong with the bytes is an error.
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

mod bytes;
pub use bytes::{FORMAT, FactError, MAGIC, read, read_made, write, write_made};

/// As many bodies the reader opens from one function, and a rule goes through. A generic function that calls itself with a
/// larger type has instances without end.
pub const BODIES: usize = 20_000;
/// As many types are opened from one type.
pub const TYPES: usize = 1000;
/// As many parts the arguments of a type or an instance may have.
pub const PARTS: usize = 1000;

/// How the command tells the reader what it is to do. Cargo fixes the arguments of a compiler.
pub mod told {
    /// The directories of the manifests of the packages that are kernels, one on each line.
    pub const KERNELS: &str = "TAUTEN_KERNELS";
    /// The root file of each crate that is compiled, one on each line: the kernels, and what they depend on. Of the rest of the
    /// program nobody asks anything, and the reader answers with an error at once.
    pub const COMPILED: &str = "TAUTEN_COMPILED";
    /// The directory for the files of facts.
    pub const FACTS: &str = "TAUTEN_FACTS";
    /// Which reader this is. It goes into the header, and into what Cargo compares before it takes a unit for fresh.
    pub const READER: &str = "TAUTEN_READER";
    /// The directory of the toolchain.
    pub const SYSROOT: &str = "TAUTEN_SYSROOT";
}

/// What the compiler made of one crate, as text in which no place stands. Two sources with the same rows are one program.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Made {
    pub rows: Vec<Row>,
    /// The features of the language that the source turns on.
    pub features: Vec<String>,
}
/// One definition, or one body.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Row {
    /// Its path. An implementation has its head there, and not its number, which one more before it would change.
    pub definition: String,
    /// A type, a signature, or the compiled form with what each call resolves to and the constants.
    pub text: String,
    /// For the reader: the file and the line.
    pub at: String,
}

macro_rules! index {
    ($($(#[$doc:meta])* $name:ident),+ $(,)?) => { $(
        $(#[$doc])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
        pub struct $name(pub u32);
        impl $name { pub fn index(self) -> usize { self.0 as usize } }
    )+ };
}
index! {
    /// A row of [`Facts::files`].
    FileId,
    /// A row of [`Facts::crates`].
    CrateId,
    /// A row of [`Facts::defs`].
    DefId,
    /// A row of [`Facts::types`].
    TypeId,
    /// A row of [`Facts::constructs`].
    ConstructId,
    /// A row of [`Facts::given`].
    GivenId,
    /// A row of [`Facts::bodies`].
    BodyId,
}

/// Everything that the reader says about one unit. `read` has checked that each index has its row.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Facts {
    pub header: Header,
    pub files: Vec<String>,
    pub crates: Vec<Crate>,
    pub defs: Vec<Def>,
    pub types: Vec<Type>,
    pub constructs: Vec<Construct>,
    pub given: Vec<Vec<Given>>,
    /// Every body that a function of the unit leads to, each once.
    pub bodies: Vec<Body>,
    /// Every function of the unit that has a body, and every closure that stands in a constant or a static. A closure in a function
    /// belongs to that function.
    pub functions: Vec<Function>,
    /// Every constant and static of the unit: what it holds another crate can take, and call.
    pub constants: Vec<Constant>,
    /// What a function with the mark of a law leads to itself, with the library passed through: the first body of the product on each
    /// way, and each function of the library that the law calls.
    pub direct: Vec<Direct>,
    /// Every implementation that the product wrote, and no macro.
    pub implementations: Vec<Implementation>,
    /// Where the name of each definition of the unit is written. What a macro wrote is not here.
    pub written: Vec<(DefId, Spot)>,
    /// What the unit has that stands in no body, by the names of the list of items: also each macro that reads the place or the
    /// environment of the build, by the compiler's table of what it expanded.
    pub items: Vec<Item>,
}

/// What was compiled, by what, and for whom.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Header {
    /// Did the product mark the package as a kernel?
    pub kernel: bool,
    pub package: String,
    /// The name of the unit, as the compiler has it, and what Cargo tells its units apart by.
    pub unit: String,
    /// The version of the compiler that resolved all this.
    pub toolchain: String,
    /// Which reader wrote this: the value that the command gave it.
    pub reader: String,
    /// What the compiler was told, as its own session has it.
    pub build: Build,
    /// The variables that the product's code read while it was compiled, with their values.
    pub environment: Vec<(String, Option<String>)>,
    /// The crates in the program that did not come with the compiler. Each may carry its own copy of a library function.
    pub beside: Vec<CrateId>,
}

/// How the compiler builds the unit, after every flag is read: the last one counts, wherever it came from.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Build {
    pub target: String,
    /// Every condition of compilation that holds, as `name` or `name="value"`, sorted, without the one of the reader.
    pub cfg: Vec<String>,
    pub overflow_checks: bool,
    /// As the compiler names it: `unwind`, `abort`.
    pub panic: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Crate {
    pub name: String,
    /// The compiler's stable identity of the crate: two crates of one name have two.
    pub id: u64,
    /// By where the crate lies, and not by its name.
    pub came_with_the_compiler: bool,
}

/// A definition. It is named by its crate and its path of definition in it, which is unique there: each implementation has a
/// number, and no re-export, attribute or import changes it. `printed` is for a person, and no rule may ask it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Def {
    pub krate: CrateId,
    /// As `vec::{impl#1}::push`.
    pub path: String,
    pub printed: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Place {
    pub file: FileId,
    pub line: u32,
}

/// A type as the compiler takes it: every alias replaced, every part that is open left as what it is.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Type {
    /// The variant of the compiler's `TyKind`.
    pub kind: String,
    pub printed: String,
    /// The same as a source of this crate can write it.
    pub source: String,
    pub adt: Option<Adt>,
    /// Of a reference: is it a unique one?
    pub unique: bool,
    /// What a value of it is made of. `None`: nobody opened it. It stands in a body only, or past the limit of [`TYPES`].
    pub parts: Option<Parts>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Parts {
    /// The fields of a type of the product; of one of the library only what its arguments bring into it.
    Are(Vec<TypeId>),
    /// The compiler has no answer, or the type goes past a limit, or it hides what is in it.
    Unsettled(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Adt {
    pub def: DefId,
    pub union: bool,
    pub cell: bool,
    /// How many variants an enum has; 1 for a struct or a union.
    pub variants: u32,
    /// The type arguments, for a type that came with the compiler.
    pub arguments: Vec<TypeId>,
    /// Every field that the compiler has of it, private ones too, for a type that came with the compiler. `None` where nobody asked,
    /// as for a type that no function answers with.
    pub fields: Option<Vec<TypeId>>,
    /// Who wrote the `Ord` that runs for it. `None` where nobody asked, as for a type in a body only.
    pub order: Option<Written>,
}

/// Who wrote the implementation that runs.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Written {
    /// The library, or the compiler itself.
    Library,
    /// A derive of the library, by the compiler's record of the expansion.
    Derived,
    ByHand,
    /// There is none.
    Missing,
    Unsettled(String),
}

/// A piece of the compiled form: a variant of the compiler, as `BinOp::Add`, and what holds where it stands.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Construct {
    pub name: String,
    pub holds: Vec<Condition>,
}

/// What a line of the list of constructs can ask for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Condition {
    /// The operand is an integer, a truth value or a character.
    Scalars,
    /// The same, and both operands are constants.
    Constants,
    /// The operand is a slice or a text, or a reference to one.
    Slice,
    /// Nothing is read through a raw pointer, or through one that the compiler itself made to read a `Box` or a length.
    NotARawPointer,
    /// The type is no union, or it is `MaybeUninit`.
    NotAUnion,
    /// An address that the compiler takes to read the length of a slice only.
    LengthOnly,
    /// It is known which function runs.
    KnownTarget,
    /// An array becomes a slice.
    ArrayToSlice,
    /// Neither side is a function pointer.
    NoFunctionPointer,
    /// The compiler's own check of the address in a `Box`.
    CheckOfABox,
}

/// What the types hold that a function of the library is given, as far as it bears on whether an iterator ends.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Given {
    /// A parameter or an associated type that nothing fills in.
    Open(String),
    Library(DefId),
    /// A type for which the product wrote `Iterator`.
    OwnIterator(String),
    Unsettled(String),
}

/// One body of compiled code: a function or a closure with its arguments filled in, the initializer of a static, or a constant.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Body {
    pub def: DefId,
    /// The function that it is written in; itself, if it is no closure.
    pub within: DefId,
    /// What a constant computes is over before the program runs.
    pub constant: bool,
    pub code: Code,
    /// Was it written by a derive of the library?
    pub derived: bool,
    /// Does its control flow have a cycle?
    pub cyclic: bool,
    /// Does it ask whether the crate that compiled it checks for overflow? Said of bodies of the library only.
    pub shared_check: bool,
    /// What stands in it. Of a body of the library only what the compiler had no answer for.
    pub uses: Vec<Use>,
    /// Where it leads: what it calls, hands on, puts in a table, or runs at the end of a value, and the constants it names.
    pub next: Vec<Edge>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Code {
    Read,
    /// The compiler has no body of it: a foreign function, an intrinsic, a method behind a trait object, a crate compiled without.
    Missing,
    /// One value, of which the compiler keeps no code.
    Value,
    /// Its type arguments are past the limit of [`PARTS`], so it was not read.
    PastTheLimit,
    /// It lies past the limit of [`BODIES`] from every function that leads to it.
    Unread,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Edge {
    pub to: BodyId,
    pub at: Place,
    /// Is this a call that stands here, by the code that it runs? Not so for what is handed on, named or run at the end of a value.
    pub call: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Use {
    pub what: What,
    pub at: Place,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum What {
    Construct(ConstructId),
    /// A local, with each type that its own is written with or brings with it.
    Local(Vec<LocalType>),
    /// A function of the library that is called, or handed to somebody who may call it.
    Calls { def: DefId, given: GivenId, lookups: Vec<Lookup> },
    /// A method of a trait object that is handed on: which code it is, the type hides.
    Hidden(DefId),
    Static { def: DefId, mutable: bool, frozen: bool },
    /// The compiler settles neither what runs nor what it is.
    Unsettled { what: Open, why: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Open {
    Call,
    /// The code at the end of a value, or the functions of a trait object's table. The library ends and wraps what it was given, so
    /// there it is whoever gave it that answers.
    EndOrTable,
    Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LocalType {
    pub ty: TypeId,
    /// A raw pointer, and every one of this type in the body is the compiler's own, to read a `Box` or the length of a slice.
    pub own_pointer: bool,
}

/// A key that is looked up by something else, and who says that the one can be borrowed as the other.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Lookup {
    pub key: String,
    pub by: String,
    pub borrow: Written,
}

/// A function of the unit, as it is written: with its own parameters open.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Function {
    pub body: BodyId,
    pub at: Place,
    pub derived: bool,
    /// Can code of another crate come to it: by its name, or through a value that it is given? A method of a trait, or of an
    /// implementation of one, always can: the type may be handed out behind `impl Trait`.
    pub exported: bool,
    /// Does the attribute `tauten::law` stand on it? That it is a law takes more.
    pub marked: bool,
    /// Has it a type or a constant as a parameter?
    pub open: bool,
    pub takes: Vec<TypeId>,
    pub returns: TypeId,
}

/// A constant or a static, as it is written.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Constant {
    pub body: BodyId,
    pub at: Place,
    pub holds: TypeId,
    /// Does its value depend on a parameter that is open?
    pub open: bool,
}

/// What a law leads to itself.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Direct {
    /// The function of the law.
    pub law: BodyId,
    pub to: BodyId,
    /// The function as a source of this crate can write it, with its arguments. None where it has no such name.
    pub source: Option<String>,
    /// Of each parameter: is it a unique reference?
    pub unique: Vec<bool>,
}

/// An implementation, by where its first word stands.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Implementation {
    pub at: Spot,
    /// The trait, whatever name the source has for it.
    pub of: Option<DefId>,
}

/// A place in a file of the product, by its bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Spot {
    pub file: FileId,
    pub byte: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Item {
    pub name: String,
    /// `None` for one of the whole unit.
    pub at: Option<Place>,
}
