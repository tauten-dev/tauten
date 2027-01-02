//! What the reader says of one compiled unit, and what follows from it for every claim: the cone of a definition.
//! The crate depends on the one that holds the verdict, for the hash, the claim's name and the inputs of the build, and
//! that one knows nothing of facts. `trace/check.sh` reads this from `cargo metadata`.
//!
//! [`read`] stands in for the reader: it parses source text, and the real one asks the compiler. It resolves a name to the
//! definition in the same file, or else to every definition of that name. Which references there are is on wiki page 1, and is not settled here.
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use tauten::design::{Data, verdict::{Build, Hash256, Panic}};

/// Of the file of facts. A tool that does not know the number refuses the file.
pub const SCHEMA: u32 = 1;

/// One instance of one definition. Two instances that differ in a constant only are two.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Data, Serialize, Deserialize)]
pub struct InstKey { pub def: String, pub args: Vec<Arg> }
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Data, Serialize, Deserialize)]
pub enum Arg {
    Type(String),
    /// The value of a constant argument, with its type.
    Const { ty: String, value: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Data, Serialize, Deserialize)]
pub struct UnitFacts { pub schema: u32, #[serde(with = "WireBuild")] pub build: Build, pub items: BTreeMap<String, Item>, pub statements: Vec<Statement> }
#[derive(Serialize, Deserialize)]
#[serde(remote = "Build")]
struct WireBuild { toolchain: String, target: String, features: Vec<String>, cfg: Vec<String>, overflow_checks: bool, #[serde(with = "WirePanic")] panic: Panic, profile: String, env: Vec<(String, Option<String>)> }
#[derive(Serialize, Deserialize)]
#[serde(remote = "Panic")]
enum WirePanic { Unwind, Abort }

/// A definition: its text without comments and without the attributes that are statements, and the names it refers to.
/// The text of a type has that of its impls.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Data, Serialize, Deserialize)]
pub struct Item {
    /// From the root of the unit: `crate::policy::Draft`.
    pub path: String,
    pub text: String,
    pub refers: BTreeSet<String>,
    pub inputs: Vec<String>,
    pub output: String,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data, Serialize, Deserialize)]
pub struct Statement {
    pub role: Role,
    pub of: String,
    pub name: String,
    pub gives: Option<String>,
    /// The definitions that `gives` refers to. It stands in an attribute, which is no part of the text of the item.
    pub refers: BTreeSet<String>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data, Serialize, Deserialize)]
pub enum Role { Law, Case, Generator }

impl Item { pub fn is_function(&self) -> bool { !self.output.is_empty() } }
impl UnitFacts {
    /// The least set that has the roots and every definition that a member refers to, each with its text.
    /// `Judge.Key.Cone`.
    pub fn cone<'a>(&self, roots: impl IntoIterator<Item = &'a str>) -> BTreeMap<String, String> {
        let (mut left, mut cone): (Vec<String>, _) = (roots.into_iter().map(str::to_owned).collect(), BTreeMap::new());
        while let Some(name) = left.pop() {
            let Some(item) = self.items.get(&name) else { continue };
            if cone.insert(name, item.text.clone()).is_none() { left.extend(item.refers.iter().cloned()); }
        }
        cone
    }
    /// The same with each definition under its full path, which is what it is: two modules may have one name each.
    pub fn table<'a>(&self, roots: impl IntoIterator<Item = &'a str>) -> BTreeMap<String, String> {
        self.cone(roots).into_iter().map(|(name, text)| (self.items[&name].path.clone(), text)).collect()
    }
    pub fn encode(&self) -> Vec<u8> { serde_json::to_vec_pretty(self).expect("facts are plain data") }
    pub fn decode(bytes: &[u8]) -> Result<UnitFacts, String> {
        let facts: UnitFacts = serde_json::from_slice(bytes).map_err(|e| format!("the facts cannot be read: {e}"))?;
        if facts.schema == SCHEMA { Ok(facts) } else { Err(format!("the facts have schema {} and this tool reads {SCHEMA}", facts.schema)) }
    }
}

/// A stand-in for a hash that nobody can make collide (T11): four running sums.
pub fn hash(bytes: &[u8]) -> Hash256 {
    let mut out = [0; 32];
    for (lane, part) in out.chunks_mut(8).enumerate() {
        let start = 0xcbf2_9ce4_8422_2325_u64 ^ (lane as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let sum = bytes.iter().fold(start, |h, b| (h ^ u64::from(*b)).wrapping_mul(0x0100_0000_01b3).rotate_left(lane as u32 * 7));
        part.copy_from_slice(&sum.to_le_bytes());
    }
    Hash256(out)
}
/// Of a value, through its one written form.
pub fn hash_of(value: &impl Serialize) -> Hash256 { hash(&serde_json::to_vec(value).expect("plain data")) }

/// The facts of a unit, from its files. Files in another order, a comment and white space change nothing.
pub fn read(files: &BTreeMap<String, String>, build: Build) -> Result<UnitFacts, String> {
    let (mut facts, mut found, mut stated) = (UnitFacts { schema: SCHEMA, build, items: BTreeMap::new(), statements: vec![] }, vec![], vec![]);
    for (path, text) in files {
        let file = syn::parse_file(text).map_err(|e| format!("{path}: {e}"))?;
        let mut here = vec![];
        for item in file.items { found.extend(one(path, item, &mut here)?); }
        stated.extend(here.into_iter().map(|s| (path, s)));
    }
    let defined: BTreeSet<(String, String)> = found.iter().filter(|d| !d.of_impl).map(|d| (d.name.clone(), d.path.clone())).collect();
    let all = |name: &str| defined.iter().filter(|(n, _)| n == name).map(|(_, path)| path.clone()).collect::<Vec<_>>();
    // A definition is called by its name, and by its file too where two have the name.
    let called = |name: &str, path: &str| if all(name).len() > 1 { format!("{name} in {path}") } else { name.to_owned() };
    let meant = |name: &str, from: &str| match all(name) { paths if paths.iter().any(|p| p == from) => vec![called(name, from)], paths => paths.iter().map(|p| called(name, p)).collect() };
    for d in &found {
        for name in if d.of_impl { meant(&d.name, &d.path) } else { vec![called(&d.name, &d.path)] } {
            let held = facts.items.entry(name).or_default();
            held.text += &d.item.text;
            held.refers.extend(d.item.refers.iter().flat_map(|r| meant(r, &d.path)));
            if !d.of_impl { (held.inputs, held.output, held.path) = (d.item.inputs.clone(), d.item.output.clone(), d.item.path.clone()); }
        }
    }
    facts.statements = stated.into_iter().map(|(path, s)| Statement { refers: s.refers.iter().flat_map(|r| meant(r, path)).collect(), ..s }).collect();
    facts.statements.sort_by(|a, b| (&a.of, a.role, &a.name).cmp(&(&b.of, b.role, &b.name)));
    Ok(facts)
}
/// The path of the module that a file is, up to the name of a definition in it.
fn module(file: &str) -> String {
    let inside = file.trim_start_matches("src/").trim_end_matches(".rs").trim_end_matches("/mod");
    if ["lib", "main"].contains(&inside) { "crate::".into() } else { format!("crate::{}::", inside.replace('/', "::")) }
}
struct Definition { name: String, path: String, of_impl: bool, item: Item }

fn one(path: &str, mut item: syn::Item, statements: &mut Vec<Statement>) -> Result<Option<Definition>, String> {
    use syn::Item::*;
    let attrs = match &mut item {
        Fn(i) => &mut i.attrs, Struct(i) => &mut i.attrs, Enum(i) => &mut i.attrs, Const(i) => &mut i.attrs, Impl(i) => &mut i.attrs,
        other => return match hidden(other) { Some(name) => Err(format!("{path}: a definition called `{name}`, which this reader does not follow")), None => Ok(None) },
    };
    let mut written = vec![];
    for attr in std::mem::take(attrs) {
        // The copy for the explorer is no part of the meaning of a type.
        if let Some(role) = role(&attr) { written.push((role, attr)) } else { attrs.push(without_data(attr)) }
    }
    syn::visit_mut::visit_item_mut(&mut NoComments, &mut item);
    let mut inputs = vec![];
    let mut output = String::new();
    let name = match &item {
        Impl(i) => match &*i.self_ty { syn::Type::Path(of) => of.path.segments.last().expect("a path has an end").ident.to_string(), _ => return Ok(None) },
        Fn(i) => {
            inputs = i.sig.inputs.iter().map(|a| match a { syn::FnArg::Typed(t) => words(&t.ty), syn::FnArg::Receiver(_) => "self".into() }).collect();
            output = match &i.sig.output { syn::ReturnType::Type(_, t) => words(t), syn::ReturnType::Default => "()".into() };
            i.sig.ident.to_string()
        }
        Struct(i) => i.ident.to_string(),
        Enum(i) => i.ident.to_string(),
        Const(i) => i.ident.to_string(),
        _ => return Ok(None),
    };
    if matches!(name.strip_prefix("r#"), Some(plain) if PRIMITIVES.contains(&plain)) { return Err(format!("{path}: a definition called `{name}`, which this reader does not follow")) }
    for (role, attr) in written {
        let pairs = attr.parse_args_with(syn::punctuated::Punctuated::<syn::MetaNameValue, syn::Token![,]>::parse_terminated).map_err(|e| format!("{name}: {e}"))?;
        let value = |key: &str| pairs.iter().find(|p| p.path.is_ident(key)).map(|p| &p.value);
        let of = value("of").map(words).ok_or_else(|| format!("{name}: a statement says what it is `of`"))?;
        statements.push(Statement { role, of, name: name.clone(), gives: value("gives").map(words), refers: value("gives").map(Names::of_an_expression).unwrap_or_default() });
    }
    let item_facts = Item { path: format!("{}{name}", module(path)), text: words(&item), refers: Names::of(&item), inputs, output };
    Ok(Some(Definition { name, path: path.into(), of_impl: matches!(item, Impl(_)), item: item_facts }))
}
/// The types that have a name without a definition. A product may define another thing by such a name, and then the name means that.
pub const PRIMITIVES: [&str; 17] = ["bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32", "f64"];
/// An item that is not in the facts, and that gives the name of a primitive type to something else. To leave it out would change
/// what the name means, and everything would still compile.
fn hidden(item: &syn::Item) -> Option<String> {
    use syn::{Item::*, UseTree};
    fn used(tree: &UseTree) -> Vec<String> {
        match tree { UseTree::Path(p) => used(&p.tree), UseTree::Name(n) => vec![n.ident.to_string()], UseTree::Rename(r) => vec![r.rename.to_string()], UseTree::Group(g) => g.items.iter().flat_map(used).collect(), UseTree::Glob(_) => vec![] }
    }
    let names = match item { Type(i) => vec![i.ident.to_string()], Trait(i) => vec![i.ident.to_string()], Union(i) => vec![i.ident.to_string()], Use(i) => used(&i.tree), _ => vec![] };
    names.into_iter().find(|n| PRIMITIVES.contains(&n.strip_prefix("r#").unwrap_or(n)))
}
fn words(of: &impl quote::ToTokens) -> String { of.to_token_stream().to_string() }
fn role(attr: &syn::Attribute) -> Option<Role> {
    let path = attr.path().segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>();
    match path.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["tauten", "law"] => Some(Role::Law),
        ["tauten", "case"] => Some(Role::Case),
        ["tauten", "generator"] => Some(Role::Generator),
        _ => None,
    }
}
fn without_data(attr: syn::Attribute) -> syn::Attribute {
    let syn::Meta::List(list) = &attr.meta else { return attr };
    let Ok(traits) = list.parse_args_with(syn::punctuated::Punctuated::<syn::Path, syn::Token![,]>::parse_terminated) else { return attr };
    if !attr.path().is_ident("derive") { return attr }
    let traits = traits.into_iter().filter(|t| !t.is_ident("Data"));
    syn::parse_quote!(#[derive(#(#traits),*)])
}

/// A comment is no part of a definition, wherever it stands in it.
struct NoComments;
impl syn::visit_mut::VisitMut for NoComments {
    fn visit_attributes_mut(&mut self, attrs: &mut Vec<syn::Attribute>) { attrs.retain(|a| !a.path().is_ident("doc")); }
}

/// Every name in a path. A field and a method have none.
#[derive(Default)]
struct Names(BTreeSet<String>);
impl Names {
    fn of(item: &syn::Item) -> BTreeSet<String> {
        let mut names = Names::default();
        syn::visit::visit_item(&mut names, item);
        names.0
    }
    fn of_an_expression(of: &syn::Expr) -> BTreeSet<String> {
        let mut names = Names::default();
        syn::visit::visit_expr(&mut names, of);
        names.0
    }
}
impl<'a> syn::visit::Visit<'a> for Names {
    fn visit_path(&mut self, path: &'a syn::Path) {
        self.0.extend(path.segments.iter().map(|s| s.ident.to_string()));
        syn::visit::visit_path(self, path);
    }
    /// What a macro makes of its words is not known here, so each is a name.
    fn visit_macro(&mut self, mac: &'a syn::Macro) { self.words(mac.tokens.clone()); }
    /// The same for an attribute. What `derive` names is a macro, and no definition of the unit.
    fn visit_attribute(&mut self, attr: &'a syn::Attribute) {
        if let syn::Meta::List(list) = &attr.meta && !attr.path().is_ident("derive") { self.words(list.tokens.clone()); }
    }
}
impl Names {
    fn words(&mut self, tokens: proc_macro2::TokenStream) {
        for t in tokens {
            match t {
                proc_macro2::TokenTree::Ident(i) => { self.0.insert(i.to_string()); }
                proc_macro2::TokenTree::Group(g) => self.words(g.stream()),
                _ => {}
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn build() -> Build { Build { toolchain: "t".into(), target: "x".into(), features: vec![], cfg: vec![], overflow_checks: true, panic: Panic::Abort, profile: "dev".into(), env: vec![("CARGO_PKG_VERSION".into(), None)] } }
    fn facts(text: &str) -> UnitFacts { read(&[("src/lib.rs".to_owned(), text.to_owned())].into(), build()).unwrap() }

    #[test]
    fn instances_that_differ_in_a_constant_are_two() {
        let of = |value: &str| InstKey { def: "take".into(), args: vec![Arg::Type("u8".into()), Arg::Const { ty: "usize".into(), value: value.into() }] };
        assert_ne!(of("4"), of("5"));
        assert_ne!(hash_of(&of("4")), hash_of(&of("5")));
    }
    #[test]
    fn a_name_is_first_that_of_its_own_file() {
        let files = [("a.rs", "fn f() { g() } fn g() {}"), ("b.rs", "fn g() { k() } fn k() {}")].map(|(p, t)| (p.to_owned(), t.to_owned()));
        let f = read(&files.into(), build()).unwrap();
        assert_eq!(f.cone(["f"]).into_keys().collect::<Vec<_>>(), ["f", "g in a.rs"]);
    }
    #[test]
    fn a_definition_is_its_full_path() {
        let files = [("src/lib.rs", "fn f() { g() }"), ("src/a/b.rs", "fn g() { h() }"), ("src/a/mod.rs", "fn h() { k() }"), ("src/c.rs", "fn k() {}"), ("src/main.rs", "fn k() {}")].map(|(p, t)| (p.to_owned(), t.to_owned()));
        let f = read(&files.into(), build()).unwrap();
        assert_eq!(f.table(["f"]).into_keys().collect::<Vec<_>>(), ["crate::a::b::g", "crate::a::h", "crate::c::k", "crate::f", "crate::k"]);
    }
    #[test]
    fn a_cone_has_what_is_reached_and_nothing_else() {
        let f = facts("pub struct P { pub g: bool } impl P { fn k() { h() } } fn f(p: &P) -> bool { p.g } fn g() {} fn h() {}");
        assert_eq!(f.cone(["f"]).into_keys().collect::<Vec<_>>(), ["P", "f", "h"]);
    }
    #[test]
    fn what_a_case_gives_refers_to_its_definitions() {
        let f = facts("#[tauten::case(of = f, gives = Some(YES))] fn c() -> bool { true } const YES: bool = NO; const NO: bool = false; fn f(x: bool) -> Option<bool> { Some(x) }");
        assert_eq!(f.statements[0].refers, ["YES".to_owned()].into());
        // Two files have a constant of this name, and a case of this name.
        let file = |value: bool| format!("#[tauten::case(of = f, gives = YES)] fn c() -> bool {{ true }} const YES: bool = {value};");
        let two = read(&[("a.rs".to_owned(), file(true)), ("b.rs".to_owned(), file(false))].into(), build()).unwrap();
        assert_eq!(two.statements.iter().map(|s| s.refers.iter().cloned().collect::<String>()).collect::<Vec<_>>(), ["YES in a.rs", "YES in b.rs"]);
    }
    #[test]
    fn nothing_gives_the_name_of_a_primitive_type_to_another_thing_unseen() {
        let read = |t: &str| read(&[("a.rs".to_owned(), t.to_owned())].into(), build());
        for text in ["type u8 = bool;", "use other::Thing as bool;", "use other::{a, i8};", "trait u16 {}", "struct r#bool;", "type r#u8 = bool;"] { assert!(read(text).is_err(), "{text}"); }
        assert!(read("struct u8(bool); use other::Thing; type Byte = u8;").unwrap().items.contains_key("u8"));
    }
    #[test]
    fn a_file_of_facts_reads_back_and_another_schema_is_refused() {
        let f = facts("/// Words.\n#[tauten::law(of = f)]\nfn l(x: &bool, out: &bool) -> bool { x == out } fn f(x: bool) -> bool { x }");
        assert_eq!(UnitFacts::decode(&f.encode()), Ok(f.clone()));
        assert_eq!(f.statements, [Statement { role: Role::Law, of: "f".into(), name: "l".into(), gives: None, refers: BTreeSet::new() }]);
        let commented = facts("#[derive(Debug)] enum E { /** One. */ A } fn derive() {}");
        assert!(!commented.items["E"].text.contains("One") && commented.items["E"].refers.is_empty());
        assert!(!f.items["l"].text.contains("Words") && !f.items["l"].text.contains("tauten"));
        let other = UnitFacts { schema: SCHEMA + 1, ..f };
        assert!(UnitFacts::decode(&other.encode()).unwrap_err().contains("schema 2"));
    }
}
