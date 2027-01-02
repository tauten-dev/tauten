//! The adapters. An engine is given one file, a program made from the input behind the job's key and from nothing else: a
//! definition that the input leaves out is missing there, and the program does not compile. That settles nothing about
//! an engine that reads the clock.
//!
//! The sampler is one: it draws, and runs the law on the function. The explorer, the verifier and the proof kernel are
//! stand-ins that try every value of a type made of `bool`, structs and enums. They say `All` and it is true of them, but
//! nothing here is a proof.
use crate::key::{Input, Part};
use crate::policy::Engine;
use crate::witness;
use quote::ToTokens;
use std::collections::BTreeMap;
use tauten::design::engine::{Adapter, Ask, Unread};
use tauten::design::verdict::{Evidence, Found, Planned, Record};
use tauten::design::{Ended, RunId, Ticks};

pub struct Engines;
impl Adapter for Engines {
    type Input = Input;
    fn ask(_: &Planned, input: &Input) -> Ask {
        let program = program(input).unwrap_or_else(|why| format!("compile_error!({why:?});"));
        Ask { files: vec![(tauten::text!(tauten::design::RelPath, "main.rs"), program.into_bytes())], args: vec![], limit: Ticks(input.config.seconds) }
    }
    fn read(job: &Planned, run: RunId, ended: &Ended) -> Result<Found, Unread> {
        let evidence = match (ended.code, ended.out.as_slice()) {
            (Some(0), b"held") => Evidence::Held { cover: job.grant.cover.clone(), base: job.grant.base, assumes: job.grant.assumes.clone() },
            (Some(1), witness) if !witness.is_empty() => Evidence::Refuted { witness: witness.to_vec() },
            (code, out) => return Err(Unread(format!("an engine ended with {code:?} and no answer: {}", String::from_utf8_lossy(out).lines().find(|l| l.contains("error")).unwrap_or("-")))),
        };
        Ok(Found { record: Record { job: job.job.clone(), evidence }, key: job.key, run: run.bytes() })
    }
}

type Table = BTreeMap<String, String>;
fn types(table: &Table) -> Vec<syn::Item> { table.values().filter_map(|t| syn::parse_file(t).ok()).flat_map(|f| f.items).collect() }

/// The outcomes that a case has to give, each as an expression; none for a type that has too many, or that is not in the table.
/// Where the list would be too long to write down, there is none and the claim is refused. How long it is, is computed before any
/// of it is written.
pub fn listed(of: &str, table: &Table) -> Result<Vec<String>, String> {
    let types = types(table);
    let few = |t: &syn::Type| Draw::of(&types).size(t).is_some_and(|(count, parts)| count <= LISTED && parts <= PARTS);
    let Some(of) = syn::parse_str(of).ok().filter(few) else { return Ok(vec![]) };
    Text { types: &types, known: BTreeMap::new() }.of(&of)?;
    Ok(values(&of, &types).unwrap_or_default())
}
/// A type with more values than this has no list of outcomes.
const LISTED: u128 = 1 << 12;
/// And a list of more bytes than this is not written: the outcomes of a type, or of a part of it.
const WRITTEN: u128 = 1 << 20;
/// How many expressions [`values`] makes of a type, and how many bytes they are together. Each type is counted once.
struct Text<'a> { types: &'a [syn::Item], known: BTreeMap<String, (u128, u128)> }
impl Text<'_> {
    fn of(&mut self, of: &syn::Type) -> Result<(u128, u128), String> {
        let (name, types) = (of.to_token_stream().to_string(), self.types);
        if witness::is_bool(of, types) { return Ok((2, 9)) }
        if let Some(known) = self.known.get(&name) { return Ok(*known) }
        let size = types.iter().find_map(|i| match i {
            syn::Item::Struct(s) if s.ident == name => Some(self.fields(&s.fields, name.len())),
            syn::Item::Enum(e) if e.ident == name => Some(e.variants.iter().try_fold((0, 0), |all, v| {
                let one = self.fields(&v.fields, name.len() + 2 + v.ident.to_string().len())?;
                within((all.0 + one.0, all.1 + one.1))
            })),
            _ => None,
        }).unwrap_or(Ok((0, 0)))?;
        self.known.insert(name, size);
        Ok(size)
    }
    fn fields(&mut self, fields: &syn::Fields, path: usize) -> Result<(u128, u128), String> {
        let mut all: (u128, u128) = (1, 0);
        for (at, field) in fields.iter().enumerate() {
            let label = field.ident.as_ref().map_or(0, |i| i.to_string().len() + 2) + if at == 0 { 0 } else { 2 };
            let one = self.of(&field.ty)?;
            let count = u128::saturating_mul(all.0, one.0);
            all = within((count, all.1.saturating_mul(one.0).saturating_add(one.1.saturating_mul(all.0)).saturating_add(count.saturating_mul(label as u128))))?;
        }
        let around = path + match fields { syn::Fields::Named(_) => 5, syn::Fields::Unnamed(_) => 2, syn::Fields::Unit => 0 };
        within((all.0, all.1.saturating_add(all.0.saturating_mul(around as u128))))
    }
}
fn within(size: (u128, u128)) -> Result<(u128, u128), String> {
    if size.1 > WRITTEN { Err(format!("the outcomes are more than {WRITTEN} bytes when they are written down")) } else { Ok(size) }
}
fn values(of: &syn::Type, types: &[syn::Item]) -> Option<Vec<String>> {
    let name = of.to_token_stream().to_string();
    if witness::is_bool(of, types) { return Some(vec!["false".into(), "true".into()]) }
    let fields = |fields: &syn::Fields, path: &str| -> Option<Vec<String>> {
        let mut all = vec![String::new()];
        for (at, field) in fields.iter().enumerate() {
            let label = field.ident.as_ref().map_or(String::new(), |i| format!("{i}: "));
            let each = values(&field.ty, types)?;
            all = all.iter().flat_map(|before| each.iter().map(move |v| (before.clone(), v))).map(|(before, v)| format!("{before}{}{label}{v}", if at == 0 { "" } else { ", " })).collect();
        }
        Some(all.into_iter().map(|inside| match fields { syn::Fields::Named(_) => format!("{path} {{ {inside} }}"), syn::Fields::Unnamed(_) => format!("{path}({inside})"), syn::Fields::Unit => path.into() }).collect())
    };
    types.iter().find_map(|i| match i {
        syn::Item::Struct(s) if s.ident == name => Some(fields(&s.fields, &name)),
        syn::Item::Enum(e) if e.ident == name => Some(e.variants.iter().map(|v| fields(&v.fields, &format!("{name}::{}", v.ident))).collect::<Option<Vec<_>>>().map(|all| all.concat())),
        _ => None,
    })?
}

/// The types of the inputs of a function, and whether it takes each by reference.
fn inputs_of(subject: &str, types: &[syn::Item]) -> Result<Vec<(syn::Type, bool)>, String> {
    let signature = types.iter().find_map(|i| match i { syn::Item::Fn(f) if f.sig.ident == subject => Some(&f.sig), _ => None }).ok_or("the subject is not in the table")?;
    signature.inputs.iter().map(|arg| match arg {
        syn::FnArg::Typed(arg) => Ok(match &*arg.ty { syn::Type::Reference(r) => ((*r.elem).clone(), true), owned => (owned.clone(), false) }),
        syn::FnArg::Receiver(_) => Err("a subject with a receiver".into()),
    }).collect()
}
/// The input that was written down, if the types that the function has now have it. What the program of an engine is given for it is
/// [`called`].
pub fn input(subject: &str, table: &Table, written: &[u8]) -> Option<String> {
    let types = types(table);
    called(subject, table, written, &types)?;
    String::from_utf8(written.to_vec()).ok()
}
/// The same as an expression in the program of an engine, where a type has its name only.
fn called(subject: &str, table: &Table, written: &[u8], types: &[syn::Item]) -> Option<String> {
    witness::read(written, &inputs_of(subject, types).ok()?, types, &witness::homes(table))
}

/// As many values an engine tries, when it tries them all.
const MOST: u128 = 1 << 16;
/// A draw is a number of 64 bits, so a type with more values than that needs a generator.
const DRAWN: u128 = 1 << 64;
/// And no value has more parts than this.
const PARTS: u64 = 1 << 16;

/// The values of a type by their number, in the order of [`values`]: how many there are, and for each named type a function
/// that makes the value with a given number. A type is looked at once, however often it stands in another.
struct Draw<'a> { types: &'a [syn::Item], known: BTreeMap<String, Option<(u128, u64)>>, makers: BTreeMap<String, String> }
impl<'a> Draw<'a> {
    fn of(types: &'a [syn::Item]) -> Self { Draw { types, known: BTreeMap::new(), makers: BTreeMap::new() } }
    /// How many values a type has, and the most parts of one. `None` for a type that it cannot make.
    fn size(&mut self, of: &syn::Type) -> Option<(u128, u64)> {
        if witness::is_bool(of, self.types) { return Some((2, 1)) }
        let name = of.to_token_stream().to_string();
        if let Some(known) = self.known.get(&name) { return *known }
        // A type inside itself is met here again, while it is being looked at.
        self.known.insert(name.clone(), None);
        let (size, make) = match self.types.iter().find(|i| matches!(i, syn::Item::Struct(syn::ItemStruct { ident, .. }) | syn::Item::Enum(syn::ItemEnum { ident, .. }) if *ident == name))? {
            syn::Item::Struct(s) => self.fields(&s.fields, &name)?,
            syn::Item::Enum(e) => {
                let (mut all, mut parts, mut arms) = (0u128, 0, String::new());
                for v in &e.variants {
                    let ((count, size), make) = self.fields(&v.fields, &format!("{name}::{}", v.ident))?;
                    arms += &format!("if n < {count} {{ return {{ {make} }} }} n -= {count}; ");
                    (all, parts) = (all.checked_add(count)?, parts.max(size));
                }
                ((all, parts), format!("{arms}unreachable!()"))
            }
            _ => return None,
        };
        self.makers.insert(name.clone(), format!("fn __nth_{}(mut n: __u128) -> {name} {{ {make} }}\n", witness::plain(&name)));
        self.known.insert(name, Some(size));
        Some(size)
    }
    fn fields(&mut self, fields: &syn::Fields, path: &str) -> Option<((u128, u64), String)> {
        let of: Vec<&syn::Type> = fields.iter().map(|f| &f.ty).collect();
        let (size, digits) = self.digits(&of)?;
        let each = fields.iter().enumerate().map(|(at, f)| format!("{}v{at}", f.ident.as_ref().map_or(String::new(), |i| format!("{i}: ")))).collect::<Vec<_>>().join(", ");
        Some((size, digits + &match fields { syn::Fields::Named(_) => format!("{path} {{ {each} }}"), syn::Fields::Unnamed(_) => format!("{path}({each})"), syn::Fields::Unit => path.into() }))
    }
    /// The number of a product is a number with a digit for each part, and the last part is the last digit.
    fn digits(&mut self, of: &[&syn::Type]) -> Option<((u128, u64), String)> {
        let (mut all, mut parts, mut text) = (1u128, 1u64, String::new());
        for (at, ty) in of.iter().enumerate().rev() {
            let (count, size) = self.size(ty)?;
            (all, parts) = (all.checked_mul(count)?, parts.saturating_add(size));
            let name = ty.to_token_stream().to_string();
            let value = if witness::is_bool(ty, self.types) { format!("n % {count} == 1") } else { format!("__nth_{}(n % {count})", witness::plain(&name)) };
            text += &format!("let v{at} = {value}; n /= {count}; ");
        }
        Some(((all, parts), text))
    }
    /// The number of inputs of a function and the function that makes them, if there are no more than `most`.
    fn inputs(&mut self, inputs: &[(syn::Type, bool)], most: u128) -> Result<(u128, String), String> {
        let of: Vec<&syn::Type> = inputs.iter().map(|(ty, _)| ty).collect();
        let ((count, parts), digits) = self.digits(&of).ok_or("a type that this engine cannot make")?;
        self.few(count, parts, most)?;
        let all = (0..of.len()).map(|at| format!("v{at}")).collect::<Vec<_>>().join(", ");
        Ok((count, digits + &if of.len() == 1 { all } else { format!("({all})") }))
    }
    fn few(&self, count: u128, parts: u64, most: u128) -> Result<(), String> {
        if count == 0 { return Err("a type without a value".into()) }
        if count > most { return Err(format!("{count} values, and this engine takes no more than {most}")) }
        if parts > PARTS { return Err(format!("a value with more than {PARTS} parts")) }
        Ok(())
    }
}

/// The program of one job. It calls the function, the laws and what makes an input, and no other code of the product: not its
/// `Clone`, since the copy may be another value than the one that is printed and given to the law. An input is made, and lent
/// to the function and to the laws; an argument that the function takes for itself is made once more.
fn program(input: &Input) -> Result<String, String> {
    let part = |part: Part| input.roots.iter().filter(move |(p, _)| *p == part).map(|(_, n)| n.as_str());
    let types = types(&input.table);
    let subject = part(Part::Subject).next().ok_or("no subject")?;
    let signature = types.iter().find_map(|i| match i { syn::Item::Fn(f) if f.sig.ident == subject => Some(&f.sig), _ => None }).ok_or("the subject is not in the table")?;
    let inputs = inputs_of(subject, &types)?;
    let mut draw = Draw::of(&types);
    let all: Vec<usize> = (0..inputs.len()).collect();
    let list = |each: &dyn Fn(usize) -> String| all.iter().map(|i| each(*i)).collect::<Vec<_>>().join(", ");
    let names = list(&|i| format!("x{i}"));
    // The others of the second making are not dropped: that would run code of the product as well.
    let again = |i: usize| format!("{{ let ({names}) = __made(i); {} x{i} }}", all.iter().filter(|o| **o != i).map(|o| format!("::std::mem::forget(x{o});")).collect::<String>());
    let call = format!("{subject}({})", list(&|i| if inputs[i].1 { format!("&*x{i}") } else { again(i) }));
    let law = |law: &str| format!("{law}({}, &*y)", list(&|i| format!("&*x{i}")));
    let given = input.gives.clone().unwrap_or_else(|| "_".into());
    // The outcome is compiled as a value of the answer's type too. So a name in it that is no constant and no variant does not
    // compile, and would be a new variable in the pattern, which every answer fits.
    let matches = format!("{{ __same(&*y, || {{ {given} }}); matches!(*y, {given}) }}");
    let case = || Ok::<_, String>(format!("{}()", part(Part::Case).next().ok_or("no case")?));
    // How many inputs, the one with the number `i`, and what has to hold of it and the answer `y`.
    let (count, made, holds) = match (input.kind.as_str(), input.engine.0) {
        ("law", engine) => {
            let config = &input.config;
            let (count, made) = match (engine, part(Part::Generator).next()) {
                _ if input.only.is_some() => (1, String::new()),
                (Engine::Sampler, Some(g)) => (config.samples.into(), format!("{g}(__mix({}, i))", config.seed)),
                (Engine::Sampler, None) => {
                    let (values, make) = draw.inputs(&inputs, DRAWN)?;
                    (config.samples.into(), format!("let mut n = __mix({}, i) as __u128 % {values}; {make}", config.seed))
                }
                _ => { let (values, make) = draw.inputs(&inputs, MOST)?; (values, format!("let mut n = i as __u128; {make}")) }
            };
            (count, made, law(part(Part::Law).next().ok_or("no law")?))
        }
        // An outcome that the laws reject is none that the function may give: each of them is asked about this very answer.
        ("case", _) => (1, case()?, part(Part::Law).fold(matches, |all, l| format!("{all} && {}", law(l)))),
        ("answers", _) => {
            let syn::ReturnType::Type(_, of) = &signature.output else { return Err("no output".into()) };
            let ((values, parts), make) = draw.digits(&[of]).ok_or("a type that this engine cannot make")?;
            draw.few(values, parts, MOST)?;
            let allowed = part(Part::Law).map(law).collect::<Vec<_>>().join(" && ");
            let holds = format!("(0..{values}u128).all(|mut n| {{ let y = ::std::mem::ManuallyDrop::new({{ {make} v0 }}); !({allowed}) || {matches} }})");
            (1, case()?, holds)
        }
        (other, _) => return Err(format!("no engine for a claim of the kind {other}")),
    };
    let made = match &input.only { Some(only) => called(subject, &input.table, only.as_bytes(), &types).ok_or("an input that the types do not have")?, None => made };
    let of = inputs.iter().map(|(t, _)| t.to_token_stream().to_string()).collect::<Vec<_>>();
    // One input is itself, and several are a tuple.
    let of = if of.len() == 1 { of.concat() } else { format!("({})", of.join(", ")) };
    let (table, makers) = (input.table.values().cloned().collect::<Vec<_>>().join("\n"), draw.makers.values().cloned().collect::<String>());
    let keep = all.iter().map(|i| format!("let x{i} = ::std::mem::ManuallyDrop::new(x{i}); ")).collect::<String>();
    let y = if input.kind == "answers" { String::new() } else { format!("let y = ::std::mem::ManuallyDrop::new({call}); ") };
    let (writers, written) = witness::writers(&inputs, &types, &witness::homes(&input.table));
    Ok(format!("#![allow(warnings)]\n{table}\n{makers}{writers}use ::core::primitive::{{u64 as __u64, u128 as __u128}};\nfn __same<T>(_: &T, _: fn() -> T) {{}}\nfn __mix(seed: __u64, i: __u64) -> __u64 {{ let h = (seed ^ i).wrapping_mul(0x9e37_79b9_7f4a_7c15); h ^ (h >> 29) }}\nfn __made(i: __u64) -> {of} {{ {made} }}\nfn main() {{\n    for i in 0..{count}u64 {{\n        let ({names}) = __made(i); {keep}\n        {y}\n        if !({holds}) {{ print!(\"{{}}\", {written}); std::process::exit(1) }}\n    }}\n    print!(\"held\");\n}}\n"))
}

#[cfg(test)]
mod tests {
    use super::*;
    /// Not the two values of the language's type.
    #[test]
    fn a_product_with_its_own_bool_has_the_values_of_that() {
        let (types, of): (Vec<syn::Item>, syn::Type) = (syn::parse_file("enum bool { Yes }").unwrap().items, syn::parse_str("bool").unwrap());
        assert_eq!(Draw::of(&types).size(&of), Some((1, 1)));
        assert!(Draw::of(&types).digits(&[&of]).unwrap().1.contains("__nth_bool"));
        assert_eq!(Draw::of(&[]).size(&of), Some((2, 1)));
    }
    #[test]
    fn a_written_input_is_read_back_or_not_accepted() {
        let table = |fields: &str| Table::from([("crate::D".into(), format!("struct D {{ {fields} }}")), ("crate::m::C".into(), "enum C { Red, Mix(bool) }".into()), ("crate::f".into(), "fn f(d: &D, c: C) {}".into())]);
        let now = table("a: bool");
        assert_eq!(input("f", &now, b"(crate::D { a: true }, crate::m::C::Mix(false))").as_deref(), Some("(crate::D { a: true }, crate::m::C::Mix(false))"));
        assert_eq!(input("f", &now, b"(crate::D { a: true }, crate::m::C::Green)"), None);
        assert_eq!(input("f", &table("a: bool, b: bool"), b"(crate::D { a: true }, crate::m::C::Red)"), None);
        assert_eq!(input("f", &table("a: u64"), b"(crate::D { a: 1u64 }, crate::m::C::Red)").as_deref(), Some("(crate::D { a: 1u64 }, crate::m::C::Red)"));
        assert_eq!(input("g", &now, b"true"), None);
    }
}

#[cfg(test)]
mod the_list_of_outcomes {
    use super::*;

    fn table(text: &str) -> Table { BTreeMap::from([("all".into(), text.into())]) }

    #[test]
    fn the_length_of_a_list_is_known_before_it_is_written() {
        let t = table("enum E { A, B(bool, bool), C { x: bool, yy: Two } } struct Two(bool, U, N); struct U; enum N {} struct T { a: E, b: bool } struct W(bool, U, T2); struct T2 { a: bool }");
        for of in ["bool", "E", "U", "N", "T", "W", "T2", "Two"] {
            let all = listed(of, &t).unwrap();
            let size = Text { types: &types(&t), known: BTreeMap::new() }.of(&syn::parse_str(of).unwrap()).unwrap();
            assert_eq!(size, (all.len() as u128, all.iter().map(|v| v.len() as u128).sum()), "{of}");
        }
    }

    /// 4096 outcomes with 32769 parts each: 512 MiB. And the same beside a part without a value, where no outcome is left.
    #[test]
    fn a_list_that_is_too_long_is_refused_and_not_skipped() {
        let mut text = "struct Z0;".to_owned();
        for n in 1..=14 { text += &format!("struct Z{n}(Z{0}, Z{0});", n - 1); }
        let bools = ["bool"; 12].join(", ");
        text += &format!("struct Long(Z14, {bools}); enum Never {{}} struct None(Long, Never); struct Short({bools});");
        for of in ["Long", "None"] {
            assert!(listed(of, &table(&text)).unwrap_err().contains("more than 1048576 bytes"), "{of}");
        }
        assert_eq!(listed("Short", &table(&text)).unwrap().len(), 4096);
    }

    #[test]
    fn a_type_of_the_product_may_be_called_bool() {
        assert_eq!(listed("T", &table("enum bool { Yes, No, Both } struct T(bool);")).unwrap(), ["T(bool::Yes)", "T(bool::No)", "T(bool::Both)"]);
    }
}
