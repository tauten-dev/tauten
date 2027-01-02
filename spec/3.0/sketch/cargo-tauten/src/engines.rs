//! The adapters. An engine is given one file, a program made from the input behind the job's key and from nothing else: a
//! definition that the input leaves out is missing there, and the program does not compile. That settles nothing about
//! an engine that reads the clock.
//!
//! The sampler is one: it draws, and runs the law on the function. The explorer, the verifier and the proof kernel are
//! stand-ins that try every value of a type made of `bool`, structs and enums. They say `All` and it is true of them, but
//! nothing here is a proof.
use crate::key::{Input, Part};
use crate::policy::Engine;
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

/// Every value of a type, each as an expression; nothing for a type that has too many, or that is not in the table.
pub fn outcomes(of: &str, table: &Table) -> Vec<String> {
    let types = types(table);
    let few = |t: &syn::Type| Draw::of(&types).size(t).is_some_and(|(count, parts)| count <= LISTED && parts <= PARTS);
    syn::parse_str(of).ok().filter(few).and_then(|t| values(&t, &types)).unwrap_or_default()
}
/// A type with more values than this has no list of outcomes.
const LISTED: u128 = 1 << 12;
fn values(of: &syn::Type, types: &[syn::Item]) -> Option<Vec<String>> {
    let name = of.to_token_stream().to_string();
    if name == "bool" { return Some(vec!["false".into(), "true".into()]) }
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
/// Every input of a function, each as an expression. Nothing for one with more than `MOST` of them.
fn every(inputs: &[(syn::Type, bool)], types: &[syn::Item]) -> Result<Vec<String>, String> {
    Draw::of(types).inputs(inputs, MOST)?;
    let mut all = vec![String::new()];
    for (ty, _) in inputs {
        let each = values(ty, types).ok_or("a type that this engine cannot make")?;
        all = all.iter().flat_map(|b| each.iter().map(move |v| if b.is_empty() { v.clone() } else { format!("{b}, {v}") })).collect();
    }
    Ok(all.into_iter().map(|v| if inputs.len() == 1 { v } else { format!("({v})") }).collect())
}
/// The input that an engine printed, as an expression of the types that the function has now. Nothing where they do not have
/// it, or have too many values to look. The text is the one of `Debug`, which leaves out the paths of variants.
pub fn input(subject: &str, table: &Table, printed: &[u8]) -> Option<String> {
    let types = types(table);
    let bare = |e: &str| e.split_inclusive(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':')).map(|w| w.rsplit_once("::").map_or(w, |(_, last)| last)).collect::<String>();
    every(&inputs_of(subject, &types).ok()?, &types).ok()?.into_iter().find(|e| bare(e).as_bytes() == printed)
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
        let name = of.to_token_stream().to_string();
        if name == "bool" { return Some((2, 1)) }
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
        self.makers.insert(name.clone(), format!("fn __nth_{name}(mut n: u128) -> {name} {{ {make} }}\n"));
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
            let value = if name == "bool" { format!("n % {count} == 1") } else { format!("__nth_{name}(n % {count})") };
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
                    (config.samples.into(), format!("let mut n = __mix({}, i) as u128 % {values}; {make}", config.seed))
                }
                _ => { let (values, make) = draw.inputs(&inputs, MOST)?; (values, format!("let mut n = i as u128; {make}")) }
            };
            (count, made, law(part(Part::Law).next().ok_or("no law")?))
        }
        // An outcome that the laws reject is none that the function may give: each of them is asked about this very answer.
        ("case", _) => (1, case()?, part(Part::Law).fold(format!("matches!(*y, {given})"), |all, l| format!("{all} && {}", law(l)))),
        ("answers", _) => {
            let syn::ReturnType::Type(_, of) = &signature.output else { return Err("no output".into()) };
            let ((values, parts), make) = draw.digits(&[of]).ok_or("a type that this engine cannot make")?;
            draw.few(values, parts, MOST)?;
            let allowed = part(Part::Law).map(law).collect::<Vec<_>>().join(" && ");
            let holds = format!("(0..{values}u128).all(|mut n| {{ let y = ::std::mem::ManuallyDrop::new({{ {make} v0 }}); !({allowed}) || matches!(*y, {given}) }})");
            (1, case()?, holds)
        }
        (other, _) => return Err(format!("no engine for a claim of the kind {other}")),
    };
    let made = input.only.clone().unwrap_or(made);
    let of = inputs.iter().map(|(t, _)| t.to_token_stream().to_string()).collect::<Vec<_>>();
    // One input is itself, and several are a tuple.
    let of = if of.len() == 1 { of.concat() } else { format!("({})", of.join(", ")) };
    let (table, makers) = (input.table.values().cloned().collect::<Vec<_>>().join("\n"), draw.makers.values().cloned().collect::<String>());
    let keep = all.iter().map(|i| format!("let x{i} = ::std::mem::ManuallyDrop::new(x{i}); ")).collect::<String>();
    let y = if input.kind == "answers" { String::new() } else { format!("let y = ::std::mem::ManuallyDrop::new({call}); ") };
    let shown = format!("({})", list(&|i| format!("&*x{i}")));
    Ok(format!("#![allow(warnings)]\n{table}\n{makers}fn __mix(seed: u64, i: u64) -> u64 {{ let h = (seed ^ i).wrapping_mul(0x9e37_79b9_7f4a_7c15); h ^ (h >> 29) }}\nfn __made(i: u64) -> {of} {{ {made} }}\nfn main() {{\n    for i in 0..{count}u64 {{\n        let ({names}) = __made(i); {keep}\n        {y}\n        if !({holds}) {{ print!(\"{{:?}}\", {shown}); std::process::exit(1) }}\n    }}\n    print!(\"held\");\n}}\n"))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_printed_input_is_found_again_or_not_accepted() {
        let table = |fields: &str| Table::from([("D".into(), format!("struct D {{ {fields} }}")), ("C".into(), "enum C { Red, Mix(bool) }".into()), ("f".into(), "fn f(d: &D, c: C) {}".into())]);
        let now = table("a: bool");
        assert_eq!(input("f", &now, b"(D { a: true }, Mix(false))").as_deref(), Some("(D { a: true }, C::Mix(false))"));
        assert_eq!(input("f", &now, b"(D { a: true }, Green)"), None);
        assert_eq!(input("f", &table("a: bool, b: bool"), b"(D { a: true }, Red)"), None);
        assert_eq!(input("f", &table("a: u64"), b"(D { a: 1 }, Red)"), None);
        assert_eq!(input("g", &now, b"true"), None);
    }
}
