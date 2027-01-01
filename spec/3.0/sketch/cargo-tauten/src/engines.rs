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
pub fn outcomes(of: &str, table: &Table) -> Vec<String> { syn::parse_str(of).ok().and_then(|t| values(&t, &types(table))).unwrap_or_default() }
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
/// Every input of a function, each as an expression.
fn every(inputs: &[(syn::Type, bool)], types: &[syn::Item]) -> Result<Vec<String>, String> {
    let mut all = vec![String::new()];
    for (ty, _) in inputs {
        let each = values(ty, types).ok_or("a type with too many values to try")?;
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

fn program(input: &Input) -> Result<String, String> {
    let part = |part: Part| input.roots.iter().filter(move |(p, _)| *p == part).map(|(_, n)| n.as_str());
    let types = types(&input.table);
    let subject = part(Part::Subject).next().ok_or("no subject")?;
    let signature = types.iter().find_map(|i| match i { syn::Item::Fn(f) if f.sig.ident == subject => Some(&f.sig), _ => None }).ok_or("the subject is not in the table")?;
    let inputs = inputs_of(subject, &types)?;
    let list = |each: &dyn Fn(usize) -> String| (0..inputs.len()).map(each).collect::<Vec<_>>().join(", ");
    let value = |i: usize| if inputs.len() == 1 { "x".to_owned() } else { format!("x.{i}") };
    let call = format!("{subject}({})", list(&|i| format!("{}{}.clone()", if inputs[i].1 { "&" } else { "" }, value(i))));
    let law = |law: &str, out: &str| format!("{law}({}, &{out})", list(&|i| format!("&{}", value(i))));
    let given = input.gives.clone().unwrap_or_else(|| "_".into());
    let every = || every(&inputs, &types).map(|all| format!("vec![{}]", all.join(", ")));
    let (from, holds) = match (input.kind.as_str(), input.engine.0) {
        ("law", engine) => {
            let holds = law(part(Part::Law).next().ok_or("no law")?, &call);
            let config = &input.config;
            let from = match (engine, part(Part::Generator).next()) {
                (Engine::Sampler, Some(g)) => format!("(0..{}u64).map(|i| {g}(mix({}, i))).collect::<Vec<_>>()", config.samples, config.seed),
                (Engine::Sampler, None) => format!("{{ let all = {}; (0..{}u64).map(|i| all[mix({}, i) as usize % all.len()].clone()).collect::<Vec<_>>() }}", every()?, config.samples, config.seed),
                _ => every()?,
            };
            (from, holds)
        }
        ("case", _) => (format!("vec![{}()]", part(Part::Case).next().ok_or("no case")?), format!("matches!({call}, {given})")),
        ("answers", _) => {
            let output = match &signature.output { syn::ReturnType::Type(_, t) => values(t, &types), syn::ReturnType::Default => None }.ok_or("an output with too many values to try")?;
            let allowed = part(Part::Law).map(|l| law(l, "y")).collect::<Vec<_>>().join(" && ");
            (format!("vec![{}()]", part(Part::Case).next().ok_or("no case")?), format!("vec![{}].into_iter().all(|y| !({allowed}) || matches!(y, {given}))", output.join(", ")))
        }
        (other, _) => return Err(format!("no engine for a claim of the kind {other}")),
    };
    let from = input.only.as_ref().map_or(from, |x| format!("vec![{x}]"));
    let table = input.table.values().cloned().collect::<Vec<_>>().join("\n");
    Ok(format!("#![allow(warnings)]\n{table}\nfn mix(seed: u64, i: u64) -> u64 {{ let h = (seed ^ i).wrapping_mul(0x9e37_79b9_7f4a_7c15); h ^ (h >> 29) }}\nfn main() {{\n    for x in {from} {{\n        if !({holds}) {{ print!(\"{{x:?}}\"); std::process::exit(1) }}\n    }}\n    print!(\"held\");\n}}\n"))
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
