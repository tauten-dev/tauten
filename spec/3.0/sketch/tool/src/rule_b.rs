//! Rule B (w03:133-157) by hand, as a program: every type in the signature of a public function, and every `State`,
//! `Command` and `Event` of a kernel, must be a domain type. Syntactic, one crate at a time.

use std::collections::BTreeMap;
use syn::{GenericArgument, Item, PathArguments, ReturnType, Type, Visibility};

#[derive(Default)]
struct Crate { refined: Vec<String>, plain: Vec<String>, types: BTreeMap<String, Vec<Type>>, aliases: BTreeMap<String, Type>, boundary: Vec<(String, Vec<Type>)> }

fn marked(attrs: &[syn::Attribute], name: &str) -> bool { attrs.iter().any(|a| a.path().segments.last().is_some_and(|s| s.ident == name)) }
fn signature(name: String, sig: &syn::Signature, owner: Option<&Type>) -> (String, Vec<Type>) {
    let mut types: Vec<Type> = sig.inputs.iter().filter_map(|a| if let syn::FnArg::Typed(t) = a { Some((*t.ty).clone()) } else { None }).collect();
    if let ReturnType::Type(_, t) = &sig.output { types.push((**t).clone()); }
    if let Some(owner) = owner { types.retain(|t| !matches!(t, Type::Path(p) if p.path.is_ident("Self"))); let _ = owner; }
    (name, types)
}

impl Crate {
    fn read(&mut self, items: &[Item]) {
        for item in items {
            match item {
                Item::Struct(s) => {
                    let name = s.ident.to_string();
                    if marked(&s.attrs, "refined") || marked(&s.attrs, "obligation") { self.refined.push(name) }
                    else if marked(&s.attrs, "plain") { self.plain.push(name) }
                    else { self.types.insert(name, s.fields.iter().map(|f| f.ty.clone()).collect()); }
                }
                Item::Enum(e) => { self.types.insert(e.ident.to_string(), e.variants.iter().flat_map(|v| v.fields.iter().map(|f| f.ty.clone())).collect()); }
                Item::Type(t) => { self.aliases.insert(t.ident.to_string(), (*t.ty).clone()); }
                Item::Fn(f) if matches!(f.vis, Visibility::Public(_)) => self.boundary.push(signature(f.sig.ident.to_string(), &f.sig, None)),
                Item::Impl(i) => for it in &i.items {
                    match it {
                        syn::ImplItem::Fn(f) if i.trait_.is_none() && matches!(f.vis, Visibility::Public(_)) => {
                            let of = quote::ToTokens::to_token_stream(&i.self_ty).to_string().replace(' ', "");
                            self.boundary.push(signature(format!("{of}::{}", f.sig.ident), &f.sig, Some(&i.self_ty)));
                        }
                        syn::ImplItem::Type(t) if ["State", "Command", "Event"].contains(&t.ident.to_string().as_str()) => self.boundary.push((format!("kernel's {}", t.ident), vec![t.ty.clone()])),
                        _ => {}
                    }
                },
                Item::Mod(m) if !marked(&m.attrs, "cfg") => if let Some((_, items)) = &m.content { self.read(items) },
                _ => {}
            }
        }
    }
    /// The first thing that is not a domain type, as `cause in path`; `tauten's` marks a type of the library, which
    /// "a struct or enum defined in the workspace" (w03:149) does not include.
    fn bad(&self, t: &Type, seen: &mut Vec<String>) -> Vec<String> {
        match t {
            Type::Reference(r) => self.bad(&r.elem, seen),
            Type::Tuple(t) => t.elems.iter().flat_map(|t| self.bad(t, seen)).collect(),
            Type::Slice(_) | Type::Array(_) => vec!["collection".into()],
            Type::BareFn(_) => vec!["function value".into()],
            Type::Path(p) => {
                let last = p.path.segments.last().unwrap();
                let name = last.ident.to_string();
                let inside = |seen: &mut Vec<String>| match &last.arguments {
                    PathArguments::AngleBracketed(a) => a.args.iter().filter_map(|a| if let GenericArgument::Type(t) = a { Some(t) } else { None }).flat_map(|t| self.bad(t, seen)).collect(),
                    _ => vec![],
                };
                match name.as_str() {
                    "bool" | "Self" => vec![],
                    "Option" | "Result" => inside(seen),
                    "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "f64" | "char" => vec!["scalar".into()],
                    "String" | "str" => vec!["text".into()],
                    "Vec" | "VecDeque" | "BTreeMap" | "BTreeSet" | "HashMap" => vec!["collection".into()],
                    _ if self.refined.contains(&name) || self.plain.contains(&name) || seen.contains(&name) => vec![],
                    _ => {
                        seen.push(name.clone());
                        if let Some(a) = self.aliases.get(&name) { return self.bad(a, seen) }
                        match self.types.get(&name) {
                            Some(fields) => fields.iter().flat_map(|t| self.bad(t, seen)).collect(),
                            None => vec![format!("tauten's {name}")],
                        }
                    }
                }
            }
            _ => vec!["other".into()],
        }
    }
    fn report(&self, title: &str, verbose: bool) {
        let mut red = vec![];
        let mut library = 0;
        for (name, types) in &self.boundary {
            let mut causes: Vec<String> = types.iter().flat_map(|t| self.bad(t, &mut vec![])).collect();
            causes.sort();
            causes.dedup();
            let own: Vec<String> = causes.iter().filter(|c| !c.starts_with("tauten's")).cloned().collect();
            if own.len() < causes.len() { library += 1; }
            if !own.is_empty() { red.push(format!("{name} ({})", own.join(", "))); }
        }
        // `try_new`, `get` and `into_inner` of a refined type are public and name the inner type (page 03 line 29).
        let generated = self.refined.len() * 3;
        println!("{title}: {} boundaries; red: {}; naming a type of the library: {library}; refined types: {}, plain: {}; generated public methods that are red: {generated}",
            self.boundary.len(), red.len(), self.refined.len(), self.plain.len());
        if verbose { red.iter().for_each(|r| println!("  {r}")); }
    }
}

fn read(files: &[&str]) -> Crate {
    let mut c = Crate::default();
    for f in files {
        let text = std::fs::read_to_string(crate::sketch().join(f)).unwrap_or_else(|e| panic!("{f}: {e}"));
        c.read(&syn::parse_file(&text).unwrap().items);
    }
    c
}

pub fn run() -> bool {
    // The pages' own kernel crates (11:17-22), as modules of the interface crate.
    let file = syn::parse_file(&std::fs::read_to_string(crate::sketch().join("iface/src/lib.rs")).unwrap()).unwrap();
    let named = syn::parse_file(&std::fs::read_to_string(crate::sketch().join("iface/src/named_only.rs")).unwrap()).unwrap();
    for (page, title) in [("page01", "tauten-facts, page 01"), ("page02", "tauten-effects, page 02"), ("page06", "tauten-verdict, page 06"), ("page07", "tauten-ratchet, page 07"), ("wiki00", "the pool kernel, wiki 00")] {
        let mut c = Crate::default();
        // All definitions, but only this page's boundaries.
        c.read(&file.items);
        c.read(&named.items);
        c.boundary.clear();
        for item in &file.items {
            if let Item::Mod(m) = item && m.ident == page { let mut only = Crate::default(); only.read(&m.content.as_ref().unwrap().1); c.boundary = only.boundary; }
        }
        (c.refined, c.plain) = (vec![], vec![]);
        c.report(title, true);
    }
    for (title, files) in crate::cost::KERNELS { read(files).report(title, true); }
    true
}
