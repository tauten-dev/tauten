//! Where a value comes in from outside: the payloads of a kernel's commands and events, as `start` and `decode` build
//! them. A bare value there is no fault; it is counted and printed. Read from the syntax, one crate at a time.
use std::collections::BTreeMap;
use syn::{Fields, GenericArgument, ImplItem, Item, PathArguments, Type};

pub const KERNELS: &[(&str, &[&str])] = &[("sketch-batch", &["batch/src/types.rs", "batch/src/decide.rs", "batch/src/kernel.rs"]), ("sketch-interactive", &["interactive/src/kernel.rs"]), ("sketch-draft", &["draft/src/policy.rs", "draft/src/kernel.rs"])];

#[derive(Default)]
struct Crate { refined: Vec<String>, parts: BTreeMap<String, Vec<(String, Type)>>, entries: Vec<(String, Type)> }

fn fields(of: &str, f: &Fields) -> Vec<(String, Type)> {
    f.members().zip(f).map(|(m, f)| (match m { syn::Member::Named(n) => format!("{of}.{n}"), syn::Member::Unnamed(_) => of.into() }, f.ty.clone())).collect()
}
impl Crate {
    fn read(&mut self, file: &str) {
        for item in syn::parse_file(&std::fs::read_to_string(crate::sketch().join(file)).unwrap()).unwrap().items {
            match item {
                Item::Struct(s) if s.attrs.iter().any(|a| a.path().segments.last().is_some_and(|s| s.ident == "refined")) => self.refined.push(s.ident.to_string()),
                Item::Struct(s) => { let n = s.ident.to_string(); self.parts.insert(n.clone(), fields(&n, &s.fields)); }
                Item::Enum(e) => { self.parts.insert(e.ident.to_string(), e.variants.iter().flat_map(|v| fields(&v.ident.to_string(), &v.fields)).collect()); }
                Item::Impl(i) if i.trait_.as_ref().is_some_and(|(_, t, _)| t.is_ident("Kernel")) => for it in i.items {
                    if let ImplItem::Type(t) = it && (t.ident == "Command" || t.ident == "Event") { self.entries.push((t.ident.to_string(), t.ty)); }
                },
                _ => {}
            }
        }
    }
    /// Each position below this type, and whether it is a bare number or text.
    fn walk(&self, at: &str, t: &Type, found: &mut Vec<(String, bool)>) {
        match t {
            Type::Tuple(t) => t.elems.iter().for_each(|t| self.walk(at, t, found)),
            Type::Array(a) => self.walk(at, &a.elem, found),
            Type::Path(p) => {
                let last = p.path.segments.last().unwrap();
                let name = last.ident.to_string();
                match name.as_str() {
                    "Never" => {}
                    "Option" | "Vec" | "Result" => if let PathArguments::AngleBracketed(a) = &last.arguments {
                        for a in &a.args { if let GenericArgument::Type(t) = a { self.walk(at, t, found); } }
                    },
                    "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "char" | "String" => found.push((at.into(), true)),
                    _ => match self.parts.get(&name) {
                        Some(parts) => parts.iter().for_each(|(at, t)| self.walk(at, t, found)),
                        None => found.push((at.into(), false)),
                    },
                }
            }
            _ => found.push((at.into(), true)),
        }
    }
}

pub fn run() -> bool {
    println!("the design: a value has to be named only where it comes in from outside");
    for (title, files) in KERNELS {
        let mut c = Crate::default();
        files.iter().for_each(|f| c.read(f));
        let mut found = vec![];
        for (what, t) in &c.entries { c.walk(what, t, &mut found); }
        let bare: Vec<&str> = found.iter().filter(|f| f.1).map(|f| f.0.as_str()).collect();
        println!("{title}: positions in commands and events: {}; with a bare value: {}{}; types that state something: {}", found.len(), bare.len(),
            if bare.is_empty() { String::new() } else { format!(" ({})", bare.join(", ")) }, c.refined.len());
    }
    true
}
