//! Structural identity of definitions, and every reference that is joined on it.

use std::fmt;
use std::str::FromStr;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::{CrateFacts, SourceSpan, TypeRef};

/// rustc's `StableCrateId`: identifies one compilation of one crate. Equal at the
/// definition and in every dependent, and stable across compiler sessions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CrateId(pub u64);

/// rustc's `DefPathHash`: identifies one definition in one [`CrateId`], whatever
/// path it is imported or printed by.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DefKey {
    pub krate: CrateId,
    pub local: u64,
}

impl fmt::Display for CrateId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:016x}", self.0)
    }
}

impl fmt::Display for DefKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{:016x}", self.krate, self.local)
    }
}

fn parse_hex(s: &str) -> Result<u64, String> {
    if s.len() != 16 || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!("expected 16 hex digits, found `{s}`"));
    }
    u64::from_str_radix(s, 16).map_err(|e| e.to_string())
}

impl FromStr for CrateId {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, String> {
        parse_hex(s).map(Self)
    }
}

impl FromStr for DefKey {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, String> {
        let (krate, local) = s
            .split_at_checked(16)
            .ok_or_else(|| format!("expected 32 hex digits, found `{s}`"))?;
        Ok(Self {
            krate: krate.parse()?,
            local: parse_hex(local)?,
        })
    }
}

macro_rules! serde_as_text {
    ($ty:ty) => {
        impl Serialize for $ty {
            fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
                s.collect_str(self)
            }
        }
        impl<'de> Deserialize<'de> for $ty {
            fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                let text = String::deserialize(d)?;
                text.parse().map_err(serde::de::Error::custom)
            }
        }
    };
}
serde_as_text!(CrateId);
serde_as_text!(DefKey);

pub(crate) fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, b| {
        (h ^ u64::from(*b)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

impl CrateId {
    /// An id for facts written by hand in tests, derived from the crate name.
    pub fn synthetic(crate_name: &str) -> Self {
        Self(fnv1a(crate_name.as_bytes()))
    }
}

impl DefKey {
    /// A key for facts written by hand in tests, derived from the path. The
    /// driver never uses it.
    pub fn synthetic(path: &str) -> Self {
        Self {
            krate: CrateId::synthetic(path.split("::").next().unwrap_or(path)),
            local: fnv1a(path.as_bytes()),
        }
    }
}

/// What a [`DefRef`] refers to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DefRefKind {
    Adt,
    /// A closure or coroutine: its definition is an item with a body.
    Closure,
    /// A trait: facts carry no definition of traits, only identities.
    Trait,
}

/// A reference to a definition appearing in a type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DefRef {
    /// Printed path as seen from the referring crate. A re-exported item prints
    /// differently here and at its definition: for messages and for matching
    /// types outside the workspace by name, never for joining.
    pub path: String,
    /// Path rooted at the defining crate, if `path` is rooted at another crate that
    /// re-exports it. Also read by the effect catalog.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub defining_path: Option<String>,
    pub key: DefKey,
    /// Name of the defining crate.
    pub crate_name: String,
    pub kind: DefRefKind,
}

impl DefRef {
    /// Every path by which the effect catalog may know this type.
    pub fn catalog_paths(&self) -> impl Iterator<Item = &str> {
        std::iter::once(self.path.as_str()).chain(self.defining_path.as_deref())
    }

    /// A reference for facts written by hand in tests (see [`DefKey::synthetic`]).
    pub fn synthetic(path: &str) -> Self {
        Self {
            path: path.to_owned(),
            defining_path: None,
            key: DefKey::synthetic(path),
            crate_name: path.split("::").next().unwrap_or(path).to_owned(),
            kind: if path.ends_with('}') {
                DefRefKind::Closure
            } else {
                DefRefKind::Adt
            },
        }
    }
}

/// Which definition a [`Reference`] must resolve to when its crate is analysed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Target {
    /// An entry of [`CrateFacts::items`].
    Item,
    /// An entry of [`CrateFacts::adts`].
    Adt,
    /// Nothing: the facts hold no definition of this kind.
    None,
}

/// One reference from analysed code to a definition, wherever it was recorded.
#[derive(Debug, Clone, Copy)]
pub struct Reference<'a> {
    /// Item or type that refers.
    pub from: &'a str,
    pub span: &'a SourceSpan,
    pub key: DefKey,
    pub path: &'a str,
    pub crate_name: &'a str,
    pub target: Target,
}

impl CrateFacts {
    /// Every reference in this crate that carries a [`DefKey`].
    pub fn references(&self) -> Vec<Reference<'_>> {
        fn push<'a>(
            out: &mut Vec<Reference<'a>>,
            from: &'a str,
            span: &'a SourceSpan,
            defs: &'a [DefRef],
        ) {
            out.extend(defs.iter().map(|d| Reference {
                from,
                span,
                key: d.key,
                path: &d.path,
                crate_name: &d.crate_name,
                target: match d.kind {
                    DefRefKind::Adt => Target::Adt,
                    DefRefKind::Closure => Target::Item,
                    DefRefKind::Trait => Target::None,
                },
            }));
        }

        let mut out = Vec::new();
        for item in &self.items {
            let from = item.def_path.as_str();
            for call in &item.calls {
                if let Some(key) = call.callee_key {
                    out.push(Reference {
                        from,
                        span: &call.span,
                        key,
                        path: &call.callee,
                        crate_name: &call.callee_crate,
                        target: if call.callee_has_body {
                            Target::Item
                        } else {
                            Target::None
                        },
                    });
                }
            }
            let signature = item.signature.param_types.iter();
            let signature = signature.chain(&item.signature.return_type);
            let typed: Vec<(&TypeRef, &SourceSpan)> = signature
                .map(|ty| (ty, &item.span))
                .chain(item.captures.iter().map(|c| (&c.ty, &c.span)))
                .chain(item.dyn_coercions.iter().map(|c| (&c.source_ty, &c.span)))
                .chain(item.drops.iter().map(|d| (&d.ty, &d.span)))
                .chain(item.await_live_types.iter().map(|l| (&l.ty, &l.span)))
                .collect();
            for (ty, span) in typed {
                push(&mut out, from, span, &ty.defs);
            }
            for c in &item.dyn_coercions {
                push(
                    &mut out,
                    from,
                    &c.span,
                    std::slice::from_ref(&c.target_trait),
                );
            }
            for b in &item.serde_boundaries {
                push(&mut out, from, &b.span, &b.defs);
            }
        }
        for adt in &self.adts {
            for f in adt.variants.iter().flat_map(|v| &v.fields) {
                push(&mut out, &adt.def_path, &adt.span, &f.ty.defs);
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keys_round_trip_as_fixed_width_text() {
        let key = DefKey {
            krate: CrateId(0x1f),
            local: u64::MAX,
        };
        let json = serde_json::to_string(&key).unwrap();
        assert_eq!(json, "\"000000000000001fffffffffffffffff\"");
        assert_eq!(serde_json::from_str::<DefKey>(&json).unwrap(), key);
        for bad in ["\"\"", "\"1f\"", "\"+00000000000001fffffffffffffffff\""] {
            assert!(serde_json::from_str::<DefKey>(bad).is_err(), "{bad}");
        }
    }
}
