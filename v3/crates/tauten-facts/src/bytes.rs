//! The form of the facts as bytes: [`MAGIC`], the number of the format in little endian, and then the rows in `postcard`.
use crate::{Code, Facts, Given, Made, Parts, Place, Spot, What};
use std::fmt;

pub const MAGIC: [u8; 8] = *b"tautenfx";
/// Goes up with every change of a type in this crate. There is no reading of an older one: the reader is run again.
pub const FORMAT: u32 = 4;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactError {
    /// The bytes are no facts at all.
    NotFacts,
    /// They are of another format. Nothing after the number was looked at.
    Format { found: u32 },
    /// The rows cannot be read.
    Rows(String),
    /// Bytes are left over.
    TooLong(usize),
    /// A row names a row of this table that is not there.
    Dangling(&'static str),
}

impl fmt::Display for FactError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FactError::NotFacts => write!(f, "this is no file of facts"),
            FactError::Format { found } => write!(f, "the facts are of format {found}, and only format {FORMAT} is read"),
            FactError::Rows(why) => write!(f, "the rows cannot be read: {why}"),
            FactError::TooLong(n) => write!(f, "{n} bytes are left after the last row"),
            FactError::Dangling(table) => write!(f, "a row names one of the table `{table}` that is not there"),
        }
    }
}
impl std::error::Error for FactError {}

pub fn write(facts: &Facts) -> Result<Vec<u8>, FactError> {
    whole(facts)?;
    let mut bytes = MAGIC.to_vec();
    bytes.extend(FORMAT.to_le_bytes());
    postcard::to_extend(facts, bytes).map_err(|e| FactError::Rows(e.to_string()))
}

pub fn read(bytes: &[u8]) -> Result<Facts, FactError> {
    let rest = bytes.strip_prefix(&MAGIC).ok_or(FactError::NotFacts)?;
    let (format, rows) = rest.split_first_chunk::<4>().ok_or(FactError::NotFacts)?;
    let found = u32::from_le_bytes(*format);
    if found != FORMAT {
        return Err(FactError::Format { found });
    }
    let (facts, left) = postcard::take_from_bytes::<Facts>(rows).map_err(|e| FactError::Rows(e.to_string()))?;
    if !left.is_empty() {
        return Err(FactError::TooLong(left.len()));
    }
    whole(&facts)?;
    Ok(facts)
}

/// What was made of a crate, for the command that asked for it a moment ago.
pub fn write_made(made: &Made) -> Result<Vec<u8>, FactError> { postcard::to_extend(made, vec![]).map_err(|e| FactError::Rows(e.to_string())) }
pub fn read_made(bytes: &[u8]) -> Result<Made, FactError> {
    match postcard::take_from_bytes(bytes) {
        Ok((made, [])) => Ok(made),
        Ok((_, left)) => Err(FactError::TooLong(left.len())),
        Err(e) => Err(FactError::Rows(e.to_string())),
    }
}

/// Every index has its row.
fn whole(f: &Facts) -> Result<(), FactError> {
    let within = |table, index: usize, len: usize| if index < len { Ok(()) } else { Err(FactError::Dangling(table)) };
    let krate = |c: crate::CrateId| within("crates", c.index(), f.crates.len());
    let def = |d: crate::DefId| within("defs", d.index(), f.defs.len());
    let ty = |t: crate::TypeId| within("types", t.index(), f.types.len());
    let body = |b: crate::BodyId| within("bodies", b.index(), f.bodies.len());
    let place = |p: Place| within("files", p.file.index(), f.files.len());

    f.header.beside.iter().try_for_each(|c| krate(*c))?;
    f.defs.iter().try_for_each(|d| krate(d.krate))?;
    for t in &f.types {
        if let Some(a) = &t.adt {
            def(a.def)?;
            a.arguments.iter().chain(a.fields.iter().flatten()).try_for_each(|t| ty(*t))?;
        }
        if let Some(Parts::Are(all)) = &t.parts {
            all.iter().try_for_each(|t| ty(*t))?;
        }
    }
    for g in f.given.iter().flatten() {
        if let Given::Library(d) = g {
            def(*d)?;
        }
    }
    for b in &f.bodies {
        def(b.def)?;
        def(b.within)?;
        for e in &b.next {
            body(e.to)?;
            place(e.at)?;
        }
        // Only a body that was read says something of what is in it.
        if b.code != Code::Read && !(b.uses.is_empty() && b.next.is_empty()) {
            return Err(FactError::Rows("a body that was not read has contents".into()));
        }
        for u in &b.uses {
            place(u.at)?;
            match &u.what {
                What::Construct(c) => within("constructs", c.index(), f.constructs.len())?,
                What::Local(all) => all.iter().try_for_each(|t| ty(t.ty))?,
                What::Calls { def: d, given, .. } => {
                    def(*d)?;
                    within("given", given.index(), f.given.len())?;
                }
                What::Hidden(d) | What::Static { def: d, .. } => def(*d)?,
                What::Unsettled { .. } => {}
            }
        }
    }
    for (d, Spot { file, .. }) in &f.written {
        def(*d)?;
        within("files", file.index(), f.files.len())?;
    }
    for x in &f.functions {
        body(x.body)?;
        place(x.at)?;
        x.takes.iter().chain([&x.returns]).try_for_each(|t| ty(*t))?;
    }
    for d in &f.direct {
        body(d.law)?;
        body(d.to)?;
    }
    for i in &f.implementations {
        within("files", i.at.file.index(), f.files.len())?;
        i.of.iter().try_for_each(|d| def(*d))?;
    }
    for c in &f.constants {
        body(c.body)?;
        place(c.at)?;
        ty(c.holds)?;
    }
    f.items.iter().filter_map(|i| i.at).try_for_each(place)
}
