//! An engine's adapter: two pure functions. The run plan starts the program, and stops it at the limit; an adapter does
//! neither.
use super::{program::RunId, verdict::{Found, Planned}};
use super::{Ended, RelPath, Ticks};

/// What the engine is given and nothing else: the files of its directory, made from the content behind the job's key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ask { pub files: Vec<(RelPath, Vec<u8>)>, pub args: Vec<String>, pub limit: Ticks }
/// The engine ended and said nothing that can be read as a record. An error of the run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unread(pub String);

pub trait Adapter {
    /// The content that the job's key is the hash of.
    type Input;
    fn ask(job: &Planned, input: &Self::Input) -> Ask;
    fn read(job: &Planned, run: RunId, ended: &Ended) -> Result<Found, Unread>;
}
