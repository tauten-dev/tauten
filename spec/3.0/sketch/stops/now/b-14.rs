// A publication can fail, and says with what.
use tauten::design::*;
pub fn published(answer: &Answer) -> Result<(), Error> { match answer { Answer::Done => Ok(()), Answer::Failed(e) => Err(*e), _ => Err(Error::Other) } }
