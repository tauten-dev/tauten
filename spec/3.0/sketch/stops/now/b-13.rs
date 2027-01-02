// No file yet is ordinary; a file that may not be read is not.
use tauten::design::*;
pub fn history(answer: Answer) -> Result<Vec<u8>, Error> {
    match answer { Answer::Bytes(b) => Ok(b), Answer::Failed(Error::NotFound) => Ok(vec![]), Answer::Failed(e) => Err(e), _ => Err(Error::Other) }
}
