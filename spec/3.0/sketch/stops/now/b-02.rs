// A line to the user. The answer can be that nobody reads any more.
use tauten::design::*;
pub fn say() -> Request { Request::Print { to: Stream::Out, text: "3 claims, 3 accepted\n".into() } }
pub fn heard(answer: &Answer) -> bool { *answer != Answer::Failed(Error::Closed) }
