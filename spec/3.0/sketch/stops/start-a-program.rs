// T-02: start the reader. `cap::Subprocess` is a type (03:34) and has no request.
pub fn start() -> tauten::Action { tauten::Action::Do(tauten::cap::Request::Subprocess(())) }
