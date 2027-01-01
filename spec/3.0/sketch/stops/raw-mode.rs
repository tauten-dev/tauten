// I-01: no capability and no request for a terminal.
pub fn open() -> tauten::Action { tauten::Action::Do(tauten::cap::Request::Terminal(())) }
