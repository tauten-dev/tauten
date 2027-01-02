// B-08: the status the model ended with, beside the number the real process ended with (w05:164).
pub fn same(model: std::process::ExitCode, real: u8) -> bool { u8::from(model) == real }
