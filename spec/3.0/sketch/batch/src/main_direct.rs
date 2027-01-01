fn main() -> std::process::ExitCode { sketch_batch::direct::main(&std::env::args().skip(1).collect::<Vec<_>>()).into() }
