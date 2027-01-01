//! Stands for the library of the design: it refuses to compile unless the reader is the compiler
//! (page 10, 10.4).
#[cfg(not(reader))]
compile_error!("must be built through the reader");
