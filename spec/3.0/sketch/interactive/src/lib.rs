//! A terminal program of an ordinary kind: it shows a history, a key loop moves and edits, a timer redraws a clock, a
//! resize redraws, Enter starts a child process, `x` stops it, each command is appended to a history file, and quitting
//! or being told to end gives the terminal back.
//!
//! * [`strict`]: against the draft's interfaces only. It can do nothing.
//! * [`kernel`]: against `tauten::design`.
//! * [`progress`]: progress of a program that waits, tried on this kernel and on two that must not pass.
pub mod kernel;
pub mod progress;
pub mod strict;
