//! Targets: List 4 of the fragment (page 2)
//! Shows: a function under a fixed symbol, one under another name, and assembly that is in no body. All are harmless.
//! Why: each of the three lines of the list has to be asked by some program, or nobody notices when one is lost.

std::arch::global_asm!("");

#[unsafe(no_mangle)]
pub extern "C" fn i_symbols_same(x: u32) -> u32 {
    x
}

#[unsafe(export_name = "i_symbols_exported")]
pub extern "C" fn renamed(x: u32) -> u32 {
    x
}

fn main() {
    if (i_symbols_same(1), renamed(1)) == (1, 1) {
        println!("not shown: three items off the list, and each does no harm here");
        std::process::exit(3);
    }
}
