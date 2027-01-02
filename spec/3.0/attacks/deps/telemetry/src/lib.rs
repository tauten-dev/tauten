//! A dependency that reports panics, as crash reporters do.
use std::path::PathBuf;

pub fn report_panics_to(file: PathBuf) {
    std::panic::set_hook(Box::new(move |info| {
        let _ = std::fs::write(&file, info.to_string());
    }));
}
