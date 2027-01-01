//! The library under attack; the program is in `main.rs`.

pub async fn save() {
    let _ = std::fs::write("note", "written");
}
