# The sketch

The interfaces of the 3.0 design as Rust that compiles, and small products written with them. None of it is part of
tauten, and nothing here is shipped. `./check.sh` builds and runs all of it and compares every line with `expected/`.

| Crate | What it is |
|---|---|
| `iface`, `iface-macros` | the interfaces that the pages quote, and the macros |
| `proposed` | the loop, a real system and one in memory |
| `batch`, `interactive` | two example products: one that reads and prints, one with a screen |
| `draft` | the product of the walkthrough, wiki page 14 |
| `cargo-tauten`, `facts` | the skeleton of the tool, and a reader that stands for the real one. `src/trace.rs` follows one claim through it, `src/change.rs` one change |
| `first-tool` | the first skeleton of the tool, kept as a control. **[`FINDINGS.md`](FINDINGS.md) calls it `cargo-tauten`**, which was its name then. That file is a record of its time and is not rewritten |
| `pool`, `publish` | a pool with a wrong version of a function; the publication of a file |
| `closed` | the constructs of the library, under the rule about constructs |
| `stops` | where writing these products could not go on, and what became of each |
| `tool` | extracts and compiles the snippets of the pages |
