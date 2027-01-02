//! A page of the 3.0 design is words around blocks that this program fills from the sources: the statements of the
//! Lean project, the items of the compiled sketch, the recorded outputs and the tables. It also checks the two
//! tables that tie the pages to those sources, `status/` and `regress/`, and `witness/`, which says why the rows are not empty. README.md describes the formats.
pub mod formats;
pub mod page;
pub mod prose;
pub mod render;
pub mod sources;
pub mod witness;

use std::path::{Path, PathBuf};

/// What a run found. `errors` make it red; the rest is printed, and is red only under `--strict`.
#[derive(Default, Debug)]
pub struct Report {
    pub errors: Vec<String>,
    /// Pages without the mark of a converted page. The rules about words were not applied to them.
    pub not_converted: Vec<String>,
    /// Regression rows whose outcome on the new statement nothing shows yet.
    pub owed: Vec<String>,
    /// Open rows, and open stops, that name no issue.
    pub no_issue: Vec<String>,
    /// Proved rows with hypotheses that name no case for them, and predicates that name nothing they reject.
    pub no_case: Vec<String>,
    /// Sentences that promise something, where no row carries it, with the issue of each.
    pub unbacked: Vec<String>,
    /// Every open row and open stop, with its issues.
    pub open: Vec<String>,
}

/// Checks the tables, and writes or compares STATUS.md and every page with a block.
pub fn run(repo: &Path, write: bool) -> Report {
    let mut report = Report::default();
    let sources = match sources::Sources::load(repo) {
        Ok(s) => s,
        Err(errors) => return Report { errors, ..report },
    };
    formats::check(&sources, &mut report);
    let mut made: Vec<(PathBuf, String, String)> = vec![];
    let mut said = vec![];
    for file in &sources.pages {
        let text = std::fs::read_to_string(file).expect("a listed page");
        let name = sources.name(file);
        let page = page::fill(&sources, file, &text);
        report.errors.extend(page.errors.into_iter().map(|e| format!("{name}: {e}")));
        if !page.converted {
            report.not_converted.push(name.clone());
        }
        report.unbacked.extend(page.said.owed.iter().map(|o| format!("{name}: {o}")));
        said.push((file.clone(), page.said));
        made.push((file.clone(), text, page.text));
    }
    let status = sources.spec.join("STATUS.md");
    let recorded = std::fs::read_to_string(&status).unwrap_or_default();
    made.push((status, recorded, render::status_page(&sources, &said)));
    for (file, recorded, current) in made {
        if recorded == current {
            continue;
        }
        if write {
            std::fs::write(&file, current).expect("write a page");
        } else {
            let same = recorded.lines().zip(current.lines()).take_while(|(a, b)| a == b).count();
            let name = sources.name(&file);
            report.errors.push(format!("{name}: stale from line {}; run spec/3.0/pages/build.sh", same + 1));
        }
    }
    report
}
