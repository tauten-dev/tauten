//! One change to the walkthrough's product, judged at each step by the skeleton of the tool. Every line is what a run
//! printed. The change itself, and the product it is made to, are in `../draft`.
use sketch_cargo_tauten::{kernel::*, site::*};
use std::collections::BTreeMap;
use tauten::design::{explore::follow, *};

#[derive(Debug, PartialEq, Eq, Hash, Data)]
struct Nothing;
impl<K: Kernel> History<K> for Nothing {
    fn begin() -> Self { Nothing }
    fn told(self, _: &Input<K::Command, K::Event>, _: &Action<K::Pass>) -> Self { self }
}
fn replaced(files: &Files, from: &str, to: &str) -> Files {
    let mut files = files.clone();
    let (file, text) = files.iter_mut().find(|(_, text)| text.contains(from)).unwrap_or_else(|| panic!("no file has `{from}`"));
    assert_eq!(text.matches(from).count(), 1, "{file}: `{from}`");
    *text = text.replace(from, to);
    files
}

fn main() {
    let now = files_of("draft");
    let mut run = 0;
    // The manifest that a run leaves, if the run wrote one.
    let mut go = |what: &str, command: &str, files: &Files, base: Option<&Vec<u8>>| {
        run += 1;
        let kept: BTreeMap<String, Vec<u8>> = base.map(|b| ("base.json".into(), sketch_cargo_tauten::files::write_base("the last release", b))).into_iter().collect();
        let mut site = Site::of(files, &kept, run);
        let inv = Invocation { args: vec!["tauten".into(), command.into()], vars: [(SERVER, "1".into())].into() };
        let status = follow::<CargoTauten, _, Nothing>(&inv, &mut site, |_, _| ()).expect("a run ends").number();
        println!("{what}, `{command}`:");
        for line in format!("{}{}", site.memory.out, site.memory.err).lines() { println!("  {line}"); }
        println!("  status {status}\n");
        site.written("manifest.json").cloned()
    };

    let law = "#[tauten::law(of = may_publish)]\n";
    let body = "{ draft.approved && !draft.blocked }";
    go("the decision without its law", "build", &replaced(&now, law, ""), None);
    let first = replaced(&now, body, "{ draft.approved }");
    go("the first attempt, with the law", "build", &first, None);
    go("the first attempt, with the law", "test", &first, None);
    go("the decision as it is now", "test", &now, None);
    go("the decision as it is now", "merge", &now, None);
    let base = go("the decision as it is now", "qualify", &now, None).expect("a manifest");

    let other = "{ !(draft.blocked || !draft.approved) }";
    go("later: the same answers from another body", "qualify", &replaced(&now, body, other), Some(&base));
    let weak = replaced(&replaced(&now, "(false, _) | (true, true) => !*out,", "(false, _) => !*out,\n        (true, true) => true,"), body, "{ draft.approved }");
    let weak = replaced(&weak, "#[tauten::case(of = may_publish, gives = false)]\npub fn blocked_later", "pub fn blocked_later");
    go("later: the law no longer speaks of blocked drafts", "qualify", &weak, Some(&base));
    sweep();
}
