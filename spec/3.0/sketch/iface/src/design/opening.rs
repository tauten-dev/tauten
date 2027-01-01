//! The library kernel that turns a plan into openings, one at a time. Finding a directory is a request too, so that
//! another program can move between two of them, and each can fail.
use super::{Error, From, Invocation, Plan, Rights, Root, Slot};

/// A plan that does not fit the roots: a fault of the product, and not of its user.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Misplanned { NoSuchRoot, NoSuchArgument, NoSuchVariable }

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Step {
    /// Is there an entry `marker` in the directory `up` levels above the working one?
    Look { up: u32, marker: &'static str },
    Dir { slot: Slot, at: Place, rights: Rights },
    /// Found on the search path, and not started.
    Program { slot: Slot, name: &'static str },
    Terminal,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Place { Named(String), Above(u32) }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Got { Done, No, NothingAbove, Failed(Error) }

#[derive(Debug, PartialEq, Eq)]
pub struct Opening { left: Vec<Wanted>, now: Wanted, up: u32, found: bool }
#[derive(Debug, Clone, PartialEq, Eq)]
struct Wanted { root: &'static Root, text: String }
#[derive(Debug, PartialEq, Eq)]
pub enum Next { Do(Opening, Step), Opened, Unopened { slot: Slot, error: Error } }

pub fn start(roots: &'static [Root], plan: &Plan, inv: &Invocation) -> Result<Next, Misplanned> {
    let mut left = vec![];
    for open in plan.0.iter().rev() {
        let root = roots.get(open.root).ok_or(Misplanned::NoSuchRoot)?;
        let argument = || open.argument.and_then(|n| inv.args.get(n)).ok_or(Misplanned::NoSuchArgument);
        let text = match root {
            Root::Dir { from: From::Argument, .. } => argument()?.clone(),
            Root::Dir { from: From::BesideArgument, .. } => match argument()?.rsplit_once('/') {
                Some(("", _)) => "/".into(),
                Some((dir, _)) => dir.into(),
                None => ".".into(),
            },
            Root::Dir { from: From::Variable(name), .. } => inv.vars.get(name).ok_or(Misplanned::NoSuchVariable)?.clone(),
            Root::Dir { from: From::Fixed(path), .. } => (*path).into(),
            _ => String::new(),
        };
        left.push(Wanted { root, text });
    }
    Ok(next(left))
}

fn next(mut left: Vec<Wanted>) -> Next {
    match left.pop() {
        Some(now) => Opening { left, now, up: 0, found: false }.step(),
        None => Next::Opened,
    }
}

impl Opening {
    fn step(self) -> Next {
        let step = match *self.now.root {
            Root::Dir { from: From::Above { marker }, .. } if !self.found => Step::Look { up: self.up, marker },
            Root::Dir { slot, from: From::Above { .. }, rights } => Step::Dir { slot, at: Place::Above(self.up), rights },
            Root::Dir { slot, rights, .. } => Step::Dir { slot, at: Place::Named(self.now.text.clone()), rights },
            Root::Program { slot, name } => Step::Program { slot, name },
            Root::Terminal => Step::Terminal,
        };
        Next::Do(self, step)
    }
    pub fn answer(self, got: Got) -> Next {
        let looking = matches!(self.now.root, Root::Dir { from: From::Above { .. }, .. }) && !self.found;
        match got {
            Got::Done if looking => Opening { found: true, ..self }.step(),
            Got::Done => next(self.left),
            Got::No if looking => Opening { up: self.up + 1, ..self }.step(),
            Got::No | Got::NothingAbove => Next::Unopened { slot: self.now.root.slot(), error: Error::NotFound },
            Got::Failed(error) => Next::Unopened { slot: self.now.root.slot(), error },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::design::Open;
    const ROOTS: &[Root] = &[
        Root::Dir { slot: Slot("tree"), from: From::Above { marker: "Cargo.toml" }, rights: Rights::Write },
        Root::Dir { slot: Slot("policy"), from: From::BesideArgument, rights: Rights::Read },
    ];
    fn inv(file: &str) -> Invocation { Invocation { args: vec![file.into()], ..Invocation::default() } }
    fn steps(plan: Plan, file: &str, mut got: Vec<Got>) -> (Vec<Step>, Next) {
        let (mut next, mut steps) = (start(ROOTS, &plan, &inv(file)).unwrap(), vec![]);
        while let Next::Do(opening, step) = next {
            steps.push(step);
            next = opening.answer(got.remove(0));
        }
        (steps, next)
    }

    #[test]
    fn a_directory_above_is_looked_for_one_level_at_a_time() {
        let tree = || Plan(vec![Open::root(0)]);
        let look = |up| Step::Look { up, marker: "Cargo.toml" };
        let (asked, end) = steps(tree(), "", vec![Got::No, Got::No, Got::Done, Got::Done]);
        assert_eq!((asked, end), (vec![look(0), look(1), look(2), Step::Dir { slot: Slot("tree"), at: Place::Above(2), rights: Rights::Write }], Next::Opened));
        assert_eq!(steps(tree(), "", vec![Got::No, Got::NothingAbove]).1, Next::Unopened { slot: Slot("tree"), error: Error::NotFound });
        // Another program took it away after it was found.
        assert_eq!(steps(tree(), "", vec![Got::Done, Got::Failed(Error::NotFound)]).1, Next::Unopened { slot: Slot("tree"), error: Error::NotFound });
    }
    #[test]
    fn the_directory_beside_a_file() {
        for (file, dir) in [("p.txt", "."), ("a/b/p.txt", "a/b"), ("/p.txt", "/")] {
            let (asked, _) = steps(Plan(vec![Open::argument(1, 0)]), file, vec![Got::Done]);
            assert_eq!(asked, [Step::Dir { slot: Slot("policy"), at: Place::Named(dir.into()), rights: Rights::Read }]);
        }
    }
    #[test]
    fn a_plan_selects_from_the_roots() {
        let wrong = |open| start(ROOTS, &Plan(vec![open]), &inv("x")).err();
        assert_eq!(wrong(Open::root(2)), Some(Misplanned::NoSuchRoot));
        assert_eq!([wrong(Open::root(1)), wrong(Open::argument(1, 1))], [Some(Misplanned::NoSuchArgument); 2]);
    }
}
