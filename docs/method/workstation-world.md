# The world the owner's tools live in

Checked: sketch: nothing checked; open 4

Status: **draft, not signed.** The four questions below are open.

One page for what is true around every tool, so that no charter has to find it out alone. A charter links it, and adds
or excludes by id ([the template](../../skills/world-charter/references/charter-template.md)).

## Facts

| id | Fact | |
|---|---|---|
| W1 | The owner works from more than one machine. | stated by the owner |
| W2 | Some of the machines are short-lived: one can be replaced, and everything on it that is in no remote repository is gone. | stated by the owner |
| W3 | Work continues on another machine from what is in git. | stated by the owner |
| W4 | One person and their agents use the tools. | stated by the owner |
| W5 | Agents run with the owner's rights. | stated by the owner |
| W6 | Agents checkpoint their work as they go. | stated by the owner |

## To confirm

Each row is a question with a recommended answer. None is a fact before the owner answers it.

| id | Question | Recommended | Why | Against it | |
|---|---|---|---|---|---|
| Q1 | Can work be offline from the remote for a time? | **yes** | it is the harder case: a tool that stands it also works online | each tool then has to say what is not yet on the remote | to confirm |
| Q2 | May a daily verb need a long-lived private key on a short-lived machine? | **no**: no such key is there, so nothing a daily verb needs may require one | a key there is lost with the machine (W2), and an agent can use it (W5) | what a daily verb writes is then not signed with such a key | to confirm |
| Q3 | Which machine, if any, may hold a signing credential that no agent can use? | **none**: the credential is not tied to a machine. It is a key that has to be touched, or a second factor ([#543](https://github.com/tauten-dev/tauten/issues/543)) | a file on any machine is within an agent's reach (W5) | each signature costs the owner a few seconds | to confirm |
| Q4 | May two machines work on the same repository at the same time? | **yes** | W1 and W3 allow it | each tool has to say what two clones do to its state | to confirm |

## What every charter takes from this

- **State that must survive a machine is in a repository with a remote**, or the charter says what is lost
  ([what it owns](../../skills/project-flow/references/belongs-here.md#what-it-owns)).
- **A verb's need for a key is stated.**
- **Two clones of one repository are in the world**, unless the charter excludes them and gives a reason.

Signed: not yet.
