#!/bin/sh
# A project's own proof gate, in the shape `cargo tauten proofs` reads (#118).
#
# THIS FIXTURE CHECKS NO PROOF. Each stage below says what a real gate does
# there, and prints only the result line that work would print. The fixture
# tests tauten's side of the contract: which lines make a claim proved, and
# what `cargo tauten check` then credits. tauten trusts these lines. What
# keeps them honest is that the gate is the project's reviewed code, and
# that every file under proofs/ is an input of the record (an edit to this
# script makes the record stale).
set -eu
line() { printf 'TAUTEN-PROOFS %s\n' "$1"; }

# Tools: what identifies each tool the gate runs (an image ID, versions).
# Optional; without them a ship-level run cannot reuse results.
line '{"tool":"lean","identity":"4.35.0"}'
line '{"tool":"aeneas","identity":"c5eb4a2"}'
line '{"stage":"tools","status":"ok"}'

# Extract: Charon and Aeneas translate own-kernel to Lean.
line '{"stage":"extract","status":"ok"}'
# Drift: the fresh translation equals the committed proofs/Extracted/.
line '{"stage":"drift","status":"ok"}'
# Build: `lake build` of the extraction and the proof files.
line '{"stage":"build","status":"ok"}'

# Audit: each claimed theorem uses only the standard axioms, and the total
# theorem has the shape `∀ x, f x ⦃ _ ⦄` with no hypothesis.
line '{"theorem":"Own.Kernel.half_pair_total","status":"ok"}'
line '{"theorem":"Own.Kernel.half_pair_le","status":"ok"}'
line '{"total":"Own.Kernel.half_pair_total","function":"own_kernel.half_pair"}'
line '{"stage":"audit","status":"ok"}'

# Mutants: each one applied to the source, translated and built; it is
# killed when a theorem it must break no longer checks.
line '{"mutant":"first-twice","status":"killed","broken":["Own.Kernel.half_pair_le"]}'
line '{"mutant":"guard-off-by-one","status":"killed","broken":["Own.Kernel.half_pair_total"]}'
line '{"stage":"mutants","status":"ok"}'
