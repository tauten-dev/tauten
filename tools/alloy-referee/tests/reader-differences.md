# The two readers of a model, compared

A record, not a test: version 3 of the referee read models with a tokenizer, version 4 reads them
through Alloy's parser (issue #296). This table compared the two before the tokenizer was deleted.
It was written by `tests/compare_readers.py` at commit 2ec24ac, whose first lines define the reasons
and say how each was checked. A model of another repository is named `repository@commit:path` and is not
copied here. A model without a row in the second table has equal inventories.

| Model | SHA-256 | Clauses before | after | identical | lost | old-coarse | old-name | old-spelling | UNEXPLAINED |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| tests/models/allow_all.als | `8341176e2ad73815` | 9 | 9 | 9 | 0 | 0 | 0 | 0 | 0 |
| tests/models/biconditional.als | `9fb70725c26a5226` | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| tests/models/conjunct_restated.als | `e8210ba09b085d9b` | 13 | 13 | 13 | 0 | 0 | 0 | 0 | 0 |
| tests/models/either_gate.als | `1e0879d4f0976fd7` | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| tests/models/frozen_names.als | `6b3337c8453c7661` | 8 | 8 | 8 | 0 | 0 | 1 | 3 | 0 |
| tests/models/glued_line.als | `03651f2e5a9b93f1` | 1 | 2 | 0 | 0 | 1 | 0 | 0 | 0 |
| tests/models/holds_without_facts.als | `9cc4540887d68883` | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| tests/models/honest_mutex.als | `4c41fae82710784a` | 12 | 12 | 12 | 0 | 0 | 0 | 0 | 0 |
| tests/models/inlined_copy.als | `350f8890ca9caa13` | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| tests/models/late_flip.als | `f3ddb683246a4ee5` | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| tests/models/line_breaks.als | `375edff5e852ee32` | 5 | 5 | 5 | 0 | 0 | 0 | 0 | 0 |
| tests/models/mixed_static.als | `dbbea15233415b7c` | 5 | 5 | 5 | 0 | 0 | 0 | 0 | 0 |
| tests/models/mutual_redundancy.als | `ba47adedd21087fb` | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| tests/models/nested_block.als | `c002db9540005dd4` | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| tests/models/partitioned.als | `01548f8d4a3b466f` | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| tests/models/partitioned_mixed.als | `7ae0fdbc7b1c6023` | 7 | 7 | 7 | 0 | 0 | 0 | 0 | 0 |
| tests/models/precedence.als | `cde20f32af2f27df` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| tests/models/redundant_guard.als | `b51d59e6265779ca` | 13 | 13 | 13 | 0 | 0 | 0 | 0 | 0 |
| tests/models/restate_four.als | `81486b63e7709493` | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| tests/models/restate_pred.als | `8b148fdb98b181cb` | 5 | 5 | 5 | 0 | 0 | 0 | 0 | 0 |
| tests/models/restate_single.als | `b4fbe7c50fefda28` | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| tests/models/scope_comment.als | `04b7b2f7ce7e032b` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| tests/models/sequence.als | `f3ea5861c8d084d0` | 3 | 9 | 0 | 0 | 3 | 0 | 0 | 0 |
| tests/models/shared_premise.als | `7f39c8befc67576c` | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| tests/models/splitter_corners.als | `047a89f03bb2c540` | 26 | 26 | 26 | 0 | 0 | 0 | 1 | 0 |
| tests/models/swapped.als | `222744d64f9188d2` | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| tests/models/unused_pred.als | `e78b78bf8436b769` | 4 | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| tests/models/lib/defs.als | `abaf45a8a4210312` | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| models/relational/TautenVerifier.als | `33ebd87d8ee2f3d6` | 96 | 96 | 96 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M01_direct_calls_only_no_closures_dyn.als | `b7855d00d2848a2f` | 96 | 96 | 96 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M02_allow_unmodeled_ext_in_pure.als | `0cde86e2c47dad9e` | 95 | 95 | 95 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M03_allow_startup_outside_ring5.als | `21459eb4b3fec1d2` | 95 | 95 | 95 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M04_allow_test_mock_caps_in_prod.als | `80a1959cd7165865` | 95 | 95 | 95 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M05_allow_cli_to_depend_on_host.als | `0691c21a9408cf4f` | 95 | 95 | 95 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M06_direct_only_global_deny_misses_transitive_ext.als | `b4cb68497a45b90b` | 96 | 96 | 96 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M07_draw_free_unconfined_critical_sink.als | `8cbd0c885c6d60aa` | 94 | 94 | 94 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M08_dead_uncalled_ring0_proof.als | `1a33e68238d06ef1` | 94 | 94 | 94 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M09_unmapped_rust_variant_drift.als | `6a453f068ba22624` | 95 | 95 | 95 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M10_allow_inline_mutant_and_skip_nontautology_probe.als | `1d88ada08792067e` | 94 | 94 | 94 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M11_confounded_multi_guard_perturbation_mutant.als | `c223b657e65c5b92` | 96 | 96 | 96 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M12_shadow_model_without_rust_trace_rejection.als | `43c1be45db921aa4` | 95 | 95 | 95 | 0 | 0 | 0 | 0 | 0 |
| models/relational/mutants/M13_v211_rev_only_stamp_cross_cell_commit.als | `5208b0d265fdb381` | 95 | 95 | 95 | 0 | 0 | 0 | 0 | 0 |
| collet@1ffb05c:models/relational/ColletBasis.als | `4645024f5a498f59` | 279 | 279 | 279 | 0 | 0 | 0 | 0 | 0 |
| gripsack@bdd7cb3:models/relational/GripsackModel.als | `65f9e79c2254db65` | 204 | 217 | 202 | 0 | 2 | 0 | 0 | 0 |
| haft@6793c7b:models/relational/HaftSession.als | `e36044239ed7839d` | 150 | 150 | 150 | 0 | 1 | 0 | 0 | 0 |
| kerf@47b3dd4:models/relational/KerfSpliceContext.als | `870bb4aa8c498b9c` | 88 | 88 | 88 | 0 | 0 | 0 | 0 | 0 |
| strop@bf3d7a5:models/relational/StropEditor.als | `5ce39480f7bc14f8` | 390 | 390 | 390 | 0 | 0 | 0 | 2 | 0 |
| tally@926b658:models/relational/TallyAdversary.als | `cf95fa00e71d2267` | 91 | 91 | 91 | 0 | 0 | 0 | 0 | 0 |
| tympan@40a0517:models/relational/TympanPercept.als | `749857cc29329e8c` | 118 | 118 | 118 | 0 | 0 | 0 | 0 | 0 |
| 49 models | | 2799 | 2819 | 2793 | 0 | 7 | 1 | 6 | 0 |

| Model | Reason | Where | What |
|---|---|---|---|
| tests/models/frozen_names.als | old-name | `valid` line 10, `valid` line 29, `valid` line 34 | changes conjuncts, direct, extra, formula_extra, frozen_formula, reach, refs, unclear |
| tests/models/frozen_names.als | old-spelling | F#2 and A/2 | one normal form |
| tests/models/frozen_names.als | old-spelling | F#3 and A/4 | one normal form |
| tests/models/frozen_names.als | old-spelling | F#4 and A/5 | one normal form |
| tests/models/glued_line.als | old-coarse | F#1 (line 4) | 2 clauses, F#1 to F#2: two formulas on one line |
| tests/models/sequence.als | old-coarse | F#1 (line 7) | 3 clauses, F#1 to F#3: `;` |
| tests/models/sequence.als | old-coarse | F#2 (line 8) | 3 clauses, F#4 to F#6: `;` |
| tests/models/sequence.als | old-coarse | F#3 (line 9) | 3 clauses, F#7 to F#9: `;` |
| tests/models/splitter_corners.als | old-spelling | fact@L8#3 and fact@L8#15 | one normal form |
| gripsack@bdd7cb3:models/relational/GripsackModel.als | old-coarse | ValidDagLinearization#1 (line 138) | 6 clauses, ValidDagLinearization#1 to ValidDagLinearization#6: `let` without a bar |
| gripsack@bdd7cb3:models/relational/GripsackModel.als | old-coarse | ExecuteSwitch#16 (line 468) | 9 clauses, ExecuteSwitch#16 to ExecuteSwitch#24: `let` without a bar |
| haft@6793c7b:models/relational/HaftSession.als | old-coarse | conjunct ProjectCtxWellBracketedAndCutSound/3 | 5 conjuncts: `let` without a bar |
| strop@bf3d7a5:models/relational/StropEditor.als | old-spelling | KeymapCompilerMechanism#9 and E5_DeterministicZeroTimeoutNoremapDispatch/5 | one normal form |
| strop@bf3d7a5:models/relational/StropEditor.als | old-spelling | KeymapCompilerMechanism#10 and E5_DeterministicZeroTimeoutNoremapDispatch/6 | one normal form |
