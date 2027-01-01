# Status of the 3.0 mathematics

One row per statement of the pages in `docs/wiki/3.0/` that claims to follow from definitions. "Proved" means: Lean's kernel accepted it, in the project `lean/` beside this file, with no axiom beyond Lean's standard three. `lean/check.sh` builds the project, audits every theorem, and fails when a name in the last column is no theorem or when the table of axioms at the end is not current.

**Everything called a repair is a proposal.** The pages are not changed by it; the designer decides.

| Status | Means |
|---|---|
| proved as written | the page's statement, with the reading given in [FINDINGS](FINDINGS.md) where the page leaves one open |
| false as written | a countermodel is in Lean. "; repaired" means a corrected statement is proved too |
| weaker than the prose | the formal statement is true or is only a definition, and a sentence near it claims more; a countermodel separates the two |
| not formalizable here | it is about what compiled Rust, the compiler or a real system does; the reason is given |

`F` numbers point to [FINDINGS](FINDINGS.md).

## Page 0, the model

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| (others) can fire between any two requests | The composition | proved as written | | `Model.others_anywhere` |
| a kill can fall at every request boundary and be followed by a power loss | consequence 2 | proved as written | | `Model.kill_then_power` |
| after a kill or a power loss, the next thing is (start) with any command | consequence 3 | false as written; repaired | F12 | `Model.blocked_reachable`, `Model.event_while_off_blocks_start`, `Model.blocked_until_power`, `Model.after_kill_not_only_start`, `Model.repaired_start_enabled` |
| quiet progress, from every reachable configuration | A promise | weaker than the prose | page 5 claims less than this page promises: F6 | `Model.reader_progress`, `Model.progress_definitions_differ` |

## Page 1, facts

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| `reach` is the smallest relation closed under its two lines | 1.6 | proved as written | | `Facts.reach_least`, `Facts.reach_mono` |
| every rule is a monotone query | 1.6 | false as written; repaired | F17 | `Facts.missingLaw_not_monotone`, `Facts.missingLaw_stratified` |
| F1 to F6, ID1, ID2, determinism of the fact base | 1.1, 1.5 | not formalizable here | conditions on the reader, Cargo and the compiler; they are hypotheses, and no proof is offered | |

## Page 2, effects

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| E1, the least solution is reachability | 2.4 | proved as written | | `Effects.e1`, `Effects.e1_unique` |
| E2, `n` passes compute it | 2.4 | proved as written | one sentence of the page's proof is not right, F24 | `Effects.e2`, `Effects.closed_is_not_fixed` |
| the worked input rejects each wrong algorithm | 2.8 | proved as written | "every bit to every node" is rejected only through a kind that nobody owns | `Effects.propagate_rejects_wrong`, `Effects.propagate_rejects_everything` |
| E3, soundness relative to the facts | 2.5 | not formalizable here | about executions of compiled Rust and the completeness of the rows | |
| E4, purity | 2.7 | not formalizable here | about what Rust code can observe of its arguments | |

## Page 3, constructs

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| C, invariant by construction | 3.1 | not formalizable here | about every step of a Rust execution; the two-line induction hides what an introduction form may show to others before it returns | |
| Rule B | 3.4 | not formalizable here | a rule over the facts, no proof is offered | |

## Page 4, laws

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| the order on coverage is partial | 4.2 | proved as written | | `covLe_iff`, `covLe_antisymm`, `bounded_sampled_incomparable` |
| more samples cover more | 4.2 with 12.3 | false as written; repaired | F20 | `more_samples_can_see_less`, `covLe_sound` |
| a minimum of `verified` is met by `verified` or `proved` | 4.2 | false as written; repaired | F3 | `piLe_iff`, `piLe_shared_assumption_fails`, `atLeast_shared_assumption` |
| a minimum of `proved` is met only by kernel-checked evidence | 4.2 | weaker than the prose | holds while the verifier's assumptions are not among the proof route's: F24 | `proved_met_by_verified`, `labelPolicy_chain` |
| no function that never gives `C` passes, if `Out(f, C)` | 4.3 | proved as written | | `Laws.out_excludes` |
| rule NV excludes laws that say nothing | 4.3 | false as written; repaired | F18 | `Laws.out_vacuous`, `Laws.lawFalse_passes_written_nv`, `Laws.weak_laws_rejected_by_outcomes` |
| determination with `α = cls` on one case per class is exactly rule NV | 4.4 | false as written; repaired | F18 | `Laws.nv_is_determination_needs_sat`, `Laws.nv_is_determination` |
| if the laws determine `f` then `Sat(L_f) = {f}` | 4.4 | false as written; repaired | F19 | `Laws.determined_by_false`, `Laws.sat_singleton` |
| A1 | 4.4 | proved as written | | `Laws.a1` |
| A2 | 4.4 | proved as written | reading: one relation before and after | `Laws.a2` |
| A2 with "hash for hash" as the hash of the law's own text | 4.4, 7.1 | false as written | F19; the repair is a hash of the closure, F8 | `Laws.a2_fails_for_text` |
| `Det` implies `Mut` | 4.4 | proved as written | for every observation | `Laws.det_implies_mut` |
| `Mut` is `Det` with `y` restricted to mutants' answers | 4.4 | false as written | the page's formula for `Mut` is a different, useful test | `Laws.mut_is_not_pointwise` |
| `determined` implies `outcomes` when each class has a case | 4.4 | proved as written | | `Laws.determined_implies_out` |
| `mutants` and `outcomes` are incomparable | 4.4 | proved as written | | `Laws.mutants_outcomes_incomparable` |
| `determined` needs no mutant, also when shown by `explored` | 4.4, 12.4 | false as written | F7 | `Laws.bounded_determination_is_not_unique` |
| the form `out == e(x)` gives `Det` | 4.7 | false as written; repaired | F7 | `Laws.shape_is_functional`, `Laws.shape_does_not_determine`, `Laws.g4_repaired` |
| the claims force each kind of request of a step function | 4.4, item 2 | false as written | F13 | `Model.request_not_forced` |
| every decision owes a law | 4.3, 4.6 | false as written | no finite set of functions can meet it: F14 | `Laws.law_of_law_regress` |
| the law of `free_slot` determines the table up to liveness | 4.7 | proved as written | | `Pool.law_determines_liveness` |
| its third part rejects the mutant that wraps | 4.7 | false as written; repaired | F11 | `Pool.law_accepts_any_unoccupied`, `Pool.right_and_wrap_both_pass`, `Pool.wrap_differs_after_alloc`, `Pool.wrap_breaks_promise`, `Pool.same_is_congruence`, `Pool.same_is_coarsest`, `Pool.liveness_is_not_preserved` |
| a freed handle is never live again (the promise of page 0) | 0, example A | proved as written | of a model of the shipped functions, for every history | `Pool.freed_stays_dead` |

## Page 5, the world

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| the power rule in words equals its formula | 5.2 | proved as written | "closed under chains" adds nothing | `Durability.downClosed_iff_perObject`, `Durability.power_rule`, `Durability.none_kept`, `Durability.all_kept` |
| a sync moves changes and a reader sees no difference | 5.2 | proved as written | for changes of one object each | `Durability.sync_view` |
| W1 | 5.3 | proved as written | | `Model.w1_reach`, `Model.w1_invariant` |
| W1, the converse is false | 5.3 | proved as written | | `Model.w1_converse_false` |
| assumptions only weaken, read for progress claims | 5.3 | weaker than the prose | the page proves it of invariants; for progress the narrowed world must still answer | `Model.w1_progress_needs_answers`, `Model.w1_progress` |
| the two checks keep an assumption from emptying a claim | 5.3 | weaker than the prose | F21 | `Model.empty_start_is_vacuous`, `Model.goal_not_free_excludes_empty_start` |
| W2 | 5.4 | proved as written | | `Model.w2` |
| W3 | 5.4 | proved as written | it is enabledness, not progress | `Model.w3`, `Model.w3_is_not_progress` |
| a kernel owes a quiet-progress claim | 5.4 | false as written; repaired | no interactive kernel can meet one: F12 | `Model.wait_has_no_progress`, `Model.waiter_is_reactive` |
| an invariant over the abstract world holds over the default one | 5.6 | false as written; repaired | true through `β` only | `Model.abstract_world_needs_reading`, `Model.abstract_world` |
| the table of 5.7 | 5.7 | proved as written | from a start with nothing pending | `Durability.publication_table` |
| the mutant without request 2 | 5.7 | proved as written | | `Durability.publication_without_data_sync` |
| after a kill at any row the next command has the same choices | 5.7 | false as written; repaired | F5 | `Durability.second_publish_recovers_A`, `Durability.publish_keeps_history`, `Durability.publish_old_or_new` |
| "old or new" is an invariant on configurations | 5.7, 0 | false as written | F5 | `Durability.promise_is_not_a_state_predicate` |
| the invariant and the goal of 5.7 state what publication promises | 5.7 | weaker than the prose | F5 | `Durability.wrong_publishers_meet_page_claim`, `Durability.publish_acknowledged`, `Durability.wrong_publishers_rejected` |
| Rule I, the definition of tied, replay | 5.1, 5.5 | not formalizable here | about the artifact and a real host; no proof is offered | |

## Page 6, the verdict

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| the verdict function is the formula of 6.3 | 6.3 | proved as written | | `Verdict.verdict_green_iff` |
| a `stated` record written by the derivation can be valid | 6.2 | false as written | F22 | `Verdict.Wrong.stated_record_invalid` |
| V1 | 6.4 | proved as written | its relation may be weakened | `Verdict.v1`, `Verdict.v1_page`, `Verdict.v1_general` |
| V2 | 6.4 | false as written; repaired | F15 | `Verdict.v2_false_empty`, `Verdict.v2_false_refuted_minimum`, `Verdict.v2_subset`, `Verdict.v2_page_fixed`, `Verdict.V2'` |
| V3 | 6.4 | proved as written | | `Verdict.v3` |
| V4 | 6.4 | proved as written | | `Verdict.v4` |
| V5 | 6.4 | proved as written | | `Verdict.v5` |
| V6 | 6.4 | proved as written | | `Verdict.v6` |
| the six laws determine the function | 6.4, 11.4 | false as written; repaired | F1 | `Verdict.v2_v3_force_red`, `Verdict.alwaysRed_meets_all_six`, `Verdict.laws_of_any_respecting_test`, `Verdict.anyPositive_meets_repaired_laws`, `Verdict.anyPositive_false_green`, `Verdict.Wrong.admitted_by_six`, `Verdict.verdictR_spec`, `Verdict.spec_unique` |
| more evidence never makes a result worse | 6, in plain words | false as written; repaired | a refutation is evidence; the true form is V1 | `Verdict.more_records_can_be_worse`, `Verdict.V1'` |
| the second row of the worked example is satisfied | 6.6 | false as written; repaired | F2 | `Verdict.worked_example_is_red`, `verified_does_not_meet_sampled`, `labelPolicy_chain` |

## Page 7, the ratchet

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| count 0 iff every mark is same or tighter | 7.2 | proved as written | | `Ratchet.count_zero_iff` |
| the four marks order the changes | 7.2 | weaker than the prose | tighter and looser can both apply: F23 | `Ratchet.changed_reason_is_tighter`, `Ratchet.lowering_reads_as_tighter`, `Ratchet.markR_spec`, `Ratchet.markSpec_unique` |
| the worked example has count 2 | 7.5 | false as written; repaired | F23 | `Ratchet.worked_example_counts_three`, `Ratchet.changed_content_is_counted` |
| R1 | 7.3 | false as written; repaired | F8 | `Ratchet.r1_what_holds`, `Ratchet.assumption_body_weakened`, `Ratchet.catalog_entry_emptied`, `Ratchet.helper_drift`, `Ratchet.generator_lobotomy`, `Ratchet.assumptions_change_at_zero`, `Ratchet.shown_strength_falls_at_zero`, `Ratchet.r1_repaired`, `Ratchet.r1_repaired_fixed` |
| count 0 is transitive | 7.2, R2 | proved as written | a key must name its kind of entry | `Ratchet.r2_transitive` |
| R2, no promise's strength falls | 7.3 | false as written | F8 | `Ratchet.shown_strength_falls_at_zero` |
| the base's tool computes the comparison | 7.4 | weaker than the prose | it may be unable to read the candidate | `Ratchet.base_tool_may_not_read` |

## Page 8, derive and compare

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| a generated file comes from the Rust | 8.1 | weaker than the prose | F16 | `Derive.copies_generate_each_other`, `Derive.generated_in_order` |
| D | 8.1 | proved as written | it is the definition | `Derive.d` |
| a tied file is tied to the Rust | 8.1 | weaker than the prose | F16 | `Derive.tie_to_itself`, `Derive.two_sided_tie` |

## Page 9, what green means

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| G, items 1, 2, 3, 5, 6 | 9.2 | not formalizable here | each is a statement about the artifact that rests on E3, E4, C, on an engine, or on replay | |
| G, item 4 | 9.2 | false as written; repaired | F7. It holds where `Det` itself was shown for all inputs and answers | `Laws.shape_does_not_determine`, `Laws.bounded_determination_is_not_unique`, `Laws.g4_repaired`, `Laws.g4_full` |
| G, item 7 | 9.2 | false as written; repaired | it is R1 | `Ratchet.shown_strength_falls_at_zero`, `Ratchet.r1_repaired` |

## Page 10, nothing is opt-in

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| Principle N, no statement occurs in what is owed | 10.1 | false as written | 4.6 owes each law that is present | `Omission.owed_depends_on_statements` |
| N | 10.1 | false as written; repaired | F10 | `Omission.n_false_error_gone`, `Omission.n_false_evidence_removed`, `Omission.red_to_green` |
| the lemma on local closure | 10.4 | not formalizable here | about where a Rust function value can come from, type parameters included | |

## Page 11, the bootstrap

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| S | 11.3 | false as written; repaired | F9 | `Bootstrap.s_one_source`, `Bootstrap.s_false_on_adopters`, `Bootstrap.s_repaired` |
| B3 shows that the new tool is not blind | 11.3, 11.4 | weaker than the prose | F9 | `Bootstrap.blind_tool_agrees`, `Bootstrap.s_over_union`, `Bootstrap.agreement_keeps_errors` |

## Page 12, tiers and cost

| Statement | Where | Status | Note | Lean |
|---|---|---|---|---|
| Q1 | 12.1 | false as written; repaired | F15 | `Cache.q1_false_as_written`, `Cache.q1_repaired` |
| green at a later tier means green at an earlier one | 12.1 | weaker than the prose | each tier has its own valid records and errors | `Cache.tiers_with_their_own_records` |
| the default table of tiers asks for more at each tier | 12.1, 4.6 | false as written; repaired | F2 | `Cache.default_tiers_not_nested`, `Cache.default_tiers_nested_repaired` |
| Q2 | 12.3 | false as written; repaired | F4 | `Cache.q2_type_predicate`, `Cache.q2_generator_and_seed`, `Cache.q2_closure_forgets_whose_body`, `Cache.q2_repaired`, `Cache.q2_necessary`, `Cache.closure_table_sound` |

## Wrong implementations

The design's rule for a function, "could it be changed without any law noticing?", applied to its own specifications. Each repaired specification is tried against implementations that a hurried or dishonest author would write, and has to reject every one. A new specification belongs here with its own list.

| Specification | Wrong implementations | Lean |
|---|---|---|
| verdict, 19 | always red; always green; any positive record; ignores refutations; ignores errors; green on nothing; compares the wrong way round; silence passes; first obligation only; one is enough; a record about any claim; coverage only; ignores assumptions; ignores the engine; assumptions the wrong way round; a waiver forgives a refutation; no waivers; equality only; last record wins | `Verdict.Wrong.build_right`, `Verdict.Wrong.alwaysRed_rejected`, `Verdict.Wrong.alwaysGreen_rejected`, `Verdict.Wrong.anyPositive_rejected`, `Verdict.Wrong.ignoresRefutations_rejected`, `Verdict.Wrong.ignoresErrors_rejected`, `Verdict.Wrong.greenOnNothing_rejected`, `Verdict.Wrong.reversedStrength_rejected`, `Verdict.Wrong.silencePasses_rejected`, `Verdict.Wrong.firstOnly_rejected`, `Verdict.Wrong.oneIsEnough_rejected`, `Verdict.Wrong.anyClaim_rejected`, `Verdict.Wrong.coverageOnly_rejected`, `Verdict.Wrong.ignoresAssumptions_rejected`, `Verdict.Wrong.ignoresEngine_rejected`, `Verdict.Wrong.reversedAssumptions_rejected`, `Verdict.Wrong.waiverForgives_rejected`, `Verdict.Wrong.rejectsWaiver_rejected`, `Verdict.Wrong.equalityOnly_rejected`, `Verdict.Wrong.lastRecordWins_rejected` |
| comparison of evidence, 10 | always; never; equality; reversed; coverage only; no engine; no assumptions; assumptions reversed; any generator; a sample as a bound | `Verdict.Wrong.wrong_comparisons_rejected` |
| validity of a record, 4 | key, pin, cache trust, or cache ignored | `Verdict.Wrong.valid_wrong_rejected` |
| the count, 12 | none; every key; looser only; incomparable only; removed entries unseen; new entries unseen; reversed; absent is same; changed is tighter; capped at one; presence only; difference of sizes | `Ratchet.wrong_comparers_rejected` |
| laws and functions under rule NV and determination, 9 | laws: true; false; "what is accepted is valid"; one input only; two inputs only. Functions: always refuses; always accepts; never returns; wrong at one far input | `Laws.weak_laws_rejected_by_outcomes`, `Laws.lawTwoPoints_needs_determination`, `Laws.wrong_functions_rejected` |
| publication, 2 | does nothing; leaves out the last sync | `Durability.wrong_publishers_rejected` |
| effect propagation, 7 | the page's five; no edges; edges reversed | `Effects.propagate_rejects_wrong`, `Effects.propagate_rejects_everything` |
| cache key, 4 | engine, law, body, or bound left out | `Cache.wrong_keys_rejected` |
| stage agreement, 1 | a tool that knows no claim | `Bootstrap.s_over_union` |

What no specification here rejects: a law that restates a wrong function (`Laws.restated_code_is_determined`), and a run in which everything owed is waived (`Verdict.only_waivers_is_green`). The first is stated on page 4. The second is a question for the design.

## Every theorem and the axioms it rests on

<!-- axioms: generated by lean/check.sh --write -->

| Theorem | Axioms |
|---|---|
| `Bootstrap.agreement_keeps_errors` | none |
| `Bootstrap.blind_tool_agrees` | none |
| `Bootstrap.s_false_on_adopters` | none |
| `Bootstrap.s_one_source` | none |
| `Bootstrap.s_over_union` | none |
| `Bootstrap.s_repaired` | none |
| `Cache.closure_table_sound` | propext |
| `Cache.default_tiers_nested_repaired` | Quot.sound, propext |
| `Cache.default_tiers_not_nested` | Classical.choice, Quot.sound, propext |
| `Cache.q1_false_as_written` | Quot.sound, propext |
| `Cache.q1_repaired` | Classical.choice, Quot.sound, propext |
| `Cache.q2_closure_forgets_whose_body` | Quot.sound, propext |
| `Cache.q2_generator_and_seed` | none |
| `Cache.q2_necessary` | Classical.choice, Quot.sound, propext |
| `Cache.q2_repaired` | none |
| `Cache.q2_type_predicate` | none |
| `Cache.tiers_with_their_own_records` | Classical.choice, Quot.sound, propext |
| `Cache.wrong_keys_rejected` | none |
| `Derive.copies_generate_each_other` | none |
| `Derive.d` | none |
| `Derive.generated_in_order` | Quot.sound, propext |
| `Derive.tie_to_itself` | Classical.choice, Quot.sound, propext |
| `Derive.two_sided_tie` | none |
| `Durability.all_kept` | Classical.choice, Quot.sound, propext |
| `Durability.apps_append` | Quot.sound, propext |
| `Durability.apps_bytes` | Quot.sound, propext |
| `Durability.apps_names` | Quot.sound, propext |
| `Durability.apps_setData` | Quot.sound, propext |
| `Durability.downClosed_iff_perObject` | propext |
| `Durability.filter_bytes` | Classical.choice, Quot.sound, propext |
| `Durability.fresh_filter` | Classical.choice, Quot.sound, propext |
| `Durability.kept_old` | Quot.sound, propext |
| `Durability.losses_append` | Quot.sound, propext |
| `Durability.losses_iff` | Classical.choice, Quot.sound, propext |
| `Durability.losses_sub` | Quot.sound, propext |
| `Durability.mem_after` | Quot.sound, propext |
| `Durability.none_kept` | Classical.choice, Quot.sound, propext |
| `Durability.power_rule` | Classical.choice, Quot.sound, propext |
| `Durability.promise_is_not_a_state_predicate` | propext |
| `Durability.publication_table` | propext |
| `Durability.publication_without_data_sync` | Quot.sound, propext |
| `Durability.publish2` | Classical.choice, Quot.sound, propext |
| `Durability.publish_acknowledged` | Classical.choice, Quot.sound, propext |
| `Durability.publish_keeps_history` | Classical.choice, Quot.sound, propext |
| `Durability.publish_old_or_new` | Classical.choice, Quot.sound, propext |
| `Durability.read_setData` | propext |
| `Durability.second_publish_recovers_A` | Quot.sound, propext |
| `Durability.sync_view` | Quot.sound, propext |
| `Durability.wrong_publishers_meet_page_claim` | Quot.sound, propext |
| `Durability.wrong_publishers_rejected` | propext |
| `Effects.closed_is_not_fixed` | none |
| `Effects.closed_stays` | Quot.sound, propext |
| `Effects.cnt_le` | propext |
| `Effects.cnt_lt` | Quot.sound, propext |
| `Effects.cnt_mono` | Quot.sound, propext |
| `Effects.cnt_pos` | Quot.sound, propext |
| `Effects.cnt_succ` | propext |
| `Effects.e1` | none |
| `Effects.e1_unique` | none |
| `Effects.e2` | Classical.choice, Quot.sound, propext |
| `Effects.pass_grows` | propext |
| `Effects.pass_serves` | propext |
| `Effects.pass_sound` | propext |
| `Effects.progress` | Classical.choice, Quot.sound, propext |
| `Effects.propagate_rejects_everything` | none |
| `Effects.propagate_rejects_wrong` | none |
| `Effects.relax_grows` | propext |
| `Facts.missingLaw_not_monotone` | propext |
| `Facts.missingLaw_stratified` | none |
| `Facts.reach_least` | none |
| `Facts.reach_mono` | none |
| `Laws.a1` | Classical.choice, Quot.sound, propext |
| `Laws.a2` | Quot.sound |
| `Laws.a2_fails_for_text` | propext |
| `Laws.bounded_determination_is_not_unique` | Quot.sound, propext |
| `Laws.det_implies_mut` | Classical.choice, Quot.sound, propext |
| `Laws.determined_by_false` | none |
| `Laws.determined_implies_out` | none |
| `Laws.g4_full` | Quot.sound |
| `Laws.g4_repaired` | Classical.choice, Quot.sound, propext |
| `Laws.lawFalse_passes_written_nv` | none |
| `Laws.lawTwoPoints_needs_determination` | Classical.choice, Quot.sound, propext |
| `Laws.law_of_law_regress` | Quot.sound, propext |
| `Laws.mut_is_not_pointwise` | propext |
| `Laws.mutants_outcomes_incomparable` | propext |
| `Laws.nv_is_determination` | none |
| `Laws.nv_is_determination_needs_sat` | propext |
| `Laws.out_excludes` | none |
| `Laws.out_vacuous` | none |
| `Laws.restated_code_is_determined` | none |
| `Laws.sat_singleton` | Classical.choice, Quot.sound, propext |
| `Laws.shape_does_not_determine` | Quot.sound, propext |
| `Laws.shape_is_functional` | none |
| `Laws.weak_laws_rejected_by_outcomes` | propext |
| `Laws.wrong_functions_rejected` | propext |
| `Model.Narrows.step` | none |
| `Model.abstract_world` | none |
| `Model.abstract_world_needs_reading` | propext |
| `Model.after_kill_not_only_start` | none |
| `Model.blocked_reachable` | propext |
| `Model.blocked_until_power` | propext |
| `Model.empty_start_is_vacuous` | none |
| `Model.event_while_off_blocks_start` | none |
| `Model.goal_not_free_excludes_empty_start` | none |
| `Model.kill_then_power` | propext |
| `Model.lost_never_ends` | propext |
| `Model.others_anywhere` | none |
| `Model.progress_definitions_differ` | propext |
| `Model.quiet_busy` | none |
| `Model.quiet_idle` | none |
| `Model.quiet_idle_eq` | none |
| `Model.quiet_kernel` | none |
| `Model.quiet_off` | none |
| `Model.quiet_perform` | none |
| `Model.quiet_waiting` | none |
| `Model.reader_progress` | propext |
| `Model.repaired_start_enabled` | propext |
| `Model.request_not_forced` | propext |
| `Model.w1_converse_false` | propext |
| `Model.w1_invariant` | none |
| `Model.w1_progress` | none |
| `Model.w1_progress_needs_answers` | propext |
| `Model.w1_reach` | none |
| `Model.w2` | none |
| `Model.w3` | none |
| `Model.w3_is_not_progress` | none |
| `Model.wait_has_no_progress` | none |
| `Model.waiter_is_reactive` | propext |
| `Omission.n_false_error_gone` | Quot.sound, propext |
| `Omission.n_false_evidence_removed` | Quot.sound, propext |
| `Omission.owed_depends_on_statements` | Quot.sound, propext |
| `Omission.red_to_green` | Classical.choice, Quot.sound, propext |
| `Pool.alloc_dead` | Quot.sound, propext |
| `Pool.dead_not_live` | Quot.sound, propext |
| `Pool.free_dead` | Quot.sound, propext |
| `Pool.freed_stays_dead` | Quot.sound, propext |
| `Pool.law_accepts_any_unoccupied` | Quot.sound, propext |
| `Pool.law_determines_liveness` | Quot.sound, propext |
| `Pool.live_iff` | Quot.sound, propext |
| `Pool.liveness_is_not_preserved` | Quot.sound, propext |
| `Pool.right_and_wrap_both_pass` | Quot.sound, propext |
| `Pool.same_is_coarsest` | none |
| `Pool.same_is_congruence` | none |
| `Pool.wrap_breaks_promise` | propext |
| `Pool.wrap_differs_after_alloc` | propext |
| `Ratchet.assumption_body_weakened` | propext |
| `Ratchet.assumptions_change_at_zero` | propext |
| `Ratchet.atR_none` | Quot.sound, propext |
| `Ratchet.at_none` | Quot.sound, propext |
| `Ratchet.base_tool_may_not_read` | propext |
| `Ratchet.catalog_entry_emptied` | propext |
| `Ratchet.changed_content_is_counted` | Quot.sound, propext |
| `Ratchet.changed_reason_is_tighter` | propext |
| `Ratchet.countR_zero_iff` | Classical.choice, Quot.sound, propext |
| `Ratchet.count_zero_iff` | Classical.choice, Quot.sound, propext |
| `Ratchet.generator_lobotomy` | propext |
| `Ratchet.helper_drift` | propext |
| `Ratchet.lowering_reads_as_tighter` | propext |
| `Ratchet.markR_spec` | propext |
| `Ratchet.markSpec_unique` | Quot.sound, propext |
| `Ratchet.not_counts_iff` | propext |
| `Ratchet.r1_repaired` | Classical.choice, Quot.sound, propext |
| `Ratchet.r1_repaired_fixed` | Classical.choice, Quot.sound, propext |
| `Ratchet.r1_what_holds` | Classical.choice, Quot.sound, propext |
| `Ratchet.r2_transitive` | Classical.choice, Quot.sound, propext |
| `Ratchet.shown_strength_falls_at_zero` | propext |
| `Ratchet.worked_example_counts_three` | propext |
| `Ratchet.wrong_comparers_rejected` | Quot.sound, propext |
| `Verdict.Color.not_green` | propext |
| `Verdict.Min.le_waived` | propext |
| `Verdict.V1'` | Classical.choice, Quot.sound, propext |
| `Verdict.V2'` | Classical.choice, Quot.sound, propext |
| `Verdict.V3'` | Quot.sound, propext |
| `Verdict.V4'` | propext |
| `Verdict.V5'` | propext |
| `Verdict.V6'` | propext |
| `Verdict.V7'` | propext |
| `Verdict.V8'` | propext |
| `Verdict.Wrong.admitted_by_six` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.alwaysGreen_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.alwaysRed_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.anyClaim_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.anyPositive_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.build_right` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.coverageOnly_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.equalityOnly_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.firstOnly_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.greenOnNothing_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.ignoresAssumptions_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.ignoresEngine_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.ignoresErrors_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.ignoresRefutations_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.lastRecordWins_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.oneIsEnough_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.rejectsWaiver_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.reversedAssumptions_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.reversedStrength_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.silencePasses_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.stated_record_invalid` | none |
| `Verdict.Wrong.valid_wrong_rejected` | Quot.sound, propext |
| `Verdict.Wrong.waiverForgives_rejected` | Classical.choice, Quot.sound, propext |
| `Verdict.Wrong.wrong_comparisons_rejected` | Quot.sound, propext |
| `Verdict.alwaysRed_meets_all_six` | propext |
| `Verdict.anyPositive_false_green` | propext |
| `Verdict.anyPositive_meets_repaired_laws` | Classical.choice, Quot.sound, propext |
| `Verdict.evLe_unchecked` | Quot.sound, propext |
| `Verdict.isRef_iff` | Quot.sound, propext |
| `Verdict.laws_of_any_respecting_test` | Classical.choice, Quot.sound, propext |
| `Verdict.meets_iff` | Classical.choice, Quot.sound, propext |
| `Verdict.meets_trans` | Classical.choice, Quot.sound, propext |
| `Verdict.more_records_can_be_worse` | Classical.choice, Quot.sound, propext |
| `Verdict.not_spec` | Classical.choice, Quot.sound, propext |
| `Verdict.only_waivers_is_green` | Quot.sound, propext |
| `Verdict.ref_iff` | Quot.sound, propext |
| `Verdict.respects_self` | none |
| `Verdict.sat_iff` | Quot.sound, propext |
| `Verdict.spec_unique` | Quot.sound, propext |
| `Verdict.v1` | Classical.choice, Quot.sound, propext |
| `Verdict.v1_general` | Classical.choice, Quot.sound, propext |
| `Verdict.v1_page` | Classical.choice, Quot.sound, propext |
| `Verdict.v2_false_empty` | Quot.sound, propext |
| `Verdict.v2_false_refuted_minimum` | Quot.sound, propext |
| `Verdict.v2_fixed` | Classical.choice, Quot.sound, propext |
| `Verdict.v2_page_fixed` | Classical.choice, Quot.sound, propext |
| `Verdict.v2_subset` | Classical.choice, Quot.sound, propext |
| `Verdict.v2_v3_force_red` | propext |
| `Verdict.v3` | propext |
| `Verdict.v4` | Classical.choice, Quot.sound, propext |
| `Verdict.v5` | Classical.choice, Quot.sound, propext |
| `Verdict.v6` | Classical.choice, Quot.sound, propext |
| `Verdict.verdictR_spec` | Classical.choice, Quot.sound, propext |
| `Verdict.verdict_green_iff` | Classical.choice, Quot.sound, propext |
| `Verdict.worked_example_is_red` | propext |
| `asmLe_iff` | Quot.sound, propext |
| `atLeast_held_iff` | Classical.choice, Quot.sound, propext |
| `atLeast_no_new_assumption` | Classical.choice, Quot.sound, propext |
| `atLeast_refl` | Classical.choice, Quot.sound, propext |
| `atLeast_shared_assumption` | Classical.choice, Quot.sound, propext |
| `atLeast_trans` | Classical.choice, Quot.sound, propext |
| `bounded_sampled_incomparable` | Classical.choice, Quot.sound, propext |
| `covLe_antisymm` | Classical.choice, Quot.sound, propext |
| `covLe_iff` | Classical.choice, Quot.sound, propext |
| `covLe_refl` | Classical.choice, Quot.sound, propext |
| `covLe_sound` | Quot.sound, propext |
| `covLe_trans` | Classical.choice, Quot.sound, propext |
| `evLe_refl` | Classical.choice, Quot.sound, propext |
| `evLe_trans` | Classical.choice, Quot.sound, propext |
| `labelPolicy_chain` | Quot.sound, propext |
| `more_samples_can_see_less` | Quot.sound, propext |
| `piLe_iff` | Classical.choice, Quot.sound, propext |
| `piLe_refl` | Classical.choice, Quot.sound, propext |
| `piLe_shared_assumption_fails` | Classical.choice, Quot.sound, propext |
| `piLe_trans` | Classical.choice, Quot.sound, propext |
| `plainLe_refl` | Classical.choice, Quot.sound, propext |
| `plainLe_trans` | Classical.choice, Quot.sound, propext |
| `proved_met_by_verified` | Quot.sound, propext |
| `trustLe_refl` | Quot.sound, propext |
| `trustLe_trans` | Quot.sound, propext |
| `verified_does_not_meet_sampled` | Classical.choice, Quot.sound, propext |
| `verified_does_not_meet_sampled_example` | propext |
| `zero_samples_are_held` | propext |
