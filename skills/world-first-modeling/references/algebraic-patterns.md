# Proven Algebraic Patterns & Adversarial Audit Checklist

Reusable mathematical structures distilled from `collet`, `gripsack`, `strop`, `tympan`,
and `writfold`.

## 1. Six Reusable Domain Algebras

| Algebra | Structure & Laws | Exemplar | Bug Class Eliminated |
|---|---|---|---|
| **Layer Override Monoid** | $(\mathcal{L}, \triangleright, \mathbf{0})$ with `Patch<T> ::= Put(T) \| Modify(δT) \| Mask`, acyclic DAG linearization, associative `EnvExpr` (`Set`, `Prepend`, `Append`, `Unset`). | Gripsack `kernel::layer_dag` + `kernel::overlay` | Depth-1 inheritance limits, add-only inability to retract inherited items, fragmented value grammars. |
| **Spec-Addressed Pinning** | Partial map $\Lambda : (\Pi \times \Sigma) \rightharpoonup \mathsf{Pin}$ keyed by `(Platform, SpecDigest)` rather than display name; explicit `trust_grade` (`Attested \| UpstreamDigest \| MirrorTOFU`) and `Purity` (`Hermetic \| LiveEditable`). | Gripsack Lock v2 (`#943`, `#944`) | Name-collision bans across environments (`E0120`), lossy sibling-platform rewrites, unhashed local tools breaking rollback. |
| **Constant-Complement Lens with Immutable $k_0$** | Cell $(\ell_{\text{live}}, b_{\text{managed}}, k_0, R_{\text{displaced}})$ over prefix-tree paths (`Path := List Seg`), explicit `Consent`, 2-phase switch (withdraw deepest-first, install shallowest-first), orthogonal modes (`link`, `seed`, `copy`, `block`, `patch`, `absent`). | Gripsack `kernel::deploy` + `kernel::patch` + `Model/Refinement.lean` | Double-displacement clobbering pre-existing user files ($k_0$), whole-dir vs per-leaf dead-ends (`E0518`), app-config drift wars. |
| **CALM Semilattice & Typed Lease Graph** | Monotone content-addressed growth needs only shared locks; non-monotone GC excludes writers and preserves everything reachable from explicit sum-type roots $\mathcal{R} = \bigsqcup_i \mathcal{R}_i$ with full CRUD. | Gripsack `store/` + `kernel::retention` + `Launch.tla` | Use-after-free of live processes, unrecoverable displaced files, orphaned root kinds with no CLI lifecycle. |
| **Chunk-Split Homomorphism & Nonce Isolation** | Streaming byte parser obeying `feed (a ++ b) s = feed b (feed a s)`, bounded state (`pending <= MAX`), session-nonce validation, and FIFO flood budget isolation. | Collet `Collet.Reel` (`R-I`..`R-IV`) | Bugs triggered when OS `read(2)` splits an escape sequence across buffers; remote `ssh` spoofing of prompt markers; `ENOSPC` crashing passthrough. |
| **Outward-Rounding Interval Geometry** | Integer sub-units (`1/1024`), half-open rectangles `[x0, x1) x [y0, y1)`, ink rounded up, room rounded down, pure checker returning exact `(dx, dy)` violations. | Tympan `tympan-kernel` (`G001`–`G009`) | Floating-point rounding turning a real visual overlap into `ok: true`; non-deterministic output across CPUs/fonts. |

## 2. Five Bridge Morphisms ($\mathcal{H} \leftrightarrows \mathcal{M}$)

When a tool spans both interactive human surfaces ($\mathcal{H}$) and composable machine
pipelines ($\mathcal{M}$), factor every crossing into these five typed bridges (Collet $\mathcal{B}_2$):

1. **Reify ($\eta : \mathcal{H} \to \text{Stream}\langle\text{Rec}\langle s\rangle\rangle$):** Export live state as schema-locked JSONL with integer units (`_bps`, `_us`, `_ms`, `_bytes`).
2. **Projected Sub-Object Selection ($\sigma_\pi : \text{Stream}\langle\tau\rangle \to \text{List}\langle\text{Sub}(\tau)\rangle$):** Display human-friendly projection $\pi(x)$ on `/dev/tty`, emit original records (or exact fields) byte-for-byte in input order. Degenerates cleanly to a read-only pager when selection is empty.
3. **Handoff ($\mu : \text{Loc} \to \mathcal{H}_{\text{editor}}$):** Pass exact `(path, line, col)` without human retyping (`0` process spawn in the viewer).
4. **Recall ($\rho : \text{Session} \to \text{Stream}\langle\text{Block}\rangle$):** Reify prior command outputs without re-running or assuming a multiplexer.
5. **Temporal Lift ($\Omega$):** Lift one-shot commands into watch loops (`watchexec`) or statistical benchmarks (`hyperfine --export-json`).

## 3. Adversarial Critic Checklist

Run this audit on every draft RFC before accepting it:

- [ ] **No circular yardstick:** Were the tasks in `docs/basis/tasks.toml` gathered from real user/agent pain rather than transcribed from today's subcommands?
- [ ] **No scope-exclusion excuses:** Does any "principle" exist solely to defend a missing orthogonal mode or missing inverse verb (e.g., `adopt` without `release`, `pin` without `drop`)?
- [ ] **No false refinement:** Does every formal model capture consent/refusal, permission bits, path hierarchy, and crash boundaries honestly?
- [ ] **Every memory has C, R, U, D:** Can a user create, list, restore/inspect, and delete every durable artifact without manually editing internal state directories?
- [ ] **No smuggled irreversibility:** Are reversible units (`up`/`down`) separated from explicitly marked one-way triggers?
- [ ] **No dead-end transitions:** Can every valid state transition (including granularity changes like whole-dir $\leftrightarrow$ per-leaf) execute and roll back in one transaction?
- [ ] **Every replacement names its deletion:** Does each milestone/PR include a concrete *Retire / Delete* table removing old code paths, error codes, fixtures, and mutants in the same change?
