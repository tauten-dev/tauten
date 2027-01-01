# Migrating to tauten 0.12.0

> **Archived.** Describes the move to 0.12.0. For 2.x see [MIGRATING-2.0.md](../MIGRATING-2.0.md). Kept for the record ([index](README.md)).

`0.12.0` is the drop-in quick-win release for existing adopters (Writfold,
Strop, Gripsack, Cadence, Tympan, etc.). It requires **zero changes to your
Rust code or Lean proofs** to get the 100×–300× proof-gate speedup, cleaner
lint signal in `core`/`edge`, and Lake-packaged verification libraries.

---

## 1. Upgrade `cargo-tauten` (and optional `tauten` crate)

Install from the release tag or crates.io:

```console
$ cargo +1.98.0 install --locked --git https://github.com/tauten-dev/tauten --tag v0.12.0 cargo-tauten
# or once published on crates.io:
$ cargo +1.98.0 install --locked --version 0.12.0 cargo-tauten
```

If you pin the container image in `[workspace.metadata.tauten]`:

```toml
[workspace.metadata.tauten]
image = "ghcr.io/tauten-dev/tauten:0.12.0"
image-lite = "ghcr.io/tauten-dev/tauten:0.12.0-lite"
```

---

## 2. Clean up now-unnecessary `core`/`edge` workarounds (`#207`)

In `0.12.0`:
- **`TAU-N001`** (`arithmetic_side_effects`), **`TAU-N002`** (lossy `as` casts),
  and **`TAU-P003`** (`indexing_slicing`) are now enforced in **`kernel` crates
  only**. `TAU-H001` (`overflow-checks = true` in `[profile.release]`) stays on
  across the entire workspace.
- **`TAU-F001`** (syntax-level `#[tauten::effects]` check) is deprecated
  (existing `#[tauten::effects]` annotations remain valid and compile unchanged;
  no need to add new ones before `2.0`).

You may remove stale `.tauten/baseline.json` entries for `TAU-N001`,
`TAU-N002`, and `TAU-P003` in `core`/`edge` crates by running:

```console
$ cargo tauten baseline
```

---

## 3. Adopt the ~60-second in-Lean proof gate (`#208`)

Previously, `proofs/gate.py` / `proofs/mutants.py` re-ran
`Charon → Aeneas → Lake` once per mutant (2–4+ hours on large proof suites).

In `0.12.0`, single-session in-Lean calibration (`Tauten.Calibrate`) verifies
all claims inside **one** `lake env lean` invocation (~10–20 s after `lake build`,
~60 s total cold).

### Option A: Using the standard `cargo tauten init --proofs` template (`gate.py`)

1. Copy the updated `gate.py` and `Proofs/TautenCalibrate.lean` from
   `crates/cargo-tauten/templates/proofs/` (or switch to `TautenMachine` below
   so you don't vendor `TautenCalibrate.lean` at all!).
2. Run your normal gate:

```console
$ cargo tauten proofs --level full
```

By default `TAUTEN_CALIBRATE=lean` is active. Every mutant result in
`proofs/claims.json` records `"calibration": "in-lean"`, and every claim records
its transitive axiom closure in `"axioms": [...]`.

To run legacy Rust-source mutant replay on demand (e.g., nightly or during an
audit), pass:

```console
$ TAUTEN_CALIBRATE=rust cargo tauten proofs --level full
```

### Option B: Custom `proofs/gate.sh` (like Writfold / Strop / Gripsack)

1. Either add `TautenMachine` to `proofs/lakefile.toml` (see §4) or copy
   `proofs/Tauten/TautenCalibrate.lean` into your proof library, and add
   `proofs/calibrate.py` to `proofs/`.
2. In `proofs/gate.sh`, replace the `mutants.py` invocation with:

```sh
cal_mode="${TAUTEN_CALIBRATE:-lean}"
if [ "$cal_mode" = "lean" ]; then
    python3 proofs/calibrate.py \
        --proofs-dir proofs \
        --proof-lib Proofs \
        --cal-mod TautenMachine.Calibrate
else
    python3 proofs/mutants.py
fi
```

(Adjust `--proof-lib` to your Lean proof library root, e.g. `Writfold`, `Strop`,
`Gripsack`, or `Proofs`, and `--cal-mod` to `TautenMachine.Calibrate` or
`<YourLib>.TautenCalibrate`.)

3. Verify the calibrator's falsification self-test inside your proofs container:

```console
$ python3 proofs/calibrate.py --proofs-dir proofs --proof-lib Proofs \
    --cal-mod TautenMachine.Calibrate --self-test
```

---

## 4. Switch from vendored `.lean` files to Lake `TautenMachine` (`#209`)

Instead of copying `TautenMachine.lean`, `TautenAlloc.lean`,
`TautenAssumption.lean`, `TautenTotal.lean`, and `TautenCalibrate.lean` into
your repository, add one dependency to `proofs/lakefile.toml`:

```toml
[[require]]
name = "TautenMachine"
git = "https://github.com/tauten-dev/tauten"
subDir = "lean/tauten-machine"
rev = "v0.12.0"
```

Then import directly:

```lean
import TautenMachine.Machine
import TautenMachine.Assumption
import TautenMachine.Alloc
import TautenMachine.Total
import TautenMachine.Calibrate
```

> **Note for `ALLOC.object-size` subsumption:** `cargo tauten check` still
> checks `Proofs/TautenAlloc.lean` byte-for-byte when crediting
> `ALLOC.object-size` subsumption. Keep that single file vendored if you use
> allocation-bounded subsumption, or import all other modules from
> `TautenMachine`.
