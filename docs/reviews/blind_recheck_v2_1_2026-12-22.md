<!--
A copy of the independent review, as delivered on 2026-12-22, with the local file-system paths, the
name of the author's compute host, private repository, branch and review-seat names, the name of the
review harness, work and session identifiers, and the model names quoted by the review's own search
patterns removed. The verdict, every finding and every number are the reviewer's; nothing else was
changed. The review was made on the corrected second revision of the anonymous review packet of
version 0.2.0: every `.lean` file of this version is one of its files, byte for byte.
-->

# Independent Cross-Family Blind Adversarial Recheck (v2.1): Erdős #394 Uniform Tail, Congruence Families, & `29/240` Density Packet

- **Reviewer:** Blind adversarial referee (Gemini Neon High, cross-family; recheck of the corrected frozen revision)
- **Date:** 2026-12-22
- **Time spent:** ~12 minutes
- **Target frozen packet:** `research/packets/e394_v2_1_uniform_2026-12-22/`
- **Frozen `SHA256SUMS` digest:** `57363a14832ddfcc75e8897ce2d565476ccbcade90a928333780dae4807fe953` (107 hashed files + `SHA256SUMS` = 108 files)
- **Baseline packet verified untouched:** `e394_v2_uniform_2026-12-22/SHA256SUMS` = `7f5b60f6ce2d36c447ab0ae77d2da9458e8171685896c521040040d6a8137eb8` (unchanged)
- **Prior review closed:** `blind_review_v2_2026-12-22.md` in this directory (Round 1 verdict: `LOCAL CORRECTIONS NEEDED`)

---

## First Verdict (Blind Recheck — 2026-12-22T22:34Z)

**`NO OBJECTION FOUND`.** Every single Round 1 finding (Findings 1–5) is completely and cleanly resolved in v2.1: all 14 local-path leaks and 2 model-name redactions are 100% gone (0 hits on acceptance scan), Gate-0 re-execution passes with an exact byte-for-byte `stdout_sha256` match (`cd890e34dc0c9232f1494aea134b44f1ab96d5f2acfa04d1d3f8ad29377c4072`), `fails_mod_720_three` is upgraded to the non-redundant triple-value theorem `t_values_mod_720_three`, the `87/720 = 29/240` lower density bound is formalized inside the Lean kernel (`many_failures_below_87`, `failures_density_29_240`), `Challenge.lean`/`Solution.lean` docstrings match all 31 theorems, and fresh compute-host gate runs (`lean_gate` runs 1, 3, 4 `RESULT: PASS`, `leanchecker` exit 0, `lake comparator` `Your solution is okay!`, 680/680 project theorems + 13 bridge audits with standard axioms only) are hash-bound to all 35 source files.

---

## 1. Integrity & Anonymity Verification — **PASS**

- **Baseline immutability:** `e394_v2_uniform_2026-12-22/SHA256SUMS` digest remains `7f5b60f6ce2d36c447ab0ae77d2da9458e8171685896c521040040d6a8137eb8`.
- **v2.1 `SHA256SUMS` digest:** `57363a14832ddfcc75e8897ce2d565476ccbcade90a928333780dae4807fe953`.
- **`shasum -a 256 -c SHA256SUMS`:** **107/107 OK**.
- **Inventory diff (`find . -type f ! -name SHA256SUMS` vs `SHA256SUMS`):** exact match (**0 extra, 0 missing files**).
- **Acceptance anonymity & leak scan across all 108 files:**
  - home-directory paths, the work-directory name, the private project name, the branch name, the review seat name, the compute-host name and the build-lock name: **0 hits** (all 14 Round 1 path-leak files cleanly scrubbed to `<workdir>`, `<projects>`, `<elan>`, explicitly disclosed in `CLAIM.md` §5; the only `.elan` strings in the tree are generic `~/.elan` lookup code inside `lean_gate.py` and `$HOME/.elan` in `verify.sh`).
  - Model, vendor and tool names (twelve searched): **0 hits** (the two Round 1 model-name hits and the third-party title hit are completely gone).
  - Host, user and session identifiers (five patterns searched): **0 hits**.

---

## 2. Mandatory Gate-0 Re-Execution — **PASS**

- Verified `tools/packet_gate.py` in author worktree is byte-identical to local `tools/packet_gate.py`.
- Re-executed `verify.py` outside the author's directory:
  ```sh
  python3 tools/packet_gate.py run \
    --script research/packets/e394_v2_1_uniform_2026-12-22/verify.py \
    --out /tmp/<mktemp>/reviewer_receipt.json --timeout 10 --mem 2G
  ```
  Result: `RESULT: PASS (0 error(s), 0 warning(s))` (wall `0.704s`).
- Ran `packet_gate.py check --packet-dir .../e394_v2_1_uniform_2026-12-22`:
  Result: `RESULT: PASS (0 error(s), 0 warning(s))` (`lint-verifier`, `receipt`, `constants` bound to 3 docs).
- Ran `python3 verify.py --self-test`:
  Result: **exit 0**, `33/33` planted violations caught in their expected directions (including new sections N, V, H, comparator, build, statements), ending in `GATE0_OK` and `CONTROL_OK`.
- **Receipt comparison (`/tmp/<mktemp>/reviewer_receipt.json` vs `gate0_receipt.json`):**
  - `stdout_sha256`: **EXACT BYTE-FOR-BYTE MATCH** — `cd890e34dc0c9232f1494aea134b44f1ab96d5f2acfa04d1d3f8ad29377c4072`
  - `script_sha256`: **EXACT MATCH** — `5321c7a9cbaa99b095597df6f3422236f4fae85e244b34202a60ba1e75b91957`
  - Only differing field: `wall_seconds` (`0.863` author vs `0.704` reviewer).

---

## 3. Audit of All v2 → v2.1 Diffs & Closure of Round 1 Findings

### 3.1 New & Upgraded Lean 4 Theorems — **SOUND**
1. **`t_values_mod_720_three` (replaces redundant `fails_mod_720_three`):**
   - `Families.lean`: `cls_720_three_mod_120` formally proves each residue in `{79, 223, 494, 574, 638, 718}` mod 720 reduces mod 120 into `{14, 38, 79, 94, 103, 118}` (`fails_cls_120`). `values_cls_720_three` proves `t (n - 3) (n!) = 6 ∧ t (n - 4) (n!) = 7` via `(j, s) = (3, 2)`. `triple_values_cls_720_three` combines both to prove `t (n - 2) (n!) = 5 ∧ t (n - 3) (n!) = 6 ∧ t (n - 4) (n!) = 7` (a genuine simultaneous double-tie / consecutive triple not implied by `fails_mod_120`).
   - Bridged to upstream `Erdos394.t` in `UpstreamBridge.lean` (`values_mod_720_three`), and accurately placed among the 66 classes failing at `s ≤ 2` in `CLAIM.md` §2 & §6 and `verify.py` sections N & E.
2. **`card_failure_classes`, `many_failures_below_87`, and `failures_density_29_240` (`Density.lean`, `Structure.lean`, `Bridge.lean`, `UpstreamBridge.lean`):**
   - `cls_24`, `cls_120`, `cls_720_two` lift the three disjoint families to Finsets mod 720 (`failure_classes := cls_24 ∪ cls_120 ∪ cls_720_two`).
   - `card_failure_classes : failure_classes.card = 87` is proved from `30 + 36 + 21` and three pairwise `Disjoint` checks (`by decide`, zero `set_option`).
   - `lt_of_mem_failure_classes` proves `a < 720` for all `a ∈ failure_classes`; `fails_of_mem_failure_classes` proves every `n` with `n % 720 ∈ failure_classes` fails `GapProperty` via `Nat.mod_mod_of_dvd`.
   - `failures_set_many_below_87 (x : ℕ)` constructs `F = (range (x / 720) ×ˢ failure_classes).image (fun p => 720 * p.1 + p.2)` and proves `F ⊆ Finset.range x`, `87 * (x / 720) ≤ F.card` (by `Set.InjOn`), and every `n ∈ F` fails. Edge cases `x < 720` give `F = ∅`, `0 ≤ 0`. Sound.
   - `failures_set_density_29_240 (x : ℕ)` proves `29 * x ≤ 240 * F.card + 29 * 719` from `x = 720 * (x / 720) + x % 720` and `x % 720 < 720` (`29 * 720 = 240 * 87`). Independently verified across `0 ≤ x < 5000` (0 violations, exact equality attained at `x = 720 k + 719`). Sound and properly sharp.
   - Bridged in `Bridge.lean` (`conjecture_set_many_below_87`, `conjecture_set_density_29_240`) and `UpstreamBridge.lean` (`many_below_87`).

### 3.2 Re-Gating, Comparator, & Source Binding — **PASS**
- **Source digest binding (`gate/v21_source_sha256.txt`):** all **35/35** files (30 in `lean/`, 5 in `lean-bridge/`) match their recorded SHA-256 digests byte-for-byte.
- **Theorem & comparator alignment:** `comparator.json` == `Solution.lean` == `Challenge.lean` (**31/31** public theorems, exact order).
- **Forbidden-construct scan across `lean/`:** zero `sorry`, `admit`, `native_decide`, `set_option`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, or `partial` in `Solution.lean` or any imported module; `Challenge.lean` has strictly the 31 deliberate statement-hole `sorry`s.
- **`gate/v21_build_default_targets.log`:** `Build completed successfully (18494 jobs)`, 0 errors, exactly 31 `sorry` warnings in `Challenge.lean`.
- **`gate/v21_lean_gate_run1.txt`:** `RESULT: PASS`, exit 0; **680/680** theorems (`theorem_names.py` exact bijection with run 1) audited with standard axioms `⊆ {propext, Classical.choice, Quot.sound}` only; `leanchecker` replayed all 20 modules.
- **`gate/v21_leanchecker.log`:** standalone `lake env leanchecker` on public modules exited 0 (`17 s`).
- **`gate/v21_lean_gate_run3.txt`:** `RESULT: PASS`, exit 0; kernel definitional-equality bridge to `Erdos394.erdos_394.variants.factorial_gap_10` confirmed (`statement fidelity: kernel-checked`).
- **`gate/v21_lean_gate_run4.txt`:** `RESULT: PASS`, exit 0; all 11 `UpstreamBridge` theorems (including `many_below_87` and `values_mod_720_three`) audited with standard axioms only (693 total axiom audits across runs 1, 3, 4; 0 foreign axioms).
- **`gate/v21_comparator.log`:** `lake comparator --config comparator.json` built `Challenge` (31 `sorry`) and `Solution`, exported all 31 theorems, and reported: `Lean default kernel accepts the solution` / `Your solution is okay!`.
- **`gate/v21_check_statements.log`:** PASS with **11/11** negative controls rejected (including the 2 new controls for `many_failures_below_87` and `t_values_mod_720_three`).

### 3.3 Docstrings & Prose — **PASS**
- `Challenge.lean` and `Solution.lean` module docstrings accurately list all **31** theorems (14 v0.1.0 + 17 v0.2.0) and definitions `t`, `GapProperty`, `Q`, `S`; `S` docstring corrected from `k` to `n - k + 1`; stray blank line removed in `gapProperty_iff_le_thirteen`.
- `CLAIM.md`, `STATEMENT_COMPARISON.md`, `CHANGES_v2_v2_1.md`, and `gate/build_record.txt` are completely consistent with the Lean code and logs.

---

## 4. Non-Blocking Cosmetic Observations

1. **[cosmetic, non-blocking] `verify.py` `--self-test` index for `PLANT_GATE` foreign axiom:** In `v21_lean_gate_run1.txt`, suppressing Python's `SyntaxWarning` shifted lines up by one, so `extra_axiom[5]` in `verify.py` overwrites line 5 (`PASS kernel replay ...`) instead of line 6 (`PASS axioms ...`). The plant is still caught in direction `GATE` (via missing kernel replay rather than foreign axiom), and `verify_gate_log` itself still checks every `PASS axioms` line unconditionally. Changing index `5` to `6` (or searching for the first `PASS axioms` line) is an optional cleanup next time `verify.py` is edited.
2. **[cosmetic, non-blocking] `STATEMENT_COMPARISON.md:104`:** writes `"so S has lower density at most 633/720 = 211/240"`. This is mathematically true (in fact the proved bound establishes the stronger statement that the **upper** density of `S` is at most `211/240`), so it is a conservative understatement rather than an error.

---

## Final Verdict

**`NO OBJECTION FOUND`**

- All five Round 1 findings are fully resolved on the new frozen digest `57363a14832ddfcc75e8897ce2d565476ccbcade90a928333780dae4807fe953` (`e394_v2_1_uniform_2026-12-22`).
- With `t_values_mod_720_three`, `many_failures_below_87`, `failures_density_29_240`, updated 31-theorem `Challenge`/`Solution` docstrings, and passing `lake comparator` + `lean_gate` runs 1/3/4, the packet is clean and ready for Palomar v0.2.0 packaging (adding `formalization.yaml` under `#563` provenance rules, `NOTICE`, `README.md`, and second-kernel `con-ron`/`nanoda` checks before human submission).

---

## What I Did Not Check

- Did not re-run `lake build`, `leanchecker`, `lake comparator`, or `con-ron`/`nanoda` locally on macOS (prohibited by compute-safety rails); verified Lean builds, kernel replay, axiom audits, and `lake comparator` via the fresh v2.1 Linux compute-host logs bound to all 35 source files by `gate/v21_source_sha256.txt` and confirmed `gate/tool/lean_gate.py` / `GateAudit.lean` are unchanged.
- Did not re-run the long C walk (`checks/e394_walk.c`) to `s = 4·10^8` (unchanged from v2).
