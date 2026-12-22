<!--
A copy of the independent review, as delivered on 2026-12-22, with the local file-system paths, the
name of the author's compute host, private repository, branch and review-seat names, the name of the
review harness, work and session identifiers, and the model names quoted by the review's own search
patterns removed. The verdict, every finding and every number are the reviewer's; nothing else was
changed. The review was made on the first revision of the anonymous review packet of version 0.2.0;
every finding was addressed in its corrected second revision, whose files are those of this version
byte for byte.
-->

# Independent Cross-Family Blind Adversarial Review: Erdős #394 v0.2.0 Uniform Tail & Congruence Families Packet

- **Reviewer:** Blind adversarial referee (Gemini Neon High, cross-family)
- **Date:** 2026-12-22
- **Time spent:** ~20 minutes
- **Target frozen packet:** `research/packets/e394_v2_uniform_2026-12-22/`
- **Frozen `SHA256SUMS` digest:** `7f5b60f6ce2d36c447ab0ae77d2da9458e8171685896c521040040d6a8137eb8` (107 files)
- **Upstream target pinned:** `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/394.lean`, commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b` (file SHA-256 `a97ef5f128a81e3e55f39a367bcff2f0c7fcbbb22f7418f085bf675815a6a0c7`)
- **Inputs read:** `CLAIM.md`, `STATEMENT_COMPARISON.md`, `UPSTREAM_394.lean`, `UPSTREAM_COMMIT.txt`, `constants.json`, `gate0_receipt.json`, `verify.py`, `lean/Challenge.lean`, `lean/Solution.lean`, `lean/comparator.json`, `lean/Pinned.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `lean/verify.sh`, `lean/Erdos394Gap/{Defs,Tail,Families,Density,Structure,Bridge,Instances}.lean`, `lean/scripts/{check_statements,theorem_names}.py`, `lean-bridge/Bridge/UpstreamBridge.lean`, `lean-bridge/Upstream/Erdos394Upstream.lean`, `lean-bridge/UPSTREAM_394_BRIDGE_CHANGES.txt`, `lean-bridge/{lakefile.toml,lake-manifest.json}`, `gate/{lean_gate_v2_run1,run2,run3,run4,run4_first_attempt_no_prefix}.txt`, `gate/{bridge_gate,bridge_gate4,bridge_build,bridge_build2,build_default_targets,check_statements}.log`, `gate/build_record.txt`, `checks/e394_walk.c`, `checks/logs/{sieve_1e5_summary,sieve_1e5_cumulative,survivors_4e8,walk_n3000}.*`, `prior_work/{394_2026-12-22_uniform.md,394_2026-12-22_uniform.raw.md,lefttosolve_394_factorial_gap_conjecture.md,epad_submission_redacted_2026-12-22.html}`.

---

## First Verdict (Blind, Initial Read — 2026-12-22T21:24Z)

**Mathematically sound and kernel-checked; `LOCAL CORRECTIONS NEEDED` on packet hygiene and presentation.** All 15 new Lean 4 structural/congruence/density theorems (`Tail.lean`, `Families.lean`, `Density.lean`, `Structure.lean`) and upstream kernel bridges (`Bridge.lean`, `UpstreamBridge.lean`) are mathematically valid, non-vacuous, and backed by clean Gate-0 and Lean-gate evidence. However, adversarial inspection found: (1) local compute-host paths (`<workdir>/...`) leaked in 14 packet files plus an incomplete model-name redaction (`[model, redacted] <model name>`) in 2 `prior_work/` files; (2) `fails_mod_720_three` is 100% logically subsumed by `fails_mod_120` as stated (`¬ GapProperty n`) and misleadingly grouped under `s ≤ 3` in `CLAIM.md` §6; and (3) stale v0.1.0 module docstrings in `Challenge.lean` and `Solution.lean` still claim 14 theorems instead of 29.

---

## 1. Integrity & Anonymity Audit

### 1.1 Cryptographic & Inventory Integrity — **PASS**
- `shasum -a 256 SHA256SUMS` = `7f5b60f6ce2d36c447ab0ae77d2da9458e8171685896c521040040d6a8137eb8` (matches expected digest).
- `shasum -a 256 -c SHA256SUMS`: **107/107 OK**.
- File inventory diff (`find . -type f ! -name SHA256SUMS` vs `SHA256SUMS`): **zero extra or missing files**.
- `UPSTREAM_394.lean` and `lean/upstream/FormalConjectures-ErdosProblems-394.lean.txt` are byte-identical (`a97ef5f128a81e3e55f39a367bcff2f0c7fcbbb22f7418f085bf675815a6a0c7`).
- `gate/tool/lean_gate.py` and `gate/tool/lean/GateAudit.lean` are byte-identical to our local repository copies (`tools/lean_gate.py`, `tools/lean/GateAudit.lean`).

### 1.2 Anonymity & Leak Scan — **FAIL (LOCAL CORRECTIONS NEEDED)**
No personal names, emails, author model family names, PR numbers, or repo handles of the author leaked. However, two concrete anonymity/redaction violations were found:
1. **Local host paths / username / workdir names in 14 files:** `<workdir>/...`, `<elan>/...`, and `<lock>` appear verbatim in:
   - `gate/lean_gate_v2_run1.txt`, `run2.txt`, `run3.txt`, `run4.txt`, `run4_first_attempt_no_prefix.txt` (command headers & Python `SyntaxWarning` paths)
   - `gate/build_full_first_attempt/step7.log` (46 hits in `LEAN_PATH` / command traces)
   - `gate/build_record.txt` (line 5: `under flock <lock>`)
   - `gate/bridge_gate.log`, `gate/bridge_gate4.log`, `gate/gate_runs.log` (`SyntaxWarning` paths)
   - `checks/logs/run_checks.log`, `walk_n3000_attempt1_parse_error.log`, `walk_n3000_attempt2_parse_error.log`, `walk_n3000_attempt2_run.log` (Python tracebacks)
2. **Incomplete model-name redaction in 2 `prior_work/` files:**
   - `prior_work/epad_submission_redacted_2026-12-22.html:553`: `Reviewed 22 December 2026 by one [model, redacted] <model name> referee seat.`
   - `prior_work/394_2026-12-22_uniform.md:23`: `reviewed by one [model, redacted] <model name> referee seat`
   - (Note: a further model name in `prior_work/394_2026-12-22_uniform.{json,raw.md}` is part of an unrelated third-party GitHub repo title `Mebin-11B/py-semantic-notes` and is benign.)

---

## 2. Mandatory Gate-0 Re-Execution — **PASS**

- Verified `diff -u` between local `tools/packet_gate.py` and author worktree `tools/packet_gate.py`: **byte-identical**.
- Re-executed `verify.py` outside the author's directory:
  ```sh
  python3 tools/packet_gate.py run \
    --script research/packets/e394_v2_uniform_2026-12-22/verify.py \
    --out /tmp/<mktemp>/reviewer_receipt.json --timeout 10 --mem 2G
  ```
  Output: `RESULT: PASS (0 error(s), 0 warning(s))` (wall time `0.442s`).
- Ran `packet_gate.py check --packet-dir .../e394_v2_uniform_2026-12-22`:
  Output: `RESULT: PASS (0 error(s), 0 warning(s))` (`lint-verifier`, `receipt`, `constants` bound to 2 docs).
- Ran `python3 verify.py --self-test`:
  Output: **exit 0**, all **24 planted violations** caught in their exact expected directions (`VIOLATION: PLANT_*`), followed by `GATE0_OK` and `CONTROL_OK`.
- Receipt comparison (`/tmp/<mktemp>/reviewer_receipt.json` vs `gate0_receipt.json`):
  - `stdout_sha256`: **EXACT BYTE-FOR-BYTE MATCH** — `0b4e550dfbf1418e6d353e226d5aae47a7759f08cdfb8ce9ce338e4670770f28`
  - `script_sha256`: **EXACT MATCH** — `89e931934b65ac2aad1f2252b89b3e8cbd52230950cb103298ffb1ca1094c52b`
  - Only field differing: `wall_seconds` (`0.386` author vs `0.442` reviewer).
- Code audit of `verify.py`: uses exact Python arbitrary-precision integer arithmetic for every decision (no bare `assert`, single `need()` enforcement point exiting `10` with `VIOLATION:`), AST-clean, no hidden symmetry assumptions.

---

## 3. Lean 4, Gate Logs, & Upstream Bridge Audit

### 3.1 Static & Formal Proof Audit of New Modules — **SOUND**
Line-by-line review of every new Lean 4 module:
- **`Erdos394Gap/Tail.lean` (297 lines):**
  - `tail_identity`: `(j + s)! * ∏ i ∈ range (n - j), (j + 1 + s + i) = n ! * Q s n` for `1 ≤ j < n`. Clean induction via `factorial_mul_prod` and `factorial_mul_Q`.
  - `not_dvd_prod_small`: proves `∏ i ∈ range (n - j), (r + i) < n !` for `1 ≤ r ≤ j < n`, avoiding any divisibility below `j + 1`.
  - `S_set_nonempty`: explicit witness `s = n! - (j + 1)` (with `i = 0` factor `n!`).
  - `t_tail`: `t (n - j) (n !) = j + 1 + S j n` for `1 ≤ j < n`, proved directly from upstream `sInf` via `t_eq_of`.
  - `S_le_S_succ` → `strict_decrease`: `t (k + 1) (n !) + 1 ≤ t k (n !)` for `1 ≤ k`, `k + 1 < n`.
  - `gap_iff_S`: `GapProperty n ↔ ∀ j, 2 ≤ j → j + 2 ≤ n → S j n < S (j + 1) n`. Checked all edge cases `n = 0, 1, 2, 3, 4`: `n = 0, 1, 2` vacuously true on both sides; `n = 3` has `k = 2` (`t 2 6 = 2 < 6 - 1 = 5`, true) and RHS vacuous; for `n ≥ 4`, `k = n - 1` always holds since `S 1 n = 0` and `S 2 n ≥ 1` (`t (n-1) = 2 < 4 - 1 = 3`). No `ℕ` subtraction underflow anywhere.
  - `fails_at_iff_S_eq` and `two_mul_le_t_of_gap`: sound and non-vacuous.
- **`Erdos394Gap/Families.lean` (249 lines):**
  - `Q_modEq`, `dvd_Q_congr`, `S_eq_S_succ_of_cong`, `not_gap_of_cong`, `not_gap_of_mem_classes`: cleanly transfer divisibility and minimality modulo `(j + s + 1)!`. Because `hle : ∀ a ∈ L, j + 3 ≤ a` and `a = n % M ≤ n`, every member automatically satisfies `j + 3 ≤ n` (no missing side-condition on `n`).
  - `sub_two_eq_four` (`t (n - 2) (n!) = 4 ↔ n % 6 = 5` for `5 ≤ n`) and `sub_two_eq_five` (`t (n - 2) (n!) = 5 ↔ n % 24 ∈ {7, 14, 22}` for `5 ≤ n`): sound via 24-case `interval_cases r <;> decide`.
  - `fails_cls_24`, `values_cls_24`, `fails_cls_120`, `t_values_mod_120`, `fails_cls_720_two`, `fails_cls_720_three`: all mathematically sound (see Finding 3 regarding redundancy of `fails_cls_720_three`).
- **`Erdos394Gap/Density.lean` (51 lines):**
  - `failures_set_many_below`: constructs `F = (range (x / 24)).image (fun i => 24 * i + 23)`, proves `F ⊆ range x` (`24 * i + 23 < x` when `i < x / 24`), `F.card = x / 24` via `InjOn`, and `fails_cls_24` on every element. Edge cases `x < 24` give `F = ∅`, `0 ≤ 0`. Sound.
  - `failures_set_infinite`: contradiction from `F ⊆ hfin.toFinset` at `x = 24 * (card + 1)`. Sound.
- **`Erdos394Gap/Structure.lean` (87 lines), `Challenge.lean` (201 lines), `Solution.lean` (150 lines), `comparator.json`:**
  - All 29 public theorem names match across `Challenge.lean`, `Solution.lean`, `comparator.json`, and `*_thm` backing theorems (`14` in `Instances.lean` + `15` in `Structure.lean`).
  - Zero `sorry`, `admit`, `native_decide`, `set_option`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, or `partial` in `Solution.lean` or any of its 18 local imported modules (the only `sorry`s in `lean/` are the 29 deliberate statement holes in `Challenge.lean`).
  - Every `.lean` module uses `module` header; all files are well under Palomar size limits (`Challenge.lean`: 201 lines / 9.8 KiB; largest proof file `RawTwelve.lean`: 1,002 lines).

### 3.2 Gate Logs & Kernel Bridge Audit — **PASS**
- `gate/build_default_targets.log`: `Build completed successfully (18494 jobs)`, exit 0, diagnostics are strictly the 29 expected `sorry` warnings in `Challenge.lean`.
- `gate/lean_gate_v2_run1.txt`: `RESULT: PASS`, exit 0. `leanchecker` replayed all 20 local modules (including `Pinned`, `Solution`, `Erdos394Gap.{Bridge,Tail,Families,Density,Structure,...}`). Audited **667/667** theorems (`theorem_names.py` exact bijection with run 1, 0 missing, 0 extra), **all** using only standard axioms `⊆ {propext, Classical.choice, Quot.sound}`.
- `gate/lean_gate_v2_run2.txt`: expected `RESULT: FAIL` (`--bridge-target` on `Pinned.lean` `def` rather than `theorem`); kept transparently for record.
- `gate/lean_gate_v2_run3.txt` & `lean-bridge/Bridge/UpstreamBridge.lean`: `RESULT: PASS`, exit 0. Diff between `UPSTREAM_394.lean` and `lean-bridge/Upstream/Erdos394Upstream.lean` matches `UPSTREAM_394_BRIDGE_CHANGES.txt` line-for-line (only import, `@[category]` attributes, linter `set_option`, and the 5 unrelated analytic theorems using removed `≪`/`≫` notations). Bridged declarations `t`, `t_eq_of`, `t_one`, `erdos_394.variants.factorial_gap_conjecture`, and `erdos_394.variants.factorial_gap_10` are verbatim. Kernel definitional equality confirmed for `matches_upstream` (`type_of% @Erdos394.erdos_394.variants.factorial_gap_10`), `defs_agree` (`rfl`), and `conjecture_set_agree` (`rfl`).
- `gate/lean_gate_v2_run4.txt`: `RESULT: PASS`, exit 0; all 9 `UpstreamBridge` theorems replayed and audited with standard axioms only (`--upstream-prefix Upstream`).
- `gate/check_statements.log`: PASS with 9/9 negative controls rejected.
- `lean/lake-manifest.json` and `lean-bridge/lake-manifest.json` are identical, pinning Lean `v4.37.0` and Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.

---

## 4. Independent From-Scratch Mathematical Verification

A fresh standalone Python script (zero imports from the packet) independently checked:
1. **Exact formulas for `t (n - 2) (n!)`:** verified from the raw definition for `n = 3..35` and via exact `S 2 n` for `n = 5..250`:
   - `t (n - 2) (n!) = 4 ↔ n % 6 = 5`: **0 mismatches** (holds even for `n = 3, 4`: `t 1 6 = 6`, `t 2 24 = 8`).
   - `t (n - 2) (n!) = 5 ↔ n % 24 ∈ {7, 14, 22}`: **0 mismatches**.
2. **Exact congruence families & union density:**
   - `(j=2, s=1)` mod `24`: exact complete list = `[23]` (1 class = 30 mod 720). Matches `fails_mod_24`.
   - `(j=2, s=2)` mod `120`: exact complete list = `[14, 38, 79, 94, 103, 118]` (6 classes = 36 mod 720; disjoint from mod 24 → union = 66/720). Matches `fails_mod_120`.
   - `(j=2, s=3)` mod `720`: exact complete list = 21 classes `[69, 78, 87, 133, 159, 213, 222, 277, 303, 349, 357, 429, 447, 493, 519, 573, 637, 654, 663, 709, 717]` (all disjoint from mod 24 ∪ mod 120 → union = **87/720 = 29/240 ≈ 0.120833**). Matches `fails_mod_720_two`.
   - `(j=3, s=2)` mod `720`: exact complete list = `[79, 223, 494, 574, 638, 718]` (6 classes). Matches `fails_mod_720_three`. **HOWEVER**, reducing these 6 residues mod 120 yields `[14, 38, 79, 94, 103, 118]` — **every single class of `fails_mod_720_three` is strictly contained in `fails_mod_120`!** (See Finding 3.)
   - Direct `t_k(n!)` spot-checks on small members of all 4 families: all match `j + 1 + s` and `j + 2 + s`.
3. **Edge-case check of `e394_walk.c`:** verified 32-bit/64-bit bounds for `smax = 4·10^8, hi = 59` (no overflow; `L(s) ≤ n + s < BOUND`). Checked the loop bound `hi_ = min(b, n - 3)` vs `j ≤ n - 2` in `gap_iff_S`: sound because for `n ≥ 4`, `n!` is never a prime power, so `t 2 (n!) < n! - 1 = t 1 (n!) - 1` always holds and `j = n - 2` can never tie `j = n - 1`.

---

## 5. Findings

1. **[anonymity — LOCAL CORRECTION] Local build-host paths, username, and workdir names leaked in 14 packet files:**
   - **Where:** `gate/lean_gate_v2_run{1,2,3,4}.txt`, `gate/lean_gate_v2_run4_first_attempt_no_prefix.txt`, `gate/build_full_first_attempt/step7.log`, `gate/build_record.txt`, `gate/bridge_gate.log`, `gate/bridge_gate4.log`, `gate/gate_runs.log`, `checks/logs/{run_checks,walk_n3000_attempt1_parse_error,walk_n3000_attempt2_parse_error,walk_n3000_attempt2_run}.log`.
   - **What:** Literal `<workdir>/...`, `<elan>/...`, and `<lock>` strings appear across these 14 files.
   - **Repair:** Scrub local absolute paths (e.g., replace the work-directory path with `<workdir>` and the toolchain path with `<elan>`) in `build_record.txt` and log headers/traces (or drop failed-attempt scratch logs `walk_n3000_attempt*` / `step7.log` if not needed, or sanitize them cleanly and note the path redaction in `CLAIM.md`), and regenerate `SHA256SUMS`. (Checked: yes.)

2. **[anonymity — LOCAL CORRECTION] Incomplete model-name redaction in `prior_work/`:**
   - **Where:** `prior_work/epad_submission_redacted_2026-12-22.html:553` and `prior_work/394_2026-12-22_uniform.md:23`.
   - **What:** Both read `by one [model, redacted] <model name> referee seat` — the vendor/family prefix was redacted but `<model name>` remained.
   - **Repair:** Replace `[model, redacted] <model name>` with `[model, redacted]` in both files and regenerate `SHA256SUMS`. (Checked: yes.)

3. **[wording / redundancy — LOCAL CORRECTION] `fails_mod_720_three` is 100% logically subsumed by `fails_mod_120`, and `CLAIM.md` §6 misleads about `s ≤ 3`:**
   - **Where:** `lean/Erdos394Gap/Families.lean:155-159`, `lean/Erdos394Gap/Structure.lean:77-79`, `lean/Challenge.lean:186-188`, `lean/Solution.lean:136-138`, `CLAIM.md:146-147`, `verify.py:662`.
   - **What:** Every residue in `{79, 223, 494, 574, 638, 718}` reduces mod `120` to `{79, 103, 14, 94, 38, 118}` — the exact 6 classes of `fails_mod_120`. Mathematically, `720 ∣ (n+1)(n+2)` with `24 ∤ (n+1)` forces `6 ∤ (n+1)` (if `6 ∣ n+1`, then `n+2` is odd, forcing `16 ∣ n+1` and hence `48 ∣ n+1`, contradiction), so every `n` with `S 3 n = S 4 n = 2` already has `S 2 n = S 3 n = 2` (a triple tie `t(n-2)=5, t(n-3)=6, t(n-4)=7`). As currently stated, `fails_mod_720_three` concludes only `¬ GapProperty n`, which is strictly implied by `fails_mod_120` and contributes **0** new classes to the `87/720 = 29/240` union (`30 + 36 + 21 = 87`). Furthermore, `CLAIM.md` §6 writes `12.68 % at s ≤ 3 (including the 21 classes of fails_mod_720_two and the 6 of fails_mod_720_three, ...)`, implying those 6 classes are newly refuted at `s = 3` when they already fail at `s = 2` (inside the 66 classes counted at `s ≤ 2`).
   - **Repair:** Either (a) strengthen the public statement of `fails_mod_720_three` (or add `t_values_mod_720_three`) to assert the triple-tie values `t (n - 2) (n !) = 5 ∧ t (n - 3) (n !) = 6 ∧ t (n - 4) (n !) = 7` (genuinely new information beyond `fails_mod_120`), OR clarify explicitly in `CLAIM.md` and `Families.lean` that `fails_mod_720_three` is a refinement of `fails_mod_120` exhibiting a second simultaneous tie at `j = 3, s = 2` (and fix `CLAIM.md` §6 / `verify.py` so those 6 classes are not described as `s = 3` additions). (Checked: yes.)

4. **[cosmetic — LOCAL CORRECTION before v0.2.0 re-gate/packaging] Stale v0.1.0 module docstrings in `Challenge.lean` and `Solution.lean`:**
   - **Where:** `lean/Challenge.lean:15-35` and `lean/Solution.lean:9-14`.
   - **What:** Both module docstrings still state `"fourteen compared theorems"` / `"Proves the fourteen theorems"` (actual count: **29**), omit all 15 v0.2.0 theorems from the `Challenge.lean` summary table, omit `Q`/`S`, and `Solution.lean`'s docstring mentions only `Erdos394Gap/Instances.lean` (omitting `Erdos394Gap/Structure.lean`). (Acknowledged in `CLAIM.md` §5 as deferred to the next re-gate.)
   - **Repair:** Update both module docstrings to 29 theorems (listing the 15 v0.2.0 theorems and `Structure.lean`, `Q`, `S`) right before the final v0.2.0 re-gate and `lake comparator` run. (Checked: yes.)

5. **[cosmetic] Minor text slips in `gate/build_record.txt` and `lean/scripts/check_statements.py`:**
   - `gate/build_record.txt:41` says `"its build has the 2 sorry of the two remaining analytic-free statements"` whereas `gate/bridge_build.log` has **1** `sorry` (`factorial_gap_conjecture`; `factorial_gap_10` uses `native_decide`).
   - `lean/scripts/check_statements.py:161` log line prints `"backing theorems of Instances.lean"` (omitting `Structure.lean`, although the check itself reads `Structure.lean` for `PUBLIC_V02`); line 159 comment writes `t_top_two` instead of `top_two`.

---

## 6. Editorial Assessment for Palomar Registry v0.2.0 Resubmission

**Does the strengthened v0.2.0 mathematics clear Palomar Registry's editorial significance bar (`#479`/`#394`/`#1055` rule)?**

**YES — the mathematical substance clearly meets the bar, and one small Lean upgrade will make resubmission airtight:**
- **Why v0.1.0 was declined:** Finite-range certification (`n ≤ 17`) with no all-`n` criterion, structural characterization, or infinite-family consequence.
- **Why v0.2.0 clears the bar:** It proves a clean, self-contained, all-`n` structural theory of `t_k(n!)` near `k = n` directly from the upstream `sInf` definition:
  1. Exact all-`n` tail reduction `t (n - j) (n!) = j + 1 + S j n` (`t_tail_formula`) and universal last value `t (n - 1) (n!) = 2` (`t_top_two`).
  2. Strict monotonicity `t (k + 1) (n!) + 1 ≤ t k (n!)` (`t_strict_decrease`), exact equivalence `GapProperty n ↔ S j n < S (j+1) n` (`gap_iff_S_strict`, `fails_iff_S_eq`), and necessary linear growth bound `2 * j ≤ t (n - j) (n!)` (`two_mul_le_t`).
  3. Exact all-`n` congruence characterizations of `t (n - 2) (n!) = 4` (density 1/6) and `= 5` (density 1/8).
  4. Explicit infinite congruence families of failures, infinitude of the complement (`failures_infinite`), and a formal positive lower density bound (`many_failures_below`, density ≥ 1/24), kernel-bridged to upstream `Erdos394`.
- **High-leverage polish recommended before Palomar v0.2.0 packaging:**
  1. **Formalize the `87/720 = 29/240` density bound directly in Lean** (replacing or complementing the `1/24` bound in `Density.lean`): since `fails_mod_24`, `fails_mod_120`, and `fails_mod_720_two` are already proved in Lean and their 87 residues mod 720 are pairwise disjoint, a ~20-line Lean lemma proves `87 * (x / 720) ≤ F.card` (or `29 * (x / 240) ≤ F.card`) inside the kernel, closing the gap between the `1/24` Lean bound and the `87/720` script claim.
  2. Fix Findings 3 and 4 (`fails_mod_720_three` upgrade/clarification; `Challenge.lean`/`Solution.lean` 29-theorem docstrings) before final re-gate.
  3. Complete standard `palomar-packaging` steps prior to human submission: add `formalization.yaml` (strictly following the `#563` provenance rule — do **not** mix `original-proof` with `independently-proves` since `factorial_gap_10` overlaps Erdős–Graham–Selfridge / upstream), `NOTICE`, `README.md`; run `lake comparator --config comparator.json` and second-kernel checks (`con-ron`/`nanoda`, verifying `RawTwelve`/`RawThirteen` do not OOM) on the exact committed tree.

---

## Final Verdict

**`LOCAL CORRECTIONS NEEDED`**

- **Mathematical & Lean Kernel Soundness:** **NO OBJECTION** — every Lean proof, upstream kernel bridge, Gate-0 check, and from-scratch numerical/algebraic check passes cleanly with zero errors and standard axioms only.
- **Blocking Packet-Hygiene / Presentation Items (must be fixed before sign-off / packaging):**
  1. Scrub local compute-host paths (`<workdir>`, `<elan>`, `lean.lock`) from the 14 affected log/record files (Finding 1) and finish redacting `<model name>` in 2 `prior_work/` files (Finding 2).
  2. Resolve the logical redundancy and `s ≤ 3` wording around `fails_mod_720_three` (Finding 3).
  3. Update the stale "fourteen theorems" module docstrings in `Challenge.lean` and `Solution.lean` (Finding 4) and re-gate before v0.2.0 Palomar packaging.

---

## What I Did Not Check

- Did not re-run `lake build`, `leanchecker`, `lake comparator`, or `con-ron`/`nanoda` locally (compute-safety rail prohibits heavy Lean builds on Mac hosts); verified Lean elaboration, kernel replay, and axiom audits via the frozen Linux compute-host gate logs (`gate/lean_gate_v2_run{1,3,4}.txt`, `gate/build_default_targets.log`) after confirming `gate/tool/lean_gate.py` and `gate/tool/lean/GateAudit.lean` match our local copies byte-for-byte.
- Did not re-execute the long C walk (`checks/e394_walk.c`) out to `s = 4·10^8` for `n = 34, 40, 41, 43, 58, 59` (not part of any Lean theorem; audited the C source for overflow/logic soundness and verified `verify.py`'s cross-check of the walk logs).
- Did not re-verify the unchanged v0.1.0 `RawThree..RawThirteen` / `Failures` proof bodies line-by-line beyond checking their inclusion in the `leanchecker` replay and axiom audit of `lean_gate_v2_run1.txt`.
