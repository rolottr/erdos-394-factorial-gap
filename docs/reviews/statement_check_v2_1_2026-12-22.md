<!--
A copy of the independent review, as delivered on 2026-12-22, with the local file-system paths, the
name of the author's compute host, private repository, branch and review-seat names, the name of the
review harness, work and session identifiers, and the model names quoted by the review's own search
patterns removed. The verdict, every finding and every number are the reviewer's; nothing else was
changed. The review was made on the corrected second revision of the anonymous review packet of
version 0.2.0: `Challenge.lean` and `comparator.json` are those of this version byte for byte.
-->

# Proof-Blind Statement-Check Delta — Erdős Problem #394 (`Erdos394Gap`, v2.1)

- **Date:** 2026-12-22
- **Reviewer:** Gemini Neon (High), proof-blind statement-check seat
- **Scope:** delta against the Round-1 v2 report (`statement_check_v2_2026-12-22.md` in this directory)
- **Proof-blind scope:** Read **only** `<scratch>/` (`Challenge.lean`, `comparator.json`, `UPSTREAM_394.lean`, `UPSTREAM_COMMIT.txt`). Did **not** read `Solution.lean`, `CLAIM.md`, any proof body, gate logs, or author summaries.
- **v2.1 stage file SHA-256 digests:**
  - `Challenge.lean`: `eba0169fc35dc46bdc2e9f497b2f01df58716f2bde04508666d1d52fd50b2efd`
  - `comparator.json`: `80d19ece7600952843c569d99a416466a3b6add892442ff869dcc728d8753984`
  - `UPSTREAM_394.lean`: `a97ef5f128a81e3e55f39a367bcff2f0c7fcbbb22f7418f085bf675815a6a0c7` (unchanged; matches `UPSTREAM_COMMIT.txt` byte-for-byte)
  - `UPSTREAM_COMMIT.txt`: `6ec1aae267da0119bb3a7728157233cd84d22a2cf9c04a7aa20ee8312a8e9978` (unchanged)

## Verdict

**`MATCH / NON-VACUOUS`**

All 31 formal theorem statements in `Challenge.lean`, all 4 definitions (`t`, `GapProperty`, `Q`, `S`), and `comparator.json` are mathematically true, non-vacuous, free of `Nat`-subtraction / off-by-one / rounding traps, and upstream-matched. Every Round-1 docstring and subsumption finding has been cleanly resolved; zero open issues remain.

---

## 1. Delta Summary (`v2` → `v2.1`)

- **Retained declarations (all 4 `def`s + 28 `theorem`s):** Verified unchanged in signature between v2 and v2.1; `t`, `GapProperty`, `factorial_gap_ten`, and the conjecture set continue to match pinned `UPSTREAM_394.lean` (`2b2948b71928c7ed08fd6f32622d83f8379fc77b`) verbatim.
- **Removed (1):** `Erdos394Gap.fails_mod_720_three` (previously flagged in Round 1 as logically subsumed by `fails_mod_120`).
- **Added (3):**
  1. `Erdos394Gap.t_values_mod_720_three`
  2. `Erdos394Gap.many_failures_below_87`
  3. `Erdos394Gap.failures_density_29_240`
- **Total compared theorems:** `29 - 1 + 3 = 31`.

---

## 2. Blind Back-Translation & Audit of the 3 New Statements

1. **`Erdos394Gap.t_values_mod_720_three`** (`Challenge.lean` lines 214–216)
   - *Lean:* `∀ n, n % 720 ∈ ({79, 223, 494, 574, 638, 718} : Finset ℕ) → t (n - 2) (n !) = 5 ∧ t (n - 3) (n !) = 6 ∧ t (n - 4) (n !) = 7`
   - *Plain English:* For every natural number $n$ with $n \bmod 720 \in \{79, 223, 494, 574, 638, 718\}$, $t_{n-2}(n!) = 5$, $t_{n-3}(n!) = 6$, and $t_{n-4}(n!) = 7$.
   - *Audit:* True, non-vacuous, and strictly stronger than the removed `fails_mod_720_three` (not subsumed by `fails_mod_120`). All 6 residues are distinct, sorted, in $[0, 719]$, and force $n \ge 79$, so $n - 2, n - 3, n - 4 \ge 75 \ge 1$ (zero `Nat` subtraction underflow; $j = 2, 3, 4 < n$). Verified $S(2,r) = S(3,r) = S(4,r) = 2$ for all 6 residues, yielding $t_{n-2}(n!) = 5, t_{n-3}(n!) = 6, t_{n-4}(n!) = 7$.

2. **`Erdos394Gap.many_failures_below_87`** (`Challenge.lean` lines 226–228)
   - *Lean:* `∀ x : ℕ, ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ 87 * (x / 720) ≤ F.card ∧ ∀ n ∈ F, ¬ GapProperty n`
   - *Plain English:* For every natural number $x$, there exists a finite set $F \subseteq \{0, 1, \dots, x - 1\}$ of cardinality at least $87 \cdot \lfloor x / 720 \rfloor$ such that every $n \in F$ fails `GapProperty n`.
   - *Audit:* True and non-vacuous. Verified exact disjointness of the three congruence families modulo 720: `fails_mod_24` (30 classes) $\sqcup$ `fails_mod_120` (36 classes) $\sqcup$ `fails_mod_720_two` (21 classes) $= 87$ classes mod 720, with minimum element $14 \ge 4$. Zero `Nat` subtraction; `x / 720` is floor division so each complete block $[720q, 720(q+1)) \subset [0, x)$ contributes 87 genuine failures (and $F = \emptyset$ handles $x < 720$).

3. **`Erdos394Gap.failures_density_29_240`** (`Challenge.lean` lines 231–233)
   - *Lean:* `∀ x : ℕ, ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ 29 * x ≤ 240 * F.card + 29 * 719 ∧ ∀ n ∈ F, ¬ GapProperty n`
   - *Plain English:* For every natural number $x$, there exists a finite set $F \subseteq \{0, 1, \dots, x - 1\}$ of natural numbers failing `GapProperty` such that $29 x \le 240 |F| + 29 \cdot 719$ (equivalently $|F| \ge \frac{29}{240}(x - 719)$, giving lower asymptotic density $\ge \frac{29}{240} = \frac{87}{720}$).
   - *Audit:* True, non-vacuous, and clean. Writing $+ 29 \cdot 719$ on the RHS avoids all `Nat` subtraction and division/rounding traps. Since $29 \cdot 720 = 20880 = 240 \cdot 87$ ($\gcd(87, 720) = 3$) and $x = 720 \lfloor x/720 \rfloor + (x \bmod 720)$ with $x \bmod 720 \le 719$, $29 x \le 240 \cdot 87 \lfloor x/720 \rfloor + 29 \cdot 719 \le 240 |F| + 29 \cdot 719$ holds for all $x \in \mathbb{N}$ (verified explicitly for $0 \le x < 3000$ and algebraically for all $x \in \mathbb{N}$). For $x \ge 720$, $29 x > 29 \cdot 719$ forces $|F| \ge \lceil \frac{29(x-719)}{240} \rceil \to \infty$.

---

## 3. Verification of Round-1 Fixes & `comparator.json`

- **Docstring Fix 1 (module header, lines 14–64):** Updated to *"thirty-one compared theorems"*, documents `Q` and `S`, lists all **31** declarations in exact declaration order across the v0.1.0 (14) and v0.2.0 (17) tables, and explicitly notes that the 3 disjoint families give `30 + 36 + 21 = 87` classes mod 720 while the 6 classes of `t_values_mod_720_three` are not counted again. **Verified.**
- **Docstring Fix 2 (`S` docstring, lines 150–152):** Updated to *"at `k = n - j` the value of `t k (n!)` is `n - k + 1` plus a shift that depends on `n` through congruences only"*. **Verified.**
- **Formatting fix (`gapProperty_iff_le_thirteen`, lines 141–143):** Stray blank line removed. **Verified.**
- **`comparator.json` audit:**
  - `challenge_module = "Challenge"`, `solution_module = "Solution"`.
  - `theorem_names`: **31** entries matching all 31 `theorem` declarations in `Challenge.lean` in **exact declaration order**, zero duplicates/omissions/extras.
  - `permitted_axioms`: `["propext", "Quot.sound", "Classical.choice"]` only.
  - No `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, or `native_decide` in `Challenge.lean`.
