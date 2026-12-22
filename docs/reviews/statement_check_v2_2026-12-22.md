<!--
A copy of the independent review, as delivered on 2026-12-22, with the local file-system paths, the
name of the author's compute host, private repository, branch and review-seat names, the name of the
review harness, work and session identifiers, and the model names quoted by the review's own search
patterns removed. The verdict, every finding and every number are the reviewer's; nothing else was
changed. The review was made on the first revision of the anonymous review packet of version 0.2.0;
the statements were checked again on the corrected second revision, whose `Challenge.lean` and
`comparator.json` are those of this version byte for byte.
-->

# Proof-Blind Statement Check — Erdős Problem #394 (`Erdos394Gap`, v2)

- **Date:** 2026-12-22
- **Reviewer:** Gemini Neon (High), proof-blind statement-check seat
- **Proof-blind scope:** Read **only** `<scratch>/` (`Challenge.lean`, `comparator.json`, `UPSTREAM_394.lean`, `UPSTREAM_COMMIT.txt`) plus process docs (the statement-check and gate procedures of the review workflow). Did **not** read `Solution.lean`, `CLAIM.md`, any proof body, gate logs, or author summaries.
- **Stage file SHA-256 digests:**
  - `Challenge.lean`: `88b819f2caf97653a813ac64756c72f0234375d472a58f81ad79e7fdbe557fe6`
  - `comparator.json`: `05d251b79f1f26744033a114aad17559c9ba4a4b39cfd5470b15ed288cc29d09`
  - `UPSTREAM_394.lean`: `a97ef5f128a81e3e55f39a367bcff2f0c7fcbbb22f7418f085bf675815a6a0c7` (matches `UPSTREAM_COMMIT.txt` byte-for-byte)
  - `UPSTREAM_COMMIT.txt`: `6ec1aae267da0119bb3a7728157233cd84d22a2cf9c04a7aa20ee8312a8e9978`
- **Upstream pin:** `google-deepmind/formal-conjectures` commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b`, file `FormalConjectures/ErdosProblems/394.lean`
- **Fidelity label:** `upstream-text-checked` by Gemini Neon (High) on the proof-blind stage (kernel-bridge compilation was outside this proof-blind scope)

## Verdict

**`MATCH / NON-VACUOUS`**

Every formal definition (`t`, `GapProperty`, `Q`, `S`), every one of the 29 Lean theorem statements in `Challenge.lean`, and the `comparator.json` manifest are mathematically true, non-vacuous, free of off-by-one / `Nat`-subtraction / `Set.ncard` traps, and match pinned `UPSTREAM_394.lean` verbatim where they correspond to upstream declarations.

**Non-blocking editorial & structural findings to note before release:**
1. **Stale module docstring in `Challenge.lean` (lines 13–32):** Still says *"This file states the fourteen compared theorems of the repository"* and lists only the 14 v0.1.0 theorems in its table (omitting `Q`, `S`, and the 15 v0.2.0 theorems).
2. **Inaccurate prose in `S` docstring (`Challenge.lean`, line 118):** States *"the value of `t k (n!)` near the end of the row is `k` plus a shift"*, whereas the formula immediately preceding it (`t (n - j) (n!) = j + 1 + S j n` with `k = n - j`) is `(n - k) + 1 + S (n - k) n` — i.e., `j + 1` (equivalently `n - k + 1`) plus a shift, not `k` plus a shift.
3. **Minor formatting (`Challenge.lean`, line 109):** Stray blank line inside the signature of `gapProperty_iff_le_thirteen`.
4. **Logical subsumption / density-accounting caution on `fails_mod_720_three`:** All 6 residues in `{79, 223, 494, 574, 638, 718} (mod 720)` reduce modulo 120 into `{14, 38, 79, 94, 103, 118}` (`79, 103, 14, 94, 38, 118`), because $720 \mid (n+1)(n+2)$ and $24 \nmid (n+1)$ algebraically forces $6 \nmid (n+1)$ and hence $S(2,n) = S(3,n) = S(4,n) = 2$. Thus `fails_mod_720_three` is **true and non-vacuous**, but as a `¬ GapProperty n` statement it is logically subsumed by `fails_mod_120` and adds **0 new failing residue classes mod 720** (union of all four congruence families is $30 + 36 + 21 = 87/720$, not $93/720$). Downstream prose must not double-count these 6 classes; if a $j=3$-distinct statement is desired, its conclusion would need to assert $S(3, n) = S(4, n) = 2$ (or $t_{n-3}(n!) = 6 \land t_{n-4}(n!) = 7$).

---

## 1. Word-for-Word Upstream Comparison (`Challenge.lean` vs `UPSTREAM_394.lean`)

| Item | `UPSTREAM_394.lean` (`Erdos394`) | `Challenge.lean` (`Erdos394Gap`) | Comparison |
|---|---|---|---|
| `t` | `noncomputable def t (k n : ℕ) : ℕ := sInf { m : ℕ \| 0 < m ∧ n ∣ ∏ i ∈ range k, (m + i) }` | `noncomputable def t (k n : ℕ) : ℕ := sInf { m : ℕ \| 0 < m ∧ n ∣ ∏ i ∈ range k, (m + i) }` | **Exact byte-for-byte match.** |
| `factorial_gap_10` / `factorial_gap_ten` | `∀ (k : ℕ), 2 ≤ k → k < 10 → t k (10 !) < t (k - 1) (10 !) - 1` | `∀ k, 2 ≤ k → k < 10 → t k (10 !) < t (k - 1) (10 !) - 1` | **Exact type match.** (`k` elaborates to explicit `(k : ℕ)` from `t k (10 !)`.) |
| `factorial_gap_conjecture` set predicate / `GapProperty` | `{ n : ℕ \| ∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1 }` | `GapProperty n := ∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1` (and the set appears verbatim in `conjecture_subset` and `conjecture_set_card`) | **Exact token-for-token match.** |

- **Catalogue / ErGr80 prose note:** `UPSTREAM_394.lean` line 122 quotes ErGr80 prose as "$1 \le k < n$" (which would invoke undefined $t_0(n!)$ at $k=1$), whereas the upstream Lean declaration correctly restricts to `2 ≤ k → k < n`. `Challenge.lean` matches the upstream Lean declaration verbatim.
- **No false claim of solving the open conjecture:** `Challenge.lean` explicitly states that `erdos_394.variants.factorial_gap_conjecture` is open and not claimed; it proves finite instances, non-instances, lower cardinality bound `7 ≤ S.encard`, and tail/failure-family theorems.

---

## 2. Trap, Edge-Case & Vacuity Audit

### 2.1 `Nat` subtraction traps
- **`t k (n !) < t (k - 1) (n !) - 1`:** In Lean `ℕ`, `a < b - 1` is equivalent to `a + 1 < b` (i.e. `a + 2 ≤ b`) for **all** `a, b : ℕ`, including `b = 0` and `b = 1` (since `a < 0` and `a + 1 < 0, 1` are all `False`). Moreover, under `2 ≤ k < n`, `t (k - 1) (n!) ≥ 3`, so no underflow occurs anyway. **Safe.**
- **`k - 1` in `GapProperty` / `factorial_gap_ten`:** Guarded by `2 ≤ k`, so `k - 1 ≥ 1`; `t 0 _` is never evaluated. **Safe.**
- **`n - 1` in `t_top_two`:** Guarded by `2 ≤ n`, so `n - 1 ≥ 1`. **Safe.**
- **`n - j` in `t_tail_formula`, `two_mul_le_t`:** Guarded by `j < n` (or `j + 2 ≤ n`), so `n - j ≥ 1` (or `≥ 2`). **Safe.**
- **`n - j - 1` and `t (n - j - 1) (n !) - 1` in `fails_iff_S_eq`:** Guarded by `2 ≤ j` and `j + 2 ≤ n`, so `(n - j) - 1 = n - (j + 1) ≥ 1`, and `t (n - j - 1) (n!) = j + 2 + S (j + 1) n ≥ 4`, so neither subtraction underflows. Operator precedence `¬ t (n - j) (n !) < t (n - j - 1) (n !) - 1 ↔ S j n = S (j + 1) n` parses as `(¬ (a < b - 1)) ↔ (c = d)`. **Safe.**
- **`n - 2` in `t_sub_two_eq_four_iff`, `t_sub_two_eq_five_iff`:** Guarded by `5 ≤ n`, so `n - 2 ≥ 3`. **Safe.**
- **`n - 2`, `n - 3` in `t_values_mod_24`:** Guarded by `n % 24 = 23`, which forces `n ≥ 23`, so `n - 2 ≥ 21` and `n - 3 ≥ 20`. **Safe.**

### 2.2 `Nat.sInf` empty-set traps
- **`t k n`:** When `k ≥ 1` and `n ≥ 1`, `m = n` witnesses `0 < n ∧ n ∣ ∏_{i=0}^{k-1} (n + i)` (the `i = 0` factor is `n`), so the set is nonempty and `t k n` is the genuine least positive integer $m$. Every theorem evaluates `t` only at `k ≥ 1` and `n! ≥ 1`. **Safe.**
- **`S j n`:** For $j < n$, since $Q(s, n) = (n + s)!/n!$, $(j + s)! \mid Q(s, n) \iff (j + s)! n! \mid (n + s)! \iff n! \mid \prod_{i=0}^{n-j-1}(j + 1 + s + i)$. Choosing $s = n! - j - 1 \ge 0$ (valid for $j < n$ since $n \ge 2 \implies n! \ge n \ge j + 1$, and $s = 0$ for $j = 0$) gives a witness, so the set is nonempty whenever $j < n$. (For $j \ge n \ge 2$, the set is empty and `Nat.sInf` returns `0`.) Every theorem invoking `S` guarantees `j < n` (and `j + 1 < n` whenever `S (j + 1) n` is invoked, via `j + 2 ≤ n`). **Safe.**

### 2.3 `Set.encard` vs `Set.ncard` trap
- `conjecture_set_card` uses `Set.encard` (`ℕ∞`), not `Set.ncard`. If the conjecture set is infinite, its `encard` is `⊤` and `7 ≤ ⊤` holds; if finite, `encard` equals its finite cardinality ($\ge 12 \ge 7$). Avoids the Mathlib `Set.ncard` trap where `S.ncard = 0` for infinite sets. **Safe.**

### 2.4 Congruence residue sets & minimum-$n$ boundary audit
Exhaustively checked all residues modulo 6, 24, 120, and 720 via exact integer arithmetic:
- `t_sub_two_eq_four_iff`: $\{r \bmod 6 : 6 \mid (r + 1)\} = \{5\}$. Exact.
- `t_sub_two_eq_five_iff`: $\{r \bmod 24 : 6 \nmid (r+1) \land 24 \mid (r+1)(r+2)\} = \{7, 14, 22\}$. Exact.
- `fails_mod_24` & `t_values_mod_24`: $\{r \bmod 24 : 24 \mid (r+1)\} = \{23\}$, giving $S(2,n)=S(3,n)=1$, $t_{n-2}(n!)=4$, $t_{n-3}(n!)=5$. Min $n = 23 \ge 4$. Exact.
- `fails_mod_120`: $\{r \bmod 120 : S(2,r) = S(3,r) = 2\} = \{14, 38, 79, 94, 103, 118\}$ (6 classes = 36 classes mod 720, disjoint from `fails_mod_24`). All residues strictly in `[0, 119]`, sorted, distinct; min $n = 14 \ge 4$. Exact.
- `fails_mod_720_two`: $\{r \bmod 720 : S(2,r) = S(3,r) = 3\} = \{69, 78, 87, 133, 159, 213, 222, 277, 303, 349, 357, 429, 447, 493, 519, 573, 637, 654, 663, 709, 717\}$ (21 classes mod 720, disjoint from `fails_mod_24` and `fails_mod_120`). All residues strictly in `[0, 719]`, sorted, distinct; min $n = 69 \ge 4$. Exact.
- `fails_mod_720_three`: $\{r \bmod 720 : S(3,r) = S(4,r) = 2\} = \{79, 223, 494, 574, 638, 718\}$ (6 classes mod 720, min $n = 79 \ge 5$). All residues strictly in `[0, 719]`, sorted, distinct. **Subsumption finding:** Every residue $r$ here reduces mod 120 into `fails_mod_120` ($79 \mapsto 79$, $223 \mapsto 103$, $494 \mapsto 14$, $574 \mapsto 94$, $638 \mapsto 38$, $718 \mapsto 118$), and satisfies $S(2,r) = S(3,r) = S(4,r) = 2$. Proof: if $6 \mid (r+1)$ while $720 = 16 \cdot 9 \cdot 5 \mid (r+1)(r+2)$, then $\gcd(r+1, r+2) = 1$ forces $16 \cdot 9 = 144 \mid (r+1)$, contradicting $24 \nmid (r+1)$; hence $6 \nmid (r+1)$ and $120 \mid (r+1)(r+2)$ hold automatically. Therefore the union of all four families has cardinality $30 + 36 + 21 = 87$ mod 720 ($29/240 \approx 12.08\%$), not $93/720$.

---

## 3. Blind Back-Translation of All 4 Definitions

1. **`Erdos394Gap.t (k n : ℕ) : ℕ`**
   - *Lean:* `sInf { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range k, (m + i) }`
   - *Plain English:* For natural numbers $k, n$, the infimum in $\mathbb{N}$ (`0` if empty, otherwise the least element) of the set of positive integers $m \ge 1$ such that $n$ divides the product of $k$ consecutive integers $m(m+1)\cdots(m+k-1)$ (empty product $1$ when $k=0$).
   - *Checks:* $t_1(n) = n$ for $n \ge 1$; $t_2(6) = 2$; $t_9(10!) = 2$; $t_8(10!) = 9$.

2. **`Erdos394Gap.GapProperty (n : ℕ) : Prop`**
   - *Lean:* `∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1`
   - *Plain English:* For every natural number $k$ with $2 \le k < n$, $t_k(n!) < t_{k-1}(n!) - 1$ (equivalently, $t_{k-1}(n!) - t_k(n!) \ge 2$).
   - *Vacuity note:* Vacuously true for $n \in \{0, 1, 2\}$ because $\{k \in \mathbb{N} : 2 \le k < n\} = \emptyset$. Non-vacuous for all $n \ge 3$. Explicitly documented in `Challenge.lean`.

3. **`Erdos394Gap.Q (s n : ℕ) : ℕ`**
   - *Lean:* `∏ i ∈ range s, (n + 1 + i)`
   - *Plain English:* The product of the $s$ consecutive positive integers starting at $n+1$: $(n+1)(n+2)\cdots(n+s) = (n+s)!/n!$ (equal to $1$ when $s = 0$).

4. **`Erdos394Gap.S (j n : ℕ) : ℕ`**
   - *Lean:* `sInf { s : ℕ | (j + s)! ∣ Q s n }`
   - *Plain English:* The infimum in $\mathbb{N}$ of the set of natural numbers $s \ge 0$ such that $(j + s)!$ divides $(n+1)(n+2)\cdots(n+s)$ (returns `0` if empty, which occurs for $j \ge n \ge 2$; nonempty for all $j < n$).
   - *Checks:* $S(1, n) = 0$ for all $n$; $S(2, 5) = 1$; $S(2, 6) = S(3, 6) = 4$; $S(2, 7) = 2$.

---

## 4. Blind Back-Translation & Verification of All 29 Theorems

| # | Theorem | Plain-English Statement (every quantifier & hypothesis) | Truth / Non-Vacuity / Witness Check |
|---|---|---|---|
| 1 | `factorial_gap_ten` | For every $k \in \mathbb{N}$ with $2 \le k < 10$, $t_k(10!) < t_{k-1}(10!) - 1$. | True, non-vacuous ($k \in \{2,\dots,9\}$). Exact match to upstream `erdos_394.variants.factorial_gap_10`. Verified $t_1\dots t_9 = 3628800, 512000, 6398, 5373, 348, 160, 30, 9, 2$. |
| 2 | `gap_three` | `GapProperty 3` holds (for all $2 \le k < 3$, i.e. $k=2$, $t_2(3!) < t_1(3!) - 1$). | True, non-vacuous ($k=2$: $2 < 6 - 1$). |
| 3 | `gap_four` | `GapProperty 4` holds (for $k \in \{2,3\}$, $t_k(4!) < t_{k-1}(4!) - 1$). | True, non-vacuous ($t_1,t_2,t_3 = 24, 8, 2$). |
| 4 | `gap_five` | `GapProperty 5` holds (for $k \in \{2,3,4\}$). | True, non-vacuous ($t_1\dots t_4 = 120, 15, 4, 2$). |
| 5 | `gap_seven` | `GapProperty 7` holds (for $k \in \{2,\dots,6\}$). | True, non-vacuous ($t_1\dots t_6 = 5040, 224, 54, 7, 5, 2$). |
| 6 | `gap_nine` | `GapProperty 9` holds (for $k \in \{2,\dots,8\}$). | True, non-vacuous ($t_1\dots t_8 = 362880, 58239, 3968, 189, 80, 27, 6, 2$). |
| 7 | `gap_ten` | `GapProperty 10` holds (for $k \in \{2,\dots,9\}$). | True, non-vacuous; defeq to `factorial_gap_ten`. |
| 8 | `gap_eleven` | `GapProperty 11` holds (for $k \in \{2,\dots,10\}$). | True, non-vacuous ($t_1\dots t_{10} = 39916800, 3628800, 246400, 8448, 348, 160, 30, 9, 4, 2$). |
| 9 | `gap_twelve` | `GapProperty 12` holds (for $k \in \{2,\dots,11\}$). | True, non-vacuous ($t_1\dots t_{11} = 479001600, 20916224, 344574, 180222, 6398, 1535, 890, 128, 48, 15, 2$). |
| 10 | `gap_thirteen` | `GapProperty 13` holds (for $k \in \{2,\dots,12\}$). | True, non-vacuous ($t_1\dots t_{12} = 6227020800, 193356800, 2253823, 885247, 15872, 4860, 1023, 128, 48, 24, 6, 2$). |
| 11 | `conjecture_subset` | The set $\{5, 7, 9, 10, 11, 12, 13\}$ is a subset of $\{n \in \mathbb{N} \mid \forall k, 2 \le k < n \implies t_k(n!) < t_{k-1}(n!) - 1\}$. | True, non-vacuous (all 7 elements $\ge 5$). RHS set matches upstream `factorial_gap_conjecture` verbatim. |
| 12 | `not_gap_set` | For every $n \in \{6, 8, 14, 15, 16, 17\}$, `GapProperty n` fails. | True, non-vacuous. Verified failing $(k, t_k, t_{k-1})$: $n=6: (4,7,8)$; $n=8: (6,11,12)$; $n=14: (12,5,6)$; $n=15: (8,15869,15870)$; $n=16: (14,19,20)$; $n=17: (14,23,24)$. |
| 13 | `conjecture_set_card` | The extended cardinality (`Set.encard`) of $\{n \in \mathbb{N} \mid \forall k, 2 \le k < n \implies t_k(n!) < t_{k-1}(n!) - 1\}$ is $\ge 7$. | True, non-vacuous (witnessed by `conjecture_subset`), avoids `Set.ncard` infinite-set trap. |
| 14 | `gapProperty_iff_le_thirteen` | For every $n \in \mathbb{N}$ with $n \le 13$, `GapProperty n` holds iff $n \in \{0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13\}$. | True, complete classification for $n \le 13$ (accurately includes vacuous $0,1,2$; excludes $6, 8$). |
| 15 | `t_top_two` | For every $n \in \mathbb{N}$ with $n \ge 2$, $t_{n-1}(n!) = 2$. | True, non-vacuous ($m=1$ gives $(n-1)! < n!$; $m=2$ gives $n!$). |
| 16 | `t_tail_formula` | For all $n, j \in \mathbb{N}$ with $1 \le j < n$, $t_{n-j}(n!) = j + 1 + S(j, n)$. | True, non-vacuous ($1 \le j < n$ ensures $n - j \ge 1$ and nonemptiness of $S(j,n)$). |
| 17 | `t_strict_decrease` | For all $n, k \in \mathbb{N}$ with $1 \le k$ and $k + 1 < n$, $t_{k+1}(n!) + 1 \le t_k(n!)$. | True, non-vacuous (all $n \ge 3$, $1 \le k \le n - 2$). |
| 18 | `gap_iff_S_strict` | For every $n \in \mathbb{N}$, `GapProperty n` holds iff for every $j \in \mathbb{N}$ with $2 \le j$ and $j + 2 \le n$, $S(j, n) < S(j + 1, n)$. | True for all $n \in \mathbb{N}$ including $n \in \{0,1,2,3\}$ (since $S(1,n)=0 < 1 \le S(2,n)$ makes the $j=1$ step automatic for $n \ge 3$). |
| 19 | `fails_iff_S_eq` | For all $n, j \in \mathbb{N}$ with $2 \le j$ and $j + 2 \le n$, $\neg(t_{n-j}(n!) < t_{n-j-1}(n!) - 1) \iff S(j, n) = S(j + 1, n)$. | True, non-vacuous ($S(j,n) \le S(j+1,n)$ always; no `Nat` subtraction underflow). |
| 20 | `two_mul_le_t` | For every $n \in \mathbb{N}$ with `GapProperty n` and every $j \in \mathbb{N}$ with $2 \le j$ and $j + 2 \le n$, $2j \le t_{n-j}(n!)$. | True, non-vacuous (hypotheses satisfied e.g. at $n=5, j=2$ where equality $4 = t_3(5!)$ holds). |
| 21 | `t_sub_two_eq_four_iff` | For every $n \in \mathbb{N}$ with $n \ge 5$, $t_{n-2}(n!) = 4 \iff n \equiv 5 \pmod 6$. | True, non-vacuous in both truth values ($n=5$ True, $n=6$ False). |
| 22 | `t_sub_two_eq_five_iff` | For every $n \in \mathbb{N}$ with $n \ge 5$, $t_{n-2}(n!) = 5 \iff n \bmod 24 \in \{7, 14, 22\}$. | True, non-vacuous in both truth values ($n=7$ True, $n=5$ False). |
| 23 | `fails_mod_24` | For every $n \in \mathbb{N}$ with $n \equiv 23 \pmod{24}$, `¬ GapProperty n`. | True, non-vacuous (min $n = 23 \ge 4$; $S(2,n)=S(3,n)=1$). |
| 24 | `t_values_mod_24` | For every $n \in \mathbb{N}$ with $n \equiv 23 \pmod{24}$, $t_{n-2}(n!) = 4 \land t_{n-3}(n!) = 5$. | True, non-vacuous ($n \ge 23$ ensures $n-2, n-3 \ge 20$). |
| 25 | `fails_mod_120` | For every $n \in \mathbb{N}$ with $n \bmod 120 \in \{14, 38, 79, 94, 103, 118\}$, `¬ GapProperty n`. | True, non-vacuous (min $n = 14 \ge 4$; exact set of $S(2,n)=S(3,n)=2$). |
| 26 | `fails_mod_720_two` | For every $n \in \mathbb{N}$ with $n \bmod 720 \in \{69, 78, 87, 133, 159, 213, 222, 277, 303, 349, 357, 429, 447, 493, 519, 573, 637, 654, 663, 709, 717\}$, `¬ GapProperty n`. | True, non-vacuous (min $n = 69 \ge 4$; exact set of 21 residues with $S(2,n)=S(3,n)=3$). |
| 27 | `fails_mod_720_three` | For every $n \in \mathbb{N}$ with $n \bmod 720 \in \{79, 223, 494, 574, 638, 718\}$, `¬ GapProperty n`. | True, non-vacuous (min $n = 79 \ge 5$; exact set of 6 residues with $S(3,n)=S(4,n)=2$). **Note:** Logically subsumed by `fails_mod_120` (all 6 residues also satisfy $S(2,n)=S(3,n)=2$); do not double-count in density claims. |
| 28 | `failures_infinite` | The set $\{n \in \mathbb{N} \mid \neg \text{GapProperty } n\}$ is infinite (`Set.Infinite`). | True, non-vacuous (standard `Set.Infinite`, e.g. from `fails_mod_24`). |
| 29 | `many_failures_below` | For every $x \in \mathbb{N}$, there exists a finite set $F \subseteq \{0, 1, \dots, x-1\}$ (`Finset.range x`) with $\lfloor x / 24 \rfloor \le |F|$ such that every $n \in F$ satisfies `¬ GapProperty n`. | True, non-vacuous (holds for all $x \in \mathbb{N}$ including $x=0$; witnessed by $\{24k+23 \mid k < \lfloor x/24 \rfloor\}$; no `liminf` trap). |

---

## 5. `comparator.json` Audit

- **`challenge_module`:** `"Challenge"`
- **`solution_module`:** `"Solution"`
- **`theorem_names`:** Exactly **29** entries, matching all 29 `theorem` declarations in `Challenge.lean` (under namespace `Erdos394Gap`) in **exact declaration order**, with zero duplicates, zero omissions, and zero extras.
- **`permitted_axioms`:** `["propext", "Quot.sound", "Classical.choice"]` — strictly standard Lean axioms only (no `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms).
- **Challenge hygiene:** `Challenge.lean` contains only the 4 `def`s (`t`, `GapProperty`, `Q`, `S`) and 29 `theorem`s (each `:= by sorry`), with no `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, or `native_decide` declarations.
