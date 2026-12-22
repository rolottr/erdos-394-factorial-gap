module

public import Mathlib

/-!
# Challenge: Erdős Problem #394 — the factorial-gap property: the instances up to `n = 13`, the first failures, the tail structure, and the congruence families of failures

[Erdős Problem #394](https://www.erdosproblems.com/394) defines $t_k(n)$ as the least $m$ with
$n \mid m(m+1)\cdots(m+k-1)$ and asks, among other things, whether $t_k(n!) < t_{k-1}(n!) - 1$ holds for
all $2 \le k < n$ for infinitely many $n$ (`Erdos394.erdos_394.variants.factorial_gap_conjecture` in
[`FormalConjectures/ErdosProblems/394.lean`](https://github.com/google-deepmind/formal-conjectures/blob/2b2948b71928c7ed08fd6f32622d83f8379fc77b/FormalConjectures/ErdosProblems/394.lean)
of google-deepmind/formal-conjectures, commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b`). That conjecture is open and is **not** claimed here.

This file states the thirty-one compared theorems of the repository; each is left as a `sorry` here and
proved in `Solution.lean`. `t` is the upstream definition, copied word for word from `Erdos394Gap/Defs.lean`
(and from the upstream file, see `Pinned.lean` and `NOTICE`); `GapProperty` is copied word for word from
`Erdos394Gap/Instances.lean`; `Q` and `S` are copied word for word from `Erdos394Gap/Tail.lean`. The file
depends on Mathlib only.

The instances up to `n = 13` and the first failures (version 0.1.0):

| Declaration | Meaning |
|---|---|
| `Erdos394Gap.factorial_gap_ten` | the statement of upstream `erdos_394.variants.factorial_gap_10` (Erdős–Graham–Selfridge, `n = 10`), proved by the kernel alone |
| `Erdos394Gap.gap_three` | `GapProperty 3` |
| `Erdos394Gap.gap_four` | `GapProperty 4` |
| `Erdos394Gap.gap_five` | `GapProperty 5` |
| `Erdos394Gap.gap_seven` | `GapProperty 7` |
| `Erdos394Gap.gap_nine` | `GapProperty 9` |
| `Erdos394Gap.gap_ten` | `GapProperty 10` |
| `Erdos394Gap.gap_eleven` | `GapProperty 11` |
| `Erdos394Gap.gap_twelve` | `GapProperty 12` |
| `Erdos394Gap.gap_thirteen` | `GapProperty 13` |
| `Erdos394Gap.conjecture_subset` | `{5, 7, 9, 10, 11, 12, 13}` lies in the set of the upstream conjecture `erdos_394.variants.factorial_gap_conjecture` |
| `Erdos394Gap.not_gap_set` | `¬ GapProperty n` for `n ∈ {6, 8, 14, 15, 16, 17}` |
| `Erdos394Gap.conjecture_set_card` | the set of the upstream conjecture has at least 7 elements (`7 ≤ S.encard`) |
| `Erdos394Gap.gapProperty_iff_le_thirteen` | for every `n ≤ 13`: `GapProperty n` iff `n ∈ {0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13}` |

For `n = 0, 1, 2` the property holds vacuously (there is no `k` with `2 ≤ k < n`); the non-vacuous
instances proved here are `n = 3, 4, 5, 7, 9, 10, 11, 12, 13`. The first failures are `n = 6, 8, 14, 15, 16, 17`.

The tail structure for every `n`, and the congruence families of failures (version 0.2.0):

| Declaration | Meaning |
|---|---|
| `Erdos394Gap.t_top_two` | `t (n - 1) (n!) = 2` for `n ≥ 2` |
| `Erdos394Gap.t_tail_formula` | `t (n - j) (n!) = j + 1 + S j n` for `1 ≤ j < n` |
| `Erdos394Gap.t_strict_decrease` | `t (k+1) (n!) + 1 ≤ t k (n!)`: at `n!` the values strictly decrease in `k` |
| `Erdos394Gap.gap_iff_S_strict` | the property holds iff `S j n < S (j + 1) n` for all `2 ≤ j` with `j + 2 ≤ n` |
| `Erdos394Gap.fails_iff_S_eq` | the inequality fails at `k = n - j` iff `S j n = S (j + 1) n` (a drop of exactly `1`) |
| `Erdos394Gap.two_mul_le_t` | the property forces `2 * j ≤ t (n - j) (n!)` |
| `Erdos394Gap.t_sub_two_eq_four_iff` | for `n ≥ 5`: `t (n - 2) (n!) = 4` iff `n % 6 = 5` |
| `Erdos394Gap.t_sub_two_eq_five_iff` | for `n ≥ 5`: `t (n - 2) (n!) = 5` iff `n % 24 ∈ {7, 14, 22}` |
| `Erdos394Gap.fails_mod_24` | `n % 24 = 23` fails |
| `Erdos394Gap.t_values_mod_24` | there `t (n - 2) (n!) = 4` and `t (n - 3) (n!) = 5` |
| `Erdos394Gap.fails_mod_120` | `n % 120 ∈ {14, 38, 79, 94, 103, 118}` fails |
| `Erdos394Gap.fails_mod_720_two` | 21 further classes modulo 720 fail |
| `Erdos394Gap.t_values_mod_720_three` | for `n % 720 ∈ {79, 223, 494, 574, 638, 718}` (classes already in `fails_mod_120`): `t (n - 2) (n!) = 5`, `t (n - 3) (n!) = 6` and `t (n - 4) (n!) = 7` |
| `Erdos394Gap.failures_infinite` | `{n | ¬ GapProperty n}` is infinite |
| `Erdos394Gap.many_failures_below` | below every `x` there are at least `x / 24` failures |
| `Erdos394Gap.many_failures_below_87` | below every `x` there are at least `87 * (x / 720)` failures |
| `Erdos394Gap.failures_density_29_240` | the failures have lower density at least `29 / 240`: below every `x` a set `F` of failures with `29 * x ≤ 240 * F.card + 29 * 719` |

The three families `fails_mod_24`, `fails_mod_120` and `fails_mod_720_two` are disjoint as classes modulo
720 (30 + 36 + 21 = 87). The six classes of `t_values_mod_720_three` are those of `fails_mod_120` reduced
modulo 120; they are not counted again.
-/

@[expose] public section

namespace Erdos394Gap

open Nat Finset
open scoped Asymptotics Topology Nat

-- `t`: copied word for word from `Erdos394Gap/Defs.lean`, which copies the upstream definition.
/--
Let $t_k(n)$ denote the least $m$ such that $n\mid m(m+1)(m+2)\cdots (m+k-1).$
-/
noncomputable def t (k n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range k, (m + i) }


-- `GapProperty`: copied word for word from `Erdos394Gap/Instances.lean`.
/-- The property of `n` that `Erdos394.erdos_394.variants.factorial_gap_conjecture` asserts for
infinitely many `n`. -/
def GapProperty (n : ℕ) : Prop :=
  ∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1


/-! ## The statements, copied word for word from `Erdos394Gap/Instances.lean` (backing names `*_thm`) -/
/-- The statement of `factorial_gap_ten_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem factorial_gap_ten : ∀ k, 2 ≤ k → k < 10 →
    t k (10 !) < t (k - 1) (10 !) - 1 := by
  sorry

/-- The statement of `gap_three_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem gap_three : GapProperty 3 := by
  sorry

/-- The statement of `gap_four_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem gap_four : GapProperty 4 := by
  sorry

/-- The statement of `gap_five_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem gap_five : GapProperty 5 := by
  sorry

/-- The statement of `gap_seven_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem gap_seven : GapProperty 7 := by
  sorry

/-- The statement of `gap_nine_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem gap_nine : GapProperty 9 := by
  sorry

/-- The statement of `gap_ten_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem gap_ten : GapProperty 10 := by
  sorry

/-- The statement of `gap_eleven_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem gap_eleven : GapProperty 11 := by
  sorry

/-- The statement of `gap_twelve_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem gap_twelve : GapProperty 12 := by
  sorry

/-- The statement of `gap_thirteen_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem gap_thirteen : GapProperty 13 := by
  sorry

/-- The statement of `conjecture_subset_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem conjecture_subset : (({5, 7, 9, 10, 11, 12, 13} : Finset ℕ) : Set ℕ) ⊆
    {n : ℕ | ∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1} := by
  sorry

/-- The statement of `not_gap_set_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem not_gap_set : ∀ n ∈ ({6, 8, 14, 15, 16, 17} : Finset ℕ), ¬ GapProperty n := by
  sorry

/-- The statement of `conjecture_set_card_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem conjecture_set_card : 7 ≤ ({n : ℕ | ∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1} : Set ℕ).encard := by
  sorry

/-- The statement of `gapProperty_iff_le_thirteen_thm` (`Erdos394Gap/Instances.lean`), copied word for word. -/
theorem gapProperty_iff_le_thirteen (n : ℕ) (hn : n ≤ 13) :
    GapProperty n ↔ n ∈ ({0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13} : Finset ℕ) := by
  sorry

-- `Q`, `S`: copied word for word from `Erdos394Gap/Tail.lean`.
/-- `Q s n = (n+1)(n+2) ⋯ (n+s)`: the `s` integers after `n`. -/
def Q (s n : ℕ) : ℕ := ∏ i ∈ range s, (n + 1 + i)

/-- **The tail formula.** For `1 ≤ j < n`, `t (n - j) (n!) = j + 1 + S j n`, where `S j n` is the least
`s` with `(j + s)! ∣ Q s n`: at `k = n - j` the value of `t k (n!)` is `n - k + 1` plus a shift that
depends on `n` through congruences only. -/
noncomputable def S (j n : ℕ) : ℕ := sInf { s : ℕ | (j + s)! ∣ Q s n }


/-! ## The statements of v0.2.0, copied word for word from `Erdos394Gap/Structure.lean` (backing names `*_thm`) -/
/-- The statement of `t_top_two_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem t_top_two : ∀ n, 2 ≤ n → t (n - 1) (n !) = 2 := by
  sorry

/-- The statement of `t_tail_formula_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem t_tail_formula : ∀ n j, 1 ≤ j → j < n → t (n - j) (n !) = j + 1 + S j n := by
  sorry

/-- The statement of `t_strict_decrease_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem t_strict_decrease : ∀ n k, 1 ≤ k → k + 1 < n → t (k + 1) (n !) + 1 ≤ t k (n !) := by
  sorry

/-- The statement of `gap_iff_S_strict_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem gap_iff_S_strict : ∀ n, GapProperty n ↔ ∀ j, 2 ≤ j → j + 2 ≤ n → S j n < S (j + 1) n := by
  sorry

/-- The statement of `fails_iff_S_eq_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem fails_iff_S_eq : ∀ n j, 2 ≤ j → j + 2 ≤ n →
    (¬ t (n - j) (n !) < t (n - j - 1) (n !) - 1 ↔ S j n = S (j + 1) n) := by
  sorry

/-- The statement of `two_mul_le_t_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem two_mul_le_t : ∀ n, GapProperty n → ∀ j, 2 ≤ j → j + 2 ≤ n → 2 * j ≤ t (n - j) (n !) := by
  sorry

/-- The statement of `t_sub_two_eq_four_iff_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem t_sub_two_eq_four_iff : ∀ n, 5 ≤ n → (t (n - 2) (n !) = 4 ↔ n % 6 = 5) := by
  sorry

/-- The statement of `t_sub_two_eq_five_iff_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem t_sub_two_eq_five_iff : ∀ n, 5 ≤ n →
    (t (n - 2) (n !) = 5 ↔ n % 24 ∈ ({7, 14, 22} : Finset ℕ)) := by
  sorry

/-- The statement of `fails_mod_24_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem fails_mod_24 : ∀ n, n % 24 = 23 → ¬ GapProperty n := by
  sorry

/-- The statement of `t_values_mod_24_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem t_values_mod_24 : ∀ n, n % 24 = 23 → t (n - 2) (n !) = 4 ∧ t (n - 3) (n !) = 5 := by
  sorry

/-- The statement of `fails_mod_120_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem fails_mod_120 : ∀ n, n % 120 ∈ ({14, 38, 79, 94, 103, 118} : Finset ℕ) → ¬ GapProperty n := by
  sorry

/-- The statement of `fails_mod_720_two_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem fails_mod_720_two : ∀ n, n % 720 ∈ ({69, 78, 87, 133, 159, 213, 222, 277, 303, 349, 357,
    429, 447, 493, 519, 573, 637, 654, 663, 709, 717} : Finset ℕ) → ¬ GapProperty n := by
  sorry

/-- The statement of `t_values_mod_720_three_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem t_values_mod_720_three : ∀ n, n % 720 ∈ ({79, 223, 494, 574, 638, 718} : Finset ℕ) →
    t (n - 2) (n !) = 5 ∧ t (n - 3) (n !) = 6 ∧ t (n - 4) (n !) = 7 := by
  sorry

/-- The statement of `failures_infinite_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem failures_infinite : {n : ℕ | ¬ GapProperty n}.Infinite := by
  sorry

/-- The statement of `many_failures_below_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem many_failures_below : ∀ x : ℕ, ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ x / 24 ≤ F.card ∧
    ∀ n ∈ F, ¬ GapProperty n := by
  sorry

/-- The statement of `many_failures_below_87_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem many_failures_below_87 : ∀ x : ℕ, ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ 87 * (x / 720) ≤ F.card ∧
    ∀ n ∈ F, ¬ GapProperty n := by
  sorry

/-- The statement of `failures_density_29_240_thm` (`Erdos394Gap/Structure.lean`), copied word for word. -/
theorem failures_density_29_240 : ∀ x : ℕ, ∃ F : Finset ℕ, F ⊆ Finset.range x ∧
    29 * x ≤ 240 * F.card + 29 * 719 ∧ ∀ n ∈ F, ¬ GapProperty n := by
  sorry

end Erdos394Gap

end
