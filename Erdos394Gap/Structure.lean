module
public import Erdos394Gap.Instances
public import Erdos394Gap.Density
public import Mathlib

/-!
# The structural results in terms of `GapProperty`

`Erdos394Gap/Tail.lean`, `Families.lean` and `Density.lean` prove the structural results from the
definition of `t` alone, writing the property out. This file restates them with `GapProperty` (the
body of the set of `Erdos394.erdos_394.variants.factorial_gap_conjecture`, defined in
`Erdos394Gap/Instances.lean`). The theorems carry their `*_thm` backing names; `Solution.lean`
declares them with their public names.

* `t_top_two_thm`: `t (n - 1) (n!) = 2` for `2 ≤ n`.
* `t_tail_formula_thm`: `t (n - j) (n!) = j + 1 + S j n` for `1 ≤ j < n`.
* `t_strict_decrease_thm`: `t (k+1) (n!) + 1 ≤ t k (n!)`: at `n!` the values strictly decrease in `k`.
* `gap_iff_S_strict_thm`, `fails_iff_S_eq_thm`: the property holds iff `S j n` is strictly increasing
  in `j`; it fails at `k = n - j` iff `S j n = S (j+1) n` (a drop of exactly `1`).
* `two_mul_le_t_thm`: the property forces `2 * j ≤ t (n - j) (n!)`.
* `t_sub_two_eq_four_iff_thm`, `t_sub_two_eq_five_iff_thm`: exact values of `t (n - 2) (n!)`.
* `fails_mod_24_thm` (with `t_values_mod_24_thm`), `fails_mod_120_thm`, `fails_mod_720_two_thm`:
  infinite congruence families of failures, 87 classes modulo 720 in total.
* `t_values_mod_720_three_thm`: on six classes modulo 720 that already fail through `fails_mod_120_thm`,
  three consecutive values of the row are `5`, `6`, `7`.
* `failures_infinite_thm`, `many_failures_below_thm`: at least `x / 24` failures below `x`.
* `many_failures_below_87_thm`, `failures_density_29_240_thm`: at least `87 * (x / 720)` failures below
  `x`: the failures have lower density at least `87 / 720 = 29 / 240`.
-/

@[expose] public section

namespace Erdos394Gap

open Nat Finset

/-- `t (n - 1) (n!) = 2` for every `n ≥ 2`: the last value of every row. -/
theorem top_two (n : ℕ) (hn : 2 ≤ n) : t (n - 1) (n !) = 2 := by
  rw [t_tail n 1 (by omega) (by omega), S_one]

theorem t_top_two_thm : ∀ n, 2 ≤ n → t (n - 1) (n !) = 2 :=
  top_two

theorem t_tail_formula_thm : ∀ n j, 1 ≤ j → j < n → t (n - j) (n !) = j + 1 + S j n :=
  t_tail

theorem t_strict_decrease_thm : ∀ n k, 1 ≤ k → k + 1 < n → t (k + 1) (n !) + 1 ≤ t k (n !) :=
  fun _ _ hk hkn => strict_decrease _ _ hk hkn

theorem gap_iff_S_strict_thm : ∀ n, GapProperty n ↔ ∀ j, 2 ≤ j → j + 2 ≤ n → S j n < S (j + 1) n :=
  gap_iff_S

theorem fails_iff_S_eq_thm : ∀ n j, 2 ≤ j → j + 2 ≤ n →
    (¬ t (n - j) (n !) < t (n - j - 1) (n !) - 1 ↔ S j n = S (j + 1) n) :=
  fun n j hj hjn => fails_at_iff_S_eq n (j := j) hj hjn

theorem two_mul_le_t_thm : ∀ n, GapProperty n → ∀ j, 2 ≤ j → j + 2 ≤ n → 2 * j ≤ t (n - j) (n !) :=
  two_mul_le_t_of_gap

theorem t_sub_two_eq_four_iff_thm : ∀ n, 5 ≤ n → (t (n - 2) (n !) = 4 ↔ n % 6 = 5) :=
  sub_two_eq_four

theorem t_sub_two_eq_five_iff_thm : ∀ n, 5 ≤ n →
    (t (n - 2) (n !) = 5 ↔ n % 24 ∈ ({7, 14, 22} : Finset ℕ)) :=
  sub_two_eq_five

theorem fails_mod_24_thm : ∀ n, n % 24 = 23 → ¬ GapProperty n :=
  fails_cls_24

theorem t_values_mod_24_thm : ∀ n, n % 24 = 23 → t (n - 2) (n !) = 4 ∧ t (n - 3) (n !) = 5 :=
  values_cls_24

theorem fails_mod_120_thm : ∀ n, n % 120 ∈ ({14, 38, 79, 94, 103, 118} : Finset ℕ) → ¬ GapProperty n :=
  fails_cls_120

theorem fails_mod_720_two_thm : ∀ n, n % 720 ∈ ({69, 78, 87, 133, 159, 213, 222, 277, 303, 349, 357,
    429, 447, 493, 519, 573, 637, 654, 663, 709, 717} : Finset ℕ) → ¬ GapProperty n :=
  fails_cls_720_two

theorem t_values_mod_720_three_thm : ∀ n, n % 720 ∈ ({79, 223, 494, 574, 638, 718} : Finset ℕ) →
    t (n - 2) (n !) = 5 ∧ t (n - 3) (n !) = 6 ∧ t (n - 4) (n !) = 7 :=
  triple_values_cls_720_three

theorem failures_infinite_thm : {n : ℕ | ¬ GapProperty n}.Infinite :=
  failures_set_infinite

theorem many_failures_below_thm : ∀ x : ℕ, ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ x / 24 ≤ F.card ∧
    ∀ n ∈ F, ¬ GapProperty n :=
  failures_set_many_below

theorem many_failures_below_87_thm : ∀ x : ℕ, ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ 87 * (x / 720) ≤ F.card ∧
    ∀ n ∈ F, ¬ GapProperty n :=
  failures_set_many_below_87

theorem failures_density_29_240_thm : ∀ x : ℕ, ∃ F : Finset ℕ, F ⊆ Finset.range x ∧
    29 * x ≤ 240 * F.card + 29 * 719 ∧ ∀ n ∈ F, ¬ GapProperty n :=
  failures_set_density_29_240

end Erdos394Gap
