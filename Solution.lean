module

public import Erdos394Gap.Instances
public import Erdos394Gap.Structure

/-!
# Solution: Erdős Problem #394 — the factorial-gap property: the instances up to `n = 13`, the first failures, the tail structure, and the congruence families of failures

Proves the thirty-one theorems stated in `Challenge.lean`. Each proof applies the backing theorem of
`Erdos394Gap/Instances.lean` (the fourteen of version 0.1.0) or of `Erdos394Gap/Structure.lean` (the
seventeen of version 0.2.0), the same theorem under its `*_thm` name, to its arguments; the
statements are those of `Challenge.lean` (the same `open` lines), over the definitions `t`
(`Erdos394Gap/Defs.lean`), `GapProperty` (`Erdos394Gap/Instances.lean`), `Q` and `S`
(`Erdos394Gap/Tail.lean`). There is no `sorry`, `admit` or `native_decide` in this file or in anything it
imports, and the thirty-one theorems depend only on `propext`, `Classical.choice` and `Quot.sound`
(`scripts/lean_gate.py` checks this out of band).
-/

@[expose] public section

namespace Erdos394Gap

open Nat Finset
open scoped Asymptotics Topology Nat
/-- Proved from `factorial_gap_ten_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem factorial_gap_ten : ∀ k, 2 ≤ k → k < 10 →
    t k (10 !) < t (k - 1) (10 !) - 1 :=
  factorial_gap_ten_thm

/-- Proved from `gap_three_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem gap_three : GapProperty 3 :=
  gap_three_thm

/-- Proved from `gap_four_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem gap_four : GapProperty 4 :=
  gap_four_thm

/-- Proved from `gap_five_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem gap_five : GapProperty 5 :=
  gap_five_thm

/-- Proved from `gap_seven_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem gap_seven : GapProperty 7 :=
  gap_seven_thm

/-- Proved from `gap_nine_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem gap_nine : GapProperty 9 :=
  gap_nine_thm

/-- Proved from `gap_ten_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem gap_ten : GapProperty 10 :=
  gap_ten_thm

/-- Proved from `gap_eleven_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem gap_eleven : GapProperty 11 :=
  gap_eleven_thm

/-- Proved from `gap_twelve_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem gap_twelve : GapProperty 12 :=
  gap_twelve_thm

/-- Proved from `gap_thirteen_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem gap_thirteen : GapProperty 13 :=
  gap_thirteen_thm

/-- Proved from `conjecture_subset_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem conjecture_subset : (({5, 7, 9, 10, 11, 12, 13} : Finset ℕ) : Set ℕ) ⊆
    {n : ℕ | ∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1} :=
  conjecture_subset_thm

/-- Proved from `not_gap_set_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem not_gap_set : ∀ n ∈ ({6, 8, 14, 15, 16, 17} : Finset ℕ), ¬ GapProperty n :=
  not_gap_set_thm

/-- Proved from `conjecture_set_card_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem conjecture_set_card : 7 ≤ ({n : ℕ | ∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1} : Set ℕ).encard :=
  conjecture_set_card_thm

/-- Proved from `gapProperty_iff_le_thirteen_thm` (`Erdos394Gap/Instances.lean`); the statement is that of `Challenge.lean`. -/
theorem gapProperty_iff_le_thirteen (n : ℕ) (hn : n ≤ 13) :
    GapProperty n ↔ n ∈ ({0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13} : Finset ℕ) :=
  gapProperty_iff_le_thirteen_thm n hn

/-- Proved from `t_top_two_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem t_top_two : ∀ n, 2 ≤ n → t (n - 1) (n !) = 2 :=
  t_top_two_thm

/-- Proved from `t_tail_formula_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem t_tail_formula : ∀ n j, 1 ≤ j → j < n → t (n - j) (n !) = j + 1 + S j n :=
  t_tail_formula_thm

/-- Proved from `t_strict_decrease_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem t_strict_decrease : ∀ n k, 1 ≤ k → k + 1 < n → t (k + 1) (n !) + 1 ≤ t k (n !) :=
  t_strict_decrease_thm

/-- Proved from `gap_iff_S_strict_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem gap_iff_S_strict : ∀ n, GapProperty n ↔ ∀ j, 2 ≤ j → j + 2 ≤ n → S j n < S (j + 1) n :=
  gap_iff_S_strict_thm

/-- Proved from `fails_iff_S_eq_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem fails_iff_S_eq : ∀ n j, 2 ≤ j → j + 2 ≤ n →
    (¬ t (n - j) (n !) < t (n - j - 1) (n !) - 1 ↔ S j n = S (j + 1) n) :=
  fails_iff_S_eq_thm

/-- Proved from `two_mul_le_t_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem two_mul_le_t : ∀ n, GapProperty n → ∀ j, 2 ≤ j → j + 2 ≤ n → 2 * j ≤ t (n - j) (n !) :=
  two_mul_le_t_thm

/-- Proved from `t_sub_two_eq_four_iff_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem t_sub_two_eq_four_iff : ∀ n, 5 ≤ n → (t (n - 2) (n !) = 4 ↔ n % 6 = 5) :=
  t_sub_two_eq_four_iff_thm

/-- Proved from `t_sub_two_eq_five_iff_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem t_sub_two_eq_five_iff : ∀ n, 5 ≤ n →
    (t (n - 2) (n !) = 5 ↔ n % 24 ∈ ({7, 14, 22} : Finset ℕ)) :=
  t_sub_two_eq_five_iff_thm

/-- Proved from `fails_mod_24_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem fails_mod_24 : ∀ n, n % 24 = 23 → ¬ GapProperty n :=
  fails_mod_24_thm

/-- Proved from `t_values_mod_24_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem t_values_mod_24 : ∀ n, n % 24 = 23 → t (n - 2) (n !) = 4 ∧ t (n - 3) (n !) = 5 :=
  t_values_mod_24_thm

/-- Proved from `fails_mod_120_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem fails_mod_120 : ∀ n, n % 120 ∈ ({14, 38, 79, 94, 103, 118} : Finset ℕ) → ¬ GapProperty n :=
  fails_mod_120_thm

/-- Proved from `fails_mod_720_two_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem fails_mod_720_two : ∀ n, n % 720 ∈ ({69, 78, 87, 133, 159, 213, 222, 277, 303, 349, 357,
    429, 447, 493, 519, 573, 637, 654, 663, 709, 717} : Finset ℕ) → ¬ GapProperty n :=
  fails_mod_720_two_thm

/-- Proved from `t_values_mod_720_three_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem t_values_mod_720_three : ∀ n, n % 720 ∈ ({79, 223, 494, 574, 638, 718} : Finset ℕ) →
    t (n - 2) (n !) = 5 ∧ t (n - 3) (n !) = 6 ∧ t (n - 4) (n !) = 7 :=
  t_values_mod_720_three_thm

/-- Proved from `failures_infinite_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem failures_infinite : {n : ℕ | ¬ GapProperty n}.Infinite :=
  failures_infinite_thm

/-- Proved from `many_failures_below_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem many_failures_below : ∀ x : ℕ, ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ x / 24 ≤ F.card ∧
    ∀ n ∈ F, ¬ GapProperty n :=
  many_failures_below_thm

/-- Proved from `many_failures_below_87_thm` (`Erdos394Gap/Structure.lean`); the statement is that of
`Challenge.lean`. The 87 disjoint classes of the three families give `87 * (x / 720)` failures below every
`x`: the Lean bound on the failures is the density `87 / 720 = 29 / 240` of the three families together. -/
theorem many_failures_below_87 : ∀ x : ℕ, ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ 87 * (x / 720) ≤ F.card ∧
    ∀ n ∈ F, ¬ GapProperty n :=
  many_failures_below_87_thm

/-- Proved from `failures_density_29_240_thm` (`Erdos394Gap/Structure.lean`); the statement is that of `Challenge.lean`. -/
theorem failures_density_29_240 : ∀ x : ℕ, ∃ F : Finset ℕ, F ⊆ Finset.range x ∧
    29 * x ≤ 240 * F.card + 29 * 719 ∧ ∀ n ∈ F, ¬ GapProperty n :=
  failures_density_29_240_thm

end Erdos394Gap

end
