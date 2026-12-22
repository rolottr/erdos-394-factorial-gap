module

public import Erdos394Gap.Instances

/-!
# Solution: Erdős Problem #394 — the factorial-gap property, the instances up to `n = 13` and the first failures

Proves the fourteen theorems stated in `Challenge.lean`. Each proof applies the backing theorem of
`Erdos394Gap/Instances.lean` (the same theorem under its `*_thm` name) to its arguments; the statements
are those of `Challenge.lean` (the same `open` lines), over the definitions `t` (`Erdos394Gap/Defs.lean`) and
`GapProperty` (`Erdos394Gap/Instances.lean`). There is no `sorry`, `admit` or `native_decide` in this file or in
anything it imports, and the fourteen theorems depend only on `propext`, `Classical.choice` and
`Quot.sound` (`scripts/lean_gate.py` checks this out of band).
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

end Erdos394Gap

end
