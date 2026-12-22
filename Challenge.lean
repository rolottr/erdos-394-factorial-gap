module

public import Mathlib

/-!
# Challenge: Erdős Problem #394 — the factorial-gap property, the instances up to `n = 13` and the first failures

[Erdős Problem #394](https://www.erdosproblems.com/394) defines $t_k(n)$ as the least $m$ with
$n \mid m(m+1)\cdots(m+k-1)$ and asks, among other things, whether $t_k(n!) < t_{k-1}(n!) - 1$ holds for
all $2 \le k < n$ for infinitely many $n$ (`Erdos394.erdos_394.variants.factorial_gap_conjecture` in
[`FormalConjectures/ErdosProblems/394.lean`](https://github.com/google-deepmind/formal-conjectures/blob/2b2948b71928c7ed08fd6f32622d83f8379fc77b/FormalConjectures/ErdosProblems/394.lean)
of google-deepmind/formal-conjectures, commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b`). That conjecture is open and is **not** claimed here.

This file states the fourteen compared theorems of the repository; each is left as a `sorry` here and
proved in `Solution.lean`. `t` is the upstream definition, copied word for word from `Erdos394Gap/Defs.lean`
(and from the upstream file, see `Pinned.lean` and `NOTICE`), and `GapProperty` is copied word for word
from `Erdos394Gap/Instances.lean`, so that this file depends on Mathlib only.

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

end Erdos394Gap

end
