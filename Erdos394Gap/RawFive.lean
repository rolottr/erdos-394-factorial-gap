module
public import Erdos394Gap.Defs
public import Erdos394Gap.Residue
public import Mathlib

open scoped Nat

@[expose] public section

namespace Erdos394Gap

/-- `t 1 (5!) = 120`: the least positive multiple of `5!`. -/
theorem five_k1 : t 1 (5 !) = 120 := t_one (by decide)

/-- `t 2 (5!) = 15`. -/
theorem five_k2 : t 2 (5 !) = 15 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 3 (5!) = 4`. -/
theorem five_k3 : t 3 (5 !) = 4 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 4 (5!) = 2`. -/
theorem five_k4 : t 4 (5 !) = 2 := t_eq_of (by decide) (by decide) (by decide)

/-- The factorial-gap property for `n = 5`, in the shape of the upstream declaration
`erdos_394.variants.factorial_gap_10`: every `k` with `2 ≤ k < 5` satisfies
`t k (n!) < t (k-1) (n!) - 1`. Each value of `t` is recomputed from the upstream `sInf`
by the upstream API lemma `Erdos394.t_eq_of` (witness at `v`, exhaustion below `v`), in the
theorems above. -/
theorem gap_raw_five : ∀ k, 2 ≤ k → k < 5 → t k (5 !) < t (k - 1) (5 !) - 1 := by
  have h1 := five_k1
  have h2 := five_k2
  have h3 := five_k3
  have h4 := five_k4
  intro k hk2 hkn
  interval_cases k
  all_goals simp only [Nat.reduceSub]
  all_goals omega

end Erdos394Gap
