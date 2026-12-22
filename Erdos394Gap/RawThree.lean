module
public import Erdos394Gap.Defs
public import Erdos394Gap.Residue
public import Mathlib

open scoped Nat

@[expose] public section

namespace Erdos394Gap

/-- `t 1 (3!) = 6`: the least positive multiple of `3!`. -/
theorem three_k1 : t 1 (3 !) = 6 := t_one (by decide)

/-- `t 2 (3!) = 2`. -/
theorem three_k2 : t 2 (3 !) = 2 := t_eq_of (by decide) (by decide) (by decide)

/-- The factorial-gap property for `n = 3`, in the shape of the upstream declaration
`erdos_394.variants.factorial_gap_10`: every `k` with `2 ≤ k < 3` satisfies
`t k (n!) < t (k-1) (n!) - 1`. Each value of `t` is recomputed from the upstream `sInf`
by the upstream API lemma `Erdos394.t_eq_of` (witness at `v`, exhaustion below `v`), in the
theorems above. -/
theorem gap_raw_three : ∀ k, 2 ≤ k → k < 3 → t k (3 !) < t (k - 1) (3 !) - 1 := by
  have h1 := three_k1
  have h2 := three_k2
  intro k hk2 hkn
  interval_cases k
  simp only [Nat.reduceSub]
  omega

end Erdos394Gap
