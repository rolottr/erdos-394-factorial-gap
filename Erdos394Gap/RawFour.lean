module
public import Erdos394Gap.Defs
public import Erdos394Gap.Residue
public import Mathlib

open scoped Nat

@[expose] public section

namespace Erdos394Gap

/-- `t 1 (4!) = 24`: the least positive multiple of `4!`. -/
theorem four_k1 : t 1 (4 !) = 24 := t_one (by decide)

/-- `t 2 (4!) = 8`. -/
theorem four_k2 : t 2 (4 !) = 8 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 3 (4!) = 2`. -/
theorem four_k3 : t 3 (4 !) = 2 := t_eq_of (by decide) (by decide) (by decide)

/-- The factorial-gap property for `n = 4`, in the shape of the upstream declaration
`erdos_394.variants.factorial_gap_10`: every `k` with `2 ≤ k < 4` satisfies
`t k (n!) < t (k-1) (n!) - 1`. Each value of `t` is recomputed from the upstream `sInf`
by the upstream API lemma `Erdos394.t_eq_of` (witness at `v`, exhaustion below `v`), in the
theorems above. -/
theorem gap_raw_four : ∀ k, 2 ≤ k → k < 4 → t k (4 !) < t (k - 1) (4 !) - 1 := by
  have h1 := four_k1
  have h2 := four_k2
  have h3 := four_k3
  intro k hk2 hkn
  interval_cases k
  all_goals simp only [Nat.reduceSub]
  all_goals omega

end Erdos394Gap
