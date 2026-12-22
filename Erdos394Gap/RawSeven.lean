module
public import Erdos394Gap.Defs
public import Erdos394Gap.Residue
public import Mathlib

open scoped Nat

@[expose] public section

namespace Erdos394Gap

/-- `t 1 (7!) = 5040`: the least positive multiple of `7!`. -/
theorem seven_k1 : t 1 (7 !) = 5040 := t_one (by decide)

/-- Exhaustion for `t 2 (7!)`: no positive `m < 224` whose product of 2 consecutive integers `7 !`
divides. Writing `m = 105 * j + r`, only the 8 residues `r < 105` whose own product of 2
consecutive integers `105` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 105` is filtered there); each chunk is one `decide +kernel` on that list
and at most 3 values of `j` (at most 24 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem seven_k2_residues : ∀ r ∈ goodResidues 105 2, r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ) := by
  decide +kernel
theorem seven_k2_chunk_000 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 0 ≤ j → j < 3 →
    0 < 105 * j + r → 105 * j + r < 224 → ¬ 7 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 2 (7!)`: the 1 chunk, on every residue class and every `j`. -/
theorem seven_k2_scan : ∀ r ∈ goodResidues 105 2, ∀ j, j < 224 / 105 + 1 → 0 < 105 * j + r → 105 * j + r < 224 → ¬ 7 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  intro r hr j hj h0 h1
  exact seven_k2_chunk_000 r (seven_k2_residues r hr) j (Nat.zero_le j) hj h0 h1

/-- `t 2 (7!) = 224`: `7 !` divides the product from `224` (`decide`) and no product from a
positive `m < 224` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem seven_k2 : t 2 (7 !) = 224 := by
  refine t_eq_of (n := 7 !) (k := 2) (v := 224) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 7 !) (k := 2) (v := 224) (M := 105) (by decide) (by decide) seven_k2_scan hpos (Finset.mem_range.1 hm)

/-- `t 3 (7!) = 54`. -/
theorem seven_k3 : t 3 (7 !) = 54 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 4 (7!) = 7`. -/
theorem seven_k4 : t 4 (7 !) = 7 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 5 (7!) = 5`. -/
theorem seven_k5 : t 5 (7 !) = 5 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 6 (7!) = 2`. -/
theorem seven_k6 : t 6 (7 !) = 2 := t_eq_of (by decide) (by decide) (by decide)

/-- The factorial-gap property for `n = 7`, in the shape of the upstream declaration
`erdos_394.variants.factorial_gap_10`: every `k` with `2 ≤ k < 7` satisfies
`t k (n!) < t (k-1) (n!) - 1`. Each value of `t` is recomputed from the upstream `sInf`
by the upstream API lemma `Erdos394.t_eq_of` (witness at `v`, exhaustion below `v`), in the
theorems above. -/
theorem gap_raw_seven : ∀ k, 2 ≤ k → k < 7 → t k (7 !) < t (k - 1) (7 !) - 1 := by
  have h1 := seven_k1
  have h2 := seven_k2
  have h3 := seven_k3
  have h4 := seven_k4
  have h5 := seven_k5
  have h6 := seven_k6
  intro k hk2 hkn
  interval_cases k
  all_goals simp only [Nat.reduceSub]
  all_goals omega

end Erdos394Gap
