module
public import Erdos394Gap.Defs
public import Erdos394Gap.Residue
public import Mathlib

open scoped Nat

@[expose] public section

namespace Erdos394Gap

/-- `t 1 (9!) = 362880`: the least positive multiple of `9!`. -/
theorem nine_k1 : t 1 (9 !) = 362880 := t_one (by decide)

/-- Exhaustion for `t 2 (9!)`: no positive `m < 58239` whose product of 2 consecutive integers `9 !`
divides. Writing `m = 105 * j + r`, only the 8 residues `r < 105` whose own product of 2
consecutive integers `105` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 105` is filtered there); each chunk is one `decide +kernel` on that list
and at most 128 values of `j` (at most 1024 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem nine_k2_residues : ∀ r ∈ goodResidues 105 2, r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ) := by
  decide +kernel
theorem nine_k2_chunk_000 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 0 ≤ j → j < 128 →
    0 < 105 * j + r → 105 * j + r < 58239 → ¬ 9 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem nine_k2_chunk_001 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 128 ≤ j → j < 256 →
    0 < 105 * j + r → 105 * j + r < 58239 → ¬ 9 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem nine_k2_chunk_002 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 256 ≤ j → j < 384 →
    0 < 105 * j + r → 105 * j + r < 58239 → ¬ 9 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem nine_k2_chunk_003 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 384 ≤ j → j < 512 →
    0 < 105 * j + r → 105 * j + r < 58239 → ¬ 9 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem nine_k2_chunk_004 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 512 ≤ j → j < 555 →
    0 < 105 * j + r → 105 * j + r < 58239 → ¬ 9 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 2 (9!)`: the 5 chunks, on every residue class and every `j`. -/
theorem nine_k2_scan : ∀ r ∈ goodResidues 105 2, ∀ j, j < 58239 / 105 + 1 → 0 < 105 * j + r → 105 * j + r < 58239 → ¬ 9 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  intro r hr j hj h0 h1
  exact (lohi_split
      (lohi_split
        (nine_k2_chunk_000 r (nine_k2_residues r hr))
        (nine_k2_chunk_001 r (nine_k2_residues r hr)))
      (lohi_split
        (nine_k2_chunk_002 r (nine_k2_residues r hr))
        (lohi_split
          (nine_k2_chunk_003 r (nine_k2_residues r hr))
          (nine_k2_chunk_004 r (nine_k2_residues r hr))))) j (Nat.zero_le j) hj h0 h1

/-- `t 2 (9!) = 58239`: `9 !` divides the product from `58239` (`decide`) and no product from a
positive `m < 58239` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem nine_k2 : t 2 (9 !) = 58239 := by
  refine t_eq_of (n := 9 !) (k := 2) (v := 58239) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 9 !) (k := 2) (v := 58239) (M := 105) (by decide) (by decide) nine_k2_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 3 (9!)`: no positive `m < 3968` whose product of 3 consecutive integers `9 !`
divides. Writing `m = 35 * j + r`, only the 9 residues `r < 35` whose own product of 3
consecutive integers `35` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 35` is filtered there); each chunk is one `decide +kernel` on that list
and at most 114 values of `j` (at most 1026 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem nine_k3_residues : ∀ r ∈ goodResidues 35 3, r ∈ (↑[0, 5, 13, 14, 19, 20, 28, 33, 34] : Multiset ℕ) := by
  decide +kernel
theorem nine_k3_chunk_000 : ∀ r ∈ (↑[0, 5, 13, 14, 19, 20, 28, 33, 34] : Multiset ℕ), ∀ j, 0 ≤ j → j < 114 →
    0 < 35 * j + r → 35 * j + r < 3968 → ¬ 9 ! ∣ ∏ i ∈ Finset.range 3, (35 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 3 (9!)`: the 1 chunk, on every residue class and every `j`. -/
theorem nine_k3_scan : ∀ r ∈ goodResidues 35 3, ∀ j, j < 3968 / 35 + 1 → 0 < 35 * j + r → 35 * j + r < 3968 → ¬ 9 ! ∣ ∏ i ∈ Finset.range 3, (35 * j + r + i) := by
  intro r hr j hj h0 h1
  exact nine_k3_chunk_000 r (nine_k3_residues r hr) j (Nat.zero_le j) hj h0 h1

/-- `t 3 (9!) = 3968`: `9 !` divides the product from `3968` (`decide`) and no product from a
positive `m < 3968` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem nine_k3 : t 3 (9 !) = 3968 := by
  refine t_eq_of (n := 9 !) (k := 3) (v := 3968) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 9 !) (k := 3) (v := 3968) (M := 35) (by decide) (by decide) nine_k3_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 4 (9!)`: no positive `m < 189` whose product of 4 consecutive integers `9 !`
divides. Each chunk is one `decide +kernel` on at most 128 values of `m`; the scan assembles the
chunks by `Erdos394Gap.lohi_split`. -/
theorem nine_k4_chunk_000 : ∀ m, 0 ≤ m → m < 128 →
    0 < m → m < 189 → ¬ 9 ! ∣ ∏ i ∈ Finset.range 4, (m + i) := by
  decide +kernel
theorem nine_k4_chunk_001 : ∀ m, 128 ≤ m → m < 190 →
    0 < m → m < 189 → ¬ 9 ! ∣ ∏ i ∈ Finset.range 4, (m + i) := by
  decide +kernel
/-- The exhaustion for `t 4 (9!)`: the 2 chunks, on every positive `m < 189`. -/
theorem nine_k4_scan : ∀ m, 0 < m → m < 189 → ¬ 9 ! ∣ ∏ i ∈ Finset.range 4, (m + i) := by
  intro m h0 h1
  exact (lohi_split
      (nine_k4_chunk_000)
      (nine_k4_chunk_001)) m (Nat.zero_le m) (Nat.lt_succ_of_lt h1) h0 h1

/-- `t 4 (9!) = 189`: `9 !` divides the product from `189` (`decide`) and no product from a
positive `m < 189` (the exhaustion above). -/
theorem nine_k4 : t 4 (9 !) = 189 := by
  refine t_eq_of (n := 9 !) (k := 4) (v := 189) (by decide) (by decide) ?_
  intro m hm hpos
  exact nine_k4_scan m hpos (Finset.mem_range.1 hm)

/-- `t 5 (9!) = 80`. -/
theorem nine_k5 : t 5 (9 !) = 80 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 6 (9!) = 27`. -/
theorem nine_k6 : t 6 (9 !) = 27 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 7 (9!) = 6`. -/
theorem nine_k7 : t 7 (9 !) = 6 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 8 (9!) = 2`. -/
theorem nine_k8 : t 8 (9 !) = 2 := t_eq_of (by decide) (by decide) (by decide)

/-- The factorial-gap property for `n = 9`, in the shape of the upstream declaration
`erdos_394.variants.factorial_gap_10`: every `k` with `2 ≤ k < 9` satisfies
`t k (n!) < t (k-1) (n!) - 1`. Each value of `t` is recomputed from the upstream `sInf`
by the upstream API lemma `Erdos394.t_eq_of` (witness at `v`, exhaustion below `v`), in the
theorems above. -/
theorem gap_raw_nine : ∀ k, 2 ≤ k → k < 9 → t k (9 !) < t (k - 1) (9 !) - 1 := by
  have h1 := nine_k1
  have h2 := nine_k2
  have h3 := nine_k3
  have h4 := nine_k4
  have h5 := nine_k5
  have h6 := nine_k6
  have h7 := nine_k7
  have h8 := nine_k8
  intro k hk2 hkn
  interval_cases k
  all_goals simp only [Nat.reduceSub]
  all_goals omega

end Erdos394Gap
