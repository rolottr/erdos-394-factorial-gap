module
public import Erdos394Gap.Defs
public import Erdos394Gap.Residue
public import Mathlib

open scoped Nat

@[expose] public section

namespace Erdos394Gap

/- The two values of `t` at which the factorial-gap property fails, for each `n`. -/

/-- `t 3 (6!) = 8`. -/
theorem six_k3 : t 3 (6 !) = 8 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 4 (6!) = 7`. -/
theorem six_k4 : t 4 (6 !) = 7 := t_eq_of (by decide) (by decide) (by decide)

/-- `n = 6` fails the property at `k = 4`: `t 4 (6!) = 7` is not below
`t 3 (6!) - 1 = 8 - 1`. -/
theorem not_gap_six : ¬ (∀ k, 2 ≤ k → k < 6 → t k (6 !) < t (k - 1) (6 !) - 1) := by
  have hprev := six_k3
  have hcur := six_k4
  intro h
  have hk := h 4 (by decide) (by decide)
  simp only [Nat.reduceSub] at hk
  omega


/-- `t 5 (8!) = 12`. -/
theorem eight_k5 : t 5 (8 !) = 12 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 6 (8!) = 11`. -/
theorem eight_k6 : t 6 (8 !) = 11 := t_eq_of (by decide) (by decide) (by decide)

/-- `n = 8` fails the property at `k = 6`: `t 6 (8!) = 11` is not below
`t 5 (8!) - 1 = 12 - 1`. -/
theorem not_gap_eight : ¬ (∀ k, 2 ≤ k → k < 8 → t k (8 !) < t (k - 1) (8 !) - 1) := by
  have hprev := eight_k5
  have hcur := eight_k6
  intro h
  have hk := h 6 (by decide) (by decide)
  simp only [Nat.reduceSub] at hk
  omega


/-- `t 11 (14!) = 6`. -/
theorem fourteen_k11 : t 11 (14 !) = 6 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 12 (14!) = 5`. -/
theorem fourteen_k12 : t 12 (14 !) = 5 := t_eq_of (by decide) (by decide) (by decide)

/-- `n = 14` fails the property at `k = 12`: `t 12 (14!) = 5` is not below
`t 11 (14!) - 1 = 6 - 1`. -/
theorem not_gap_fourteen : ¬ (∀ k, 2 ≤ k → k < 14 → t k (14 !) < t (k - 1) (14 !) - 1) := by
  have hprev := fourteen_k11
  have hcur := fourteen_k12
  intro h
  have hk := h 12 (by decide) (by decide)
  simp only [Nat.reduceSub] at hk
  omega


/-- Exhaustion for `t 7 (15!)`: no positive `m < 15870` whose product of 7 consecutive integers `15
!` divides. Writing `m = 143 * j + r`, only the 49 residues `r < 143` whose own product of 7
consecutive integers `143` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 143` is filtered there); each chunk is one `decide +kernel` on that list
and at most 83 values of `j` (at most 4067 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem fifteen_k7_residues : ∀ r ∈ goodResidues 143 7, r ∈ (↑[0, 7, 8, 9, 10, 11, 20, 21, 22, 33, 38, 39, 49, 50, 51, 52, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 76, 77, 85, 86, 87, 88, 98, 99, 104, 115, 116, 117, 126, 127, 128, 129, 130, 137, 138, 139, 140, 141, 142] : Multiset ℕ) := by
  decide +kernel
theorem fifteen_k7_chunk_000 : ∀ r ∈ (↑[0, 7, 8, 9, 10, 11, 20, 21, 22, 33, 38, 39, 49, 50, 51, 52, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 76, 77, 85, 86, 87, 88, 98, 99, 104, 115, 116, 117, 126, 127, 128, 129, 130, 137, 138, 139, 140, 141, 142] : Multiset ℕ), ∀ j, 0 ≤ j → j < 83 →
    0 < 143 * j + r → 143 * j + r < 15870 → ¬ 15 ! ∣ ∏ i ∈ Finset.range 7, (143 * j + r + i) := by
  decide +kernel
theorem fifteen_k7_chunk_001 : ∀ r ∈ (↑[0, 7, 8, 9, 10, 11, 20, 21, 22, 33, 38, 39, 49, 50, 51, 52, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 76, 77, 85, 86, 87, 88, 98, 99, 104, 115, 116, 117, 126, 127, 128, 129, 130, 137, 138, 139, 140, 141, 142] : Multiset ℕ), ∀ j, 83 ≤ j → j < 111 →
    0 < 143 * j + r → 143 * j + r < 15870 → ¬ 15 ! ∣ ∏ i ∈ Finset.range 7, (143 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 7 (15!)`: the 2 chunks, on every residue class and every `j`. -/
theorem fifteen_k7_scan : ∀ r ∈ goodResidues 143 7, ∀ j, j < 15870 / 143 + 1 → 0 < 143 * j + r → 143 * j + r < 15870 → ¬ 15 ! ∣ ∏ i ∈ Finset.range 7, (143 * j + r + i) := by
  intro r hr j hj h0 h1
  exact (lohi_split
      (fifteen_k7_chunk_000 r (fifteen_k7_residues r hr))
      (fifteen_k7_chunk_001 r (fifteen_k7_residues r hr))) j (Nat.zero_le j) hj h0 h1

/-- `t 7 (15!) = 15870`: `15 !` divides the product from `15870` (`decide`) and no product from a
positive `m < 15870` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem fifteen_k7 : t 7 (15 !) = 15870 := by
  refine t_eq_of (n := 15 !) (k := 7) (v := 15870) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 15 !) (k := 7) (v := 15870) (M := 143) (by decide) (by decide) fifteen_k7_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 8 (15!)`: no positive `m < 15869` whose product of 8 consecutive integers `15
!` divides. Writing `m = 143 * j + r`, only the 64 residues `r < 143` whose own product of 8
consecutive integers `143` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 143` is filtered there); each chunk is one `decide +kernel` on that list
and at most 64 values of `j` (at most 4096 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem fifteen_k8_residues : ∀ r ∈ goodResidues 143 8, r ∈ (↑[0, 6, 7, 8, 9, 10, 11, 19, 20, 21, 22, 26, 32, 33, 37, 38, 39, 48, 49, 50, 51, 52, 59, 60, 61, 62, 63, 64, 65, 71, 72, 73, 74, 75, 76, 77, 84, 85, 86, 87, 88, 97, 98, 99, 103, 104, 110, 114, 115, 116, 117, 125, 126, 127, 128, 129, 130, 136, 137, 138, 139, 140, 141, 142] : Multiset ℕ) := by
  decide +kernel
theorem fifteen_k8_chunk_000 : ∀ r ∈ (↑[0, 6, 7, 8, 9, 10, 11, 19, 20, 21, 22, 26, 32, 33, 37, 38, 39, 48, 49, 50, 51, 52, 59, 60, 61, 62, 63, 64, 65, 71, 72, 73, 74, 75, 76, 77, 84, 85, 86, 87, 88, 97, 98, 99, 103, 104, 110, 114, 115, 116, 117, 125, 126, 127, 128, 129, 130, 136, 137, 138, 139, 140, 141, 142] : Multiset ℕ), ∀ j, 0 ≤ j → j < 64 →
    0 < 143 * j + r → 143 * j + r < 15869 → ¬ 15 ! ∣ ∏ i ∈ Finset.range 8, (143 * j + r + i) := by
  decide +kernel
theorem fifteen_k8_chunk_001 : ∀ r ∈ (↑[0, 6, 7, 8, 9, 10, 11, 19, 20, 21, 22, 26, 32, 33, 37, 38, 39, 48, 49, 50, 51, 52, 59, 60, 61, 62, 63, 64, 65, 71, 72, 73, 74, 75, 76, 77, 84, 85, 86, 87, 88, 97, 98, 99, 103, 104, 110, 114, 115, 116, 117, 125, 126, 127, 128, 129, 130, 136, 137, 138, 139, 140, 141, 142] : Multiset ℕ), ∀ j, 64 ≤ j → j < 111 →
    0 < 143 * j + r → 143 * j + r < 15869 → ¬ 15 ! ∣ ∏ i ∈ Finset.range 8, (143 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 8 (15!)`: the 2 chunks, on every residue class and every `j`. -/
theorem fifteen_k8_scan : ∀ r ∈ goodResidues 143 8, ∀ j, j < 15869 / 143 + 1 → 0 < 143 * j + r → 143 * j + r < 15869 → ¬ 15 ! ∣ ∏ i ∈ Finset.range 8, (143 * j + r + i) := by
  intro r hr j hj h0 h1
  exact (lohi_split
      (fifteen_k8_chunk_000 r (fifteen_k8_residues r hr))
      (fifteen_k8_chunk_001 r (fifteen_k8_residues r hr))) j (Nat.zero_le j) hj h0 h1

/-- `t 8 (15!) = 15869`: `15 !` divides the product from `15869` (`decide`) and no product from a
positive `m < 15869` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem fifteen_k8 : t 8 (15 !) = 15869 := by
  refine t_eq_of (n := 15 !) (k := 8) (v := 15869) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 15 !) (k := 8) (v := 15869) (M := 143) (by decide) (by decide) fifteen_k8_scan hpos (Finset.mem_range.1 hm)

/-- `n = 15` fails the property at `k = 8`: `t 8 (15!) = 15869` is not below
`t 7 (15!) - 1 = 15870 - 1`. -/
theorem not_gap_fifteen : ¬ (∀ k, 2 ≤ k → k < 15 → t k (15 !) < t (k - 1) (15 !) - 1) := by
  have hprev := fifteen_k7
  have hcur := fifteen_k8
  intro h
  have hk := h 8 (by decide) (by decide)
  simp only [Nat.reduceSub] at hk
  omega


/-- `t 13 (16!) = 20`. -/
theorem sixteen_k13 : t 13 (16 !) = 20 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 14 (16!) = 19`. -/
theorem sixteen_k14 : t 14 (16 !) = 19 := t_eq_of (by decide) (by decide) (by decide)

/-- `n = 16` fails the property at `k = 14`: `t 14 (16!) = 19` is not below
`t 13 (16!) - 1 = 20 - 1`. -/
theorem not_gap_sixteen : ¬ (∀ k, 2 ≤ k → k < 16 → t k (16 !) < t (k - 1) (16 !) - 1) := by
  have hprev := sixteen_k13
  have hcur := sixteen_k14
  intro h
  have hk := h 14 (by decide) (by decide)
  simp only [Nat.reduceSub] at hk
  omega


/-- `t 13 (17!) = 24`. -/
theorem seventeen_k13 : t 13 (17 !) = 24 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 14 (17!) = 23`. -/
theorem seventeen_k14 : t 14 (17 !) = 23 := t_eq_of (by decide) (by decide) (by decide)

/-- `n = 17` fails the property at `k = 14`: `t 14 (17!) = 23` is not below
`t 13 (17!) - 1 = 24 - 1`. -/
theorem not_gap_seventeen : ¬ (∀ k, 2 ≤ k → k < 17 → t k (17 !) < t (k - 1) (17 !) - 1) := by
  have hprev := seventeen_k13
  have hcur := seventeen_k14
  intro h
  have hk := h 14 (by decide) (by decide)
  simp only [Nat.reduceSub] at hk
  omega

end Erdos394Gap
