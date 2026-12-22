module
public import Erdos394Gap.Defs
public import Erdos394Gap.Residue
public import Mathlib

open scoped Nat

@[expose] public section

namespace Erdos394Gap

/-- `t 1 (10!) = 3628800`: the least positive multiple of `10!`. -/
theorem ten_k1 : t 1 (10 !) = 3628800 := t_one (by decide)

/-- Exhaustion for `t 2 (10!)`: no positive `m < 512000` whose product of 2 consecutive integers `10
!` divides. Writing `m = 105 * j + r`, only the 8 residues `r < 105` whose own product of 2
consecutive integers `105` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 105` is filtered there); each chunk is one `decide +kernel` on that list
and at most 128 values of `j` (at most 1024 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem ten_k2_residues : ∀ r ∈ goodResidues 105 2, r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ) := by
  decide +kernel
theorem ten_k2_chunk_000 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 0 ≤ j → j < 128 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_001 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 128 ≤ j → j < 256 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_002 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 256 ≤ j → j < 384 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_003 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 384 ≤ j → j < 512 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_004 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 512 ≤ j → j < 640 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_005 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 640 ≤ j → j < 768 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_006 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 768 ≤ j → j < 896 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_007 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 896 ≤ j → j < 1024 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_008 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 1024 ≤ j → j < 1152 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_009 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 1152 ≤ j → j < 1280 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_010 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 1280 ≤ j → j < 1408 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_011 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 1408 ≤ j → j < 1536 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_012 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 1536 ≤ j → j < 1664 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_013 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 1664 ≤ j → j < 1792 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_014 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 1792 ≤ j → j < 1920 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_015 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 1920 ≤ j → j < 2048 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_016 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 2048 ≤ j → j < 2176 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_017 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 2176 ≤ j → j < 2304 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_018 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 2304 ≤ j → j < 2432 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_019 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 2432 ≤ j → j < 2560 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_020 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 2560 ≤ j → j < 2688 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_021 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 2688 ≤ j → j < 2816 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_022 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 2816 ≤ j → j < 2944 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_023 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 2944 ≤ j → j < 3072 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_024 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 3072 ≤ j → j < 3200 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_025 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 3200 ≤ j → j < 3328 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_026 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 3328 ≤ j → j < 3456 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_027 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 3456 ≤ j → j < 3584 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_028 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 3584 ≤ j → j < 3712 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_029 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 3712 ≤ j → j < 3840 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_030 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 3840 ≤ j → j < 3968 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_031 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 3968 ≤ j → j < 4096 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_032 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 4096 ≤ j → j < 4224 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_033 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 4224 ≤ j → j < 4352 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_034 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 4352 ≤ j → j < 4480 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_035 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 4480 ≤ j → j < 4608 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_036 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 4608 ≤ j → j < 4736 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_037 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 4736 ≤ j → j < 4864 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
theorem ten_k2_chunk_038 : ∀ r ∈ (↑[0, 14, 20, 35, 69, 84, 90, 104] : Multiset ℕ), ∀ j, 4864 ≤ j → j < 4877 →
    0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 2 (10!)`: the 39 chunks, on every residue class and every `j`. -/
theorem ten_k2_scan : ∀ r ∈ goodResidues 105 2, ∀ j, j < 512000 / 105 + 1 → 0 < 105 * j + r → 105 * j + r < 512000 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 2, (105 * j + r + i) := by
  intro r hr j hj h0 h1
  exact (lohi_split
      (lohi_split
        (lohi_split
          (lohi_split
            (lohi_split
              (ten_k2_chunk_000 r (ten_k2_residues r hr))
              (ten_k2_chunk_001 r (ten_k2_residues r hr)))
            (lohi_split
              (ten_k2_chunk_002 r (ten_k2_residues r hr))
              (ten_k2_chunk_003 r (ten_k2_residues r hr))))
          (lohi_split
            (lohi_split
              (ten_k2_chunk_004 r (ten_k2_residues r hr))
              (ten_k2_chunk_005 r (ten_k2_residues r hr)))
            (lohi_split
              (ten_k2_chunk_006 r (ten_k2_residues r hr))
              (lohi_split
                (ten_k2_chunk_007 r (ten_k2_residues r hr))
                (ten_k2_chunk_008 r (ten_k2_residues r hr))))))
        (lohi_split
          (lohi_split
            (lohi_split
              (ten_k2_chunk_009 r (ten_k2_residues r hr))
              (ten_k2_chunk_010 r (ten_k2_residues r hr)))
            (lohi_split
              (ten_k2_chunk_011 r (ten_k2_residues r hr))
              (lohi_split
                (ten_k2_chunk_012 r (ten_k2_residues r hr))
                (ten_k2_chunk_013 r (ten_k2_residues r hr)))))
          (lohi_split
            (lohi_split
              (ten_k2_chunk_014 r (ten_k2_residues r hr))
              (ten_k2_chunk_015 r (ten_k2_residues r hr)))
            (lohi_split
              (ten_k2_chunk_016 r (ten_k2_residues r hr))
              (lohi_split
                (ten_k2_chunk_017 r (ten_k2_residues r hr))
                (ten_k2_chunk_018 r (ten_k2_residues r hr)))))))
      (lohi_split
        (lohi_split
          (lohi_split
            (lohi_split
              (ten_k2_chunk_019 r (ten_k2_residues r hr))
              (ten_k2_chunk_020 r (ten_k2_residues r hr)))
            (lohi_split
              (ten_k2_chunk_021 r (ten_k2_residues r hr))
              (lohi_split
                (ten_k2_chunk_022 r (ten_k2_residues r hr))
                (ten_k2_chunk_023 r (ten_k2_residues r hr)))))
          (lohi_split
            (lohi_split
              (ten_k2_chunk_024 r (ten_k2_residues r hr))
              (ten_k2_chunk_025 r (ten_k2_residues r hr)))
            (lohi_split
              (ten_k2_chunk_026 r (ten_k2_residues r hr))
              (lohi_split
                (ten_k2_chunk_027 r (ten_k2_residues r hr))
                (ten_k2_chunk_028 r (ten_k2_residues r hr))))))
        (lohi_split
          (lohi_split
            (lohi_split
              (ten_k2_chunk_029 r (ten_k2_residues r hr))
              (ten_k2_chunk_030 r (ten_k2_residues r hr)))
            (lohi_split
              (ten_k2_chunk_031 r (ten_k2_residues r hr))
              (lohi_split
                (ten_k2_chunk_032 r (ten_k2_residues r hr))
                (ten_k2_chunk_033 r (ten_k2_residues r hr)))))
          (lohi_split
            (lohi_split
              (ten_k2_chunk_034 r (ten_k2_residues r hr))
              (ten_k2_chunk_035 r (ten_k2_residues r hr)))
            (lohi_split
              (ten_k2_chunk_036 r (ten_k2_residues r hr))
              (lohi_split
                (ten_k2_chunk_037 r (ten_k2_residues r hr))
                (ten_k2_chunk_038 r (ten_k2_residues r hr)))))))) j (Nat.zero_le j) hj h0 h1

/-- `t 2 (10!) = 512000`: `10 !` divides the product from `512000` (`decide`) and no product from a
positive `m < 512000` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem ten_k2 : t 2 (10 !) = 512000 := by
  refine t_eq_of (n := 10 !) (k := 2) (v := 512000) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 10 !) (k := 2) (v := 512000) (M := 105) (by decide) (by decide) ten_k2_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 3 (10!)`: no positive `m < 6398` whose product of 3 consecutive integers `10
!` divides. Writing `m = 35 * j + r`, only the 9 residues `r < 35` whose own product of 3
consecutive integers `35` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 35` is filtered there); each chunk is one `decide +kernel` on that list
and at most 128 values of `j` (at most 1152 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem ten_k3_residues : ∀ r ∈ goodResidues 35 3, r ∈ (↑[0, 5, 13, 14, 19, 20, 28, 33, 34] : Multiset ℕ) := by
  decide +kernel
theorem ten_k3_chunk_000 : ∀ r ∈ (↑[0, 5, 13, 14, 19, 20, 28, 33, 34] : Multiset ℕ), ∀ j, 0 ≤ j → j < 128 →
    0 < 35 * j + r → 35 * j + r < 6398 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 3, (35 * j + r + i) := by
  decide +kernel
theorem ten_k3_chunk_001 : ∀ r ∈ (↑[0, 5, 13, 14, 19, 20, 28, 33, 34] : Multiset ℕ), ∀ j, 128 ≤ j → j < 183 →
    0 < 35 * j + r → 35 * j + r < 6398 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 3, (35 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 3 (10!)`: the 2 chunks, on every residue class and every `j`. -/
theorem ten_k3_scan : ∀ r ∈ goodResidues 35 3, ∀ j, j < 6398 / 35 + 1 → 0 < 35 * j + r → 35 * j + r < 6398 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 3, (35 * j + r + i) := by
  intro r hr j hj h0 h1
  exact (lohi_split
      (ten_k3_chunk_000 r (ten_k3_residues r hr))
      (ten_k3_chunk_001 r (ten_k3_residues r hr))) j (Nat.zero_le j) hj h0 h1

/-- `t 3 (10!) = 6398`: `10 !` divides the product from `6398` (`decide`) and no product from a
positive `m < 6398` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem ten_k3 : t 3 (10 !) = 6398 := by
  refine t_eq_of (n := 10 !) (k := 3) (v := 6398) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 10 !) (k := 3) (v := 6398) (M := 35) (by decide) (by decide) ten_k3_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 4 (10!)`: no positive `m < 5373` whose product of 4 consecutive integers `10
!` divides. Writing `m = 35 * j + r`, only the 16 residues `r < 35` whose own product of 4
consecutive integers `35` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 35` is filtered there); each chunk is one `decide +kernel` on that list
and at most 128 values of `j` (at most 2048 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem ten_k4_residues : ∀ r ∈ goodResidues 35 4, r ∈ (↑[0, 4, 5, 7, 12, 13, 14, 18, 19, 20, 25, 27, 28, 32, 33, 34] : Multiset ℕ) := by
  decide +kernel
theorem ten_k4_chunk_000 : ∀ r ∈ (↑[0, 4, 5, 7, 12, 13, 14, 18, 19, 20, 25, 27, 28, 32, 33, 34] : Multiset ℕ), ∀ j, 0 ≤ j → j < 128 →
    0 < 35 * j + r → 35 * j + r < 5373 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 4, (35 * j + r + i) := by
  decide +kernel
theorem ten_k4_chunk_001 : ∀ r ∈ (↑[0, 4, 5, 7, 12, 13, 14, 18, 19, 20, 25, 27, 28, 32, 33, 34] : Multiset ℕ), ∀ j, 128 ≤ j → j < 154 →
    0 < 35 * j + r → 35 * j + r < 5373 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 4, (35 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 4 (10!)`: the 2 chunks, on every residue class and every `j`. -/
theorem ten_k4_scan : ∀ r ∈ goodResidues 35 4, ∀ j, j < 5373 / 35 + 1 → 0 < 35 * j + r → 35 * j + r < 5373 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 4, (35 * j + r + i) := by
  intro r hr j hj h0 h1
  exact (lohi_split
      (ten_k4_chunk_000 r (ten_k4_residues r hr))
      (ten_k4_chunk_001 r (ten_k4_residues r hr))) j (Nat.zero_le j) hj h0 h1

/-- `t 4 (10!) = 5373`: `10 !` divides the product from `5373` (`decide`) and no product from a
positive `m < 5373` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem ten_k4 : t 4 (10 !) = 5373 := by
  refine t_eq_of (n := 10 !) (k := 4) (v := 5373) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 10 !) (k := 4) (v := 5373) (M := 35) (by decide) (by decide) ten_k4_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 5 (10!)`: no positive `m < 348` whose product of 5 consecutive integers `10 !`
divides. Each chunk is one `decide +kernel` on at most 128 values of `m`; the scan assembles the
chunks by `Erdos394Gap.lohi_split`. -/
theorem ten_k5_chunk_000 : ∀ m, 0 ≤ m → m < 128 →
    0 < m → m < 348 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 5, (m + i) := by
  decide +kernel
theorem ten_k5_chunk_001 : ∀ m, 128 ≤ m → m < 256 →
    0 < m → m < 348 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 5, (m + i) := by
  decide +kernel
theorem ten_k5_chunk_002 : ∀ m, 256 ≤ m → m < 349 →
    0 < m → m < 348 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 5, (m + i) := by
  decide +kernel
/-- The exhaustion for `t 5 (10!)`: the 3 chunks, on every positive `m < 348`. -/
theorem ten_k5_scan : ∀ m, 0 < m → m < 348 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 5, (m + i) := by
  intro m h0 h1
  exact (lohi_split
      (ten_k5_chunk_000)
      (lohi_split
        (ten_k5_chunk_001)
        (ten_k5_chunk_002))) m (Nat.zero_le m) (Nat.lt_succ_of_lt h1) h0 h1

/-- `t 5 (10!) = 348`: `10 !` divides the product from `348` (`decide`) and no product from a
positive `m < 348` (the exhaustion above). -/
theorem ten_k5 : t 5 (10 !) = 348 := by
  refine t_eq_of (n := 10 !) (k := 5) (v := 348) (by decide) (by decide) ?_
  intro m hm hpos
  exact ten_k5_scan m hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 6 (10!)`: no positive `m < 160` whose product of 6 consecutive integers `10 !`
divides. Each chunk is one `decide +kernel` on at most 128 values of `m`; the scan assembles the
chunks by `Erdos394Gap.lohi_split`. -/
theorem ten_k6_chunk_000 : ∀ m, 0 ≤ m → m < 128 →
    0 < m → m < 160 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 6, (m + i) := by
  decide +kernel
theorem ten_k6_chunk_001 : ∀ m, 128 ≤ m → m < 161 →
    0 < m → m < 160 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 6, (m + i) := by
  decide +kernel
/-- The exhaustion for `t 6 (10!)`: the 2 chunks, on every positive `m < 160`. -/
theorem ten_k6_scan : ∀ m, 0 < m → m < 160 → ¬ 10 ! ∣ ∏ i ∈ Finset.range 6, (m + i) := by
  intro m h0 h1
  exact (lohi_split
      (ten_k6_chunk_000)
      (ten_k6_chunk_001)) m (Nat.zero_le m) (Nat.lt_succ_of_lt h1) h0 h1

/-- `t 6 (10!) = 160`: `10 !` divides the product from `160` (`decide`) and no product from a
positive `m < 160` (the exhaustion above). -/
theorem ten_k6 : t 6 (10 !) = 160 := by
  refine t_eq_of (n := 10 !) (k := 6) (v := 160) (by decide) (by decide) ?_
  intro m hm hpos
  exact ten_k6_scan m hpos (Finset.mem_range.1 hm)

/-- `t 7 (10!) = 30`. -/
theorem ten_k7 : t 7 (10 !) = 30 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 8 (10!) = 9`. -/
theorem ten_k8 : t 8 (10 !) = 9 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 9 (10!) = 2`. -/
theorem ten_k9 : t 9 (10 !) = 2 := t_eq_of (by decide) (by decide) (by decide)

/-- The factorial-gap property for `n = 10`, in the shape of the upstream declaration
`erdos_394.variants.factorial_gap_10`: every `k` with `2 ≤ k < 10` satisfies
`t k (n!) < t (k-1) (n!) - 1`. Each value of `t` is recomputed from the upstream `sInf`
by the upstream API lemma `Erdos394.t_eq_of` (witness at `v`, exhaustion below `v`), in the
theorems above. -/
theorem gap_raw_ten : ∀ k, 2 ≤ k → k < 10 → t k (10 !) < t (k - 1) (10 !) - 1 := by
  have h1 := ten_k1
  have h2 := ten_k2
  have h3 := ten_k3
  have h4 := ten_k4
  have h5 := ten_k5
  have h6 := ten_k6
  have h7 := ten_k7
  have h8 := ten_k8
  have h9 := ten_k9
  intro k hk2 hkn
  interval_cases k
  all_goals simp only [Nat.reduceSub]
  all_goals omega

end Erdos394Gap
