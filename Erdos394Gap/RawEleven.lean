module
public import Erdos394Gap.Defs
public import Erdos394Gap.Residue
public import Mathlib

open scoped Nat

@[expose] public section

namespace Erdos394Gap

/-- `t 1 (11!) = 39916800`: the least positive multiple of `11!`. -/
theorem eleven_k1 : t 1 (11 !) = 39916800 := t_one (by decide)

/-- Exhaustion for `t 2 (11!)`: no positive `m < 3628800` whose product of 2 consecutive integers
`11 !` divides. Writing `m = 1155 * j + r`, only the 16 residues `r < 1155` whose own product of
2 consecutive integers `1155` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 1155` is filtered there); each chunk is one `decide +kernel` on that
list and at most 128 values of `j` (at most 2048 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem eleven_k2_residues : ∀ r ∈ goodResidues 1155 2, r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ) := by
  decide +kernel
theorem eleven_k2_chunk_000 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 0 ≤ j → j < 128 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_001 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 128 ≤ j → j < 256 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_002 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 256 ≤ j → j < 384 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_003 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 384 ≤ j → j < 512 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_004 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 512 ≤ j → j < 640 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_005 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 640 ≤ j → j < 768 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_006 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 768 ≤ j → j < 896 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_007 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 896 ≤ j → j < 1024 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_008 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1024 ≤ j → j < 1152 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_009 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1152 ≤ j → j < 1280 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_010 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1280 ≤ j → j < 1408 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_011 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1408 ≤ j → j < 1536 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_012 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1536 ≤ j → j < 1664 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_013 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1664 ≤ j → j < 1792 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_014 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1792 ≤ j → j < 1920 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_015 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1920 ≤ j → j < 2048 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_016 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2048 ≤ j → j < 2176 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_017 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2176 ≤ j → j < 2304 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_018 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2304 ≤ j → j < 2432 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_019 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2432 ≤ j → j < 2560 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_020 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2560 ≤ j → j < 2688 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_021 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2688 ≤ j → j < 2816 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_022 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2816 ≤ j → j < 2944 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_023 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2944 ≤ j → j < 3072 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem eleven_k2_chunk_024 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 3072 ≤ j → j < 3142 →
    0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 2 (11!)`: the 25 chunks, on every residue class and every `j`. -/
theorem eleven_k2_scan : ∀ r ∈ goodResidues 1155 2, ∀ j, j < 3628800 / 1155 + 1 → 0 < 1155 * j + r → 1155 * j + r < 3628800 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  intro r hr j hj h0 h1
  exact (lohi_split
      (lohi_split
        (lohi_split
          (lohi_split
            (eleven_k2_chunk_000 r (eleven_k2_residues r hr))
            (lohi_split
              (eleven_k2_chunk_001 r (eleven_k2_residues r hr))
              (eleven_k2_chunk_002 r (eleven_k2_residues r hr))))
          (lohi_split
            (eleven_k2_chunk_003 r (eleven_k2_residues r hr))
            (lohi_split
              (eleven_k2_chunk_004 r (eleven_k2_residues r hr))
              (eleven_k2_chunk_005 r (eleven_k2_residues r hr)))))
        (lohi_split
          (lohi_split
            (eleven_k2_chunk_006 r (eleven_k2_residues r hr))
            (lohi_split
              (eleven_k2_chunk_007 r (eleven_k2_residues r hr))
              (eleven_k2_chunk_008 r (eleven_k2_residues r hr))))
          (lohi_split
            (eleven_k2_chunk_009 r (eleven_k2_residues r hr))
            (lohi_split
              (eleven_k2_chunk_010 r (eleven_k2_residues r hr))
              (eleven_k2_chunk_011 r (eleven_k2_residues r hr))))))
      (lohi_split
        (lohi_split
          (lohi_split
            (eleven_k2_chunk_012 r (eleven_k2_residues r hr))
            (lohi_split
              (eleven_k2_chunk_013 r (eleven_k2_residues r hr))
              (eleven_k2_chunk_014 r (eleven_k2_residues r hr))))
          (lohi_split
            (eleven_k2_chunk_015 r (eleven_k2_residues r hr))
            (lohi_split
              (eleven_k2_chunk_016 r (eleven_k2_residues r hr))
              (eleven_k2_chunk_017 r (eleven_k2_residues r hr)))))
        (lohi_split
          (lohi_split
            (eleven_k2_chunk_018 r (eleven_k2_residues r hr))
            (lohi_split
              (eleven_k2_chunk_019 r (eleven_k2_residues r hr))
              (eleven_k2_chunk_020 r (eleven_k2_residues r hr))))
          (lohi_split
            (lohi_split
              (eleven_k2_chunk_021 r (eleven_k2_residues r hr))
              (eleven_k2_chunk_022 r (eleven_k2_residues r hr)))
            (lohi_split
              (eleven_k2_chunk_023 r (eleven_k2_residues r hr))
              (eleven_k2_chunk_024 r (eleven_k2_residues r hr))))))) j (Nat.zero_le j) hj h0 h1

/-- `t 2 (11!) = 3628800`: `11 !` divides the product from `3628800` (`decide`) and no product from a
positive `m < 3628800` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem eleven_k2 : t 2 (11 !) = 3628800 := by
  refine t_eq_of (n := 11 !) (k := 2) (v := 3628800) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 11 !) (k := 2) (v := 3628800) (M := 1155) (by decide) (by decide) eleven_k2_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 3 (11!)`: no positive `m < 246400` whose product of 3 consecutive integers `11
!` divides. Writing `m = 385 * j + r`, only the 27 residues `r < 385` whose own product of 3
consecutive integers `385` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 385` is filtered there); each chunk is one `decide +kernel` on that list
and at most 128 values of `j` (at most 3456 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem eleven_k3_residues : ∀ r ∈ goodResidues 385 3, r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ) := by
  decide +kernel
theorem eleven_k3_chunk_000 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 0 ≤ j → j < 128 →
    0 < 385 * j + r → 385 * j + r < 246400 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
theorem eleven_k3_chunk_001 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 128 ≤ j → j < 256 →
    0 < 385 * j + r → 385 * j + r < 246400 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
theorem eleven_k3_chunk_002 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 256 ≤ j → j < 384 →
    0 < 385 * j + r → 385 * j + r < 246400 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
theorem eleven_k3_chunk_003 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 384 ≤ j → j < 512 →
    0 < 385 * j + r → 385 * j + r < 246400 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
theorem eleven_k3_chunk_004 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 512 ≤ j → j < 640 →
    0 < 385 * j + r → 385 * j + r < 246400 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
theorem eleven_k3_chunk_005 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 640 ≤ j → j < 641 →
    0 < 385 * j + r → 385 * j + r < 246400 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 3 (11!)`: the 6 chunks, on every residue class and every `j`. -/
theorem eleven_k3_scan : ∀ r ∈ goodResidues 385 3, ∀ j, j < 246400 / 385 + 1 → 0 < 385 * j + r → 385 * j + r < 246400 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  intro r hr j hj h0 h1
  exact (lohi_split
      (lohi_split
        (eleven_k3_chunk_000 r (eleven_k3_residues r hr))
        (lohi_split
          (eleven_k3_chunk_001 r (eleven_k3_residues r hr))
          (eleven_k3_chunk_002 r (eleven_k3_residues r hr))))
      (lohi_split
        (eleven_k3_chunk_003 r (eleven_k3_residues r hr))
        (lohi_split
          (eleven_k3_chunk_004 r (eleven_k3_residues r hr))
          (eleven_k3_chunk_005 r (eleven_k3_residues r hr))))) j (Nat.zero_le j) hj h0 h1

/-- `t 3 (11!) = 246400`: `11 !` divides the product from `246400` (`decide`) and no product from a
positive `m < 246400` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem eleven_k3 : t 3 (11 !) = 246400 := by
  refine t_eq_of (n := 11 !) (k := 3) (v := 246400) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 11 !) (k := 3) (v := 246400) (M := 385) (by decide) (by decide) eleven_k3_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 4 (11!)`: no positive `m < 8448` whose product of 4 consecutive integers `11
!` divides. Writing `m = 385 * j + r`, only the 64 residues `r < 385` whose own product of 4
consecutive integers `385` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 385` is filtered there); each chunk is one `decide +kernel` on that list
and at most 22 values of `j` (at most 1408 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem eleven_k4_residues : ∀ r ∈ goodResidues 385 4, r ∈ (↑[0, 19, 20, 32, 33, 42, 53, 54, 55, 63, 74, 75, 77, 88, 97, 98, 109, 110, 118, 119, 130, 132, 140, 152, 153, 154, 165, 173, 174, 175, 187, 195, 207, 208, 209, 217, 228, 229, 230, 242, 250, 252, 263, 264, 272, 273, 284, 285, 294, 305, 307, 308, 319, 327, 328, 329, 340, 349, 350, 362, 363, 382, 383, 384] : Multiset ℕ) := by
  decide +kernel
theorem eleven_k4_chunk_000 : ∀ r ∈ (↑[0, 19, 20, 32, 33, 42, 53, 54, 55, 63, 74, 75, 77, 88, 97, 98, 109, 110, 118, 119, 130, 132, 140, 152, 153, 154, 165, 173, 174, 175, 187, 195, 207, 208, 209, 217, 228, 229, 230, 242, 250, 252, 263, 264, 272, 273, 284, 285, 294, 305, 307, 308, 319, 327, 328, 329, 340, 349, 350, 362, 363, 382, 383, 384] : Multiset ℕ), ∀ j, 0 ≤ j → j < 22 →
    0 < 385 * j + r → 385 * j + r < 8448 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 4, (385 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 4 (11!)`: the 1 chunk, on every residue class and every `j`. -/
theorem eleven_k4_scan : ∀ r ∈ goodResidues 385 4, ∀ j, j < 8448 / 385 + 1 → 0 < 385 * j + r → 385 * j + r < 8448 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 4, (385 * j + r + i) := by
  intro r hr j hj h0 h1
  exact eleven_k4_chunk_000 r (eleven_k4_residues r hr) j (Nat.zero_le j) hj h0 h1

/-- `t 4 (11!) = 8448`: `11 !` divides the product from `8448` (`decide`) and no product from a
positive `m < 8448` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem eleven_k4 : t 4 (11 !) = 8448 := by
  refine t_eq_of (n := 11 !) (k := 4) (v := 8448) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 11 !) (k := 4) (v := 8448) (M := 385) (by decide) (by decide) eleven_k4_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 5 (11!)`: no positive `m < 348` whose product of 5 consecutive integers `11 !`
divides. Writing `m = 77 * j + r`, only the 25 residues `r < 77` whose own product of 5
consecutive integers `77` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 77` is filtered there); each chunk is one `decide +kernel` on that list
and at most 5 values of `j` (at most 125 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem eleven_k5_residues : ∀ r ∈ goodResidues 77 5, r ∈ (↑[0, 7, 10, 11, 18, 19, 20, 21, 31, 32, 33, 40, 41, 42, 52, 53, 54, 55, 62, 63, 66, 73, 74, 75, 76] : Multiset ℕ) := by
  decide +kernel
theorem eleven_k5_chunk_000 : ∀ r ∈ (↑[0, 7, 10, 11, 18, 19, 20, 21, 31, 32, 33, 40, 41, 42, 52, 53, 54, 55, 62, 63, 66, 73, 74, 75, 76] : Multiset ℕ), ∀ j, 0 ≤ j → j < 5 →
    0 < 77 * j + r → 77 * j + r < 348 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 5, (77 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 5 (11!)`: the 1 chunk, on every residue class and every `j`. -/
theorem eleven_k5_scan : ∀ r ∈ goodResidues 77 5, ∀ j, j < 348 / 77 + 1 → 0 < 77 * j + r → 77 * j + r < 348 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 5, (77 * j + r + i) := by
  intro r hr j hj h0 h1
  exact eleven_k5_chunk_000 r (eleven_k5_residues r hr) j (Nat.zero_le j) hj h0 h1

/-- `t 5 (11!) = 348`: `11 !` divides the product from `348` (`decide`) and no product from a
positive `m < 348` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem eleven_k5 : t 5 (11 !) = 348 := by
  refine t_eq_of (n := 11 !) (k := 5) (v := 348) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 11 !) (k := 5) (v := 348) (M := 77) (by decide) (by decide) eleven_k5_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 6 (11!)`: no positive `m < 160` whose product of 6 consecutive integers `11 !`
divides. Each chunk is one `decide +kernel` on at most 128 values of `m`; the scan assembles the
chunks by `Erdos394Gap.lohi_split`. -/
theorem eleven_k6_chunk_000 : ∀ m, 0 ≤ m → m < 128 →
    0 < m → m < 160 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 6, (m + i) := by
  decide +kernel
theorem eleven_k6_chunk_001 : ∀ m, 128 ≤ m → m < 161 →
    0 < m → m < 160 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 6, (m + i) := by
  decide +kernel
/-- The exhaustion for `t 6 (11!)`: the 2 chunks, on every positive `m < 160`. -/
theorem eleven_k6_scan : ∀ m, 0 < m → m < 160 → ¬ 11 ! ∣ ∏ i ∈ Finset.range 6, (m + i) := by
  intro m h0 h1
  exact (lohi_split
      (eleven_k6_chunk_000)
      (eleven_k6_chunk_001)) m (Nat.zero_le m) (Nat.lt_succ_of_lt h1) h0 h1

/-- `t 6 (11!) = 160`: `11 !` divides the product from `160` (`decide`) and no product from a
positive `m < 160` (the exhaustion above). -/
theorem eleven_k6 : t 6 (11 !) = 160 := by
  refine t_eq_of (n := 11 !) (k := 6) (v := 160) (by decide) (by decide) ?_
  intro m hm hpos
  exact eleven_k6_scan m hpos (Finset.mem_range.1 hm)

/-- `t 7 (11!) = 30`. -/
theorem eleven_k7 : t 7 (11 !) = 30 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 8 (11!) = 9`. -/
theorem eleven_k8 : t 8 (11 !) = 9 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 9 (11!) = 4`. -/
theorem eleven_k9 : t 9 (11 !) = 4 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 10 (11!) = 2`. -/
theorem eleven_k10 : t 10 (11 !) = 2 := t_eq_of (by decide) (by decide) (by decide)

/-- The factorial-gap property for `n = 11`, in the shape of the upstream declaration
`erdos_394.variants.factorial_gap_10`: every `k` with `2 ≤ k < 11` satisfies
`t k (n!) < t (k-1) (n!) - 1`. Each value of `t` is recomputed from the upstream `sInf`
by the upstream API lemma `Erdos394.t_eq_of` (witness at `v`, exhaustion below `v`), in the
theorems above. -/
theorem gap_raw_eleven : ∀ k, 2 ≤ k → k < 11 → t k (11 !) < t (k - 1) (11 !) - 1 := by
  have h1 := eleven_k1
  have h2 := eleven_k2
  have h3 := eleven_k3
  have h4 := eleven_k4
  have h5 := eleven_k5
  have h6 := eleven_k6
  have h7 := eleven_k7
  have h8 := eleven_k8
  have h9 := eleven_k9
  have h10 := eleven_k10
  intro k hk2 hkn
  interval_cases k
  all_goals simp only [Nat.reduceSub]
  all_goals omega

end Erdos394Gap
