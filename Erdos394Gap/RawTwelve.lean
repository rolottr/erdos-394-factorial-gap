module
public import Erdos394Gap.Defs
public import Erdos394Gap.Residue
public import Mathlib

open scoped Nat

@[expose] public section

namespace Erdos394Gap

/-- `t 1 (12!) = 479001600`: the least positive multiple of `12!`. -/
theorem twelve_k1 : t 1 (12 !) = 479001600 := t_one (by decide)

/-- Exhaustion for `t 2 (12!)`: no positive `m < 20916224` whose product of 2 consecutive integers
`12 !` divides. Writing `m = 1155 * j + r`, only the 16 residues `r < 1155` whose own product of
2 consecutive integers `1155` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 1155` is filtered there); each chunk is one `decide +kernel` on that
list and at most 128 values of `j` (at most 2048 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem twelve_k2_residues : ∀ r ∈ goodResidues 1155 2, r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ) := by
  decide +kernel
theorem twelve_k2_chunk_000 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 0 ≤ j → j < 128 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_001 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 128 ≤ j → j < 256 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_002 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 256 ≤ j → j < 384 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_003 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 384 ≤ j → j < 512 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_004 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 512 ≤ j → j < 640 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_005 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 640 ≤ j → j < 768 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_006 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 768 ≤ j → j < 896 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_007 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 896 ≤ j → j < 1024 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_008 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1024 ≤ j → j < 1152 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_009 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1152 ≤ j → j < 1280 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_010 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1280 ≤ j → j < 1408 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_011 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1408 ≤ j → j < 1536 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_012 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1536 ≤ j → j < 1664 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_013 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1664 ≤ j → j < 1792 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_014 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1792 ≤ j → j < 1920 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_015 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 1920 ≤ j → j < 2048 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_016 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2048 ≤ j → j < 2176 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_017 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2176 ≤ j → j < 2304 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_018 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2304 ≤ j → j < 2432 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_019 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2432 ≤ j → j < 2560 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_020 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2560 ≤ j → j < 2688 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_021 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2688 ≤ j → j < 2816 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_022 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2816 ≤ j → j < 2944 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_023 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 2944 ≤ j → j < 3072 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_024 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 3072 ≤ j → j < 3200 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_025 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 3200 ≤ j → j < 3328 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_026 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 3328 ≤ j → j < 3456 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_027 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 3456 ≤ j → j < 3584 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_028 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 3584 ≤ j → j < 3712 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_029 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 3712 ≤ j → j < 3840 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_030 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 3840 ≤ j → j < 3968 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_031 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 3968 ≤ j → j < 4096 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_032 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 4096 ≤ j → j < 4224 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_033 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 4224 ≤ j → j < 4352 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_034 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 4352 ≤ j → j < 4480 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_035 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 4480 ≤ j → j < 4608 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_036 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 4608 ≤ j → j < 4736 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_037 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 4736 ≤ j → j < 4864 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_038 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 4864 ≤ j → j < 4992 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_039 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 4992 ≤ j → j < 5120 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_040 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 5120 ≤ j → j < 5248 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_041 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 5248 ≤ j → j < 5376 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_042 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 5376 ≤ j → j < 5504 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_043 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 5504 ≤ j → j < 5632 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_044 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 5632 ≤ j → j < 5760 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_045 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 5760 ≤ j → j < 5888 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_046 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 5888 ≤ j → j < 6016 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_047 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 6016 ≤ j → j < 6144 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_048 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 6144 ≤ j → j < 6272 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_049 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 6272 ≤ j → j < 6400 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_050 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 6400 ≤ j → j < 6528 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_051 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 6528 ≤ j → j < 6656 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_052 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 6656 ≤ j → j < 6784 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_053 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 6784 ≤ j → j < 6912 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_054 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 6912 ≤ j → j < 7040 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_055 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 7040 ≤ j → j < 7168 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_056 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 7168 ≤ j → j < 7296 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_057 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 7296 ≤ j → j < 7424 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_058 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 7424 ≤ j → j < 7552 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_059 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 7552 ≤ j → j < 7680 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_060 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 7680 ≤ j → j < 7808 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_061 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 7808 ≤ j → j < 7936 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_062 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 7936 ≤ j → j < 8064 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_063 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 8064 ≤ j → j < 8192 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_064 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 8192 ≤ j → j < 8320 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_065 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 8320 ≤ j → j < 8448 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_066 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 8448 ≤ j → j < 8576 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_067 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 8576 ≤ j → j < 8704 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_068 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 8704 ≤ j → j < 8832 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_069 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 8832 ≤ j → j < 8960 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_070 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 8960 ≤ j → j < 9088 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_071 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 9088 ≤ j → j < 9216 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_072 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 9216 ≤ j → j < 9344 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_073 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 9344 ≤ j → j < 9472 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_074 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 9472 ≤ j → j < 9600 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_075 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 9600 ≤ j → j < 9728 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_076 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 9728 ≤ j → j < 9856 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_077 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 9856 ≤ j → j < 9984 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_078 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 9984 ≤ j → j < 10112 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_079 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 10112 ≤ j → j < 10240 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_080 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 10240 ≤ j → j < 10368 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_081 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 10368 ≤ j → j < 10496 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_082 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 10496 ≤ j → j < 10624 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_083 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 10624 ≤ j → j < 10752 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_084 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 10752 ≤ j → j < 10880 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_085 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 10880 ≤ j → j < 11008 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_086 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 11008 ≤ j → j < 11136 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_087 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 11136 ≤ j → j < 11264 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_088 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 11264 ≤ j → j < 11392 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_089 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 11392 ≤ j → j < 11520 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_090 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 11520 ≤ j → j < 11648 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_091 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 11648 ≤ j → j < 11776 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_092 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 11776 ≤ j → j < 11904 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_093 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 11904 ≤ j → j < 12032 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_094 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 12032 ≤ j → j < 12160 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_095 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 12160 ≤ j → j < 12288 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_096 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 12288 ≤ j → j < 12416 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_097 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 12416 ≤ j → j < 12544 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_098 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 12544 ≤ j → j < 12672 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_099 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 12672 ≤ j → j < 12800 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_100 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 12800 ≤ j → j < 12928 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_101 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 12928 ≤ j → j < 13056 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_102 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 13056 ≤ j → j < 13184 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_103 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 13184 ≤ j → j < 13312 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_104 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 13312 ≤ j → j < 13440 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_105 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 13440 ≤ j → j < 13568 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_106 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 13568 ≤ j → j < 13696 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_107 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 13696 ≤ j → j < 13824 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_108 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 13824 ≤ j → j < 13952 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_109 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 13952 ≤ j → j < 14080 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_110 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 14080 ≤ j → j < 14208 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_111 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 14208 ≤ j → j < 14336 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_112 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 14336 ≤ j → j < 14464 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_113 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 14464 ≤ j → j < 14592 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_114 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 14592 ≤ j → j < 14720 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_115 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 14720 ≤ j → j < 14848 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_116 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 14848 ≤ j → j < 14976 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_117 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 14976 ≤ j → j < 15104 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_118 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 15104 ≤ j → j < 15232 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_119 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 15232 ≤ j → j < 15360 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_120 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 15360 ≤ j → j < 15488 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_121 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 15488 ≤ j → j < 15616 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_122 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 15616 ≤ j → j < 15744 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_123 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 15744 ≤ j → j < 15872 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_124 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 15872 ≤ j → j < 16000 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_125 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 16000 ≤ j → j < 16128 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_126 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 16128 ≤ j → j < 16256 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_127 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 16256 ≤ j → j < 16384 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_128 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 16384 ≤ j → j < 16512 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_129 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 16512 ≤ j → j < 16640 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_130 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 16640 ≤ j → j < 16768 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_131 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 16768 ≤ j → j < 16896 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_132 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 16896 ≤ j → j < 17024 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_133 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 17024 ≤ j → j < 17152 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_134 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 17152 ≤ j → j < 17280 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_135 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 17280 ≤ j → j < 17408 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_136 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 17408 ≤ j → j < 17536 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_137 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 17536 ≤ j → j < 17664 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_138 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 17664 ≤ j → j < 17792 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_139 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 17792 ≤ j → j < 17920 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_140 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 17920 ≤ j → j < 18048 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
theorem twelve_k2_chunk_141 : ∀ r ∈ (↑[0, 209, 230, 329, 384, 440, 539, 560, 594, 615, 714, 770, 825, 924, 945, 1154] : Multiset ℕ), ∀ j, 18048 ≤ j → j < 18110 →
    0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 2 (12!)`: the 142 chunks, on every residue class and every `j`. -/
theorem twelve_k2_scan : ∀ r ∈ goodResidues 1155 2, ∀ j, j < 20916224 / 1155 + 1 → 0 < 1155 * j + r → 1155 * j + r < 20916224 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 2, (1155 * j + r + i) := by
  intro r hr j hj h0 h1
  exact (lohi_split
      (lohi_split
        (lohi_split
          (lohi_split
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_000 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_001 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_002 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_003 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_004 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_005 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_006 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_007 r (twelve_k2_residues r hr)))))
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_008 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_009 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_010 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_011 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_012 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_013 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_014 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_015 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_016 r (twelve_k2_residues r hr)))))))
          (lohi_split
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_017 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_018 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_019 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_020 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_021 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_022 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_023 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_024 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_025 r (twelve_k2_residues r hr))))))
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_026 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_027 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_028 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_029 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_030 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_031 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_032 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_033 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_034 r (twelve_k2_residues r hr))))))))
        (lohi_split
          (lohi_split
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_035 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_036 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_037 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_038 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_039 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_040 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_041 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_042 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_043 r (twelve_k2_residues r hr))))))
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_044 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_045 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_046 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_047 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_048 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_049 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_050 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_051 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_052 r (twelve_k2_residues r hr)))))))
          (lohi_split
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_053 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_054 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_055 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_056 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_057 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_058 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_059 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_060 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_061 r (twelve_k2_residues r hr))))))
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_062 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_063 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_064 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_065 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_066 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_067 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_068 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_069 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_070 r (twelve_k2_residues r hr)))))))))
      (lohi_split
        (lohi_split
          (lohi_split
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_071 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_072 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_073 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_074 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_075 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_076 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_077 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_078 r (twelve_k2_residues r hr)))))
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_079 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_080 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_081 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_082 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_083 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_084 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_085 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_086 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_087 r (twelve_k2_residues r hr)))))))
          (lohi_split
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_088 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_089 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_090 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_091 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_092 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_093 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_094 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_095 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_096 r (twelve_k2_residues r hr))))))
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_097 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_098 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_099 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_100 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_101 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_102 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_103 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_104 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_105 r (twelve_k2_residues r hr))))))))
        (lohi_split
          (lohi_split
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_106 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_107 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_108 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_109 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_110 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_111 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_112 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_113 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_114 r (twelve_k2_residues r hr))))))
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_115 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_116 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_117 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_118 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_119 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_120 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_121 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_122 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_123 r (twelve_k2_residues r hr)))))))
          (lohi_split
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_124 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_125 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_126 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_127 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_128 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_129 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_130 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_131 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_132 r (twelve_k2_residues r hr))))))
            (lohi_split
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_133 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_134 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_135 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_136 r (twelve_k2_residues r hr))))
              (lohi_split
                (lohi_split
                  (twelve_k2_chunk_137 r (twelve_k2_residues r hr))
                  (twelve_k2_chunk_138 r (twelve_k2_residues r hr)))
                (lohi_split
                  (twelve_k2_chunk_139 r (twelve_k2_residues r hr))
                  (lohi_split
                    (twelve_k2_chunk_140 r (twelve_k2_residues r hr))
                    (twelve_k2_chunk_141 r (twelve_k2_residues r hr)))))))))) j (Nat.zero_le j) hj h0 h1

/-- `t 2 (12!) = 20916224`: `12 !` divides the product from `20916224` (`decide`) and no product from a
positive `m < 20916224` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem twelve_k2 : t 2 (12 !) = 20916224 := by
  refine t_eq_of (n := 12 !) (k := 2) (v := 20916224) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 12 !) (k := 2) (v := 20916224) (M := 1155) (by decide) (by decide) twelve_k2_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 3 (12!)`: no positive `m < 344574` whose product of 3 consecutive integers `12
!` divides. Writing `m = 385 * j + r`, only the 27 residues `r < 385` whose own product of 3
consecutive integers `385` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 385` is filtered there); each chunk is one `decide +kernel` on that list
and at most 128 values of `j` (at most 3456 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem twelve_k3_residues : ∀ r ∈ goodResidues 385 3, r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ) := by
  decide +kernel
theorem twelve_k3_chunk_000 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 0 ≤ j → j < 128 →
    0 < 385 * j + r → 385 * j + r < 344574 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k3_chunk_001 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 128 ≤ j → j < 256 →
    0 < 385 * j + r → 385 * j + r < 344574 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k3_chunk_002 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 256 ≤ j → j < 384 →
    0 < 385 * j + r → 385 * j + r < 344574 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k3_chunk_003 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 384 ≤ j → j < 512 →
    0 < 385 * j + r → 385 * j + r < 344574 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k3_chunk_004 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 512 ≤ j → j < 640 →
    0 < 385 * j + r → 385 * j + r < 344574 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k3_chunk_005 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 640 ≤ j → j < 768 →
    0 < 385 * j + r → 385 * j + r < 344574 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k3_chunk_006 : ∀ r ∈ (↑[0, 20, 33, 54, 55, 75, 98, 110, 119, 153, 154, 174, 175, 208, 209, 229, 230, 264, 273, 285, 308, 328, 329, 350, 363, 383, 384] : Multiset ℕ), ∀ j, 768 ≤ j → j < 895 →
    0 < 385 * j + r → 385 * j + r < 344574 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 3 (12!)`: the 7 chunks, on every residue class and every `j`. -/
theorem twelve_k3_scan : ∀ r ∈ goodResidues 385 3, ∀ j, j < 344574 / 385 + 1 → 0 < 385 * j + r → 385 * j + r < 344574 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 3, (385 * j + r + i) := by
  intro r hr j hj h0 h1
  exact (lohi_split
      (lohi_split
        (twelve_k3_chunk_000 r (twelve_k3_residues r hr))
        (lohi_split
          (twelve_k3_chunk_001 r (twelve_k3_residues r hr))
          (twelve_k3_chunk_002 r (twelve_k3_residues r hr))))
      (lohi_split
        (lohi_split
          (twelve_k3_chunk_003 r (twelve_k3_residues r hr))
          (twelve_k3_chunk_004 r (twelve_k3_residues r hr)))
        (lohi_split
          (twelve_k3_chunk_005 r (twelve_k3_residues r hr))
          (twelve_k3_chunk_006 r (twelve_k3_residues r hr))))) j (Nat.zero_le j) hj h0 h1

/-- `t 3 (12!) = 344574`: `12 !` divides the product from `344574` (`decide`) and no product from a
positive `m < 344574` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem twelve_k3 : t 3 (12 !) = 344574 := by
  refine t_eq_of (n := 12 !) (k := 3) (v := 344574) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 12 !) (k := 3) (v := 344574) (M := 385) (by decide) (by decide) twelve_k3_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 4 (12!)`: no positive `m < 180222` whose product of 4 consecutive integers `12
!` divides. Writing `m = 385 * j + r`, only the 64 residues `r < 385` whose own product of 4
consecutive integers `385` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 385` is filtered there); each chunk is one `decide +kernel` on that list
and at most 64 values of `j` (at most 4096 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem twelve_k4_residues : ∀ r ∈ goodResidues 385 4, r ∈ (↑[0, 19, 20, 32, 33, 42, 53, 54, 55, 63, 74, 75, 77, 88, 97, 98, 109, 110, 118, 119, 130, 132, 140, 152, 153, 154, 165, 173, 174, 175, 187, 195, 207, 208, 209, 217, 228, 229, 230, 242, 250, 252, 263, 264, 272, 273, 284, 285, 294, 305, 307, 308, 319, 327, 328, 329, 340, 349, 350, 362, 363, 382, 383, 384] : Multiset ℕ) := by
  decide +kernel
theorem twelve_k4_chunk_000 : ∀ r ∈ (↑[0, 19, 20, 32, 33, 42, 53, 54, 55, 63, 74, 75, 77, 88, 97, 98, 109, 110, 118, 119, 130, 132, 140, 152, 153, 154, 165, 173, 174, 175, 187, 195, 207, 208, 209, 217, 228, 229, 230, 242, 250, 252, 263, 264, 272, 273, 284, 285, 294, 305, 307, 308, 319, 327, 328, 329, 340, 349, 350, 362, 363, 382, 383, 384] : Multiset ℕ), ∀ j, 0 ≤ j → j < 64 →
    0 < 385 * j + r → 385 * j + r < 180222 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 4, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k4_chunk_001 : ∀ r ∈ (↑[0, 19, 20, 32, 33, 42, 53, 54, 55, 63, 74, 75, 77, 88, 97, 98, 109, 110, 118, 119, 130, 132, 140, 152, 153, 154, 165, 173, 174, 175, 187, 195, 207, 208, 209, 217, 228, 229, 230, 242, 250, 252, 263, 264, 272, 273, 284, 285, 294, 305, 307, 308, 319, 327, 328, 329, 340, 349, 350, 362, 363, 382, 383, 384] : Multiset ℕ), ∀ j, 64 ≤ j → j < 128 →
    0 < 385 * j + r → 385 * j + r < 180222 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 4, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k4_chunk_002 : ∀ r ∈ (↑[0, 19, 20, 32, 33, 42, 53, 54, 55, 63, 74, 75, 77, 88, 97, 98, 109, 110, 118, 119, 130, 132, 140, 152, 153, 154, 165, 173, 174, 175, 187, 195, 207, 208, 209, 217, 228, 229, 230, 242, 250, 252, 263, 264, 272, 273, 284, 285, 294, 305, 307, 308, 319, 327, 328, 329, 340, 349, 350, 362, 363, 382, 383, 384] : Multiset ℕ), ∀ j, 128 ≤ j → j < 192 →
    0 < 385 * j + r → 385 * j + r < 180222 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 4, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k4_chunk_003 : ∀ r ∈ (↑[0, 19, 20, 32, 33, 42, 53, 54, 55, 63, 74, 75, 77, 88, 97, 98, 109, 110, 118, 119, 130, 132, 140, 152, 153, 154, 165, 173, 174, 175, 187, 195, 207, 208, 209, 217, 228, 229, 230, 242, 250, 252, 263, 264, 272, 273, 284, 285, 294, 305, 307, 308, 319, 327, 328, 329, 340, 349, 350, 362, 363, 382, 383, 384] : Multiset ℕ), ∀ j, 192 ≤ j → j < 256 →
    0 < 385 * j + r → 385 * j + r < 180222 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 4, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k4_chunk_004 : ∀ r ∈ (↑[0, 19, 20, 32, 33, 42, 53, 54, 55, 63, 74, 75, 77, 88, 97, 98, 109, 110, 118, 119, 130, 132, 140, 152, 153, 154, 165, 173, 174, 175, 187, 195, 207, 208, 209, 217, 228, 229, 230, 242, 250, 252, 263, 264, 272, 273, 284, 285, 294, 305, 307, 308, 319, 327, 328, 329, 340, 349, 350, 362, 363, 382, 383, 384] : Multiset ℕ), ∀ j, 256 ≤ j → j < 320 →
    0 < 385 * j + r → 385 * j + r < 180222 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 4, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k4_chunk_005 : ∀ r ∈ (↑[0, 19, 20, 32, 33, 42, 53, 54, 55, 63, 74, 75, 77, 88, 97, 98, 109, 110, 118, 119, 130, 132, 140, 152, 153, 154, 165, 173, 174, 175, 187, 195, 207, 208, 209, 217, 228, 229, 230, 242, 250, 252, 263, 264, 272, 273, 284, 285, 294, 305, 307, 308, 319, 327, 328, 329, 340, 349, 350, 362, 363, 382, 383, 384] : Multiset ℕ), ∀ j, 320 ≤ j → j < 384 →
    0 < 385 * j + r → 385 * j + r < 180222 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 4, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k4_chunk_006 : ∀ r ∈ (↑[0, 19, 20, 32, 33, 42, 53, 54, 55, 63, 74, 75, 77, 88, 97, 98, 109, 110, 118, 119, 130, 132, 140, 152, 153, 154, 165, 173, 174, 175, 187, 195, 207, 208, 209, 217, 228, 229, 230, 242, 250, 252, 263, 264, 272, 273, 284, 285, 294, 305, 307, 308, 319, 327, 328, 329, 340, 349, 350, 362, 363, 382, 383, 384] : Multiset ℕ), ∀ j, 384 ≤ j → j < 448 →
    0 < 385 * j + r → 385 * j + r < 180222 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 4, (385 * j + r + i) := by
  decide +kernel
theorem twelve_k4_chunk_007 : ∀ r ∈ (↑[0, 19, 20, 32, 33, 42, 53, 54, 55, 63, 74, 75, 77, 88, 97, 98, 109, 110, 118, 119, 130, 132, 140, 152, 153, 154, 165, 173, 174, 175, 187, 195, 207, 208, 209, 217, 228, 229, 230, 242, 250, 252, 263, 264, 272, 273, 284, 285, 294, 305, 307, 308, 319, 327, 328, 329, 340, 349, 350, 362, 363, 382, 383, 384] : Multiset ℕ), ∀ j, 448 ≤ j → j < 469 →
    0 < 385 * j + r → 385 * j + r < 180222 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 4, (385 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 4 (12!)`: the 8 chunks, on every residue class and every `j`. -/
theorem twelve_k4_scan : ∀ r ∈ goodResidues 385 4, ∀ j, j < 180222 / 385 + 1 → 0 < 385 * j + r → 385 * j + r < 180222 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 4, (385 * j + r + i) := by
  intro r hr j hj h0 h1
  exact (lohi_split
      (lohi_split
        (lohi_split
          (twelve_k4_chunk_000 r (twelve_k4_residues r hr))
          (twelve_k4_chunk_001 r (twelve_k4_residues r hr)))
        (lohi_split
          (twelve_k4_chunk_002 r (twelve_k4_residues r hr))
          (twelve_k4_chunk_003 r (twelve_k4_residues r hr))))
      (lohi_split
        (lohi_split
          (twelve_k4_chunk_004 r (twelve_k4_residues r hr))
          (twelve_k4_chunk_005 r (twelve_k4_residues r hr)))
        (lohi_split
          (twelve_k4_chunk_006 r (twelve_k4_residues r hr))
          (twelve_k4_chunk_007 r (twelve_k4_residues r hr))))) j (Nat.zero_le j) hj h0 h1

/-- `t 4 (12!) = 180222`: `12 !` divides the product from `180222` (`decide`) and no product from a
positive `m < 180222` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem twelve_k4 : t 4 (12 !) = 180222 := by
  refine t_eq_of (n := 12 !) (k := 4) (v := 180222) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 12 !) (k := 4) (v := 180222) (M := 385) (by decide) (by decide) twelve_k4_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 5 (12!)`: no positive `m < 6398` whose product of 5 consecutive integers `12
!` divides. Writing `m = 77 * j + r`, only the 25 residues `r < 77` whose own product of 5
consecutive integers `77` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 77` is filtered there); each chunk is one `decide +kernel` on that list
and at most 84 values of `j` (at most 2100 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem twelve_k5_residues : ∀ r ∈ goodResidues 77 5, r ∈ (↑[0, 7, 10, 11, 18, 19, 20, 21, 31, 32, 33, 40, 41, 42, 52, 53, 54, 55, 62, 63, 66, 73, 74, 75, 76] : Multiset ℕ) := by
  decide +kernel
theorem twelve_k5_chunk_000 : ∀ r ∈ (↑[0, 7, 10, 11, 18, 19, 20, 21, 31, 32, 33, 40, 41, 42, 52, 53, 54, 55, 62, 63, 66, 73, 74, 75, 76] : Multiset ℕ), ∀ j, 0 ≤ j → j < 84 →
    0 < 77 * j + r → 77 * j + r < 6398 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 5, (77 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 5 (12!)`: the 1 chunk, on every residue class and every `j`. -/
theorem twelve_k5_scan : ∀ r ∈ goodResidues 77 5, ∀ j, j < 6398 / 77 + 1 → 0 < 77 * j + r → 77 * j + r < 6398 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 5, (77 * j + r + i) := by
  intro r hr j hj h0 h1
  exact twelve_k5_chunk_000 r (twelve_k5_residues r hr) j (Nat.zero_le j) hj h0 h1

/-- `t 5 (12!) = 6398`: `12 !` divides the product from `6398` (`decide`) and no product from a
positive `m < 6398` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem twelve_k5 : t 5 (12 !) = 6398 := by
  refine t_eq_of (n := 12 !) (k := 5) (v := 6398) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 12 !) (k := 5) (v := 6398) (M := 77) (by decide) (by decide) twelve_k5_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 6 (12!)`: no positive `m < 1535` whose product of 6 consecutive integers `12
!` divides. Writing `m = 77 * j + r`, only the 36 residues `r < 77` whose own product of 6
consecutive integers `77` divides can work (`Erdos394Gap.goodResidues`). The residue theorem
lists them once (`range 77` is filtered there); each chunk is one `decide +kernel` on that list
and at most 20 values of `j` (at most 720 pairs); the scan assembles the chunks by
`Erdos394Gap.lohi_split`. -/
theorem twelve_k6_residues : ∀ r ∈ goodResidues 77 6, r ∈ (↑[0, 6, 7, 9, 10, 11, 17, 18, 19, 20, 21, 28, 30, 31, 32, 33, 39, 40, 41, 42, 44, 51, 52, 53, 54, 55, 61, 62, 63, 65, 66, 72, 73, 74, 75, 76] : Multiset ℕ) := by
  decide +kernel
theorem twelve_k6_chunk_000 : ∀ r ∈ (↑[0, 6, 7, 9, 10, 11, 17, 18, 19, 20, 21, 28, 30, 31, 32, 33, 39, 40, 41, 42, 44, 51, 52, 53, 54, 55, 61, 62, 63, 65, 66, 72, 73, 74, 75, 76] : Multiset ℕ), ∀ j, 0 ≤ j → j < 20 →
    0 < 77 * j + r → 77 * j + r < 1535 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 6, (77 * j + r + i) := by
  decide +kernel
/-- The exhaustion for `t 6 (12!)`: the 1 chunk, on every residue class and every `j`. -/
theorem twelve_k6_scan : ∀ r ∈ goodResidues 77 6, ∀ j, j < 1535 / 77 + 1 → 0 < 77 * j + r → 77 * j + r < 1535 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 6, (77 * j + r + i) := by
  intro r hr j hj h0 h1
  exact twelve_k6_chunk_000 r (twelve_k6_residues r hr) j (Nat.zero_le j) hj h0 h1

/-- `t 6 (12!) = 1535`: `12 !` divides the product from `1535` (`decide`) and no product from a
positive `m < 1535` (`Erdos394Gap.no_dvd_of_residues` with the exhaustion above). -/
theorem twelve_k6 : t 6 (12 !) = 1535 := by
  refine t_eq_of (n := 12 !) (k := 6) (v := 1535) (by decide) (by decide) ?_
  intro m hm hpos
  exact no_dvd_of_residues (n := 12 !) (k := 6) (v := 1535) (M := 77) (by decide) (by decide) twelve_k6_scan hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 7 (12!)`: no positive `m < 890` whose product of 7 consecutive integers `12 !`
divides. Each chunk is one `decide +kernel` on at most 128 values of `m`; the scan assembles the
chunks by `Erdos394Gap.lohi_split`. -/
theorem twelve_k7_chunk_000 : ∀ m, 0 ≤ m → m < 128 →
    0 < m → m < 890 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 7, (m + i) := by
  decide +kernel
theorem twelve_k7_chunk_001 : ∀ m, 128 ≤ m → m < 256 →
    0 < m → m < 890 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 7, (m + i) := by
  decide +kernel
theorem twelve_k7_chunk_002 : ∀ m, 256 ≤ m → m < 384 →
    0 < m → m < 890 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 7, (m + i) := by
  decide +kernel
theorem twelve_k7_chunk_003 : ∀ m, 384 ≤ m → m < 512 →
    0 < m → m < 890 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 7, (m + i) := by
  decide +kernel
theorem twelve_k7_chunk_004 : ∀ m, 512 ≤ m → m < 640 →
    0 < m → m < 890 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 7, (m + i) := by
  decide +kernel
theorem twelve_k7_chunk_005 : ∀ m, 640 ≤ m → m < 768 →
    0 < m → m < 890 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 7, (m + i) := by
  decide +kernel
theorem twelve_k7_chunk_006 : ∀ m, 768 ≤ m → m < 891 →
    0 < m → m < 890 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 7, (m + i) := by
  decide +kernel
/-- The exhaustion for `t 7 (12!)`: the 7 chunks, on every positive `m < 890`. -/
theorem twelve_k7_scan : ∀ m, 0 < m → m < 890 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 7, (m + i) := by
  intro m h0 h1
  exact (lohi_split
      (lohi_split
        (twelve_k7_chunk_000)
        (lohi_split
          (twelve_k7_chunk_001)
          (twelve_k7_chunk_002)))
      (lohi_split
        (lohi_split
          (twelve_k7_chunk_003)
          (twelve_k7_chunk_004))
        (lohi_split
          (twelve_k7_chunk_005)
          (twelve_k7_chunk_006)))) m (Nat.zero_le m) (Nat.lt_succ_of_lt h1) h0 h1

/-- `t 7 (12!) = 890`: `12 !` divides the product from `890` (`decide`) and no product from a
positive `m < 890` (the exhaustion above). -/
theorem twelve_k7 : t 7 (12 !) = 890 := by
  refine t_eq_of (n := 12 !) (k := 7) (v := 890) (by decide) (by decide) ?_
  intro m hm hpos
  exact twelve_k7_scan m hpos (Finset.mem_range.1 hm)

/-- Exhaustion for `t 8 (12!)`: no positive `m < 128` whose product of 8 consecutive integers `12 !`
divides. Each chunk is one `decide +kernel` on at most 128 values of `m`; the scan assembles the
chunks by `Erdos394Gap.lohi_split`. -/
theorem twelve_k8_chunk_000 : ∀ m, 0 ≤ m → m < 128 →
    0 < m → m < 128 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 8, (m + i) := by
  decide +kernel
theorem twelve_k8_chunk_001 : ∀ m, 128 ≤ m → m < 129 →
    0 < m → m < 128 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 8, (m + i) := by
  decide +kernel
/-- The exhaustion for `t 8 (12!)`: the 2 chunks, on every positive `m < 128`. -/
theorem twelve_k8_scan : ∀ m, 0 < m → m < 128 → ¬ 12 ! ∣ ∏ i ∈ Finset.range 8, (m + i) := by
  intro m h0 h1
  exact (lohi_split
      (twelve_k8_chunk_000)
      (twelve_k8_chunk_001)) m (Nat.zero_le m) (Nat.lt_succ_of_lt h1) h0 h1

/-- `t 8 (12!) = 128`: `12 !` divides the product from `128` (`decide`) and no product from a
positive `m < 128` (the exhaustion above). -/
theorem twelve_k8 : t 8 (12 !) = 128 := by
  refine t_eq_of (n := 12 !) (k := 8) (v := 128) (by decide) (by decide) ?_
  intro m hm hpos
  exact twelve_k8_scan m hpos (Finset.mem_range.1 hm)

/-- `t 9 (12!) = 48`. -/
theorem twelve_k9 : t 9 (12 !) = 48 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 10 (12!) = 15`. -/
theorem twelve_k10 : t 10 (12 !) = 15 := t_eq_of (by decide) (by decide) (by decide)

/-- `t 11 (12!) = 2`. -/
theorem twelve_k11 : t 11 (12 !) = 2 := t_eq_of (by decide) (by decide) (by decide)

/-- The factorial-gap property for `n = 12`, in the shape of the upstream declaration
`erdos_394.variants.factorial_gap_10`: every `k` with `2 ≤ k < 12` satisfies
`t k (n!) < t (k-1) (n!) - 1`. Each value of `t` is recomputed from the upstream `sInf`
by the upstream API lemma `Erdos394.t_eq_of` (witness at `v`, exhaustion below `v`), in the
theorems above. -/
theorem gap_raw_twelve : ∀ k, 2 ≤ k → k < 12 → t k (12 !) < t (k - 1) (12 !) - 1 := by
  have h1 := twelve_k1
  have h2 := twelve_k2
  have h3 := twelve_k3
  have h4 := twelve_k4
  have h5 := twelve_k5
  have h6 := twelve_k6
  have h7 := twelve_k7
  have h8 := twelve_k8
  have h9 := twelve_k9
  have h10 := twelve_k10
  have h11 := twelve_k11
  intro k hk2 hkn
  interval_cases k
  all_goals simp only [Nat.reduceSub]
  all_goals omega

end Erdos394Gap
