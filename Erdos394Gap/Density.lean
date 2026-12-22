module
public import Erdos394Gap.Families
public import Mathlib

/-!
# How many failures there are

`fails_mod_24` gives one failure in every 24 consecutive integers, so below every `x` there are at
least `x / 24` naturals without the factorial-gap property (`failures_set_many_below`), and the failures
form an infinite set (`failures_set_infinite`).

The families `fails_cls_24`, `fails_cls_120` and `fails_cls_720_two` are disjoint as classes modulo 720:
`failure_classes` has 30 + 36 + 21 = 87 elements, a computation of the kernel (`card_failure_classes`).
So below every `x` there are at least `87 * (x / 720)` failures (`failures_set_many_below_87`): the
failures have lower density at least `87 / 720 = 29 / 240` (`failures_set_density_29_240`).

Here the property is written out, as in the set of the upstream conjecture; `Erdos394Gap/Structure.lean`
and `Erdos394Gap/Bridge.lean` restate it with `GapProperty` and with the upstream `t`.
-/

@[expose] public section

namespace Erdos394Gap

open Nat Finset

/-- Below every `x` there are at least `x / 24` failures: the numbers `24 i + 23` with `i < x / 24`. -/
theorem failures_set_many_below (x : ℕ) :
    ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ x / 24 ≤ F.card ∧
      ∀ n ∈ F, ¬ (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1) := by
  refine ⟨(range (x / 24)).image (fun i => 24 * i + 23), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    have hi' : i < x / 24 := Finset.mem_range.1 hi
    exact Finset.mem_range.2 (by omega)
  · have hinj : Set.InjOn (fun i : ℕ => 24 * i + 23) ↑(range (x / 24)) := by
      intro a ha b hb h
      have ha' : a < x / 24 := Finset.mem_range.1 (Finset.mem_coe.1 ha)
      have h' : 24 * a + 23 = 24 * b + 23 := h
      omega
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    exact fails_cls_24 _ (by omega)

/-- The naturals without the factorial-gap property form an infinite set. -/
theorem failures_set_infinite :
    {n : ℕ | ¬ (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1)}.Infinite := by
  show ¬ {n : ℕ | ¬ (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1)}.Finite
  intro hfin
  obtain ⟨F, _, hcard, hmem⟩ := failures_set_many_below (24 * (hfin.toFinset.card + 1))
  have h1 : F ⊆ hfin.toFinset := fun n hn => hfin.mem_toFinset.2 (hmem n hn)
  have h2 := le_trans hcard (Finset.card_le_card h1)
  have h3 : 24 * (hfin.toFinset.card + 1) / 24 = hfin.toFinset.card + 1 := by omega
  omega

/-! ## The 87 classes of the three disjoint families, modulo 720 -/

/-- The class `23` modulo `24` of `fails_cls_24`, as its 30 classes modulo `720`. -/
def cls_24 : Finset ℕ := (range 30).image (fun i => 24 * i + 23)

/-- The six classes modulo `120` of `fails_cls_120`, as their 36 classes modulo `720`. -/
def cls_120 : Finset ℕ :=
  ({14, 38, 79, 94, 103, 118} : Finset ℕ).biUnion (fun a => (range 6).image (fun i => 120 * i + a))

/-- The 21 classes modulo `720` of `fails_cls_720_two`. -/
def cls_720_two : Finset ℕ :=
  {69, 78, 87, 133, 159, 213, 222, 277, 303, 349, 357, 429, 447, 493, 519, 573, 637, 654, 663, 709, 717}

/-- The classes modulo `720` of the three families together. -/
def failure_classes : Finset ℕ := cls_24 ∪ cls_120 ∪ cls_720_two

/-- The three families are disjoint as classes modulo `720`: 30 + 36 + 21 = 87. Each count and each
pairwise disjointness is a computation of the kernel. -/
theorem card_failure_classes : failure_classes.card = 87 := by
  have h24 : cls_24.card = 30 := by decide
  have h120 : cls_120.card = 36 := by decide
  have h720 : cls_720_two.card = 21 := by decide
  have d12 : Disjoint cls_24 cls_120 := by decide
  have d23 : Disjoint cls_24 cls_720_two := by decide
  have d33 : Disjoint cls_120 cls_720_two := by decide
  rw [failure_classes, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d23, d33⟩),
    Finset.card_union_of_disjoint d12, h24, h120, h720]

/-- Every one of the 87 classes is a residue modulo `720` (a computation, family by family). -/
theorem lt_of_mem_failure_classes {a : ℕ} (h : a ∈ failure_classes) : a < 720 := by
  have h24 : ∀ b ∈ cls_24, b < 720 := by decide
  have h120 : ∀ b ∈ cls_120, b < 720 := by decide
  have h720 : ∀ b ∈ cls_720_two, b < 720 := by decide
  rw [failure_classes, Finset.mem_union, Finset.mem_union] at h
  rcases h with (h | h) | h
  · exact h24 a h
  · exact h120 a h
  · exact h720 a h

/-- Every `n` whose residue modulo `720` is one of the 87 classes fails. -/
theorem fails_of_mem_failure_classes {n : ℕ} (h : n % 720 ∈ failure_classes) :
    ¬ (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1) := by
  -- in each family the residue of `n` modulo the modulus of the family is read off its residue modulo 720
  have mod24 : n % 24 = n % 720 % 24 := (Nat.mod_mod_of_dvd n (by decide : 24 ∣ 720)).symm
  have mod120 : n % 120 = n % 720 % 120 := (Nat.mod_mod_of_dvd n (by decide : 120 ∣ 720)).symm
  rw [failure_classes, Finset.mem_union, Finset.mem_union] at h
  rcases h with (h | h) | h
  · obtain ⟨i, -, he⟩ := Finset.mem_image.1 h
    rw [← he, Nat.mul_add_mod_self_left] at mod24
    exact fails_cls_24 n (by rw [mod24])
  · obtain ⟨a, ha, hm⟩ := Finset.mem_biUnion.1 h
    obtain ⟨i, -, he⟩ := Finset.mem_image.1 hm
    rw [← he, Nat.mul_add_mod_self_left] at mod120
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact fails_cls_120 n (by simp only [Finset.mem_insert, Finset.mem_singleton]; rw [mod120]; decide)
  · exact fails_cls_720_two n h

/-- **87 failures in every 720 integers.** Below every `x` there are at least `87 * (x / 720)` failures:
in each block of 720 integers below `x`, the 87 classes of the three families. -/
theorem failures_set_many_below_87 (x : ℕ) :
    ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ 87 * (x / 720) ≤ F.card ∧
      ∀ n ∈ F, ¬ (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1) := by
  refine ⟨(range (x / 720) ×ˢ failure_classes).image (fun p => 720 * p.1 + p.2), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨⟨i, a⟩, hp, he⟩ := Finset.mem_image.1 hy
    have hp' := Finset.mem_product.1 hp
    have hi : i < x / 720 := Finset.mem_range.1 hp'.1
    have ha : a < 720 := lt_of_mem_failure_classes hp'.2
    rw [← he]
    show 720 * i + a ∈ Finset.range x
    exact Finset.mem_range.2 (by omega)
  · have hinj : Set.InjOn (fun p : ℕ × ℕ => 720 * p.1 + p.2) ↑(range (x / 720) ×ˢ failure_classes) := by
      intro p hp q hq he
      have hpa := lt_of_mem_failure_classes (Finset.mem_product.1 (Finset.mem_coe.1 hp)).2
      have hqa := lt_of_mem_failure_classes (Finset.mem_product.1 (Finset.mem_coe.1 hq)).2
      simp only at he
      exact Prod.ext (by omega) (by omega)
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, card_failure_classes, Finset.card_range]
    omega
  · intro y hy
    obtain ⟨⟨i, a⟩, hp, he⟩ := Finset.mem_image.1 hy
    have hp' := Finset.mem_product.1 hp
    have ha : a < 720 := lt_of_mem_failure_classes hp'.2
    have hy720 : y % 720 = a := by
      rw [← he]
      show (720 * i + a) % 720 = a
      omega
    refine fails_of_mem_failure_classes ?_
    rw [hy720]
    exact hp'.2

/-- **The failures have lower density at least `29 / 240`.** Since `87 / 720 = 29 / 240`, the theorem above
reads: below every `x` there is a set `F` of failures with `29 * x ≤ 240 * F.card + 29 * 719` (the last,
possibly incomplete block of 720 accounts for the additive term). -/
theorem failures_set_density_29_240 (x : ℕ) :
    ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ 29 * x ≤ 240 * F.card + 29 * 719 ∧
      ∀ n ∈ F, ¬ (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1) := by
  obtain ⟨F, hF, hcard, hmem⟩ := failures_set_many_below_87 x
  refine ⟨F, hF, ?_, hmem⟩
  have h1 := Nat.div_add_mod x 720
  have h2 := Nat.mod_lt x (by decide : 0 < 720)
  omega

end Erdos394Gap
