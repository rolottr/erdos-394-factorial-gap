module
public import Erdos394Gap.Tail
public import Mathlib

/-!
# Congruence families of failures

`S j n` depends on `n` through the divisibility `(j + s)! ∣ Q s n` alone, and that is a congruence
condition on `n` modulo `(j + s)!`. So a failure seen at one `a` repeats for every `n ≡ a [MOD (j + s + 1)!]`
(`not_gap_of_cong`): at such `n`, `S j n = S (j+1) n = s`, the drop of `t k (n!)` between
`k = n - j` and `k - 1` is exactly `1`, and the factorial-gap property fails.

The families proved here (the arithmetic at each representative is checked by the kernel; the list of
classes is the complete list for that `j`, `s`):

| modulus | classes of `n` | `j`, `s` | values of `t k (n!)` at `k = n - j`, `k - 1` |
|---|---|---|---|
| 24 | 23 | 2, 1 | 4, 5 |
| 120 | 14, 38, 79, 94, 103, 118 | 2, 2 | 5, 6 |
| 720 | 21 classes (`fails_cls_720_two`) | 2, 3 | 6, 7 |

As classes modulo 720 these three families are disjoint: 30 + 36 + 21 = 87 classes, and below every `x`
there are at least `87 * (x / 720)` failures (`Erdos394Gap/Density.lean`).

A fourth list is a refinement of the second family, not a new family of failures. For the six classes
`n % 720 ∈ {79, 223, 494, 574, 638, 718}` one has `S 3 n = S 4 n = 2`: reduced modulo 120 the six classes
are those of `fails_cls_120` (`cls_720_three_mod_120`), so every such `n` already fails at `k = n - 2`
through `S 2 n = S 3 n = 2`. What the list adds is a second simultaneous tie one step further: three
consecutive values of the row differ by exactly `1`, `t (n-2) (n!) = 5`, `t (n-3) (n!) = 6`,
`t (n-4) (n!) = 7` (`triple_values_cls_720_three`).

`sub_two_eq_four` and `sub_two_eq_five` are exact: `t (n - 2) (n!) = 4` iff `n ≡ 5 [MOD 6]`,
and `= 5` iff `n % 24 ∈ {7, 14, 22}`.
-/

@[expose] public section

namespace Erdos394Gap

open Nat Finset

/-! ## `S` is determined by congruences -/

/-- `n % M = a` gives `n ≡ a [MOD M]`. -/
theorem modEq_of_mod_eq {n M a : ℕ} (h : n % M = a) : n ≡ a [MOD M] := by
  show n % M = a % M
  rw [← h, Nat.mod_mod]

/-- `Q s n` only depends on `n` modulo `M`. -/
theorem Q_modEq (n a M s : ℕ) (h : n ≡ a [MOD M]) : Q s n ≡ Q s a [MOD M] :=
  Nat.ModEq.prod fun i _ => Nat.ModEq.add_right i (Nat.ModEq.add_right 1 h)

/-- Divisibility of `Q s n` by a divisor of `M` only depends on `n` modulo `M`. -/
theorem dvd_Q_congr (n a M s d : ℕ) (hdM : d ∣ M) (h : n ≡ a [MOD M]) : (d ∣ Q s n) ↔ (d ∣ Q s a) := by
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun hh => (Nat.ModEq.of_dvd hdM (Q_modEq n a M s h)).symm.trans hh,
    fun hh => (Nat.ModEq.of_dvd hdM (Q_modEq n a M s h)).trans hh⟩

/-- `S j n = s` exactly when `s` works and nothing smaller does. -/
theorem S_eq_iff (n j s : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
    S j n = s ↔ ((j + s)! ∣ Q s n ∧ ∀ s' < s, ¬ (j + s')! ∣ Q s' n) := by
  constructor
  · intro h; subst h
    exact ⟨S_mem n j hj hjn, fun s' hs' => not_dvd_of_lt_S n j s' hs'⟩
  · rintro ⟨hd, hmin⟩
    have h1 : S j n ≤ s := S_le_of_dvd n j s hd
    by_contra hne
    have h2 : S j n < s := by omega
    exact hmin _ h2 (S_mem n j hj hjn)

/-- If `n ≡ a [MOD (j + s + 1)!]` and at `a` the factorial `(j + s + 1)!` divides `Q s a` while no
`b < s` has `(j + b)! ∣ Q b a`, then `S j n = S (j + 1) n = s`. -/
theorem S_eq_S_succ_of_cong (n a j s : ℕ) (hj : 1 ≤ j) (hjn : j + 1 < n)
    (h : n ≡ a [MOD (j + s + 1)!])
    (h2 : (j + s + 1)! ∣ Q s a) (hmin : ∀ s' < s, ¬ (j + s')! ∣ Q s' a) :
    S j n = s ∧ S (j + 1) n = s := by
  have hd1 : ∀ s' ≤ s, (j + s')! ∣ (j + s + 1)! := fun s' _ => Nat.factorial_dvd_factorial (by omega)
  have hd2 : ∀ s' ≤ s, (j + 1 + s')! ∣ (j + s + 1)! := fun s' _ => Nat.factorial_dvd_factorial (by omega)
  have h2' : (j + 1 + s)! ∣ Q s n := by
    have e : j + 1 + s = j + s + 1 := Nat.add_right_comm _ _ _
    rw [e]
    exact (dvd_Q_congr n a _ s _ (dvd_refl _) h).2 h2
  have hmin' : ∀ s' < s, ¬ (j + s')! ∣ Q s' n := fun s' hs' =>
    ((dvd_Q_congr n a _ s' _ (hd1 s' hs'.le) h).not.2 (hmin s' hs'))
  have hmin2' : ∀ s' < s, ¬ (j + 1 + s')! ∣ Q s' n := fun s' hs' hd =>
    hmin' s' hs' ((Nat.factorial_dvd_factorial (by omega)).trans hd)
  have h1 : (j + s)! ∣ Q s n := (Nat.factorial_dvd_factorial (by omega)).trans h2'
  exact ⟨(S_eq_iff n j s hj (by omega)).2 ⟨h1, hmin'⟩,
    (S_eq_iff n (j + 1) s (by omega) hjn).2 ⟨h2', hmin2'⟩⟩

/-- **A congruence family of failures.** -/
theorem not_gap_of_cong (n a j s : ℕ) (hj : 2 ≤ j) (hn : j + 3 ≤ n) (h : n ≡ a [MOD (j + s + 1)!])
    (h2 : (j + s + 1)! ∣ Q s a) (hmin : ∀ s' < s, ¬ (j + s')! ∣ Q s' a) :
    ¬ (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1) := by
  obtain ⟨hS1, hS2⟩ := S_eq_S_succ_of_cong n a j s (by omega) (by omega) h h2 hmin
  intro hgap
  have h1 := hgap (n - j) (by omega) (by omega)
  rw [t_tail n j (by omega) (by omega), hS1, show n - j - 1 = n - (j + 1) from by omega,
    t_tail n (j + 1) (by omega) (by omega), hS2] at h1
  omega

/-- The values behind a congruence family: `t (n - j) (n!) = j + 1 + s` and `t (n - j - 1) (n!) = j + 2 + s`. -/
theorem t_values_of_cong (n a j s : ℕ) (hj : 1 ≤ j) (hn : j + 2 ≤ n) (h : n ≡ a [MOD (j + s + 1)!])
    (h2 : (j + s + 1)! ∣ Q s a) (hmin : ∀ s' < s, ¬ (j + s')! ∣ Q s' a) :
    t (n - j) (n !) = j + 1 + s ∧ t (n - (j + 1)) (n !) = j + 2 + s := by
  obtain ⟨hS1, hS2⟩ := S_eq_S_succ_of_cong n a j s hj (by omega) h h2 hmin
  exact ⟨by rw [t_tail n j hj (by omega), hS1], by rw [t_tail n (j + 1) (by omega) (by omega), hS2]⟩

/-- The form in which the families are used: a list of classes modulo `(j + s + 1)!`, the arithmetic at
the representatives (decided), and the least class at least `j + 3`. -/
theorem not_gap_of_mem_classes (n j s : ℕ) (hj : 2 ≤ j) (L : Finset ℕ)
    (key : ∀ a ∈ L, (j + s + 1)! ∣ Q s a ∧ ∀ s' < s, ¬ (j + s')! ∣ Q s' a)
    (hle : ∀ a ∈ L, j + 3 ≤ a) (h : n % (j + s + 1)! ∈ L) :
    ¬ (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1) := by
  obtain ⟨a, ha, hna⟩ : ∃ a ∈ L, n % (j + s + 1)! = a := ⟨_, h, rfl⟩
  obtain ⟨h2, hmin⟩ := key a ha
  have hmod : n ≡ a [MOD (j + s + 1)!] := modEq_of_mod_eq hna
  have han : a ≤ n := by rw [← hna]; exact Nat.mod_le n _
  have := hle a ha
  exact not_gap_of_cong n a j s hj (by omega) hmod h2 hmin

theorem t_values_of_mem_classes (n j s : ℕ) (hj : 1 ≤ j) (L : Finset ℕ)
    (key : ∀ a ∈ L, (j + s + 1)! ∣ Q s a ∧ ∀ s' < s, ¬ (j + s')! ∣ Q s' a)
    (hle : ∀ a ∈ L, j + 2 ≤ a) (h : n % (j + s + 1)! ∈ L) :
    t (n - j) (n !) = j + 1 + s ∧ t (n - (j + 1)) (n !) = j + 2 + s := by
  obtain ⟨a, ha, hna⟩ : ∃ a ∈ L, n % (j + s + 1)! = a := ⟨_, h, rfl⟩
  obtain ⟨h2, hmin⟩ := key a ha
  have hmod : n ≡ a [MOD (j + s + 1)!] := modEq_of_mod_eq hna
  have han : a ≤ n := by rw [← hna]; exact Nat.mod_le n _
  have := hle a ha
  exact t_values_of_cong n a j s hj (by omega) hmod h2 hmin

/-! ## The families -/

/-- **`n ≡ 23 [MOD 24]` fails** (at `k = n - 2`: `t (n-2) (n!) = 4`, `t (n-3) (n!) = 5`). -/
theorem fails_cls_24 (n : ℕ) (h : n % 24 = 23) :
    ¬ (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1) := by
  have hm : (2 + 1 + 1)! = 24 := by decide
  have hmod : n ≡ 23 [MOD (2 + 1 + 1)!] := by rw [hm]; exact modEq_of_mod_eq h
  exact not_gap_of_cong n 23 2 1 (by omega) (by omega) hmod (by decide) (by decide)

/-- For every `n ≡ 23 [MOD 24]`: `t (n - 2) (n!) = 4` and `t (n - 3) (n!) = 5`. -/
theorem values_cls_24 (n : ℕ) (h : n % 24 = 23) : t (n - 2) (n !) = 4 ∧ t (n - 3) (n !) = 5 := by
  have hm : (2 + 1 + 1)! = 24 := by decide
  have hmod : n ≡ 23 [MOD (2 + 1 + 1)!] := by rw [hm]; exact modEq_of_mod_eq h
  exact t_values_of_cong n 23 2 1 (by omega) (by omega) hmod (by decide) (by decide)

/-- The classes `mod 120` with `S 2 n = S 3 n = 2`: the property fails (`t (n-2) (n!) = 5`, `t (n-3) (n!) = 6`). -/
theorem fails_cls_120 (n : ℕ) (h : n % 120 ∈ ({14, 38, 79, 94, 103, 118} : Finset ℕ)) :
    ¬ (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1) := by
  have hm : (2 + 2 + 1)! = 120 := by decide
  rw [← hm] at h
  exact not_gap_of_mem_classes n 2 2 (by omega) _ (by decide) (by decide) h

theorem t_values_mod_120 (n : ℕ) (h : n % 120 ∈ ({14, 38, 79, 94, 103, 118} : Finset ℕ)) :
    t (n - 2) (n !) = 5 ∧ t (n - 3) (n !) = 6 := by
  have hm : (2 + 2 + 1)! = 120 := by decide
  rw [← hm] at h
  exact t_values_of_mem_classes n 2 2 (by omega) _ (by decide) (by decide) h

/-- The classes `mod 720` with `S 2 n = S 3 n = 3`: the property fails (`t (n-2) (n!) = 6`, `t (n-3) (n!) = 7`). -/
theorem fails_cls_720_two (n : ℕ)
    (h : n % 720 ∈ ({69, 78, 87, 133, 159, 213, 222, 277, 303, 349, 357, 429, 447, 493, 519, 573,
      637, 654, 663, 709, 717} : Finset ℕ)) :
    ¬ (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1) := by
  have hm : (2 + 3 + 1)! = 720 := by decide
  rw [← hm] at h
  exact not_gap_of_mem_classes n 2 3 (by omega) _ (by decide) (by decide) h

/-- The six classes modulo 720 with `S 3 n = S 4 n = 2` are not new failures: reduced modulo 120 they are,
in the order 79, 223, 494, 574, 638, 718, the classes 79, 103, 14, 94, 38, 118 of `fails_cls_120`. -/
theorem cls_720_three_mod_120 {n : ℕ} (h : n % 720 ∈ ({79, 223, 494, 574, 638, 718} : Finset ℕ)) :
    n % 120 ∈ ({14, 38, 79, 94, 103, 118} : Finset ℕ) := by
  have e : n % 120 = n % 720 % 120 := (Nat.mod_mod_of_dvd n (by decide : 120 ∣ 720)).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with h | h | h | h | h | h <;> rw [h] at e <;> omega

/-- On these six classes `t (n-3) (n!) = 6` and `t (n-4) (n!) = 7`: a second simultaneous tie
(`S 3 n = S 4 n = 2`) on classes that already fail through `fails_cls_120`. -/
theorem values_cls_720_three (n : ℕ) (h : n % 720 ∈ ({79, 223, 494, 574, 638, 718} : Finset ℕ)) :
    t (n - 3) (n !) = 6 ∧ t (n - 4) (n !) = 7 := by
  have hm : (3 + 2 + 1)! = 720 := by decide
  rw [← hm] at h
  exact t_values_of_mem_classes n 3 2 (by omega) _ (by decide) (by decide) h

/-- **A triple of consecutive values one apart.** For `n % 720 ∈ {79, 223, 494, 574, 638, 718}`:
`t (n-2) (n!) = 5`, `t (n-3) (n!) = 6` and `t (n-4) (n!) = 7`. -/
theorem triple_values_cls_720_three (n : ℕ) (h : n % 720 ∈ ({79, 223, 494, 574, 638, 718} : Finset ℕ)) :
    t (n - 2) (n !) = 5 ∧ t (n - 3) (n !) = 6 ∧ t (n - 4) (n !) = 7 := by
  obtain ⟨h1, -⟩ := t_values_mod_120 n (cls_720_three_mod_120 h)
  obtain ⟨h3, h4⟩ := values_cls_720_three n h
  exact ⟨h1, h3, h4⟩

/-! ## Exact values of `t (n - 2) (n!)` on two sets of positive density -/

theorem factorial_three : (2 + 1)! = 6 := by decide
theorem factorial_four : (2 + 2)! = 24 := by decide

theorem S_two_eq_one_iff (n : ℕ) (hn : 3 ≤ n) : S 2 n = 1 ↔ 6 ∣ n + 1 := by
  constructor
  · intro h
    have := ((S_eq_iff n 2 1 (by omega) (by omega)).1 h).1
    rwa [Q_one, factorial_three] at this
  · intro h
    refine (S_eq_iff n 2 1 (by omega) (by omega)).2 ⟨by rwa [Q_one, factorial_three], ?_⟩
    intro s' hs'
    have : s' = 0 := by omega
    subst this
    simp [Q]

theorem S_two_eq_two_iff (n : ℕ) (hn : 3 ≤ n) :
    S 2 n = 2 ↔ (¬ 6 ∣ n + 1 ∧ 24 ∣ (n + 1) * (n + 2)) := by
  constructor
  · intro h
    obtain ⟨hdvd, _⟩ := (S_eq_iff n 2 2 (by omega) (by omega)).1 h
    rw [Q_two, factorial_four] at hdvd
    refine ⟨fun h6 => ?_, hdvd⟩
    have h1 : (2 + 1)! ∣ Q 1 n := by rwa [Q_one, factorial_three]
    have := S_le_of_dvd n 2 1 h1
    omega
  · rintro ⟨h6, h24⟩
    refine (S_eq_iff n 2 2 (by omega) (by omega)).2 ⟨by rwa [Q_two, factorial_four], ?_⟩
    intro s' hs'
    have : s' = 0 ∨ s' = 1 := by omega
    rcases this with rfl | rfl
    · simp [Q]
    · intro hd
      exact h6 (by rwa [Q_one, factorial_three] at hd)

theorem modEq_of_mod (n M : ℕ) : n ≡ n % M [MOD M] := (Nat.mod_modEq n M).symm

theorem modEq_zero_congr {a b M d : ℕ} (hdM : d ∣ M) (h : a ≡ b [MOD M]) :
    (a ≡ 0 [MOD d]) ↔ (b ≡ 0 [MOD d]) :=
  ⟨fun hh => (Nat.ModEq.of_dvd hdM h).symm.trans hh, fun hh => (Nat.ModEq.of_dvd hdM h).trans hh⟩

/-- The congruence condition of `S_two_eq_two_iff` is a condition on `n % 24`. -/
theorem sub_two_class_iff (n : ℕ) :
    (¬ 6 ∣ n + 1 ∧ 24 ∣ (n + 1) * (n + 2)) ↔ n % 24 ∈ ({7, 14, 22} : Finset ℕ) := by
  obtain ⟨r, hr, hn⟩ : ∃ r, r < 24 ∧ n % 24 = r := ⟨_, Nat.mod_lt _ (by decide), rfl⟩
  have hm : n ≡ r [MOD 24] := by rw [← hn]; exact modEq_of_mod n 24
  have e1 : (6 ∣ n + 1) ↔ (6 ∣ r + 1) := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact modEq_zero_congr (by decide) (hm.add_right 1)
  have e2 : (24 ∣ (n + 1) * (n + 2)) ↔ (24 ∣ (r + 1) * (r + 2)) := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact modEq_zero_congr dvd_rfl ((hm.add_right 1).mul (hm.add_right 2))
  rw [e1, e2, hn]
  interval_cases r <;> decide

/-- **Exact formula, first part.** For `5 ≤ n`: `t (n - 2) (n!) = 4` iff `n ≡ 5 [MOD 6]`. -/
theorem sub_two_eq_four (n : ℕ) (hn : 5 ≤ n) : t (n - 2) (n !) = 4 ↔ n % 6 = 5 := by
  rw [t_tail n 2 (by omega) (by omega)]
  constructor
  · intro h
    have hs : S 2 n = 1 := by omega
    have := (S_two_eq_one_iff n (by omega)).1 hs
    omega
  · intro h
    have h6 : 6 ∣ n + 1 := by omega
    have := (S_two_eq_one_iff n (by omega)).2 h6
    omega

/-- **Exact formula, second part.** For `5 ≤ n`: `t (n - 2) (n!) = 5` iff `n % 24 ∈ {7, 14, 22}`. -/
theorem sub_two_eq_five (n : ℕ) (hn : 5 ≤ n) :
    t (n - 2) (n !) = 5 ↔ n % 24 ∈ ({7, 14, 22} : Finset ℕ) := by
  rw [t_tail n 2 (by omega) (by omega), ← sub_two_class_iff]
  constructor
  · intro h
    have hs : S 2 n = 2 := by omega
    exact (S_two_eq_two_iff n (by omega)).1 hs
  · intro h
    have := (S_two_eq_two_iff n (by omega)).2 h
    omega

end Erdos394Gap
