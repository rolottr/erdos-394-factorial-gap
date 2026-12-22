module
public import Erdos394Gap.Defs
public import Mathlib

/-!
# The tail of the factorial-gap property: `t k (n!)` for `k = n - j`

For `n > j ≥ 1` the least `m` with `n ! ∣ m (m+1) ⋯ (m + n - j - 1)` is governed by the products
`Q s n = (n+1)(n+2) ⋯ (n+s)` alone:

* `tail_identity`:  `(j + s)! * (j+1+s)(j+2+s) ⋯ (n+s) = n ! * Q s n`, so
  `n ! ∣ (j+1+s) ⋯ (n+s)` iff `(j + s)! ∣ Q s n` (`dvd_prod_iff`);
* nothing at or below `j` works (`not_dvd_prod_small`: the product is below `n !`);
* hence `t (n - j) (n!) = j + 1 + S j n`, where `S j n` is the least `s` with `(j + s)! ∣ Q s n`
  (`t_tail`). `S j n` depends on `n` through congruences only.

Consequences, for every `n`:

* `S j n ≤ S (j+1) n`, so `t (n-j) (n!) < t (n-j-1) (n!)` (`t_tail_strict`, `strict_decrease`):
  at `n!` the sequence `t 1 (n!), t 2 (n!), …` is strictly decreasing, and the factorial-gap
  property asks exactly where the drop is `1` instead of `≥ 2` (`gap_iff_S`, `fails_at_iff_S_eq`);
* under the property `S j n` is strictly increasing from `S 1 n = 0`, so `j - 1 ≤ S j n` and the
  property forces `2 * j ≤ t (n - j) (n!)` (`two_mul_le_t_of_gap`).

Everything is proved from the definition `t` of `Erdos394Gap/Defs.lean` (the upstream `sInf`) through
the upstream API lemma `t_eq_of`. No computation beyond `omega` and `ring` on naturals.
-/

@[expose] public section

namespace Erdos394Gap

open Nat Finset

/-! ## Products of consecutive integers and factorials -/

theorem prod_range_add_eq_ascFactorial (a k : ℕ) : ∏ i ∈ range k, (a + i) = a.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, Nat.ascFactorial_succ, mul_comm]

/-- `(a-1)! * a (a+1) ⋯ (a+k-1) = (a+k-1)!` for `1 ≤ a`. -/
theorem factorial_mul_prod (a k : ℕ) (ha : 1 ≤ a) :
    (a - 1)! * ∏ i ∈ range k, (a + i) = (a + k - 1)! := by
  induction k with
  | zero => simp only [Finset.prod_range_zero, mul_one, Nat.add_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have h1 : a + (k + 1) - 1 = a + k := by omega
    have h2 : a + k - 1 + 1 = a + k := by omega
    have h3 := Nat.factorial_succ (a + k - 1)
    rw [h2] at h3
    rw [h1]
    exact (mul_comm _ _).trans h3.symm

/-- `Q s n = (n+1)(n+2) ⋯ (n+s)`: the `s` integers after `n`. -/
def Q (s n : ℕ) : ℕ := ∏ i ∈ range s, (n + 1 + i)

theorem Q_zero (n : ℕ) : Q 0 n = 1 := by simp [Q]

theorem Q_one (n : ℕ) : Q 1 n = n + 1 := by simp [Q]

theorem Q_two (n : ℕ) : Q 2 n = (n + 1) * (n + 2) := by
  unfold Q
  rw [Finset.prod_range_succ]
  simp only [Finset.prod_range_one, Nat.add_zero]

theorem factorial_mul_Q (n s : ℕ) : n ! * Q s n = (n + s)! := by
  have h := factorial_mul_prod (n + 1) s (by omega)
  have e1 : n + 1 - 1 = n := by omega
  have e2 : n + 1 + s - 1 = n + s := by omega
  rw [e1, e2] at h
  simpa only [Q] using h

/-- The identity behind the tail formula: the product of the `n - j` integers from `j + 1 + s` to
`n + s`, times `(j + s)!`, is `n !` times the `s` integers after `n`. -/
theorem tail_identity (n j s : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
    (j + s)! * ∏ i ∈ range (n - j), (j + 1 + s + i) = n ! * Q s n := by
  have h := factorial_mul_prod (j + 1 + s) (n - j) (by omega)
  have e1 : j + 1 + s - 1 = j + s := by omega
  have e2 : j + 1 + s + (n - j) - 1 = n + s := by omega
  rw [e1, e2] at h
  rw [factorial_mul_Q n s]
  exact h

/-- `n !` divides the product of `n - j` consecutive integers from `j + 1 + s` iff `(j + s)!`
divides the `s` integers after `n`. -/
theorem dvd_prod_iff (n j s : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
    n ! ∣ ∏ i ∈ range (n - j), (j + 1 + s + i) ↔ (j + s)! ∣ Q s n := by
  have h := tail_identity n j s hj hjn
  have hn : 0 < n ! := Nat.factorial_pos n
  have hs : 0 < (j + s)! := Nat.factorial_pos _
  constructor
  · intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    rw [hc] at h
    refine ⟨c, Nat.eq_of_mul_eq_mul_left hn ?_⟩
    rw [← h]; ring
  · intro hdvd
    obtain ⟨d, hd⟩ := hdvd
    rw [hd] at h
    refine ⟨d, Nat.eq_of_mul_eq_mul_left hs ?_⟩
    rw [h]; ring

theorem pos_prod_range (r k : ℕ) (hr : 1 ≤ r) : 0 < ∏ i ∈ range k, (r + i) :=
  Finset.prod_pos fun _ _ => by omega

/-- For `1 ≤ r ≤ j < n` the product of `n - j` consecutive integers from `r` is below `n !`. -/
theorem prod_small_lt (n j r : ℕ) (_hj1 : 1 ≤ j) (hjn : j < n) (hr : 1 ≤ r) (hrj : r ≤ j) :
    ∏ i ∈ range (n - j), (r + i) < n ! := by
  have h := factorial_mul_prod r (n - j) hr
  have hpos : 0 < (r - 1)! := Nat.factorial_pos _
  have h1 : (r - 1)! * ∏ i ∈ range (n - j), (r + i) ≤ (n - 1)! := by
    rw [h]
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_dvd_factorial (by omega))
  have h3 : ∏ i ∈ range (n - j), (r + i) ≤ (r - 1)! * ∏ i ∈ range (n - j), (r + i) :=
    Nat.le_mul_of_pos_left _ hpos
  have h4 : (n - 1)! < n ! := (Nat.factorial_lt (by omega)).2 (by omega)
  omega

/-- Nothing at or below `j` works for `k = n - j`. -/
theorem not_dvd_prod_small (n j r : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) (hr : 1 ≤ r) (hrj : r ≤ j) :
    ¬ n ! ∣ ∏ i ∈ range (n - j), (r + i) := by
  intro h
  have hle := Nat.le_of_dvd (pos_prod_range r (n - j) hr) h
  have hlt := prod_small_lt n j r hj1 hjn hr hrj
  omega

/-! ## The tail formula -/

/-- If `(j + s)! ∣ Q s n` and no smaller `s` does, then `t (n - j) (n!) = j + 1 + s`. -/
theorem t_tail_of (n j s : ℕ) (hj : 1 ≤ j) (hjn : j < n)
    (hd : (j + s)! ∣ Q s n) (hmin : ∀ s' < s, ¬ (j + s')! ∣ Q s' n) :
    t (n - j) (n !) = j + 1 + s := by
  refine t_eq_of (v := j + 1 + s) (by omega) ((dvd_prod_iff n j s hj hjn).2 hd) ?_
  intro m hm hpos
  by_cases hmj : m ≤ j
  · exact not_dvd_prod_small n j m hj hjn (by omega) hmj
  · have hmlt : m < j + 1 + s := Finset.mem_range.1 hm
    have hs' : m - j - 1 < s := by omega
    have hm' : m = j + 1 + (m - j - 1) := by omega
    rw [hm']
    intro h
    exact hmin _ hs' ((dvd_prod_iff n j (m - j - 1) hj hjn).1 h)

/-- Some `s` always works: the one with `j + 1 + s = n !`. -/
theorem S_set_nonempty (n j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : { s : ℕ | (j + s)! ∣ Q s n }.Nonempty := by
  have hle : n ≤ n ! := Nat.self_le_factorial n
  have hF : Nat.factorial n = n ! := rfl
  refine ⟨Nat.factorial n - (j + 1), ?_⟩
  have e0 : j + (Nat.factorial n - (j + 1)) = Nat.factorial n - 1 := by omega
  have h := tail_identity n j (Nat.factorial n - (j + 1)) hj hjn
  rw [e0, hF] at h
  have hkn : 0 < n - j := by omega
  have hd : n ! ∣ ∏ i ∈ range (n - j), (n ! + i) :=
    Finset.dvd_prod_of_mem (fun i => n ! + i) (Finset.mem_range.2 hkn)
  obtain ⟨c, hc⟩ := hd
  have eprod : ∀ i, j + 1 + (Nat.factorial n - (j + 1)) + i = n ! + i := fun i => by omega
  simp only [eprod] at h
  rw [hc] at h
  have hgoal : (j + (Nat.factorial n - (j + 1)))! ∣ Q (Nat.factorial n - (j + 1)) n := by
    rw [show j + (Nat.factorial n - (j + 1)) = Nat.factorial n - 1 from by omega, hF]
    refine ⟨c, Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) ?_⟩
    rw [← h]; ring
  exact hgoal

/-- **The tail formula.** For `1 ≤ j < n`, `t (n - j) (n!) = j + 1 + S j n`, where `S j n` is the least
`s` with `(j + s)! ∣ Q s n`: at `k = n - j` the value of `t k (n!)` is `n - k + 1` plus a shift that
depends on `n` through congruences only. -/
noncomputable def S (j n : ℕ) : ℕ := sInf { s : ℕ | (j + s)! ∣ Q s n }

theorem S_mem (n j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : (j + S j n)! ∣ Q (S j n) n :=
  Nat.sInf_mem (S_set_nonempty n j hj hjn)

theorem S_le_of_dvd (n j s : ℕ) (h : (j + s)! ∣ Q s n) : S j n ≤ s := Nat.sInf_le h

theorem not_dvd_of_lt_S (n j s : ℕ) (hs : s < S j n) : ¬ (j + s)! ∣ Q s n := fun h =>
  absurd (S_le_of_dvd n j s h) (by omega)

/-- **The tail formula.** For `1 ≤ j < n`, `t (n - j) (n!) = j + 1 + S j n`. -/
theorem t_tail (n j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : t (n - j) (n !) = j + 1 + S j n :=
  t_tail_of n j (S j n) hj hjn (S_mem n j hj hjn) (not_dvd_of_lt_S n j)

/-- There always is an `s` with `(j + s)! ∣ Q s n`. -/
theorem exists_Q_dvd (n j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : ∃ s, (j + s)! ∣ Q s n :=
  S_set_nonempty n j hj hjn

/-! ## Consequences -/

/-- `S` is nondecreasing in `j`. -/
theorem S_le_S_succ (n j : ℕ) (hj : 1 ≤ j) (hjn : j + 1 < n) : S j n ≤ S (j + 1) n :=
  S_le_of_dvd n j (S (j + 1) n)
    ((Nat.factorial_dvd_factorial (by omega)).trans (S_mem n (j + 1) (by omega) hjn))

/-- `t k (n!)` drops by at least one when `k` grows: the pair `k = n - j`, `k - 1`. -/
theorem t_tail_strict (n j : ℕ) (hj : 1 ≤ j) (hjn : j + 1 < n) :
    t (n - j) (n !) + 1 ≤ t (n - (j + 1)) (n !) := by
  rw [t_tail n j hj (by omega), t_tail n (j + 1) (by omega) hjn]
  have := S_le_S_succ n j hj hjn
  omega

/-- **Strict decrease.** For `1 ≤ k` and `k + 1 < n`: `t (k+1) (n!) < t k (n!)`. The
factorial-gap property asks for a drop of at least `2`; the failures are exactly the places where
the drop is `1`. -/
theorem strict_decrease (n k : ℕ) (hk : 1 ≤ k) (hkn : k + 1 < n) :
    t (k + 1) (n !) + 1 ≤ t k (n !) := by
  have h := t_tail_strict n (n - k - 1) (by omega) (by omega)
  rw [show n - (n - k - 1 + 1) = k from by omega, show n - (n - k - 1) = k + 1 from by omega] at h
  exact h

/-- `S 1 n = 0`. -/
theorem S_one (n : ℕ) : S 1 n = 0 := by
  have h0 : (1 + 0)! ∣ Q 0 n := by simp [Q]
  have := S_le_of_dvd n 1 0 h0
  omega

/-- `S 2 n ≥ 1`. -/
theorem S_two_pos (n : ℕ) (hn : 3 ≤ n) : 1 ≤ S 2 n := by
  have hmem := S_mem n 2 (by omega) (by omega)
  by_contra h0
  have hz : S 2 n = 0 := by omega
  rw [hz] at hmem
  have hfalse : ¬ ((2 + 0)! ∣ Q 0 n) := by simp [Q]
  exact absurd hmem hfalse

/-- If `S` is strictly increasing below `j` (as the property of `n` forces), then `j - 1 ≤ S j n`. -/
theorem S_ge_of_strict (n j : ℕ) (hn : 4 ≤ n)
    (hstr : ∀ j', 2 ≤ j' → j' < j → S j' n < S (j' + 1) n) : j - 1 ≤ S j n := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj1 : 2 ≤ j
    · have h1 : S j n < S (j + 1) n := hstr j hj1 (Nat.lt_succ_self j)
      have h2 : j - 1 ≤ S j n := ih fun j' h2 hlt => hstr j' h2 (by omega)
      have e : j + 1 - 1 = j := by omega
      rw [e]
      omega
    · have e : j = 0 ∨ j = 1 := by omega
      rcases e with rfl | rfl
      · omega
      · have h2 : 1 ≤ S 2 n := S_two_pos n (by omega)
        have e : (1 + 1) = 2 := rfl
        omega

/-- The property of `n` (the body of the set of the upstream conjecture) in terms of `S`: it holds iff
`S j n < S (j+1) n` for `2 ≤ j`, `j + 2 ≤ n`. -/
theorem gap_iff_S (n : ℕ) :
    (∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1) ↔
      ∀ j, 2 ≤ j → j + 2 ≤ n → S j n < S (j + 1) n := by
  constructor
  · intro h j hj hjn
    have h1 := h (n - j) (by omega) (by omega)
    rw [t_tail n j (by omega) (by omega), show n - j - 1 = n - (j + 1) from by omega,
      t_tail n (j + 1) (by omega) (by omega)] at h1
    omega
  · intro h k hk hkn
    by_cases hk2 : k + 2 ≤ n
    · obtain ⟨j, rfl, hj1, hj2⟩ : ∃ j, n - j = k ∧ 2 ≤ j ∧ j + 2 ≤ n :=
        ⟨n - k, by omega, by omega, by omega⟩
      rw [show n - j - 1 = n - (j + 1) from by omega]
      rw [t_tail n j (by omega) (by omega), t_tail n (j + 1) (by omega) (by omega)]
      have h1 := h j hj1 hj2
      omega
    · have hk1 : k = n - 1 := by omega
      subst hk1
      rw [show n - 1 - 1 = n - 2 from by omega, t_tail n 1 (by omega) (by omega), S_one,
        t_tail n 2 (by omega) (by omega)]
      have := S_two_pos n (by omega)
      omega

/-- **A necessary condition.** If the property holds for `n`, then `2 * j ≤ t (n - j) (n!)`. -/
theorem two_mul_le_t_of_gap (n : ℕ) (h : ∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1)
    {j : ℕ} (hj : 2 ≤ j) (hjn : j + 2 ≤ n) : 2 * j ≤ t (n - j) (n !) := by
  have h1 := (gap_iff_S n).1 h
  have h2 := S_ge_of_strict n j (by omega) fun j' hj' hj'j => h1 j' hj' (by omega)
  rw [t_tail n j (by omega) (by omega)]
  omega

/-- If the property holds for `n`, then `2 * (n - k) ≤ t k (n!)` for `2 ≤ k`, `k + 2 ≤ n`. -/
theorem two_mul_sub_le_t_of_gap (n : ℕ) (h : ∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1)
    {k : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) : 2 * (n - k) ≤ t k (n !) := by
  have := two_mul_le_t_of_gap n h (j := n - k) (by omega) (by omega)
  rw [show n - (n - k) = k from by omega] at this
  exact this

/-- **Failures are ties.** For `2 ≤ j`, `j + 2 ≤ n`: the property fails at the pair `k = n - j`,
`k - 1` iff `S j n = S (j + 1) n`. -/
theorem fails_at_iff_S_eq (n : ℕ) {j : ℕ} (hj : 2 ≤ j) (hjn : j + 2 ≤ n) :
    ¬ (t (n - j) (n !) < t (n - j - 1) (n !) - 1) ↔ S j n = S (j + 1) n := by
  have h := S_le_S_succ n j (by omega) (by omega)
  rw [t_tail n j (by omega) (by omega), show n - j - 1 = n - (j + 1) from by omega,
    t_tail n (j + 1) (by omega) (by omega)]
  constructor <;> intro h'
  · omega
  · omega

end Erdos394Gap
