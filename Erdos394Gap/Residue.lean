module
public import Erdos394Gap.Defs
public import Mathlib

/-!
# A residue-class reduction for exhaustions of products of consecutive integers

To show that no positive `m < v` satisfies `n ∣ m (m+1) ⋯ (m+k-1)`, one can exhaust the residue
classes modulo a divisor `M ∣ n`: write `m = M * j + r`. The product from `m` is congruent modulo
`M` to the product from `r`, so only the residues `r < M` whose own product is divisible by `M`
can work, and for each of those only `j < v / M + 1` with `0 < M * j + r < v` has to be checked.
`no_dvd_of_residues` feeds such a reduced exhaustion to the upstream API lemma `Erdos394.t_eq_of`.

The reduced exhaustion is a bounded universal statement that the Lean kernel decides
(`decide +kernel`). The kernel's recursion depth grows with the length of the bounded quantifier
it decides and its heartbeat budget is per declaration, so the generated modules (`Raw*.lean`,
`Failures.lean`) prove it in pieces, one theorem each:

* a residue theorem: every `r` in `goodResidues M k` lies in an explicit list (the kernel filters
  `range M` once here, not once per chunk);
* chunks: on that list and on an interval of `j`-values of length at most 128, each;
* a scan: the chunks assembled with `lohi_split`, which is pure case analysis.

Nothing needs `set_option`: every theorem of the project compiles under the default `maxRecDepth`
and `maxHeartbeats`.
-/

@[expose] public section

namespace Erdos394Gap

open Finset

/-- The residues `r < M` for which `M` divides the product of the `k` consecutive integers
starting at `r`. -/
def goodResidues (M k : ℕ) : Finset ℕ :=
  (Finset.range M).filter (fun r => decide (M ∣ ∏ i ∈ Finset.range k, (r + i)))

theorem mem_goodResidues {M k r : ℕ} (hr : r < M) :
    r ∈ goodResidues M k ↔ M ∣ ∏ i ∈ Finset.range k, (r + i) := by
  simp [goodResidues, hr]

/-- `∏ (m % M + i) ≡ ∏ (m + i) [MOD M]`. -/
theorem prod_mod_modEq (M m k : ℕ) :
    (∏ i ∈ Finset.range k, (m % M + i)) ≡ (∏ i ∈ Finset.range k, (m + i)) [MOD M] := by
  induction k with
  | zero => exact Nat.ModEq.refl _
  | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact Nat.ModEq.mul ih ((Nat.mod_modEq m M).add (Nat.ModEq.refl _))

/-- A bounded statement on `[a, b)` and on `[b, c)` gives it on `[a, c)`. This assembles the chunks of
a reduced exhaustion: case analysis only, so it costs the kernel no computation. -/
theorem lohi_split {p : ℕ → Prop} {a b c : ℕ}
    (h₁ : ∀ j, a ≤ j → j < b → p j) (h₂ : ∀ j, b ≤ j → j < c → p j) :
    ∀ j, a ≤ j → j < c → p j := by
  intro j hj hlt
  rcases Nat.lt_or_ge j b with hjb | hjb
  · exact h₁ j hj hjb
  · exact h₂ j hjb hlt

/-- If `M ∣ n` and the reduced exhaustion below `v` finds nothing positive, then no positive
`m < v` satisfies `n ∣ m (m+1) ⋯ (m+k-1)`. (Positivity matters: `n` divides the empty product
`0 ⋯ (k-1)` at `m = 0`, and `0` is a good residue.) -/
theorem no_dvd_of_residues {n M v k : ℕ} (hMn : M ∣ n) (hM : 0 < M)
    (h : ∀ r ∈ goodResidues M k, ∀ j, j < v / M + 1 → 0 < M * j + r → M * j + r < v →
      ¬ n ∣ ∏ i ∈ Finset.range k, (M * j + r + i)) {m : ℕ} (hpos : 0 < m) (hm : m < v) :
    ¬ n ∣ ∏ i ∈ Finset.range k, (m + i) := by
  intro hprod
  have hdvd : M ∣ ∏ i ∈ Finset.range k, (m % M + i) :=
    Nat.modEq_zero_iff_dvd.1 ((prod_mod_modEq M m k).trans (Nat.modEq_zero_iff_dvd.2 (hMn.trans hprod)))
  have hr : m % M ∈ goodResidues M k := (mem_goodResidues (Nat.mod_lt m hM)).2 hdvd
  have hj : m / M < v / M + 1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (c := M) (le_of_lt hm))
  have hval : M * (m / M) + m % M = m := Nat.div_add_mod m M
  refine h (m % M) hr (m / M) hj (by rw [hval]; exact hpos) (by rw [hval]; exact hm) ?_
  rw [hval]
  exact hprod

end Erdos394Gap
