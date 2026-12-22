module
public import Mathlib

/-!
# The definitions of Erdős problem #394, restated verbatim

`t`, `t_eq_of` and `t_one` below are copied verbatim from
`FormalConjectures/ErdosProblems/394.lean` of google-deepmind/formal-conjectures (commit
2b2948b71928c7ed08fd6f32622d83f8379fc77b, see `NOTICE`), with the upstream `open`s, into the
namespace `Erdos394Gap`. `Erdos394Gap/Bridge.lean` proves with `rfl` that `Erdos394Gap.t` is the
`Erdos394.t` of `Pinned.lean`, itself a verbatim copy of the upstream definition.
-/

@[expose] public section

open Nat Finset
open scoped Asymptotics Topology Nat

namespace Erdos394Gap

/--
Let $t_k(n)$ denote the least $m$ such that $n\mid m(m+1)(m+2)\cdots (m+k-1).$
-/
noncomputable def t (k n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range k, (m + i) }

/-- `t k n = v` when `v` works and nothing positive below it does. -/
theorem t_eq_of {n k v : ℕ} (hv : 0 < v)
    (hdvd : n ∣ ∏ i ∈ range k, (v + i))
    (hlt : ∀ m ∈ range v, 0 < m → ¬ (n ∣ ∏ i ∈ range k, (m + i))) :
    t k n = v := by
  refine le_antisymm (Nat.sInf_le ⟨hv, hdvd⟩) ?_
  by_contra! hc
  have hne : { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range k, (m + i) }.Nonempty := ⟨v, hv, hdvd⟩
  obtain ⟨hpos, hd⟩ := Nat.sInf_mem hne
  exact hlt _ (mem_range.mpr hc) hpos hd

/-- The least positive multiple of `n` is `n`, so `t 1 n = n`. -/
theorem t_one {n : ℕ} (hn : 0 < n) : t 1 n = n := by
  refine le_antisymm (Nat.sInf_le ⟨hn, by simp⟩) ?_
  have hne : { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range 1, (m + i) }.Nonempty := ⟨n, hn, by simp⟩
  obtain ⟨hpos, hd⟩ := Nat.sInf_mem hne
  rw [prod_range_one, add_zero] at hd
  exact Nat.le_of_dvd hpos hd

end Erdos394Gap
