module
public import Erdos394Gap.Defs
public import Erdos394Gap.Structure
public import Pinned
public import Solution

/-!
# Kernel-checked agreement with the pinned upstream text

`Erdos394Gap/Defs.lean` restates the upstream definition of `t` in the namespace `Erdos394Gap`;
`Pinned.lean` holds the upstream text itself, under the upstream namespace `Erdos394`. The three
theorems below are accepted by the Lean kernel only if the two agree:

* `defs_agree`: `Erdos394Gap.t` is `Erdos394.t` (both are the same `sInf`), by definitional equality.
* `matches_upstream`: `Erdos394Gap.factorial_gap_ten` (the public theorem of `Solution.lean`) has
  exactly the statement of upstream `erdos_394.variants.factorial_gap_10`, as copied verbatim in
  `Pinned.lean`.
* `conjecture_set_agree`: the set whose members the project exhibits and counts is the set of the
  upstream conjecture `erdos_394.variants.factorial_gap_conjecture`, as copied verbatim in `Pinned.lean`.

That the text in `Pinned.lean` is the upstream text is a byte comparison, not a Lean proof:
`scripts/check_statements.py` makes it against the kept copy of the upstream file and checks the
file's SHA-256 (recorded in `NOTICE`). Before this repository was ported to Lean v4.37.0, the same
bridge was run against the compiled upstream package itself, under that package's own toolchain;
the gate logs of that run are in `records/packet-v4.34.1/`.
-/

@[expose] public section

open scoped Nat

namespace Erdos394Gap.Bridge

/-- The project's `t` is the upstream `t` (both are the same `sInf`), by definitional equality. -/
theorem defs_agree (k n : ℕ) : Erdos394Gap.t k n = Erdos394.t k n := rfl

/-- `factorial_gap_ten` has exactly the statement of upstream `erdos_394.variants.factorial_gap_10`
(the proposition copied verbatim in `Pinned.lean`). -/
theorem matches_upstream : Erdos394.factorial_gap_10 :=
  Erdos394Gap.factorial_gap_ten

/-- The set of the upstream conjecture is the set the project exhibits members of and counts. -/
theorem conjecture_set_agree : Erdos394.factorial_gap_conjecture_set =
    { n : ℕ | ∀ k, 2 ≤ k → k < n → Erdos394Gap.t k (n !) < Erdos394Gap.t (k - 1) (n !) - 1 } := rfl

/-! ### The structural results (version 0.2.0), stated with the upstream `t` and the upstream set

Each line below is accepted by the kernel only if the statement with `Erdos394.t` (the verbatim copy
of the upstream definition in `Pinned.lean`) is the same statement as the one proved in
`Erdos394Gap/Structure.lean` with `Erdos394Gap.t`: the two definitions are the same `sInf`
(`defs_agree`), so the terms unify by definitional equality. -/

/-- Every `n ≡ 23 [MOD 24]` lies outside the set of the upstream conjecture. -/
theorem conjecture_set_avoids_mod_24 : ∀ n, n % 24 = 23 →
    n ∉ Erdos394.factorial_gap_conjecture_set :=
  Erdos394Gap.fails_cls_24

/-- The values behind `conjecture_set_avoids_mod_24`, with the upstream `t`. -/
theorem upstream_t_values_mod_24 : ∀ n, n % 24 = 23 →
    Erdos394.t (n - 2) (n !) = 4 ∧ Erdos394.t (n - 3) (n !) = 5 :=
  Erdos394Gap.values_cls_24

/-- The complement of the set of the upstream conjecture is infinite. -/
theorem conjecture_set_complement_infinite :
    {n : ℕ | n ∉ Erdos394.factorial_gap_conjecture_set}.Infinite :=
  Erdos394Gap.failures_set_infinite

/-- Below every `x` there are at least `x / 24` naturals outside the set of the upstream conjecture. -/
theorem conjecture_set_many_below (x : ℕ) : ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ x / 24 ≤ F.card ∧
    ∀ n ∈ F, n ∉ Erdos394.factorial_gap_conjecture_set :=
  Erdos394Gap.failures_set_many_below x

/-- Below every `x` there are at least `87 * (x / 720)` naturals outside the set of the upstream conjecture:
the 87 disjoint classes of the three families. -/
theorem conjecture_set_many_below_87 (x : ℕ) : ∃ F : Finset ℕ, F ⊆ Finset.range x ∧ 87 * (x / 720) ≤ F.card ∧
    ∀ n ∈ F, n ∉ Erdos394.factorial_gap_conjecture_set :=
  Erdos394Gap.failures_set_many_below_87 x

/-- The complement of the set of the upstream conjecture has lower density at least `29 / 240`. -/
theorem conjecture_set_density_29_240 (x : ℕ) : ∃ F : Finset ℕ, F ⊆ Finset.range x ∧
    29 * x ≤ 240 * F.card + 29 * 719 ∧ ∀ n ∈ F, n ∉ Erdos394.factorial_gap_conjecture_set :=
  Erdos394Gap.failures_set_density_29_240 x

/-- With the upstream `t`: `t (n - 1) (n!) = 2` for `2 ≤ n`. -/
theorem upstream_t_top_two : ∀ n, 2 ≤ n → Erdos394.t (n - 1) (n !) = 2 :=
  Erdos394Gap.top_two

/-- With the upstream `t`: `t (k+1) (n!) + 1 ≤ t k (n!)`. -/
theorem upstream_t_strict_decrease : ∀ n k, 1 ≤ k → k + 1 < n →
    Erdos394.t (k + 1) (n !) + 1 ≤ Erdos394.t k (n !) :=
  fun _ _ hk hkn => Erdos394Gap.strict_decrease _ _ hk hkn

/-- With the upstream `t`: `t (n - 2) (n!) = 4` iff `n ≡ 5 [MOD 6]`. -/
theorem upstream_t_sub_two_eq_four_iff : ∀ n, 5 ≤ n →
    (Erdos394.t (n - 2) (n !) = 4 ↔ n % 6 = 5) :=
  Erdos394Gap.sub_two_eq_four

end Erdos394Gap.Bridge

end
