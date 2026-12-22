module
public import Erdos394Gap.Defs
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

end Erdos394Gap.Bridge

end
