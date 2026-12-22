/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

/-!
# Pinned upstream definitions and statements of Erdős problem #394

This file holds, under the upstream namespace `Erdos394`, what this repository measures itself against:
the definition `t` and the two statements `erdos_394.variants.factorial_gap_10` and
`erdos_394.variants.factorial_gap_conjecture` of
`FormalConjectures/ErdosProblems/394.lean` in google-deepmind/formal-conjectures at commit
2b2948b71928c7ed08fd6f32622d83f8379fc77b (file SHA-256 a97ef5f128a81e3e55f39a367bcff2f0c7fcbbb22f7418f085bf675815a6a0c7;
the file itself is kept unchanged as `upstream/FormalConjectures-ErdosProblems-394.lean.txt`).
The text of `t` (with its docstring and the upstream `open`s) and the bodies of the two statements are
copied verbatim; `scripts/check_statements.py` compares them with the kept file and checks its digest.
The two statements are recorded as propositions (`def ... : Prop`), not as theorems: upstream proves
`factorial_gap_10` with `native_decide` and states `factorial_gap_conjecture` with `sorry`, and neither
proof is part of this repository. The repository does not depend on the formal-conjectures package.
-/

@[expose] public section

open Nat Filter Finset
open scoped Asymptotics Topology Nat

namespace Erdos394

-- `t`: verbatim from the upstream file, with its docstring.
/--
Let $t_k(n)$ denote the least $m$ such that $n\mid m(m+1)(m+2)\cdots (m+k-1).$
-/
noncomputable def t (k n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range k, (m + i) }

/-- The statement of upstream `erdos_394.variants.factorial_gap_10` (`research solved`; upstream proves
it with `native_decide`), as a proposition; its body is verbatim. -/
def factorial_gap_10 : Prop :=
    ∀ (k : ℕ), 2 ≤ k → k < 10 →
    t k (10 !) <
    t (k - 1) (10 !) - 1

/-- The set of upstream `erdos_394.variants.factorial_gap_conjecture` (`research open`), whose
infinitude that conjecture asserts (`Set.Infinite` of this set); its body is verbatim. -/
def factorial_gap_conjecture_set : Set ℕ :=
    { n : ℕ | ∀ k, 2 ≤ k → k < n →
    t k (n !) < t (k - 1) (n !) - 1 }

end Erdos394

end
