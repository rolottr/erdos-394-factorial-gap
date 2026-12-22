# Records of the frozen v2 packet (Lean v4.34.1)

Before this repository was ported to Lean v4.37.0 and to the Challenge/Solution layout, the proof
modules were frozen and gated as a packet under the toolchain of the upstream package
(`leanprover/lean4:v4.34.1`, Mathlib `v4.34.1` = `d13f23b723b8a846827a245b89c10fc7d3f11612`,
formal-conjectures `2b2948b71928c7ed08fd6f32622d83f8379fc77b`). The files here are that packet's records,
unchanged:

| File | What it is |
|---|---|
| `lean_gate_instances.txt` | Gate run 1 (2026-12-22T02:18Z): source scan, build, pinned packages, `leanchecker` replay of the thirteen project modules, out-of-band axiom audit of the ten instance theorems. `RESULT: PASS`. |
| `lean_gate_bridge.txt` | Gate run 2 (2026-12-22T02:27Z): the same, plus the kernel-level bridge: the type of `Erdos394Gap.Bridge.matches_upstream` is, by the kernel's definitional equality, the type of upstream `Erdos394.erdos_394.variants.factorial_gap_10` **as compiled in the pinned formal-conjectures package**, and the bridge proof reaches `Erdos394Gap.factorial_gap_ten`. `RESULT: PASS`. |
| `build_record.txt` | Timing and status lines of the build journals of that packet. |
| `selftest.log`, `table_n17_recheck.log` | The check-first script's self-test and its re-run up to `n = 17` on 2026-12-22. |
| `SHA256SUMS` | The digest list of the packet's 36 files. Its own SHA-256 is `b00082d1749ff42a32e4995c3c09d95ae743d64cfba407530f536b8208d9a9ad`. |

The Lean sources of this repository are those of the packet with the following changes, and no others:
the nine `Raw*.lean` modules and `Residue.lean` are byte-identical, except that in `RawThree.lean` the
two `all_goals` prefixes are dropped (a single goal; the linter of v4.37.0 flags them); `Failures.lean`
differs in six docstrings (`t (k-1) (n!) - 1 = v - 1`, correcting `t (k-1) (n!) = v - 1`); `Instances.lean`
carries its fourteen public theorems under their `*_thm` backing names (declared with their public names
in `Solution.lean`), two corrected sentences in
its module docstring, and the two `open` lines of `Defs.lean` in place of `open scoped Nat`; `Defs.lean` has one corrected
sentence in its module docstring. No statement or proof changed. The packet's `Bridge.lean` and
`Upstream/Import.lean`, which imported the compiled upstream package, are replaced by `Pinned.lean` and
the in-tree `Erdos394Gap/Bridge.lean` (this repository does not depend on the formal-conjectures package).

The `#` header lines of the two gate logs were written by the run script of that packet and name its
layout (`--root lean/erdos394gap`, `tools/lean_gate.py`); everything below them is the gate's own output.
