# The factorial-gap property of Erdős Problem #394: instances up to `n = 13`, the first failures, and the tail structure with infinite congruence families of failures (87 classes modulo 720, density `29 / 240`), checked by the Lean kernel

**Version 0.2.1 (2026-12-23). Preliminary; metadata only.** Every `.lean` file and `comparator.json` is byte-identical to
version 0.2.0: no statement, proof, definition or script changed. The release carries the four corrections that the
editorial review of the registry submission of version 0.2.0 asked for, in `README.md` and `formalization.yaml`, and the
new version and date in `CITATION.cff`: the conclusion drawn from the computation is limited to the values of `n` and the
levels that were tested; the digest of the pinned upstream file, which `formalization.yaml` had recorded with one wrong
hexadecimal digit, was recomputed and is now stated in the same explicit form in `README.md` and `formalization.yaml`;
the six classes with three consecutive values are described as six classes modulo 720 within the mod-120 family; and the
sentence on infinitely many `n` says that the question is open. The workflows of this repository run the mechanical gate,
the comparator and the registry's preflight on the commit of this version. The corrected text was written by the same
agent and has not been read by a second reviewer.

**Version 0.2.0 (2026-12-22). Preliminary.** The v0.1.0 results are unchanged; version 0.2.0 adds the tail structure, the
congruence families of failures and their density described below. The Lean proofs pass the mechanical gate (kernel, kernel
replay, axiom audit) and the comparator. For this version, an anonymous review packet of the frozen sources was read by two
independent agents of another model family, in two rounds: the proof-blind statement check (of `Challenge.lean` and
`comparator.json` only) first found the statements a faithful, non-vacuous match and the adversarial blind review found every
theorem sound while listing local corrections (the classification of one class list, the docstrings, and the hygiene of the
packet), all made before release; the corrected packet then passed a second statement check (`MATCH / NON-VACUOUS`) and a second
blind review (`NO OBJECTION FOUND`), which reproduced the packet's Gate-0 receipt byte for byte. Copies of the four reports are
in `docs/reviews/`. No human mathematician has reviewed the proofs.

**Version 0.1.0. Preliminary.** Lean 4 and Mathlib `v4.37.0`, Lean's module system. The proofs were written by an
AI agent and checked by machines; **no human has read the proofs**. What was done: every theorem was accepted by the
Lean kernel and replayed by `leanchecker`; an out-of-band audit found only the three standard axioms; a
proof-blind statement check by a second model family (`READY`) and an independent blind adversarial review by a second
model family (`NO OBJECTION FOUND`) are on record for the frozen proof sources; the port to `v4.37.0` and the
Challenge/Solution layout of this version were checked by the same mechanical gate only. What was not done: a wording
review by a second reader, and any review by a human mathematician.

[Erdős Problem #394](https://www.erdosproblems.com/394) defines $t_k(n)$ as the least $m$ with
$n \mid m(m+1)\cdots(m+k-1)$ and asks, among other things, whether $t_k(n!) < t_{k-1}(n!) - 1$ holds for all
$2 \le k < n$ for infinitely many $n$. Erdős, Graham and Selfridge showed that it holds for $n = 10$. **That
infinitude question is open, and this repository does not answer it.** What it does: it proves, with the Lean kernel
alone, that the property holds for $n = 3, 4, 5, 7, 9, 10, 11, 12, 13$, that it fails for $n = 6, 8, 14, 15, 16, 17$,
that it holds for exactly the listed values among all $n \le 13$, and that the set of the conjecture has at least
seven elements.

## Version 0.2.0: the tail of `t k (n!)`, for every `n`

For `1 ≤ j < n` put `Q s n = (n+1)(n+2)⋯(n+s)` and let `S j n` be the least `s` with `(j + s)! ∣ Q s n`. The
product identity `(j + s)! · (j+1+s)(j+2+s)⋯(n+s) = n! · Q s n` gives, for **every** `n`:

* **Tail formula** (`t_tail_formula`): `t (n - j) (n!) = j + 1 + S j n`. Near the end of the row, the values of
  `t k (n!)` depend on `n` through congruences only. In particular `t (n - 1) (n!) = 2` (`t_top_two`).
* **Strict decrease** (`t_strict_decrease`): `t (k+1) (n!) + 1 ≤ t k (n!)` for `1 ≤ k`, `k + 1 < n`. The
  factorial-gap property asks for a drop of at least `2`; **the failures are exactly the places where the drop is
  `1`**: the property holds iff `S j n < S (j+1) n` for all `2 ≤ j`, `j + 2 ≤ n` (`gap_iff_S_strict`), and it fails at
  `k = n - j` iff `S j n = S (j+1) n` (`fails_iff_S_eq`). It forces `2 j ≤ t (n - j) (n!)` (`two_mul_le_t`).
* **Exact values on positive-density sets**: for `5 ≤ n`, `t (n - 2) (n!) = 4` iff `n ≡ 5 [MOD 6]`, and
  `t (n - 2) (n!) = 5` iff `n % 24 ∈ {7, 14, 22}` (`t_sub_two_eq_four_iff`, `t_sub_two_eq_five_iff`).
* **Infinite congruence families of failures** (`fails_mod_24`, `fails_mod_120`, `fails_mod_720_two`), each with its
  values (`t_values_mod_24`, …):

  | `n` modulo | classes | failure at | values |
  |---|---|---|---|
  | 24 | 23 | `k = n - 2` | `t (n-2) (n!) = 4`, `t (n-3) (n!) = 5` |
  | 120 | 14, 38, 79, 94, 103, 118 | `k = n - 2` | 5, 6 |
  | 720 | 69, 78, 87, 133, 159, 213, 222, 277, 303, 349, 357, 429, 447, 493, 519, 573, 637, 654, 663, 709, 717 | `k = n - 2` | 6, 7 |

  Each list is the complete list for its `(j, s)`. The classes are transferred from the representative by one lemma
  (`Q s n` depends on `n` modulo `(j + s + 1)!`); the arithmetic at the representatives is decided by the kernel.
  A fourth list adds no family: for `n % 720 ∈ {79, 223, 494, 574, 638, 718}`, six classes modulo 720 within the
  second family (the mod-120 family, which covers 36 classes modulo 720; reduced modulo 120: 79, 103, 14, 94, 38, 118),
  three consecutive values differ by exactly `1`:
  `t (n-2) (n!) = 5`, `t (n-3) (n!) = 6`, `t (n-4) (n!) = 7` (`t_values_mod_720_three`).
* **Density** (`many_failures_below_87`, `failures_density_29_240`, `failures_infinite`): the three families are
  disjoint as classes modulo 720 (30 + 36 + 21 = 87, a computation of the kernel), so below every `x` there are at
  least `87 * (x / 720)` naturals without the property. The failures have lower density at least `87 / 720 = 29 / 240`
  (below every `x` a set `F` of failures with `29 * x ≤ 240 * F.card + 29 * 719`), the set of the conjecture has upper
  density at most `211 / 240`, and the failures form an infinite set. The weaker bound `x / 24` is kept as
  `many_failures_below`. `Erdos394Gap/Bridge.lean` states these with the upstream `t` and the upstream set.

All of this is proved from the definition of `t` (the upstream `sInf`) through the upstream API lemma `t_eq_of`, with
no computation beyond `omega`, `ring` and kernel-decided arithmetic at the class representatives; each new module
builds in a few seconds. The v0.1.0 instance proofs are unchanged.

**What the computation shows beyond the theorems** (scripts kept outside this repository, not formalised). For one `n`, the
search walks the levels `s = 1, 2, …` (each value `S j n` is recorded at its level of first passage) and stops at the first
level at which it detects a failure; that `n` *passes every level below* `s` means that no failure was found below that
level. About 6 % of the `n ≤ 3000` pass every level below `10^6`, and `n = 40, 41, 43, 58, 59` pass every level below
`s = 4·10^8` (`n = 34` fails at `s = 182 058 986`). So for these five values of `n` no failure was found below
`s = 4·10^8`, and among the `n ≤ 3000` the failures found below `10^6` do not cover every `n`. These are statements about
the values of `n` and the levels that were tested, and about nothing else. They do not show that no finite congruence
covering of the failures exists: whether additional residue classes, including classes whose failures would first be
found at higher levels, could form a finite covering of all large `n`, and so refute the conjecture, remains open.
Whether any `n ≥ 18` satisfies the property is open.

## The problem

Upstream statement: `Erdos394.erdos_394.variants.factorial_gap_conjecture` in
[`FormalConjectures/ErdosProblems/394.lean`](https://github.com/google-deepmind/formal-conjectures/blob/2b2948b71928c7ed08fd6f32622d83f8379fc77b/FormalConjectures/ErdosProblems/394.lean)
of google-deepmind/formal-conjectures, pinned at commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b` (a git commit id). The SHA-256
digest of the bytes of that file at that commit (6335 bytes) is
`a97ef5f128a81e3e55f39a367bcff2f0c7fcbbb22f7418f085bf675815a6a0c7`. It was recomputed on 2026-12-23 with
`curl -sSL` and `shasum -a 256` from
`https://raw.githubusercontent.com/google-deepmind/formal-conjectures/2b2948b71928c7ed08fd6f32622d83f8379fc77b/FormalConjectures/ErdosProblems/394.lean`,
which serves bytes identical to those of the file on the `main` branch on that date. The same file is kept unchanged
in this repository as `upstream/FormalConjectures-ErdosProblems-394.lean.txt` and has the same digest
(`shasum -a 256 upstream/FormalConjectures-ErdosProblems-394.lean.txt`); `formalization.yaml` and `NOTICE` record the
same digest:

```lean
noncomputable def t (k n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range k, (m + i) }

theorem erdos_394.variants.factorial_gap_conjecture :
    Set.Infinite { n : ℕ | ∀ k, 2 ≤ k → k < n →
    t k (n !) < t (k - 1) (n !) - 1 } := by
  sorry
```

Upstream also states the instance $n = 10$, `erdos_394.variants.factorial_gap_10`, as research solved; its proof
trusts compiled code (`native_decide`) for $k = 2, 3, 4$ and raises `maxRecDepth`. Issue
[#5606](https://github.com/google-deepmind/formal-conjectures/issues/5606) of that repository lists it among the
research-solved declarations that depend on `native_decide` axioms.

## The theorems

All in the namespace `Erdos394Gap`, where `t` is the upstream definition restated verbatim (`Erdos394Gap/Defs.lean`).
Write `GapProperty n` for `∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1`, the body of the set in the
upstream conjecture. The thirty-one compared theorems are stated in `Challenge.lean` (Mathlib only, each with a
deliberate `sorry`) and declared in `Solution.lean`. The fourteen of version 0.1.0:

| Theorem | Statement |
|---|---|
| `factorial_gap_ten` | `∀ k, 2 ≤ k → k < 10 → t k (10 !) < t (k - 1) (10 !) - 1` — the statement of upstream `erdos_394.variants.factorial_gap_10` |
| `gap_three`, `gap_four`, `gap_five`, `gap_seven`, `gap_nine`, `gap_ten`, `gap_eleven`, `gap_twelve`, `gap_thirteen` | `GapProperty n` for `n = 3, 4, 5, 7, 9, 10, 11, 12, 13` |
| `conjecture_subset` | `{5, 7, 9, 10, 11, 12, 13}` (as a set) is contained in the set of the upstream conjecture |
| `conjecture_set_card` | that set has at least 7 elements: `7 ≤ S.encard` (`Set.encard` is `ω` for an infinite set, so no finiteness is assumed) |
| `not_gap_set` | `¬ GapProperty n` for `n ∈ {6, 8, 14, 15, 16, 17}` |
| `gapProperty_iff_le_thirteen` | for every `n ≤ 13`: `GapProperty n ↔ n ∈ {0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13}` |

A further public theorem of the proof modules, `gapProperty_def` (`GapProperty n ↔ n ∈ {n | ∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1}`,
by `Iff.rfl`), not one of the compared theorems, ties the abbreviation to the set-builder of the upstream statement.

The seventeen of version 0.2.0: `t_top_two`, `t_tail_formula`, `t_strict_decrease`, `gap_iff_S_strict`,
`fails_iff_S_eq`, `two_mul_le_t`, `t_sub_two_eq_four_iff`, `t_sub_two_eq_five_iff`, `fails_mod_24`, `t_values_mod_24`,
`fails_mod_120`, `fails_mod_720_two`, `t_values_mod_720_three`, `failures_infinite`, `many_failures_below`,
`many_failures_below_87`, `failures_density_29_240`. Their statements are those of the first section, written out in
`Challenge.lean` over `Q` and `S` as well.

**Statement fidelity.** `Erdos394Gap.t` is the upstream `t`: `Erdos394Gap/Bridge.lean` proves
`Erdos394Gap.t k n = Erdos394.t k n` by `rfl`, where `Erdos394.t` is the verbatim copy in `Pinned.lean`. In the same
file, `matches_upstream : Erdos394.factorial_gap_10 := Erdos394Gap.factorial_gap_ten` is accepted by the kernel, so
`factorial_gap_ten` has exactly the statement of upstream `erdos_394.variants.factorial_gap_10` (copied verbatim as a
proposition), and `conjecture_set_agree` (by `rfl`) identifies the set of `conjecture_subset` and `conjecture_set_card`
with the set in the upstream conjecture. That the text in `Pinned.lean` is the upstream text is a byte comparison
made by `scripts/check_statements.py` against the kept file and its SHA-256, not a Lean proof. Before the port to
`v4.37.0`, the same bridge was run against the **compiled upstream package itself**, under that package's toolchain:
the kernel's definitional equality between the type of the bridge theorem and the type of
`Erdos394.erdos_394.variants.factorial_gap_10` as compiled in the pinned package (`records/packet-v4.34.1/lean_gate_bridge.txt`,
line `PASS bridge target`). This repository itself does not depend on the formal-conjectures package.

**Non-vacuity.** For $n \ge 3$ the range $\{k : 2 \le k < n\}$ is non-empty, so the nine `gap_*` theorems are not
vacuous; the seven listed values in `conjecture_subset` are all $\ge 5$. For $n = 0, 1, 2$ the property holds
vacuously (no $k$ with $2 \le k < n$); `gapProperty_iff_le_thirteen` classifies every $n \le 13$ and therefore lists
them, but they are not counted in `conjecture_subset` or `conjecture_set_card`.

## What is Lean-kernel-verified

The values behind the theorems, $t_k(n!)$ for $k = 2, \dots, n - 1$:

| `n` | `t 2, t 3, …` | property |
|---|---|---|
| 3 | 2 | holds |
| 4 | 8, 2 | holds |
| 5 | 15, 4, 2 | holds |
| 6 | 80, 8, 7, 2 | fails at `k = 4` |
| 7 | 224, 54, 7, 5, 2 | holds |
| 8 | 4095, 448, 62, 12, 11, 2 | fails at `k = 6` |
| 9 | 58239, 3968, 189, 80, 27, 6, 2 | holds |
| 10 | 512000, 6398, 5373, 348, 160, 30, 9, 2 | holds |
| 11 | 3628800, 246400, 8448, 348, 160, 30, 9, 4, 2 | holds |
| 12 | 20916224, 344574, 180222, 6398, 1535, 890, 128, 48, 15, 2 | holds |
| 13 | 193356800, 2253823, 885247, 15872, 4860, 1023, 128, 48, 24, 6, 2 | holds |
| 14 | 672358400, 157773824, 7064574, 15872, 15871, 1023, 1022, 48, 47, 6, 5, 2 | fails at `k = 12` |
| 15 | 2985984000, 232906750, 21605373, 1071872, 827900, 15870, 15869, 1372, 48, 44, 21, 9, 2 | fails at `k = 8` |
| 16 | 2985984000, 2985983999, 124927998, 107978750, 1023997, 180219, 180218, 15868, 1020, 510, 117, 20, 19, 2 | fails at `k = 14` |
| 17 | 1004293914624, 106981834750, 2876981247, 124927998, 66232320, 512000, 360444, 15872, 1020, 510, 117, 24, 23, 4, 2 | fails at `k = 14` |

- **Holds, proved in Lean:** $n = 3, 4, 5, 7, 9, 10, 11, 12, 13$ (and $n = 0, 1, 2$, vacuously).
- **Fails, proved in Lean:** $n = 6, 8, 14, 15, 16, 17$.
- **Classification, proved in Lean:** among all $n \le 13$, exactly $0$–$5$, $7$, $9$–$13$.
- **Every value of every holding row is a Lean theorem.** For the failing rows only the two witness values are
  formalised: $t_3(6!) = 8$, $t_4(6!) = 7$; $t_5(8!) = 12$, $t_6(8!) = 11$; $t_{11}(14!) = 6$, $t_{12}(14!) = 5$;
  $t_7(15!) = 15870$, $t_8(15!) = 15869$; $t_{13}(16!) = 20$, $t_{14}(16!) = 19$; $t_{13}(17!) = 24$, $t_{14}(17!) = 23$.
  The other entries of those rows come from the Python table `checks/table_n24.json` and are **not** claimed as proved.
- **`n = 10` by the kernel alone.** `factorial_gap_ten` is the statement of upstream `erdos_394.variants.factorial_gap_10`
  with a proof that uses neither `native_decide` nor `set_option`; see below.
- **Not a tail.** The run $9$–$13$ is followed by failures at $14$–$17$, so the property does not simply hold from
  some point on. The Python table (not formalised) also shows a failure at $n = 18$, at $k = 6$.

**No `set_option`, no `native_decide`, no `sorry`** occurs anywhere in the proof modules, `Pinned.lean`, `Solution.lean`
or `Erdos394Gap/Bridge.lean`; the only `sorry`s of the repository are the thirty-one deliberate statement holes of
`Challenge.lean`. Every theorem compiles under the default `maxRecDepth` (512) and `maxHeartbeats` (200000), and so does
the `leanchecker` replay. Every theorem of the repository depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Evidence

| Part | Checked by | Settles | Novelty (as far as found on 2026-12-22) |
|---|---|---|---|
| `factorial_gap_ten` | lean | upstream-kernel-checked | independent-confirmation |
| `conjecture_subset`, `conjecture_set_card` | lean | upstream-range | original-unclaimed |
| `gap_three` … `gap_thirteen`, `not_gap_set`, `gapProperty_iff_le_thirteen` | lean | own-formulation | original-unclaimed |
| the tail structure, the families and the density bounds (v0.2.0) | lean | own-formulation | original-unclaimed |

Labels are defined in [docs/method/02-verification-and-evidence.md](https://github.com/rolottr/mining-science-erdos-swarm/blob/52f9f663bed66cb3d7efa7071c14f61978712802/docs/method/02-verification-and-evidence.md)
of the toolkit this repository was produced with. `independent-confirmation`: the instance $n = 10$ was claimed by
Erdős, Graham and Selfridge and is recorded upstream; the proof here is by different means (kernel only, default
limits). `original-unclaimed` is a search result, not a priority claim (see Prior work).

The trusted base: the Lean 4 kernel and `lake` at `leanprover/lean4:v4.37.0`; Mathlib `v4.37.0`
(`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`), trusted by its pin and not replayed; the gate script
`scripts/lean_gate.py` with `scripts/lean/GateAudit.lean`; and the generator `checks/e394_gen_lean.py`, which is not
trusted for the numbers, since every value is reproved from the upstream definition. The Python table and script are
evidence for the *choice* of values only.

## What is not claimed

- **The conjecture stays open.** Whether infinitely many `n` satisfy the factorial-gap property — whether the set of
  `Erdos394.erdos_394.variants.factorial_gap_conjecture` is infinite — is neither proved nor refuted. What is proved is
  the opposite statement for the failures: infinitely many `n` fail the property (`failures_infinite`), and no single
  `n ≥ 18` is proved to have it.
- **No individual `n ≥ 18` outside the listed classes.** Every `n` in the classes above fails; whether any other given
  `n ≥ 18` has the property is not decided here. The Python table runs to `n = 24` but is incomplete for `n \ge 18`; its
  `n = 18` failure is not formalised.
- **The failing rows are only partly formalised:** the two witness values per failing `n`, as listed above.
- **Nothing about the other questions of problem #394** (the sums of $t_2$ and $t_k$, the Hall conjecture, the
  behaviour of $t_{n-3}(n!)$), which have other work listed under Prior work.
- **That the upstream statement is what the problem means.** The catalogue writes `$1 \le k < n$`; at $k = 1$ the
  inequality would read $t_1(n!) < t_0(n!) - 1$, which holds for no `n` ($t_1(n!) = n!$ and $t_0(N) \le 1$, so the
  right side is `0`). Upstream's Lean and this repository quantify `2 ≤ k`. Whether that is the intended reading is a
  question for a person.
- **Human review.** Every check above is a machine check or a check by another AI model; no person has read the proofs.

## How the values are proved

Each value `t k (n!) = v` is recomputed from the upstream `sInf` through the upstream API lemma `t_eq_of`: a
divisibility witness at `v` (`decide`) and an exhaustion of all positive `m < v`. The files `Erdos394Gap/Raw*.lean` and
`Erdos394Gap/Failures.lean` are generated by `checks/e394_gen_lean.py` and contain, per value with `v ≥ 100`:

1. a residue theorem: writing `m = M * j + r` for a divisor `M` of `n!`, every residue `r < M` whose own product of
   `k` consecutive integers `M` divides lies in an explicit list (the kernel filters `range M` here, once);
2. chunks: `decide +kernel` on that list and on an interval of at most 128 values of `j` (at most 4096 residue–`j`
   pairs) — no positive `m = M * j + r < v` works; 392 chunks in all, 976 454 pairs;
3. a scan: the chunks assembled by `lohi_split`, case analysis only;
4. the value theorem: `t_eq_of` applied to the witness and to `no_dvd_of_residues`, the residue-class reduction of
   `Erdos394Gap/Residue.lean`.

The residue-class pieces exist only where the generator finds a beneficial modulus `M`; for the smaller exhaustions
with `v ≥ 100` (`nine_k4`, `ten_k5`, `ten_k6`, `eleven_k6`, `twelve_k7`, `twelve_k8`, `thirteen_k8`) it chunks `m`
itself. The pieces are small because the kernel's recursion depth grows with the length of a `Finset.range`
quantifier that it decides and its heartbeat budget is per declaration. Hand-written: `Erdos394Gap/Defs.lean` (the
verbatim upstream definitions and their two API lemmas), `Erdos394Gap/Residue.lean` (one definition, four lemmas),
`Pinned.lean`, `Erdos394Gap/Bridge.lean` and the head of `Erdos394Gap/Instances.lean` (`GapProperty`,
`gapProperty_def`). Everything else is generated.

## Prior work

Searched on 2026-12-21 and re-run on 2026-12-22 in: the problem page erdosproblems.com/394, the teorth/erdosproblems
database, erdosproblemaday.com, the file and the pull requests and issues of google-deepmind/formal-conjectures,
GitHub repository and code search (`erdos-394`, `erdos_394 language:Lean`, `factorial_gap language:Lean`), the Palomar
Registry (full-text search and the recent feed), Zenodo, the OEIS and arXiv (arXiv answered on 2026-12-21 with no
paper, and returned an error on 2026-12-22, so it was not re-checked that day). This is not a complete literature
search.

- **Erdős, Graham and Selfridge:** the instance $n = 10$, as recorded on the catalogue page ("They proved (with
  Selfridge) that this holds for $n = 10$"). This repository reproves that instance by other means and adds the
  instances and failures listed above.
- **google-deepmind/formal-conjectures, `394.lean`** at commit `2b2948b7…`: the definitions and the statements used
  here, and a `native_decide` proof of $n = 10$. Issue
  [#5606](https://github.com/google-deepmind/formal-conjectures/issues/5606) (open since 2026-09-11) lists
  `erdos_394.variants.factorial_gap_10` among five research-solved declarations that depend on `native_decide` axioms
  and names "replace with kernel-checked proofs" as a possible response; `factorial_gap_ten` is such a replacement.
- **Other sub-questions of the same problem, no overlap with the factorial-gap instances:** `laughingbear/erdos-394-lean`
  (a lower bound for $\sum t_2$; its open pull request #8234 proves `variants.lower_bound` upstream),
  `RamDib/erdos-problem-394`, `mnn31/erdos-394-palomar` (the limsup of $t_{n-3}(n!)/n$; open pull request #8268), the
  Zenodo record 25129805 on the average order of $t_2$, and Palomar entry PALOMAR-2026-12-10-000005 (a disproof of
  the Erdős–Hall conjecture, `variants.hall_conjecture`).
- No earlier claim was found, on either date, for any instance of the factorial-gap property other than $n = 10$,
  positive or negative, and no other Lean repository mentions `factorial_gap` for this problem.
- Not checked: a web search (none was configured), and the contents of the third-party repositories above.

## How to verify

```sh
./verify.sh
```

One command; it needs `elan`, `curl` and Python 3 (standard library only) and takes about 25 minutes on two cores.
It checks, in this order: that `Erdos394Gap/Raw*.lean`, `Erdos394Gap/Failures.lean` and `Erdos394Gap/Instances.lean`
regenerate byte for byte from `checks/table_n24.json` (`checks/e394_gen_lean.py`); the self-test of the check-first
script `checks/erdos394_factorial_gap.py` (four planted violations must be reported, the untouched claims must pass);
that `Challenge.lean`, `Solution.lean`, `Pinned.lean` and `Erdos394Gap/Bridge.lean` say what the project files and the
upstream file say (`scripts/check_statements.py`, eleven negative controls, the upstream file fetched and compared byte
for byte with the kept copy); that `Challenge.lean` elaborates with exactly as many `sorry` as `comparator.json` names
theorems (thirty-one) and nothing else; that
every module builds with no diagnostic; the Lean gate (`scripts/lean_gate.py`): a source scan as a pre-filter, the
pinned packages at their revisions, a kernel replay of every module by the toolchain's own `leanchecker` (no
`leanchecker` is a failure), and an out-of-band axiom audit of every theorem of the repository
(`scripts/lean/GateAudit.lean` loads the built modules as data and walks what each theorem uses); and that
`comparator.json` names exactly the thirty-one public theorems of `Solution.lean`. It does not check that the upstream
statement says what the problem means. `verify.sh` and the gate are part of this repository; a reader who does not want
to trust the author runs them with their own copy of the tools.

The registry comparison can be run locally with `lake comparator --config comparator.json` (it needs `bubblewrap`);
GitHub Actions runs `verify.sh` on every push, tag and pull request (`.github/workflows/verify.yml`), and on a push to
`main` also Palomar's advisory mechanical preflight (`.github/workflows/palomar-preflight.yml`), which includes the
comparator and two independent kernels.

The whole table of the check-first script, independently of Lean (two methods that must agree on every entry):

```sh
python3 checks/erdos394_factorial_gap.py --self-test
python3 checks/erdos394_factorial_gap.py --nmax 17 --limit 3000000 --combo-cap 30000000 --out /tmp/t17.json
```

## Repository layout

| Path | Role |
|---|---|
| `Challenge.lean` | The thirty-one compared theorems, each with a `sorry`, over `t`, `GapProperty`, `Q` and `S` copied word for word; Mathlib only |
| `Solution.lean` | The thirty-one public theorems, each proved from its backing theorem `*_thm` of `Erdos394Gap/Instances.lean` or `Erdos394Gap/Structure.lean` |
| `Pinned.lean` | The upstream `t` (verbatim, under the upstream namespace `Erdos394`) and the two upstream statements as propositions |
| `Erdos394Gap/Defs.lean` | The upstream `t`, `t_eq_of`, `t_one`, verbatim, in the namespace `Erdos394Gap` |
| `Erdos394Gap/Residue.lean` | `goodResidues`, `mem_goodResidues`, `prod_mod_modEq`, `lohi_split`, `no_dvd_of_residues` |
| `Erdos394Gap/RawThree.lean` … `Erdos394Gap/RawThirteen.lean` | Generated: the values of the nine holding rows and `gap_raw_*` |
| `Erdos394Gap/Failures.lean` | Generated: the twelve witness values and `not_gap_six` … `not_gap_seventeen` |
| `Erdos394Gap/Instances.lean` | Generated: `GapProperty`, `gapProperty_def`, and the fourteen backing theorems `*_thm` |
| `Erdos394Gap/Tail.lean`, `Erdos394Gap/Families.lean`, `Erdos394Gap/Density.lean` | Hand-written (v0.2.0): `Q`, `S`, the tail formula, the congruence families, the 87 classes and the density bounds, from the definition of `t` |
| `Erdos394Gap/Structure.lean` | The seventeen public theorems of v0.2.0 with `GapProperty`, under their `*_thm` backing names |
| `Erdos394Gap/Bridge.lean` | `defs_agree`, `matches_upstream`, `conjecture_set_agree`, and the results of v0.2.0 with the upstream `t` and the upstream set (kernel-checked against `Pinned.lean`) |
| `checks/` | `erdos394_factorial_gap.py` (check-first script), `e394_gen_lean.py` (generator), `table_n24.json` |
| `scripts/` | `check_statements.py`, `theorem_names.py`, `lean_gate.py`, `leanlex.py`, `lean/GateAudit.lean` |
| `upstream/FormalConjectures-ErdosProblems-394.lean.txt` | The pinned upstream file, unchanged (data for `scripts/check_statements.py`) |
| `records/packet-v4.34.1/` | Gate logs of the frozen proof sources under the upstream package's toolchain |
| `docs/reviews/` | Copies of the four independent reviews of version 0.2.0 (statement checks and blind reviews, two rounds), with local paths and work identifiers removed |
| `SHA256SUMS` | SHA-256 of every file of the repository |
| `comparator.json`, `formalization.yaml` | Registry comparison configuration and metadata |

## Changes from the frozen proof sources

The proof modules were first gated under the toolchain of the upstream package (`records/packet-v4.34.1/`). In this
version they are ported to `v4.37.0` and the module system with these changes, and no others: the nine `Raw*.lean`
modules and `Residue.lean` are byte-identical except that in `RawThree.lean` two `all_goals` prefixes are dropped
(a single goal; the linter of `v4.37.0` flags them); `Failures.lean` differs in six docstrings
(`t (k-1) (n!) - 1 = v - 1`, correcting `t (k-1) (n!) = v - 1`); `Instances.lean` carries its fourteen public theorems
under their `*_thm` backing names (declared with their public names in `Solution.lean`), two corrected sentences in
its module docstring, and the two `open` lines of `Defs.lean` in place of `open scoped Nat` (so that `Challenge.lean`,
`Solution.lean` and `Instances.lean` state the theorems in the same context); `Defs.lean` has one corrected sentence in
its module docstring. No statement and no proof step changed. The bridge to the compiled upstream package is replaced by the in-tree bridge against `Pinned.lean`.
The modules `Tail.lean`, `Families.lean`, `Density.lean` and `Structure.lean`, and the theorems of `Bridge.lean` beyond the
three bridges, are new in version 0.2.0.

## AI involvement

- **Proofs, generator, scripts:** written by an AI agent (GLM family) working from the problem statement; the agent
  also wrote `checks/erdos394_factorial_gap.py` and `checks/e394_gen_lean.py`.
- **Independent checks by a second model family (Gemini):** a proof-blind statement check of the frozen sources
  (verdict `READY`) and a blind adversarial review of the frozen packet (verdict `NO OBJECTION FOUND`), both dated
  2026-12-22, neither by the agent that wrote the proofs.
- **Checks of version 0.2.0, by a second model family (Gemini), neither by the agent that wrote the proofs:** a
  proof-blind statement check (first round on the statements: `MATCH / NON-VACUOUS`, with remarks on the docstrings
  and on one class list) and a blind adversarial review of the frozen anonymous packet (first round: `NO OBJECTION` on
  the mathematics and the kernel evidence, `LOCAL CORRECTIONS NEEDED` on the packet). After the corrections, a second
  statement check of all 31 statements (`MATCH / NON-VACUOUS`) and a second blind review (`NO OBJECTION FOUND`, with
  the packet's Gate-0 receipt reproduced byte for byte). All dated 2026-12-22; copies in `docs/reviews/`.
- **Port and packaging:** the port to `v4.37.0`, the Challenge/Solution pair, `Pinned.lean`, `Erdos394Gap/Bridge.lean`,
  `scripts/check_statements.py`, `scripts/theorem_names.py`, `verify.sh`, the workflows and this README were written
  by an AI agent (GLM 5.4) and checked by the same mechanical gate; no separate agent statement check was made of
  them, nor of the metadata of version 0.2.0 (this README, `formalization.yaml`, the workflows).
- **Version 0.2.1 (metadata only):** the four corrections asked by the editorial review of the registry submission of
  version 0.2.0 were written by the same agent (GLM 5.4); no second agent and no human has read the corrected text.
  Every `.lean` file and `comparator.json` is byte-identical to version 0.2.0.
- **Human checks:** none of the proofs. The author reviewed the claims and the records and decided on publication.
  The kernel checks, not the agents, are what the results rest on.

## Citation

See `CITATION.cff`.

## Licence

Apache License, Version 2.0 (`LICENSE`). `Erdos394Gap.t`, `t_eq_of`, `t_one` and the statements restated in
`Pinned.lean` are copied verbatim from google-deepmind/formal-conjectures (Apache-2.0, Copyright 2026 The Formal
Conjectures Authors); see `NOTICE`.
Contact: open an issue in this repository, or `nmartini.dev@gmail.com`.
