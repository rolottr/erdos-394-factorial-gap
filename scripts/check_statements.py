#!/usr/bin/env python3
"""Check that Challenge.lean, Solution.lean, Pinned.lean and Erdos394Gap/Bridge.lean say what the
project files and the upstream file say.

Text comparison (whitespace-normalised), run by verify.sh with `python3 -I -B`. Nothing here is a Lean
check: the kernel checks are `lake build`, `leanchecker` and the out-of-band axiom audit of
scripts/lean_gate.py, the statement match between Challenge.lean and Solution.lean that a registry makes
is `lake comparator`, and the agreement of the project with Pinned.lean is proved in the kernel by
Erdos394Gap/Bridge.lean. What this script adds is that the text compared is the text that was meant:

  1. the kept copy of the upstream file has the SHA-256 recorded in NOTICE (and in this script);
  2. Pinned.lean holds the upstream `t` verbatim (docstring and `open`s included) and the bodies of the
     two upstream statements `erdos_394.variants.factorial_gap_10` and
     `erdos_394.variants.factorial_gap_conjecture` verbatim;
  3. Erdos394Gap/Defs.lean holds the upstream `t`, `t_eq_of` and `t_one` verbatim (upstream's
     `@[category ...]` lines excepted);
  4. Challenge.lean copies `t` from Defs.lean, `GapProperty` from Instances.lean and (v0.2.0) `Q`, `S`
     from Erdos394Gap/Tail.lean word for word, and states the compared theorems exactly as Solution.lean
     states them and as the backing theorems `*_thm` of Instances.lean (v0.1.0) and Structure.lean
     (v0.2.0) state them;
  5. comparator.json names exactly those public theorems.

Negative controls at the end show that the comparison fails on a changed statement, a missing statement,
a changed definition, a Solution that differs from the Challenge, a changed upstream copy and a changed
Pinned.lean. `--upstream FILE` compares a freshly downloaded copy of the pinned upstream file with the
kept one, byte for byte.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from leanlex import blank  # noqa: E402  (comment-aware blanking; positions preserved)

UPSTREAM_COMMIT = "2b2948b71928c7ed08fd6f32622d83f8379fc77b"
UPSTREAM_SHA256 = "a97ef5f128a81e3e55f39a367bcff2f0c7fcbbb22f7418f085bf675815a6a0c7"
UPSTREAM_URL = ("https://raw.githubusercontent.com/google-deepmind/formal-conjectures/%s/"
                "FormalConjectures/ErdosProblems/394.lean" % UPSTREAM_COMMIT)
KEPT_UPSTREAM = "upstream/FormalConjectures-ErdosProblems-394.lean.txt"
PUBLIC_V01 = ["factorial_gap_ten", "gap_three", "gap_four", "gap_five", "gap_seven", "gap_nine", "gap_ten",
              "gap_eleven", "gap_twelve", "gap_thirteen", "conjecture_subset", "not_gap_set",
              "conjecture_set_card", "gapProperty_iff_le_thirteen"]
# v0.2.0: the tail structure, the congruence families and their density; backing theorems `*_thm` in
# Structure.lean (fails_mod_720_three, subsumed by fails_mod_120 as stated, is not among them)
PUBLIC_V02 = ["t_top_two", "t_tail_formula", "t_strict_decrease", "gap_iff_S_strict", "fails_iff_S_eq",
              "two_mul_le_t", "t_sub_two_eq_four_iff", "t_sub_two_eq_five_iff", "fails_mod_24",
              "t_values_mod_24", "fails_mod_120", "fails_mod_720_two", "t_values_mod_720_three",
              "failures_infinite", "many_failures_below", "many_failures_below_87", "failures_density_29_240"]
PUBLIC = PUBLIC_V01 + PUBLIC_V02
T_BLOCK = (r"/--\nLet \$t_k\(n\)\$ denote the least \$m\$ such that \$n\\mid m\(m\+1\)\(m\+2\)\\cdots \(m\+k-1\)\.\$\n-/\n"
           r"noncomputable def t \(k n : ℕ\) : ℕ :=\n  sInf \{ m : ℕ \| 0 < m ∧ n ∣ ∏ i ∈ range k, \(m \+ i\) \}")
GAP_BLOCK = (r"/-- The property of `n` that `Erdos394\.erdos_394\.variants\.factorial_gap_conjecture` asserts for\n"
             r"infinitely many `n`\. -/\n"
             r"def GapProperty \(n : ℕ\) : Prop :=\n"
             r"  ∀ k, 2 ≤ k → k < n → t k \(n !\) < t \(k - 1\) \(n !\) - 1")
Q_BLOCK = (r"/-- `Q s n = \(n\+1\)\(n\+2\) ⋯ \(n\+s\)`: the `s` integers after `n`\. -/\n"
           r"def Q \(s n : ℕ\) : ℕ := ∏ i ∈ range s, \(n \+ 1 \+ i\)")
S_BLOCK = (r"/-- \*\*The tail formula\.\*\* For `1 ≤ j < n`, `t \(n - j\) \(n!\) = j \+ 1 \+ S j n`, where `S j n` is the least\n"
           r"`s` with `\(j \+ s\)! ∣ Q s n`: at `k = n - j` the value of `t k \(n!\)` is `n - k \+ 1` plus a shift that\n"
           r"depends on `n` through congruences only\. -/\n"
           r"noncomputable def S \(j n : ℕ\) : ℕ := sInf \{ s : ℕ \| \(j \+ s\)! ∣ Q s n \}")
OPENS = ["open Nat Filter Finset", "open scoped Asymptotics Topology Nat"]   # the upstream `open`s


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def strip_docs(text):
    text = re.sub(r"(?m)^\s*--.*$", "", text)            # line comments
    return re.sub(r"/--.*?-/\n", "", text, flags=re.S)   # docstrings


def code(text):
    """Code with comments blanked, `@[...]` attribute lines dropped, whitespace-normalised."""
    c = blank(text)
    c = re.sub(r"(?m)^\s*@\[[^\n]*\]\s*$", "", c)
    return c


def decl(text, name, kinds=("def",)):
    """A definition (or, with kinds=("theorem",), a theorem) from its keyword to the end of the
    declaration: continuation lines are indented; stops at the next top-level line."""
    c = code(text)
    m = re.search(r"(?m)^(?:noncomputable\s+)?(?:" + "|".join(kinds) + r")\s+" + re.escape(name) + r"(?![\w.«])", c)
    assert m, "%s not found" % name
    lines = c[m.start():].split("\n")
    out = [lines[0]]
    for l in lines[1:]:
        if l.startswith((" ", "\t")) or not l.strip():
            out.append(l)
        else:
            break
    while out and not out[-1].strip():
        out.pop()
    return norm("\n".join(out))


def def_body(text, name):
    """The `:= ...` body of a definition whose type is given before `:=`."""
    d = decl(text, name)
    i = d.index(":=")
    return norm(d[i + 2:])


def theorem_stmt(text, name):
    """Text between `theorem NAME` and the proof separator ` :=` (binders and statement)."""
    c = code(text)
    m = re.search(r"(?m)^theorem\s+" + re.escape(name) + r"(?![\w.«])(.*?):=", c, re.S)
    assert m, "theorem %s not found" % name
    return norm(m.group(1))


def must(cond, message):
    if not cond:
        raise AssertionError(message)


def check(challenge_text, solution_text, pinned_text, upstream_text, notice_text, comparator_json,
          defs_text, instances_text, structure_text, tail_text, root=ROOT):
    msgs = []
    # 1. the upstream copy
    must(hashlib.sha256(upstream_text.encode("utf-8")).hexdigest() == UPSTREAM_SHA256,
         "the upstream file does not have the SHA-256 %s recorded in NOTICE" % UPSTREAM_SHA256)
    must(UPSTREAM_SHA256 in notice_text and UPSTREAM_COMMIT in notice_text, "NOTICE lacks the upstream digest or commit")
    msgs.append("PASS: the kept upstream file has the SHA-256 recorded in NOTICE (%s)" % UPSTREAM_SHA256[:16])

    # 2. Pinned.lean against the upstream file
    for o in OPENS:
        must(re.search(r"(?m)^" + re.escape(o) + r"\s*$", upstream_text), "upstream: `%s` not found" % o)
        must(re.search(r"(?m)^" + re.escape(o) + r"\s*$", pinned_text), "Pinned.lean: `%s` not found" % o)
    up_t = re.search(T_BLOCK, upstream_text, re.S)
    pi_t = re.search(T_BLOCK, pinned_text, re.S)
    must(up_t and pi_t, "the upstream `t` block (docstring and definition) was not found verbatim")
    must(up_t.group(0) == pi_t.group(0), "Pinned.lean: `t` is not the upstream `t`, verbatim")
    must(re.search(r"(?m)^namespace Erdos394\s*$", upstream_text) and re.search(r"(?m)^namespace Erdos394\s*$", pinned_text),
         "the upstream namespace `Erdos394` is not kept in Pinned.lean")
    up10 = theorem_stmt(upstream_text, "erdos_394.variants.factorial_gap_10").lstrip(":").strip()
    must(norm(def_body(pinned_text, "factorial_gap_10")) == up10,
         "Pinned.lean: the body of `factorial_gap_10` differs from the upstream statement")
    upc = theorem_stmt(upstream_text, "erdos_394.variants.factorial_gap_conjecture").lstrip(":").strip()
    m = re.fullmatch(r"Set\.Infinite\s+(\{.*\})", upc)
    must(m, "upstream: `Set.Infinite { ... }` not recognised in %r" % upc)
    must(norm(def_body(pinned_text, "factorial_gap_conjecture_set")) == m.group(1),
         "Pinned.lean: the body of `factorial_gap_conjecture_set` differs from the upstream set")
    msgs.append("PASS: Pinned.lean holds the upstream `t` (verbatim, with its docstring and `open`s) and the bodies of "
          "`erdos_394.variants.factorial_gap_10` and `erdos_394.variants.factorial_gap_conjecture`")

    # 3. Defs.lean against the upstream file
    for name in ("t", "t_eq_of", "t_one"):
        must(decl(defs_text, name, ("def", "theorem")) == decl(upstream_text, name, ("def", "theorem")),
             "Erdos394Gap/Defs.lean: `%s` differs from the upstream declaration" % name)
    must(re.search(T_BLOCK, defs_text, re.S), "Defs.lean: the docstring of `t` is not the upstream one")
    msgs.append("PASS: Erdos394Gap/Defs.lean holds the upstream `t`, `t_eq_of` and `t_one` verbatim (attribute lines excepted)")

    # 4. Challenge.lean against the project files, and against Solution.lean and the backing theorems
    ch_t = re.search(T_BLOCK, challenge_text, re.S)
    must(ch_t and ch_t.group(0) == re.search(T_BLOCK, defs_text, re.S).group(0), "Challenge.lean: `t` differs from Defs.lean")
    ch_g = re.search(GAP_BLOCK, challenge_text, re.S)
    in_g = re.search(GAP_BLOCK, instances_text, re.S)
    must(ch_g and in_g and ch_g.group(0) == in_g.group(0), "Challenge.lean: `GapProperty` differs from Instances.lean")
    for o in ("open Nat Finset", "open scoped Asymptotics Topology Nat"):
        must(re.search(r"(?m)^" + re.escape(o) + r"\s*$", defs_text) and re.search(r"(?m)^" + re.escape(o) + r"\s*$", challenge_text),
             "Challenge.lean does not have the `open` line `%s` of Defs.lean" % o)
    msgs.append("PASS: Challenge.lean copies `t` (Defs.lean) and `GapProperty` (Instances.lean) word for word, with the same "
          "`open`s; its theorems are compared below with Solution.lean and the backing theorems of Instances.lean and "
          "Structure.lean")
    # v0.2.0: the definitions `Q` and `S` of Tail.lean, word for word (docstrings included)
    for blk, nm in ((Q_BLOCK, "Q"), (S_BLOCK, "S")):
        must(re.search(blk, challenge_text, re.S) and re.search(blk, tail_text, re.S),
             "Challenge.lean: `%s` (with its docstring) is not the `%s` of Erdos394Gap/Tail.lean" % (nm, nm))
    msgs.append("PASS: Challenge.lean copies `Q` and `S` (Erdos394Gap/Tail.lean) word for word")
    c = {m.group(1): norm(m.group(2)) for m in
         re.finditer(r"(?m)^theorem (\w+) (.*?):= by\n  sorry$", challenge_text, re.S)}
    s = {m.group(1): norm(m.group(2)) for m in
         re.finditer(r"(?m)^theorem (\w+) (.*?) :=", solution_text, re.S)}
    # outside comments: an unclosed comment would hide declarations from Lean while leaving the text intact
    for label, text in (("Challenge.lean", challenge_text), ("Solution.lean", solution_text)):
        n_code = len(re.findall(r"(?m)^theorem\s", code(text)))
        must(n_code == len(PUBLIC), "%s has %d theorems outside comments, not %d" % (label, n_code, len(PUBLIC)))
    must(sorted(c) == sorted(PUBLIC), "Challenge.lean states %s" % sorted(c))
    must(sorted(s) == sorted(PUBLIC), "Solution.lean proves %s" % sorted(s))
    for name in PUBLIC:
        backing = instances_text if name in PUBLIC_V01 else structure_text
        b = theorem_stmt(backing, name + "_thm")
        must(c[name] == s[name] == b, "the statement of %s differs between Challenge.lean, Solution.lean and %s_thm" % (name, name))
        must(re.search(r"(?m)^theorem " + re.escape(name) + r"(.*?) :=\n  " + re.escape(name) + r"_thm\b", solution_text, re.S),
             "Solution.lean: %s is not proved by %s_thm" % (name, name))
    must(len(re.findall(r"(?m)^theorem\s", code(instances_text))) == len(PUBLIC_V01) + 1,   # the *_thm and gapProperty_def
         "Instances.lean declares an unexpected number of theorems")
    must(len(re.findall(r"(?m)^theorem\s", code(structure_text))) == len(PUBLIC_V02) + 1,   # the *_thm and top_two
         "Structure.lean declares an unexpected number of theorems")
    msgs.append("PASS: the %d statements are identical in Challenge.lean, Solution.lean and the backing theorems of "
          "Instances.lean and Structure.lean" % len(PUBLIC))

    # 5. comparator.json, Bridge.lean
    names = comparator_json["theorem_names"]
    must(names == ["Erdos394Gap." + n for n in PUBLIC], "comparator.json does not name the %d public theorems" % len(PUBLIC))
    must(comparator_json["challenge_module"] == "Challenge" and comparator_json["solution_module"] == "Solution",
         "comparator.json: unexpected module names")
    bridge = code((root / "Erdos394Gap" / "Bridge.lean").read_text(encoding="utf-8"))
    must(re.search(r"theorem matches_upstream : Erdos394\.factorial_gap_10 :=\s*Erdos394Gap\.factorial_gap_ten", bridge),
         "Erdos394Gap/Bridge.lean: `matches_upstream : Erdos394.factorial_gap_10 := Erdos394Gap.factorial_gap_ten` not found")
    must(re.search(r"theorem defs_agree \(k n : ℕ\) : Erdos394Gap\.t k n = Erdos394\.t k n := rfl", bridge),
         "Erdos394Gap/Bridge.lean: `defs_agree ... := rfl` not found")
    must(re.search(r"theorem conjecture_set_agree : Erdos394\.factorial_gap_conjecture_set =\s*\{ n : ℕ \| ∀ k, 2 ≤ k → k < n → "
                  r"Erdos394Gap\.t k \(n !\) < Erdos394Gap\.t \(k - 1\) \(n !\) - 1 \} := rfl", bridge),
         "Erdos394Gap/Bridge.lean: `conjecture_set_agree ... := rfl` not found")
    for pat in (r"theorem conjecture_set_avoids_mod_24 : ∀ n, n % 24 = 23 →\s*n ∉ Erdos394\.factorial_gap_conjecture_set :=\s*Erdos394Gap\.fails_cls_24",
                r"theorem conjecture_set_complement_infinite :\s*\{n : ℕ \| n ∉ Erdos394\.factorial_gap_conjecture_set\}\.Infinite :=\s*Erdos394Gap\.failures_set_infinite",
                r"theorem conjecture_set_many_below_87 \(x : ℕ\) : ∃ F : Finset ℕ, F ⊆ Finset\.range x ∧ 87 \* \(x / 720\) ≤ F\.card ∧\s*"
                r"∀ n ∈ F, n ∉ Erdos394\.factorial_gap_conjecture_set :=\s*Erdos394Gap\.failures_set_many_below_87 x"):
        must(re.search(pat, bridge), "Erdos394Gap/Bridge.lean: a v0.2.0 bridge theorem is not as described: %s" % pat[:60])
    msgs.append("PASS: comparator.json names the %d public theorems; Erdos394Gap/Bridge.lean bridges to Pinned.lean as described" % len(PUBLIC))
    return msgs


def load(root=ROOT):
    rd = lambda p: (root / p).read_text(encoding="utf-8")
    return dict(challenge_text=rd("Challenge.lean"), solution_text=rd("Solution.lean"), pinned_text=rd("Pinned.lean"),
                upstream_text=rd(KEPT_UPSTREAM), notice_text=rd("NOTICE"), comparator_json=json.loads(rd("comparator.json")),
                defs_text=rd("Erdos394Gap/Defs.lean"), instances_text=rd("Erdos394Gap/Instances.lean"),
                structure_text=rd("Erdos394Gap/Structure.lean"), tail_text=rd("Erdos394Gap/Tail.lean"), root=root)


def main():
    args = [a for a in sys.argv[1:]]
    kw = load()
    if "--upstream" in args:
        fresh = Path(args[args.index("--upstream") + 1]).read_bytes()
        must(fresh == (ROOT / KEPT_UPSTREAM).read_bytes(),
             "the freshly fetched upstream file differs from the kept copy (digest %s)" % hashlib.sha256(fresh).hexdigest())
        print("PASS: the freshly fetched %s is byte-identical to %s" % (UPSTREAM_URL, KEPT_UPSTREAM))
    for line in check(**kw):
        print(line)
    print("PASS: all text comparisons hold (Challenge.lean, Solution.lean, Pinned.lean, Erdos394Gap/Bridge.lean, "
          "the project files, the kept upstream file and comparator.json)")
    if "--no-controls" in args:
        return
    controls = [
        ("a changed statement (conjecture_set_card: 7 -> 6)", "challenge_text",
         lambda t: t.replace(".encard := by", ".encard - 0 := by", 1)),
        ("a missing statement (gap_three dropped)", "challenge_text",
         lambda t: re.sub(r"/-- The statement of `gap_three_thm`.*?theorem gap_three : GapProperty 3 := by\n  sorry\n\n", "", t, flags=re.S)),
        ("a changed definition (t: 0 < m -> 0 ≤ m)", "challenge_text",
         lambda t: t.replace("sInf { m : ℕ | 0 < m ∧", "sInf { m : ℕ | 0 ≤ m ∧", 1)),
        ("Solution differing from Challenge (gap_four: 4 -> 5)", "solution_text",
         lambda t: t.replace("theorem gap_four : GapProperty 4 :=", "theorem gap_four : GapProperty 5 :=", 1)),
        ("a changed upstream copy (one digit of a value)", "upstream_text",
         lambda t: t.replace("3628800", "3628801", 1)),
        ("a changed Pinned.lean (2 ≤ k -> 1 ≤ k in factorial_gap_10)", "pinned_text",
         lambda t: t.replace("∀ (k : ℕ), 2 ≤ k → k < 10 →", "∀ (k : ℕ), 1 ≤ k → k < 10 →", 1)),
        ("a changed v0.2.0 statement (fails_mod_24: class 23 -> 22)", "challenge_text",
         lambda t: t.replace("theorem fails_mod_24 : ∀ n, n % 24 = 23 →", "theorem fails_mod_24 : ∀ n, n % 24 = 22 →", 1)),
        ("a changed v0.2.0 definition (S: least s -> least s + 1)", "challenge_text",
         lambda t: t.replace("noncomputable def S (j n : ℕ) : ℕ := sInf { s : ℕ | (j + s)! ∣ Q s n }", "noncomputable def S (j n : ℕ) : ℕ := sInf { s : ℕ | (j + s)! ∣ Q (s + 1) n }", 1)),
        ("a changed statement (many_failures_below_87: 87 -> 86)", "challenge_text",
         lambda t: t.replace("∧ 87 * (x / 720) ≤ F.card", "∧ 86 * (x / 720) ≤ F.card", 1)),
        ("a changed statement (t_values_mod_720_three: 7 -> 8)", "challenge_text",
         lambda t: t.replace("t (n - 2) (n !) = 5 ∧ t (n - 3) (n !) = 6 ∧ t (n - 4) (n !) = 7 := by",
                             "t (n - 2) (n !) = 5 ∧ t (n - 3) (n !) = 6 ∧ t (n - 4) (n !) = 8 := by", 1)),
        ("a dropped v0.2.0 statement (t_values_mod_24)", "challenge_text",
         lambda t: re.sub(r"/-- The statement of `t_values_mod_24_thm`.*?theorem t_values_mod_24 .*?:= by\n  sorry\n\n", "", t, flags=re.S)),
    ]
    for label, key, mutate in controls:
        kw2 = dict(kw)
        kw2[key] = mutate(kw[key])
        must(kw2[key] != kw[key], "control did not change anything: %s" % label)
        try:
            check(**kw2)
        except AssertionError:
            print("PASS: negative control rejected (%s)" % label)
        else:
            raise AssertionError("negative control NOT rejected: %s" % label)


if __name__ == "__main__":
    main()
