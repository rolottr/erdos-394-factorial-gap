#!/usr/bin/env bash
# One command that a reader runs to check this repository. Exit 0 only if every step passes.
# Requires elan (the toolchain is pinned in lean-toolchain) and Python 3 (standard library only).
#
# What it checks: that the generated proof modules reproduce byte for byte from the two-method table
# (checks/); the negative-control self-test of the check-first script; that Challenge.lean, Solution.lean,
# Pinned.lean and Erdos394Gap/Bridge.lean say what the project files and the upstream file say; that
# Challenge.lean elaborates with exactly the deliberate `sorry` of its compared theorems and nothing else; the build of every
# module with no diagnostic; and the Lean gate (scripts/lean_gate.py): a source scan as a pre-filter, the
# pinned packages, a kernel replay of every module with the toolchain's own leanchecker, and an
# out-of-band axiom audit of every theorem of the repository (scripts/lean/GateAudit.lean loads the built
# modules as data and walks what each theorem uses). What it does not check: whether the upstream
# statement says what the problem means, and anything about the proof's ideas. This script and the gate
# live in the repository they check, so their author could change them: a reader who does not want to
# trust the author runs the checks with their own copy of the tools.
set -euo pipefail
cd "$(dirname "$0")"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

fail() { echo "FAIL: $*"; exit 1; }
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
UPSTREAM_URL="https://raw.githubusercontent.com/google-deepmind/formal-conjectures/2b2948b71928c7ed08fd6f32622d83f8379fc77b/FormalConjectures/ErdosProblems/394.lean"

echo "== [1/7] the generated modules reproduce byte for byte from the two-method table (checks/e394_gen_lean.py)"
python3 -I -B checks/e394_gen_lean.py checks/table_n24.json "$tmp/regen" --max-n 13 \
  --positive 3,4,5,7,9,10,11,12,13 --headline 5,7,9,10,11,12,13 --negative 6,8,14,15,16,17 \
  --classification --classify-n 13 --classify-set 0,1,2,3,4,5,7,9,10,11,12,13
for f in "$tmp"/regen/*.lean; do cmp "$f" "Erdos394Gap/$(basename "$f")"; done
echo "PASS: Raw*.lean, Failures.lean and Instances.lean regenerate byte for byte"

echo "== [2/7] the check-first script's self-test: every planted violation is reported, the untouched claims pass"
selftest="$(python3 -I -B checks/erdos394_factorial_gap.py --self-test)" || fail "the self-test exited with $?"
printf '%s\n' "$selftest"
[ "$(printf '%s\n' "$selftest" | tail -n 1)" = "CONTROL_OK" ] || fail "the self-test did not end with CONTROL_OK"
[ "$(printf '%s\n' "$selftest" | grep -c '^VIOLATION:')" -eq 4 ] || fail "the self-test did not report its four planted violations"

echo "== [3/7] Challenge.lean, Solution.lean, Pinned.lean and Bridge.lean say what the project files and the upstream file say (scripts/check_statements.py)"
upstream_args=""
if [ "${SKIP_UPSTREAM_FETCH:-0}" != "1" ]; then
  curl -fsSL --max-time 60 -o "$tmp/upstream.lean" "$UPSTREAM_URL" \
    || fail "could not fetch the pinned upstream file for the byte comparison (SKIP_UPSTREAM_FETCH=1 skips this step offline)"
  upstream_args="--upstream $tmp/upstream.lean"
fi
python3 -I -B scripts/check_statements.py $upstream_args

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching the Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

n_public="$(python3 -I -B -c 'import json; print(len(json.load(open("comparator.json", encoding="utf-8"))["theorem_names"]))')"
echo "== [4/7] Challenge.lean elaborates with exactly $n_public deliberate sorry warnings and nothing else"
rc=0
lake env lean Challenge.lean > "$tmp/challenge.log" 2>&1 || rc=$?
cat "$tmp/challenge.log"
[ "$rc" -eq 0 ] || fail "Challenge.lean did not elaborate (exit $rc)"
n_sorry="$(grep -cE "declaration uses .sorry." "$tmp/challenge.log" || true)"
[ "$n_sorry" -eq "$n_public" ] || fail "expected $n_public sorry warnings in Challenge.lean, found $n_sorry"
if grep -E "error|warning" "$tmp/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  fail "unexpected diagnostics in Challenge.lean"
fi
echo "PASS: Challenge.lean elaborates with exactly the $n_public statement holes"

echo "== [5/7] building every module, one at a time, single-threaded (no diagnostic other than the $n_public sorry of Challenge.lean)"
: > "$tmp/build.log"
for mod in Pinned Erdos394Gap.Defs Erdos394Gap.Residue Erdos394Gap.Tail Erdos394Gap.Families \
           Erdos394Gap.Density Erdos394Gap.RawThree Erdos394Gap.RawFour \
           Erdos394Gap.RawFive Erdos394Gap.RawSeven Erdos394Gap.RawNine Erdos394Gap.RawTen \
           Erdos394Gap.RawEleven Erdos394Gap.RawTwelve Erdos394Gap.RawThirteen Erdos394Gap.Failures \
           Erdos394Gap.Instances Erdos394Gap.Structure Solution Erdos394Gap.Bridge Challenge; do
  echo "   lake build $mod"
  LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build "$mod" >> "$tmp/build.log" 2>&1 || { cat "$tmp/build.log"; fail "lake build $mod"; }
done
grep -E "^(✔|⚠|⚡|ℹ|✖|error)" "$tmp/build.log" | grep -vE "^ℹ" | tail -n 20 || true
n_sorry="$(grep -cE "declaration uses .sorry." "$tmp/build.log" || true)"
[ "$n_sorry" -eq "$n_public" ] || fail "expected exactly $n_public sorry warnings in the whole build (all in Challenge.lean), found $n_sorry"
bad="$(grep -E "^(error|warning):|: error" "$tmp/build.log" | grep -vE "^warning: Challenge\.lean:" || true)"
[ -z "$bad" ] || { printf '%s\n' "$bad"; fail "unexpected diagnostics in the build"; }
echo "PASS: every module builds; the only diagnostics are the $n_public sorry of Challenge.lean"

echo "== [6/7] Lean 4 gate: source scan, pinned packages, kernel replay of every module (leanchecker), out-of-band axiom audit of every theorem"
theorem_args="$(python3 -I -B scripts/theorem_names.py Pinned.lean Erdos394Gap/*.lean Solution.lean | sed 's/^/--theorem /' | tr '\n' ' ')"
n_theorems="$(printf '%s\n' "$theorem_args" | wc -w | tr -d ' ')"; n_theorems="$((n_theorems / 2))"
echo "   auditing $n_theorems theorems"
# shellcheck disable=SC2086
python3 -B scripts/lean_gate.py --root "$PWD" --module Pinned --module Solution --module Erdos394Gap.Bridge $theorem_args

echo "== [7/7] the public theorems of Solution.lean are the $n_public of comparator.json"
python3 -I -B - <<'EOF'
import json, re, sys
sys.path.insert(0, "scripts")
from theorem_names import names
comp = json.load(open("comparator.json", encoding="utf-8"))["theorem_names"]
sol = names("Solution.lean")
assert sol == comp, ("Solution.lean declares", sol, "comparator.json names", comp)
print("PASS: comparator.json names exactly the %d public theorems of Solution.lean" % len(comp))
EOF

echo "RESULT: PASS"
