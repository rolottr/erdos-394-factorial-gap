#!/usr/bin/env python3
"""check-first script for the factorial-gap property of Erdos problem #394.

Upstream (google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/394.lean):

    noncomputable def t (k n : ℕ) : ℕ := sInf { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range k, (m + i) }

    theorem erdos_394.variants.factorial_gap_conjecture :
        Set.Infinite { n : ℕ | ∀ k, 2 ≤ k → k < n → t k (n !) < t (k - 1) (n !) - 1 }

Finite claim tested here (exact integers only), for 2 ≤ n ≤ N:

    P(n) : ∀ k, 2 ≤ k → k < n → t k (n!) < t (k-1) (n!) - 1

Every table entry t k (n!) is produced by two independent methods that must agree:

  A. t_bruteforce : scans m = 1, 2, ... with exact divisibility (the same exhaustion the Lean
                    proof replays), bounded by `--limit`.
  B. t_crt        : no scan. For each prime power q = p^e of n! it enumerates the residues
                    a mod q with  Σ_i min (v_p (a + i), e) ≥ e  (i < k, indices mod q) and
                    takes the least positive representative of every CRT combination.

Reference suite (must reproduce): the literal values in the upstream Lean proof of
`erdos_394.variants.factorial_gap_10` for n = 10:
    t 2..9 (10!) = 512000, 6398, 5373, 348, 160, 30, 9, 2.

Self-test (direction aware). The claim has three separate failure directions, and one planted
violation is injected for each; every plant must be reported with exit code 10 and a
structured `VIOLATION:` record, then the untouched claim must pass with `CONTROL_OK`:

  PLANT_WITNESS     a value one *below* the true t (the divisibility witness fails);
  PLANT_MINIMALITY  a genuine but non-minimal witness (divisibility holds, minimality fails);
  PLANT_GAP         the gap inequality reversed on a known-failing n (6 and 8).

Usage (bounded job on the compute host):
    python3 erdos394_factorial_gap.py --self-test
    python3 erdos394_factorial_gap.py --nmax 20 --limit 3000000 --out table.json
"""
import argparse
import itertools
import json
import sys
from math import factorial

EXIT_OK = 0
EXIT_USAGE = 2
EXIT_VIOLATION = 10

UPSTREAM_TEN = {2: 512000, 3: 6398, 4: 5373, 5: 348, 6: 160, 7: 30, 8: 9, 9: 2}


class Violation(Exception):
    def __init__(self, name, detail):
        super().__init__(name)
        self.name = name
        self.detail = detail


def vp(x, p):
    e = 0
    while x % p == 0 and x != 0:
        x //= p
        e += 1
    return e


def prime_powers_of_factorial(n):
    """{p: v_p(n!)} for n >= 2."""
    out = {}
    for p in sieve_primes(n):
        e = 0
        q = p
        while q <= n:
            e += n // q
            q *= p
        out[p] = e
    return out


def sieve_primes(n):
    if n < 2:
        return []
    flag = bytearray([1]) * (n + 1)
    flag[0] = flag[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if flag[i]:
            flag[i * i :: i] = bytearray(len(flag[i * i :: i]))
    return [i for i in range(2, n + 1) if flag[i]]


def divides_product(n_fact, k, m):
    prod = 1
    for i in range(k):
        prod *= m + i
    return prod % n_fact == 0


def t_bruteforce(k, n_fact, need, limit):
    """Method A: least m in [1, limit] with n_fact | m(m+1)...(m+k-1); None if none in range."""
    if limit <= 0:
        return None
    # rolling window of valuations per prime
    sums = {}
    for p, e in need.items():
        s = 0
        for i in range(k):
            s += min(vp(i + 1, p), e)
        sums[p] = s
    for m in range(1, limit + 1):
        if all(sums[p] >= e for p, e in need.items()):
            if not divides_product(n_fact, k, m):
                raise Violation("INTERNAL", "valuation/product mismatch at k=%d m=%d" % (k, m))
            return m
        if m < limit:
            for p, e in need.items():
                sums[p] += min(vp(m + k, p), e) - min(vp(m, p), e)
    return None


ALL = None  # sentinel: the local condition is vacuous (every residue is admissible)


def local_good(p, e, k, need):
    """Residues a mod p^e with  Σ_{i<k} min(v_p(a+i), e) ≥ need, indices taken mod p^e and the
    residue 0 counted as valuation e. `ALL` means every residue qualifies.
    Recursion: a ≡ a0 (mod p) puts the multiples of p in the window into an arithmetic
    progression of step p with c terms; each contributes 1 + v, so dividing by p lowers e by
    one and the target by c."""
    if need <= 0:
        return ALL
    if e == 0:
        return []
    out = []
    qe1 = p ** (e - 1)
    for a0 in range(p):
        i1 = (-a0) % p
        if i1 >= k:
            continue
        c = (k - i1 + p - 1) // p
        t = 1 if a0 != 0 else 0
        sub = local_good(p, e - 1, c, need - c)
        if sub is ALL:
            out.extend(a0 + p * b for b in range(qe1))
            continue
        for bp in sub:
            b = (bp - t) % qe1
            out.append(a0 + p * b)
    return out


def t_crt(k, n, need, combo_cap):
    """Method B: least positive m with n! | m...(m+k-1) by CRT over the prime powers of n!.
    Returns (value, number_of_combinations) or (None, count) if the count exceeds the cap."""
    n_fact = factorial(n)
    locals_ = []
    for p, e in sorted(need.items()):
        g = local_good(p, e, k, e)
        if g is not None and not g:
            return None, 0
        if g is None or len(g) == p ** e:
            continue  # vacuous local condition: drop the modulus
        locals_.append((p, p ** e, g))
    total = 1
    for _, _, g in locals_:
        total *= len(g)
    if total > combo_cap:
        return None, total
    if not locals_:
        raise Violation("INTERNAL", "no constrained modulus (k=%d, n=%d)" % (k, n))
    best = None
    q_all = 1
    for _, q, _ in locals_:
        q_all *= q
    if n_fact % q_all != 0:
        raise Violation("INTERNAL", "constrained moduli do not divide n! (k=%d, n=%d)" % (k, n))
    for combo in itertools.product(*[g for _, _, g in locals_]):
        r = 0
        for (p, q, _), a in zip(locals_, combo):
            mp = q_all // q
            r = (r + a * mp * pow(mp, -1, q)) % q_all
        if r == 0:
            r = q_all  # least positive representative; the vacuous moduli impose nothing
        if best is None or r < best:
            best = r
    if not divides_product(n_fact, k, best):
        raise Violation("INTERNAL", "CRT representative %d is not a witness (k=%d, n=%d)" % (best, k, n))
    return best, total


def gap_holds(vals, n):
    return all(vals[k] < vals[k - 1] - 1 for k in range(2, n))


# ---------------------------------------------------------------------------------------
# Verification of a *claim*, used by the self-test. Each direction raises its own Violation.
# ---------------------------------------------------------------------------------------

def verify_value(k, n, claimed, brute_limit):
    """Check `t k (n!) = claimed`: divisibility witness, then minimality by exhaustion."""
    n_fact = factorial(n)
    if claimed <= 0:
        raise Violation("WITNESS", "t %d (%d!) claimed %d is not positive" % (k, n, claimed))
    if not divides_product(n_fact, k, claimed):
        raise Violation(
            "WITNESS",
            "PLANT_WITNESS: %d! does not divide the product of %d consecutive integers "
            "starting at the claimed t=%d" % (n, k, claimed))
    need = prime_powers_of_factorial(n)
    earlier = t_bruteforce(k, n_fact, need, claimed - 1)
    if earlier is not None:
        raise Violation(
            "MINIMALITY",
            "PLANT_MINIMALITY: %d is a witness for t %d (%d!) but %d < %d is an earlier one"
            % (claimed, k, n, earlier, claimed))
    return True


def verify_gap(n, claimed_holds, vals):
    holds = gap_holds(vals, n)
    if holds != claimed_holds:
        bad = [k for k in range(2, n) if not vals[k] < vals[k - 1] - 1]
        raise Violation(
            "GAP",
            "PLANT_GAP: P(%d) is %s but the claim says %s (failing k: %s)"
            % (n, holds, claimed_holds, bad if bad else "none"))
    return True


def self_test():
    n = 10
    need = prime_powers_of_factorial(n)
    n_fact = factorial(n)
    # reference suite: reproduce the upstream literal values for n = 10
    vals10 = {1: n_fact}
    for k, want in UPSTREAM_TEN.items():
        got = t_bruteforce(k, n_fact, need, 600000)
        if got != want:
            raise Violation("REFERENCE", "upstream t %d (10!) = %d but method A gives %s" % (k, want, got))
        vals10[k] = got
    print("REFERENCE_OK n=10 " + " ".join("t%d=%d" % (k, vals10[k]) for k in range(2, 10)))

    # reference for the gap plants: n = 6 fails at k = 4, n = 8 fails at k = 6
    vals6 = {1: factorial(6)}
    need6 = prime_powers_of_factorial(6)
    for k in range(2, 6):
        vals6[k] = t_bruteforce(k, factorial(6), need6, 100000)
    vals8 = {1: factorial(8)}
    need8 = prime_powers_of_factorial(8)
    for k in range(2, 8):
        vals8[k] = t_bruteforce(k, factorial(8), need8, 100000)

    plants = [
        ("PLANT_WITNESS t 3 (10!) = 6397 (true 6398)",
         lambda: verify_value(3, 10, 6397, 600000), "WITNESS"),
        ("PLANT_MINIMALITY t 8 (9!) = 3 (true 2; 3 is a witness)",
         lambda: verify_value(8, 9, 3, 100000), "MINIMALITY"),
        ("PLANT_GAP P(6) claimed true (it fails at k=4)",
         lambda: verify_gap(6, True, vals6), "GAP"),
        ("PLANT_GAP P(7) claimed false (it holds)",
         lambda: verify_gap(7, False, {1: 5040, 2: 224, 3: 54, 4: 7, 5: 5, 6: 2}), "GAP"),
    ]
    caught = []
    for label, run, kind in plants:
        try:
            run()
        except Violation as v:
            if v.name != kind:
                raise Violation("SELFTEST", "plant %s reported as %s: %s" % (label, v.name, v.detail))
            caught.append(kind)
            print("VIOLATION: %s | kind=%s | %s" % (label, v.name, v.detail))
        else:
            raise Violation("SELFTEST", "plant NOT caught: %s" % label)
    if sorted(caught) != ["GAP", "GAP", "MINIMALITY", "WITNESS"]:
        raise Violation("SELFTEST", "unexpected plant set caught: %s" % caught)

    # positive control: the untouched claims pass
    verify_value(3, 10, 6398, 600000)
    verify_value(8, 9, 2, 100000)
    verify_gap(6, False, vals6)
    verify_gap(8, False, vals8)
    verify_gap(10, True, vals10)
    if not gap_holds(vals6, 6) and not gap_holds(vals8, 8) and gap_holds(vals10, 10):
        print("CONTROL_OK")
        return EXIT_OK
    raise Violation("SELFTEST", "control values inconsistent")


def main_table(nmax, limit, combo_cap, out_path):
    rows = []
    status = 0
    for n in range(2, nmax + 1):
        n_fact = factorial(n)
        need = prime_powers_of_factorial(n)
        vals = {1: n_fact}
        methods = {}
        for k in range(2, n):
            a = t_bruteforce(k, n_fact, need, limit)
            b, combos = t_crt(k, n, need, combo_cap)
            if a is not None and b is not None and a != b:
                raise Violation("CROSSCHECK", "methods disagree: n=%d k=%d A=%s B=%s" % (n, k, a, b))
            if b is not None:
                vals[k], methods[k] = b, ("A=B" if a is not None else "B")
            elif a is not None:
                vals[k], methods[k] = a, "A"
            else:
                vals[k], methods[k] = None, "INCONCLUSIVE"
                status = 1
        complete = all(vals[k] is not None for k in range(2, n)) or n <= 2
        holds = gap_holds(vals, n) if complete else None
        rows.append({"n": n, "t": [vals[k] for k in range(1, n)], "methods": methods,
                     "P(n)": holds, "complete": complete})
        print("n=%d P(n)=%s t=%s methods=%s" % (
            n, holds, [vals[k] for k in range(1, n)],
            "".join("B" if methods.get(k) == "B" else ("=" if methods.get(k) == "A=B" else "?")
                    for k in range(2, n))), flush=True)
    if nmax >= 10:
        row10 = next(r for r in rows if r["n"] == 10)
        if row10["t"][1:] != [UPSTREAM_TEN[k] for k in range(2, 10)]:
            raise Violation("REFERENCE", "n=10 row does not match the upstream literals")
    if out_path:
        with open(out_path, "w", encoding="utf-8") as fh:
            json.dump({"problem": 394, "definition": "t k n = sInf {m | 0 < m ∧ n ∣ ∏ i ∈ range k, (m+i)}",
                       "limit": limit, "combo_cap": combo_cap, "rows": rows}, fh, indent=1)
    print("DONE rows=%d incomplete=%d" % (len(rows), sum(1 for r in rows if not r["complete"])))
    return status


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--nmax", type=int, default=13)
    ap.add_argument("--limit", type=int, default=3000000, help="method A scan bound")
    ap.add_argument("--combo-cap", type=int, default=4000000, help="method B combination cap")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    try:
        if args.self_test:
            return self_test()
        return main_table(args.nmax, args.limit, args.combo_cap, args.out)
    except Violation as v:
        print("VIOLATION: %s | %s" % (v.name, v.detail))
        return EXIT_VIOLATION


if __name__ == "__main__":
    sys.exit(main())
