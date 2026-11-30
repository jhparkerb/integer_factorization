#!/usr/bin/env python3
"""Small-case checks of the explicit-constant fields of `ClassicalInputs`
(`IntegerFactorization/ClassicalInputs.lean`): C2 `BrunTitchmarsh`, C3 `PolyaVinogradov`,
C5 `LargeSieve`, in the exact Lean normalization.

These fields have no existential constants, so small cases are genuine tests. The script reads
no files and needs numpy. Run it by hand from the repository root (it is not part of
`scripts/status.sh`): `python3 -I scripts/classical_small_cases.py`. `--plant c2|c3|c5` plants
the defect named below and must make that check FAIL (red run).

* C2: for real u >= 1, h > 1: pi(floor(u+h)) - pi(floor u) < 2h/ln h. The primes in (u, u+h]
  form a run p..q of consecutive primes with h > q - p, so the worst case of a run is
  inf_{h > max(1, q-p)} 2h/ln h (= 2e if q-p < e, else 2a/ln a with a = q-p, not attained).
  Checked: every run p <= q <= 10^6 with q - p <= 2000 has count < that infimum.
  Planted defect: constant 1 instead of 2.
* C3: for every primitive chi mod r, 3 <= r <= 300 (r = 1, 2 have no primitive chi with r > 1),
  max over M1 in Z, L >= 1 of |sum_{M1 < n <= M1+L} chi(n)| < sqrt(r) ln r. The prefix sums are
  r-periodic (a non-principal chi sums to 0 over a period), so the max is the diameter of the
  prefix sums over one period. Planted defect: (1/2) sqrt(r) ln r.
* C5: sum_{r <= Q} (r/phi(r)) sum_{chi primitive mod r} |sum_{M1<n<=M1+L} a_n chi(n)|^2
  <= (L - 1 + Q^2) sum |a_n|^2, for Q <= 10, L <= 40, M1 in {-7, 0, 5}, with random a_n and
  a_n = conj chi(n) for each primitive chi mod r <= Q; relative tolerance 1e-9.
  The trivial character mod 1 (value 1 everywhere) is primitive, as in Mathlib.
  Planted defect: right side Q^2 instead of L - 1 + Q^2.

Primitivity is tested from the definition (conductor = r): chi mod r is imprimitive iff chi is
trivial on the units a = 1 (mod d) for some proper divisor d of r; it suffices to test the
maximal proper divisors d = r/p. The count of primitive characters is cross-checked against
sum_{d | r} mu(r/d) phi(d).
"""
import argparse
import bisect
import cmath
import math
import random
import sys

import numpy as np


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def phi(n):
    r = n
    for p in factor(n):
        r = r // p * (p - 1)
    return r


def mobius(n):
    f = factor(n)
    if any(e > 1 for e in f.values()):
        return 0
    return -1 if len(f) % 2 else 1


def local_generators(p, k):
    """Generators (g, order) of (Z/p^k)^*, as an internal direct product of cyclic groups."""
    q = p ** k
    if p == 2:
        if k == 1:
            return []
        if k == 2:
            return [(q - 1, 2)]
        return [(q - 1, 2), (5, 2 ** (k - 2))]
    order = phi(q)
    for g in range(2, q):
        if math.gcd(g, q) != 1:
            continue
        if all(pow(g, order // l, q) != 1 for l in factor(order)):
            return [(g, order)]
    raise AssertionError


def characters(r):
    """All Dirichlet characters mod r, as (phase, denom): chi(n) = exp(2 pi i phase[n]/denom)
    for gcd(n, r) = 1, and chi(n) = 0 otherwise (phase[n] = None)."""
    comps = []  # (modulus q, gens, log table: unit mod q -> exponent tuple)
    for p, k in factor(r).items():
        q = p ** k
        gens = local_generators(p, k)
        # enumerate all products of generator powers
        elems = [(1 % q, ())]
        for g, o in gens:
            new = []
            for (x, ex) in elems:
                y = x
                for e in range(o):
                    new.append((y, ex + (e,)))
                    y = y * g % q
            elems = new
        logs = {x: ex for x, ex in elems}
        assert len(logs) == phi(q), (r, q)
        comps.append((q, gens, logs))
    orders = [o for (_, gens, _) in comps for (_, o) in gens]
    denom = 1
    for o in orders:
        denom = denom * o // math.gcd(denom, o)
    # exponent vectors of every unit residue mod r
    unit_logs = [None] * r
    for n in range(r):
        if math.gcd(n, r) != 1:
            continue
        v = []
        for (q, gens, logs) in comps:
            v.extend(logs[n % q])
        unit_logs[n] = v
    chars = []
    choice = [[]]
    for o in orders:
        choice = [c + [x] for c in choice for x in range(o)]
    for c in choice:
        phase = [None] * r
        for n in range(r):
            if unit_logs[n] is None:
                continue
            phase[n] = sum(ci * ei * (denom // oi) for ci, ei, oi in zip(c, unit_logs[n], orders)) % denom
        chars.append(phase)
    assert len(chars) == phi(r)
    return chars, denom


def is_primitive(phase, r):
    for p in factor(r):
        d = r // p
        # chi factors through mod d iff chi(a) = 1 for all units a = 1 (mod d)
        if all(phase[a % r] == 0 for a in range(1, r + 1, d) if math.gcd(a, r) == 1):
            return False
    return True  # r = 1: no proper divisor, the trivial character is primitive


def prim_chars(r):
    chars, denom = characters(r)
    prims = [ph for ph in chars if is_primitive(ph, r)]
    expect = sum(mobius(r // d) * phi(d) for d in range(1, r + 1) if r % d == 0)
    assert len(prims) == expect, (r, len(prims), expect)
    out = []
    for ph in prims:
        v = np.array([0j if x is None else cmath.exp(2j * math.pi * x / denom) for x in ph])
        out.append(v)
    return out


def check_c2(plant):
    N, W = 10 ** 6, 2000
    const = 1.0 if plant else 2.0
    sieve = bytearray([1]) * (N + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(range(i * i, N + 1, i)))
    primes = [i for i in range(N + 1) if sieve[i]]
    e = math.e
    worst, worst_at, runs = float("inf"), None, 0
    for i, p in enumerate(primes):
        j_end = bisect.bisect_right(primes, p + W)
        for j in range(i, j_end):
            a = max(1, primes[j] - p)
            bound = const * e if a < e else const * a / math.log(a)
            count = j - i + 1
            runs += 1
            if bound - count < worst:
                worst, worst_at = bound - count, (p, primes[j], count, bound)
    ok = worst > 0
    print(f"C2 {'PASS' if ok else 'FAIL'}: {runs} runs p<=q<=10^6, q-p<=2000, constant {const:g}; "
          f"min(bound - count) = {worst:.4f} at (p, q, count, bound) = {worst_at}")
    return ok


def check_c3(plant):
    factor_c = 0.5 if plant else 1.0
    worst, worst_at, nchars = float("inf"), None, 0
    for r in range(3, 301):
        bound = factor_c * math.sqrt(r) * math.log(r)
        for v in prim_chars(r):
            nchars += 1
            assert abs(v.sum()) < 1e-9  # non-principal: zero sum over a period
            P = np.concatenate(([0j], np.cumsum(v[1:])))  # P[b] = sum_{n=1}^{b} chi(n), b < r
            d = np.abs(P[:, None] - P[None, :]).max()
            if bound - d < worst:
                worst, worst_at = bound - d, (r, round(float(d), 6), round(bound, 6))
    ok = worst > 1e-9
    print(f"C3 {'PASS' if ok else 'FAIL'}: {nchars} primitive characters, 3<=r<=300, factor {factor_c:g}; "
          f"min(bound - max|sum|) = {worst:.6f} at (r, max|sum|, bound) = {worst_at}")
    return ok


def check_c5(plant):
    rng = random.Random(20261130)
    prim = {r: prim_chars(r) for r in range(1, 11)}
    worst, worst_at, cases = float("inf"), None, 0
    for Q in range(1, 11):
        chis = [(r, v) for r in range(1, Q + 1) for v in prim[r]]
        for L in range(1, 41):
            for M1 in (-7, 0, 5):
                ns = range(M1 + 1, M1 + L + 1)
                tests = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in ns] for _ in range(3)]
                tests.append([1 + 0j for _ in ns])
                tests += [[v[n % r].conjugate() for n in ns] for (r, v) in chis]
                for a in tests:
                    lhs = 0.0
                    for (r, v) in chis:
                        s = sum(an * v[n % r] for an, n in zip(a, ns))
                        lhs += r / phi(r) * abs(s) ** 2
                    norm = sum(abs(x) ** 2 for x in a)
                    rhs = (Q ** 2 if plant else L - 1 + Q ** 2) * norm
                    cases += 1
                    margin = (rhs - lhs) / max(rhs, 1e-300)
                    if margin < worst:
                        worst, worst_at = margin, (Q, L, M1, round(lhs, 6), round(rhs, 6))
    ok = worst >= -1e-9
    print(f"C5 {'PASS' if ok else 'FAIL'}: {cases} cases Q<=10, L<=40, M1 in {{-7,0,5}}, "
          f"rhs {'Q^2' if plant else 'L-1+Q^2'}; min relative margin = {worst:.3e} at (Q, L, M1, lhs, rhs) = {worst_at}")
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--plant", choices=["c2", "c3", "c5"], help="plant one defect (red run)")
    args = ap.parse_args()
    results = [check_c2(args.plant == "c2"), check_c3(args.plant == "c3"), check_c5(args.plant == "c5")]
    sys.exit(0 if all(results) else 1)


if __name__ == "__main__":
    main()
