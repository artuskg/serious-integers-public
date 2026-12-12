#!/usr/bin/env python3
"""s06_decoy_semigroup.py -- the frontier's formal chain decoy violates the Weierstrass-semigroup axiom.

Synthetic data only (no modular level is involved).  Following the Wave 20 formal multiplicativity
obstruction: length M, primes p_1 < ... < p_{d+1} in (M/4, M/2], a base multiplicative series with all
prime traces 0 (weight-two good recurrence), and d further series whose traces at the chosen primes are
the rows of the chain matrix  (u_1 - u_2 = 0;  u_1 + 2 u_i - u_{i+1} = 0, 2 <= i <= d).
For genuine weight-two cusp forms on X_0(N) the pivot columns are the Weierstrass gaps at the cusp
(LAB_NOTEBOOK T1), so the non-pivot indices must be closed under addition.  The decoy's are not.
Usage:  uv run --offline --with sympy python3 -B s06_decoy_semigroup.py
"""
import sys
import hashlib
from fractions import Fraction as Fr


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def series(traces, M):
    """Multiplicative weight-two series: a_{p^{k+1}} = a_p a_{p^k} - p a_{p^{k-1}}."""
    a = [0, 1] + [0] * (M - 1)
    for n in range(2, M + 1):
        p = next(q for q in range(2, n + 1) if n % q == 0)
        m, e = n, 0
        while m % p == 0:
            m //= p
            e += 1
        if m > 1:
            a[n] = a[p ** e] * a[m]
        elif e == 1:
            a[n] = traces.get(p, 0)
        else:
            a[n] = traces.get(p, 0) * a[p ** (e - 1)] - p * a[p ** (e - 2)]
    return a[1:]


def pivots(rows, M):
    A = [[Fr(x) for x in r] for r in rows]
    piv, r = [], 0
    for c in range(M):
        if r == len(A):
            break
        s = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if s is None:
            continue
        A[r], A[s] = A[s], A[r]
        for i in range(r + 1, len(A)):
            if A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c + 1)
        r += 1
    return piv


def main():
    out = []
    for d, M in ((4, 116), (5, 116), (7, 200), (12, 400)):
        ps = [p for p in primes_upto(M // 2) if p > M // 4 and p > 3][: d + 1]
        assert len(ps) == d + 1
        chain = [[1, -1] + [0] * (d - 1)]
        for i in range(2, d + 1):
            row = [0] * (d + 1)
            row[0], row[i - 1], row[i] = 1, 2, -1
            chain.append(row)
        rows = [series({}, M)]
        for r in chain:
            tr = {p: r[k] for k, p in enumerate(ps)}
            assert all(abs(v) <= 2 * p ** 0.5 for p, v in tr.items())
            rows.append(series(tr, M))
        piv = pivots(rows, M)
        assert len(piv) == d + 1 and piv[0] == 1 and set(piv[1:]) <= set(ps)
        nong = [n for n in range(1, M + 1) if n not in piv]
        bad = next((a, b) for a in nong for b in nong if a + b in piv)
        assert nong[0] == 2 and bad[0] + bad[1] in piv
        # the chain cost: the last coordinate of the relation is (2^d - 1) times the first
        out.append((d, M, piv, bad))
        print(f"d={d} M={M}: pivot set {piv}; non-pivots contain {bad[0]} and {bad[1]} "
              f"but not {bad[0] + bad[1]}: not a numerical semigroup; first non-pivot is 2 (a modular curve "
              f"of gonality > 2 cannot have it).")
    print("DIGEST s06", hashlib.sha256(repr(out).encode()).hexdigest()[:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
