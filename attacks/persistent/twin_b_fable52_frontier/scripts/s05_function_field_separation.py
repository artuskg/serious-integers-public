#!/usr/bin/env python3
"""s05_function_field_separation.py -- exact witnesses for the positive-characteristic model separation.

Model: global function fields F over F_p(t), all p, archive constants kept independent of p.
  (P1) literal abc fails:  t^q + (1-t)^q = 1  (q = p^k): height q, radical degree 2;
       exhaustive Mason-Stothers check on all coprime separable triples of small degree.
  (P3) Artin-Schreier: classes of f in t F_p[t], deg <= D, modulo f ~ c f + h^p - h;
       count (p^{D - floor(D/p)} - 1)/(p-1); discriminant exponent versus the archive exponent 1/(g+1).
  (P4) ThreeSets pattern fails for A = C = F_p^x, B = F_p for every N in [p, (p-1)^{n+1}].
  (P2') literal Dedekind quotient fails for a constant field extension (poles at u = -1, -1/q);
        the zero-location statement (P2) is Weil's theorem and holds.
Usage:  uv run --offline --with sympy python3 -B s05_function_field_separation.py
"""
import sys
import hashlib
from itertools import product
from fractions import Fraction as Fr
import sympy as sp


def trim(f):
    f = list(f)
    while f and f[-1] == 0:
        f.pop()
    return f


def add(f, g, p):
    n = max(len(f), len(g))
    return trim([((f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0)) % p for i in range(n)])


def mul(f, g, p):
    if not f or not g:
        return []
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] = (out[i + j] + a * b) % p
    return trim(out)


def power(f, e, p):
    r = [1]
    for _ in range(e):
        r = mul(r, f, p)
    return r


def divmod_poly(f, g, p):
    f, q = list(f), [0] * max(1, len(f) - len(g) + 1)
    inv = pow(g[-1], p - 2, p)
    while len(f) >= len(g) and f:
        c = f[-1] * inv % p
        k = len(f) - len(g)
        q[k] = c
        for i, b in enumerate(g):
            f[i + k] = (f[i + k] - c * b) % p
        f = trim(f)
    return trim(q), f


def gcd_poly(f, g, p):
    while g:
        f, g = g, divmod_poly(f, g, p)[1]
    if f:
        inv = pow(f[-1], p - 2, p)
        f = [x * inv % p for x in f]
    return f


def deriv(f, p):
    return trim([(i * f[i]) % p for i in range(1, len(f))])


def rad_degree(f, p):
    """Degree of the radical of f over F_p (number of distinct roots in the algebraic closure)."""
    f = trim(f)
    if len(f) <= 1:
        return 0
    d = deriv(f, p)
    if not d:                                   # f = h(t)^p
        return rad_degree([f[i] for i in range(0, len(f), p)], p)
    g = gcd_poly(f, d, p)
    w = divmod_poly(f, g, p)[0]                 # product of the factors with exponent prime to p
    # remaining part of g coprime to w consists of p-th powers of other factors
    rest = g
    while True:
        h = gcd_poly(rest, w, p)
        if len(h) <= 1:
            break
        rest = divmod_poly(rest, h, p)[0]
    return (len(w) - 1) + rad_degree(rest, p)


def main():
    rows = []
    # ---- P1: Frobenius family and Mason-Stothers on separable triples
    for p in (2, 3, 5, 7):
        for k in (1, 2):
            q = p ** k
            a = power([0, 1], q, p)
            b = power([1, p - 1], q, p)
            assert add(a, b, p) == [1]
            assert not deriv(a, p) and not deriv(b, p)
            rd = rad_degree(mul(a, b, p), p)
            assert rd == 2 and len(a) - 1 == q
            rows.append(("P1", p, q, rd))
    viol = tested = 0
    for p, dmax in ((2, 5), (3, 4), (5, 3)):
        polys = [trim(c) for d in range(0, dmax + 1) for c in product(range(p), repeat=d + 1) if c[-1] != 0]
        for a in polys:
            for b in polys:
                c = add(a, b, p)
                if not c or len(gcd_poly(a, b, p)) > 1:
                    continue
                if not deriv(a, p) and not deriv(b, p):
                    continue                    # inseparable triple (all three are p-th powers)
                h = max(len(a), len(b), len(c)) - 1
                if h == 0:
                    continue
                tested += 1
                if h > rad_degree(mul(mul(a, b, p), c, p), p) - 1:
                    viol += 1
    assert viol == 0 and tested > 10000
    rows.append(("Mason-Stothers", tested, viol))
    print(f"P1: t^q + (1-t)^q = 1 verified for p in (2,3,5,7), q = p, p^2: height q, radical degree 2.")
    print(f"    Mason-Stothers on {tested} coprime separable triples (p = 2,3,5): {viol} violations.")
    # ---- P3: Artin-Schreier classes
    for p, D in ((2, 7), (3, 5), (5, 3)):
        seen, classes = set(), 0
        hs = [list(c) for d in range(0, D // p + 1) for c in product(range(p), repeat=d + 1)]
        shifts = set()
        for h in hs:
            s = add(power(trim(h), p, p), [(-x) % p for x in trim(h)], p)
            if len(s) - 1 <= D:
                shifts.add(tuple(s + [0] * (D + 1 - len(s))))
        seen.update(shifts)                     # the trivial class: f = h^p - h gives the split algebra
        for c in product(range(p), repeat=D):
            f = (0,) + c
            if not any(f) or f in seen:
                continue
            classes += 1
            for u in range(1, p):
                fu = tuple(u * x % p for x in f)
                for s in shifts:
                    seen.add(tuple((x + y) % p for x, y in zip(fu, s)))
        formula = (p ** (D - D // p) - 1) // (p - 1)
        assert classes == formula, (p, D, classes, formula)
        rows.append(("P3", p, D, classes))
        print(f"P3: p={p}, deg <= {D}: {classes} Artin-Schreier classes ramified only at infinity "
              f"(formula (p^(D-[D/p])-1)/(p-1) = {formula}).")
    for p in (2, 3, 5, 7, 11):
        # fields with reduced f of exact degree m (p does not divide m): p^{m - [m/p] - 1};
        # discriminant norm p^{(p-1)(m+1)}; exponent ratio tends to 1/p, archive allows 1/(g+1), g >= p
        m = 10 * p + 1
        expo = Fr(m - m // p - 1, (p - 1) * (m + 1))
        assert expo > Fr(1, p + 1)
        lim = Fr(1, p)
        assert abs(expo - lim) < Fr(1, 4 * p)
        rows.append(("P3-exponent", p, str(expo)))
    print("P3: multiplicity exponent of one discriminant value tends to 1/p > 1/(p+1) (degree d = g = p).")
    # ---- P4: ThreeSets pattern
    for p in (5, 7, 11, 13):
        A = set(range(1, p))
        Bs = set(range(p))
        ApB = {(a + b) % p for a in A for b in Bs}
        AC = {(a * c) % p for a in A for c in A}
        assert len(ApB) == p and len(AC) == p - 1
        for n in (1, 2, 3):
            for N in (p, (p - 1) ** (n + 1)):
                # alternative 1 holds iff (#A #B)^{n+1} < #(A+B)^{n+1} N ; alternative 2 similarly
                alt1 = (len(A) * len(Bs)) ** (n + 1) < len(ApB) ** (n + 1) * N
                alt2 = (len(A) * len(A)) ** (n + 1) < len(AC) ** (n + 1) * N
                assert not alt1 and not alt2
            N = (p - 1) ** (n + 1) + 1
            assert (len(A) * len(A)) ** (n + 1) < len(AC) ** (n + 1) * N     # sharp threshold
        rows.append(("P4", p))
    print("P4: A = C = F_p^x, B = F_p: both ThreeSets alternatives fail for every p <= N <= (p-1)^(n+1).")
    # ---- P2': Dedekind quotient for a constant field extension
    u, q = sp.symbols("u q")
    zk = 1 / ((1 - u) * (1 - q * u))
    zK = 1 / ((1 - u ** 2) * (1 - q ** 2 * u ** 2))
    quo = sp.simplify(zK / zk)
    assert sp.simplify(quo - 1 / ((1 + u) * (1 + q * u))) == 0
    rows.append(("P2'", str(quo)))
    print("P2': zeta_{F_{q^2}(t)}/zeta_{F_q(t)} = 1/((1+u)(1+qu)), u = q^{-s}: poles, so the literal Dedekind")
    print("     quotient statement fails for constant extensions; zeros stay on Re s = 1/2 (Weil).")
    print("DIGEST s05", hashlib.sha256(repr(rows).encode()).hexdigest()[:16])
    return 0


if __name__ == "__main__":
    sys.exit(main())
