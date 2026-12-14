#!/usr/bin/env python3
"""Exact projective and period-lattice tests for the polarized orbit bound."""
import argparse
from fractions import Fraction as Q
from math import isqrt

P = 257


def action(a, b, c, d):
    def image(x):
        u, v = (1, 0) if x == P else (x, 1)
        i, j = a*u + b*v, c*u + d*v
        return i * pow(j, -1, P) % P if j % P else P
    return tuple(map(image, range(P + 1)))


def orbits(*maps):
    left = set(range(P + 1))
    sizes = []
    while left:
        q = [left.pop()]
        for x in q:
            for f in maps:
                if f[x] in left:
                    q.append(f[x])
                    left.discard(f[x])
        sizes.append(len(q))
    return sorted(sizes)


def test_torus(d):
    # Multiplications a+sqrt(d), together with field conjugation.
    conj = action(1, 0, 0, -1)
    for a in range(P):
        if (a*a-d) % P == 0:
            continue
        g = action(a, d, 1, a)
        if orbits(g) == [P+1]:
            break
    else:
        return False
    return (orbits(tuple(g[g[i]] for i in range(P+1)), conj) == [129, 129]
            and orbits(tuple(g[g[g[i]]] for i in range(P+1)), conj) == [86, 172])


def period_minima(weight):
    # The quotient periods correspond to sublattices of index P after scaling.
    out = []
    for m in range(P+1):
        a, b = ((1, 0), (0, weight)) if m == P else ((m, 1), (weight, 0))
        def dot(x, y):
            return 4*x[0]*y[0]+2*(x[0]*y[1]+x[1]*y[0])+5*x[1]*y[1]
        while True:
            if dot(b, b) < dot(a, a):
                a, b = b, a
            c = dot(a, a)
            j = (2*dot(a, b)+c)//(2*c)
            if not j:
                break
            b = (b[0]-j*a[0], b[1]-j*a[1])
        out.append(c)
    return out


def shell_minima():
    # Independent reconstruction by shortest representatives of each line.
    best = [16*P+1]*(P+1)
    bound = 3*isqrt(P)+3
    for x in range(-bound, bound+1):
        for y in range(bound+1):
            v = (2*x+y)**2 + 4*y*y
            if not v or v > 16*P:
                continue
            i = x * pow(y, -1, P) % P if y else P
            best[i] = min(v, best[i])
    if max(best) > 16*P:
        raise ValueError("missing line")
    return best


def feasible(h, denominator):
    # Optimize the signed log-weight deficit at the exact window endpoints.
    a = Q(h, denominator)
    def low(r):
        return r*P*P + r*(r+1)//2
    def high(r):
        return low(P-1) - low(P-1-r) + r
    return [r for r in range(P) if
            (1-a)*low(r)-a*high(P-1-r) < 24 and
            (1-a)*high(r)-a*low(P-1-r) > -24]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    exact = shell_minima()
    if period_minima(P) != exact or not test_torus(3):
        raise ValueError("Hecke lattices or torus orbits")
    if feasible(86, P+1) or feasible(129, P+1) != [128]:
        raise ValueError("wrong orbit separation")
    if args.self_test:
        if test_torus(4) or period_minima(P+1) == exact:
            raise ValueError("split torus or wrong index passed")
        if feasible(86, P-1) != [86]:
            raise ValueError("wrong normalization did not admit a spurious orbit")
    print("Period minima and projective orbit separation agree.")


if __name__ == "__main__":
    main()
