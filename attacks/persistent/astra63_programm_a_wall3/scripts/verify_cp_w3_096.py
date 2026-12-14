#!/usr/bin/env python3
"""Compute graph stabilizers on repeated elliptic slots over finite rings."""
from collections import Counter
from itertools import product
from sys import argv


def cost(p, t):
    q = p**t

    def mul(a, b):
        x,y,z,w = a
        r,s,u,v = b
        return ((x*r+y*u)%q, (x*s+y*v)%q, (z*r+w*u)%q, (z*s+w*v)%q)

    # Multiplication by a root of X^2+X+1 at two, or X^2+1 at three.
    theta = (0, -1, 1, -int(p==2))
    identity = (1,0,0,1)
    basis = (identity, theta, (0,p,0,0), (0,0,0,p))
    def inner(a):
        x,y,z,w = a
        return (y+z) % p == 0 and (w-x-z*theta[3]) % p == 0

    def coord(a):
        # Use action on 1 and theta as the two columns.  The trace
        # annihilator of the unramified order is the internal kernel.
        x,y,z,w = a
        th = mul(a, theta)
        return (x+w)%q, (th[0]+th[3])%q, x%(q//p), y%(q//p), z%(q//p), w%(q//p)

    step = q//p
    kernel = [(step, theta[3]*step, 0, -step), (0, step, step, 0)]
    G, H = Counter(), Counter()
    for a in product(range(q), repeat=4):
        d = (a[0]*a[3]-a[1]*a[2]) % q
        if d % p == 0:
            continue
        G[d] += 1
        images = [mul(a, b) for b in basis]
        if not all(inner(b) for b in images):
            continue
        # Test preservation of the lifted graph using its generators.
        if any(any(coord(mul(a,b))) for b in kernel):
            continue
        H[d, tuple(coord(b) for b in images)] += 1
    return sum(v*v for v in G.values()), sum(v*v for v in H.values())


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    for p,t,expected in [(2,2,24), (2,3,192), (3,2,432)]:
        total, fixed = cost(p,t)
        if not fixed or total != expected*fixed:
            raise RuntimeError(f"wrong graph index at {p**t}: {total}, {fixed}")
    print("The graph on the quotient lattices has field index 24 at four, "
          "192 at eight and 432 at nine.")


if __name__ == "__main__":
    main()
