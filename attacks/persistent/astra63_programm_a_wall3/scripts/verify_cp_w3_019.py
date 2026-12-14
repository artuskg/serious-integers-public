#!/usr/bin/env python3
"""A complete window, a collapsed power map, and the integral inertia subgroup."""
from argparse import ArgumentParser
from itertools import product
from math import gcd, isqrt, prod
from sympy import isprime

B = 1727


def require(ok, why):
    if not ok:
        raise ValueError(why)


def mult(z, h):
    r, s = z
    v, w = h
    return (r*v-B*s*w, r*w+s*v)


def seventh(z):
    z2 = mult(z, z)
    z4 = mult(z2, z2)
    return mult(z4, mult(z2, z))


def window():
    pairs = [(34265408, 5181), (47666928, 12089), (67251108, 12089),
             (94959096, 12089), (134345058, 12089), (190631442, 12089)]
    z, norms = (1, 0), []
    for j, t in enumerate(pairs, 1):
        q = t[0]**2+B*t[1]**2
        require(q.bit_length() == 50+j and q < 2**64 and isprime(q), "window")
        norms.append(q)
        z = mult(z, t)
    v, w = seventh(z)
    P, Q = 1728*v*v-1, 1728*B*w*w+1
    require(P % B == 0 and gcd(P, Q) == 1 and gcd(prod(norms), 6*B) == 1,
            "pole trace or integral model")
    require(pow((P//B)*Q, 3, 7) == 1 and isqrt((P//B)*Q)**2 != (P//B)*Q,
            "real quadratic residue labels")
    for e, i, ell in [(1, v, 5), (-B, w, 17)]:
        require(all((t**3-e*t-16*e*e*i) % ell for t in range(ell)),
                "rational cubic has a local root")


def closure(gens):
    identity = (1, 0, 0, 1)
    group, queue = {identity}, [identity]
    while queue:
        a, b, c, d = queue.pop()
        for r, s, t, u in gens:
            x = ((a*r+b*t) % 8, (a*s+b*u) % 8, (c*r+d*t) % 8, (c*s+d*u) % 8)
            if x not in group:
                group.add(x)
                queue.append(x)
    return group


def layer():
    target = {(a, b, c, d) for a, b, c, d in product(range(8), repeat=4)
              if (a*d-b*c) % 8 == 1 and (a%2, b%2, c%2, d%2) == (1, 0, 0, 1)}
    gens = [(1, 14, 0, 1), (1, 0, -14, 1), (1-14, 14, -14, 1+14)]
    require(closure(gens) == target and closure(gens[:2]) < target,
            "the third direction in the congruence layer")


def sieve():
    for ell, bijective in [(17, True), (13, False)]:
        images = {tuple(a % ell for a in seventh(t)) for t in product(range(ell), repeat=2)}
        require((len(images) == ell*ell) == bijective, "power permutation")
        if bijective:
            permitted = {(x**3+B*x)*pow(16*B*B, -1, ell) % ell for x in range(ell)}
            require(6*sum(w not in permitted for v, w in images) >= ell*ell,
                    "sieve exclusion on the image")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    window()
    layer()
    sieve()
    print("Paired irreducibility and level-eight inertia verified. "
          "The excluded prime collapses the power map.")
