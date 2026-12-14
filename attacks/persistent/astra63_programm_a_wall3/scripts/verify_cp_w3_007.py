#!/usr/bin/env python3
"""Actual field differents for J(U^2), including reducible fibres."""
import argparse
from fractions import Fraction as F
from subprocess import run
from math import gcd


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def factors(n):
    n = abs(n)
    p = 2
    while p*p <= n:
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        if v:
            yield p, v
        p += 1
    if n > 1:
        yield n, 1


def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def fields(vals):
    code = ["u=t^2; Jnum=4*(1-u+u^2)^3; Jden=27*u^2*(1-u)^2;"]
    for x in vals:
        code.append(f"z=factor({x.denominator}*Jnum-({x.numerator})*Jden)[,1];"
                    'for(i=1,#z,print(poldegree(z[i])," ",abs(nfdisc(z[i]))));print("end");')
    out = run(["gp", "-fq", "-s", "128M"], input="\n".join(code)+"\n", text=True,
              capture_output=True, check=True, timeout=150)
    require(not out.stderr, out.stderr)
    return [[tuple(map(int, line.split())) for line in block.strip().splitlines()]
            for block in out.stdout.strip().split("end")[:-1]]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    vals = [F(5, 7), F(5**2, 11), F(1-7**3, 1), F(11**3, 17**2),
            F(-13, 5**4), F(1, 11**3), F(1+17**2, 1), F(7**4, 19**5)]
    for u in (F(5, 7), F(1, 11), F(25, 9), F(4, 1)):
        vals.append(4*(1-u+u*u)**3/(27*u*u*(1-u)**2))
    fibres = fields(vals)
    require(len(fibres) == len(vals), "missing field data")
    irreducible = false_full = false_radical = False
    for x, groups in zip(vals, fibres):
        require(sum(d for d, _ in groups) == 12, "branch collision")
        irreducible |= len(groups) == 1
        a, c = x.numerator, x.denominator
        supports = {}
        for z, cycles, floor_e in [(a, [3]*4, 3), (c-a, [2]*6, 2), (c, [4, 4, 2, 2], 2)]:
            for p, m in factors(z):
                if p > 3:
                    pred = sum(e-gcd(e, m) for e in cycles)
                    actual = sum(valuation(disc, p) for _, disc in groups)
                    require(actual == pred, f"wrong fibre discriminant at {x}, {p}")
                    for d, disc in groups:
                        v = valuation(disc, p)
                        if m % floor_e:
                            require(floor_e*v >= d*(floor_e-1), "lost per-factor inertia")
                        false_full |= 12*v != d*pred
                        false_radical |= not v and not pred
                    supports[p] = m
        for _, disc in groups:
            for p in (2, 3, *supports):
                disc //= p**valuation(disc, p)
            require(disc == 1, "unexpected branch support")
    require(irreducible and false_full and false_radical,
            "need an irreducible fibre and counterexamples to both stronger formulas")
    print("PARI field differents recover all inertia cycles together. A single component can lose pole weight.")


if __name__ == "__main__":
    main()
