#!/usr/bin/env python3
"""Test the inertia-rank inequality on certified nontrivial class groups."""
import argparse
from math import prod
from subprocess import run


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read_gp(cases):
    body = []
    for f, p in cases:
        body.extend([f"f={f}; p={p}; b=bnfinit(f);",
                     'if(!bnfcertify(b),error("class certificate"));',
                     'print("G ",polgalois(f)[1]," ",poldegree(f)," ",abs(b.disc));',
                     'for(i=1,#b.cyc,print("C ",b.cyc[i]));',
                     'T=factor(abs(b.disc));',
                     'for(i=1,matsize(T)[1],q=T[i,1];v=idealprimedec(b,q);'
                     'print("P ",q," ",T[i,2]," ",sum(j=1,#v,v[j].f)));',
                     'print("end");'])
    r = run(["gp", "-fq", "-s", "192M"], input="\n".join(body)+"\n", text=True,
            capture_output=True, check=True, timeout=120)
    require(not r.stderr, r.stderr)
    return [b.strip().splitlines() for b in r.stdout.split("end") if b.strip()]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    cases = [("x^2+1155", 2), ("x^3-34*x^2-37*x-1", 3),
             ("x^3-24*x^2-27*x-1", 3), ("x^4-2*x^2-57", 2),
             ("x^4-2*x^2-5", 2), ("x^4+1", 2)]
    data = read_gp(cases)
    require(len(data) == len(cases), "lost witness")
    sharp, nonnormal, high, tame_saving = set(), False, False, False
    for (_, p), lines in zip(cases, data):
        degree, d, disc = map(int, lines[0].split()[1:])
        while degree % p == 0:
            degree //= p
        require(degree == 1, "closure is not a p-group")
        components = [int(x[2:]) for x in lines if x[0] == 'C']
        local = [tuple(map(int, x.split()[1:])) for x in lines if x[0] == 'P']
        bound = 1-d
        for q, exponent, cycles in local:
            inertia = d-cycles
            cost = (2 if q == p == 2 else 1)*inertia
            require(0 < cost <= exponent, "wild budget exceeded")
            if p != q:
                require(exponent == inertia, "wrong tame orbit dimension")
                tame_saving |= inertia < d-1
            bound += cost
        rank = sum(a % p == 0 for a in components)
        require(rank <= bound, f"rank overflow at {disc}")
        if rank == bound and rank > 0:
            sharp.add(p)
        if d == 4 and disc == 46080:
            nonnormal = (5, 1, 3) in local
        torsion = prod(p**(int(a % p == 0)+int(a % (p*p) == 0)) for a in components)
        high |= torsion > p**rank
    require(sharp == {2, 3} and high and nonnormal and tame_saving,
            "need sharp ranks, nonnormal partial inertia and genuine higher torsion")
    print("Rank equality occurs at both primes. The nonnormal quartic has tame codimension one above 5.")


if __name__ == "__main__":
    main()
