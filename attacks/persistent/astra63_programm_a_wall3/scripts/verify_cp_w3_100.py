#!/usr/bin/env python3
"""Local witness for four independent ordinates and formal points."""
from math import isqrt
from sys import argv

from sympy import Poly, symbols


def T(u):
    return u**9-17*(u**7+((1-4*u*u)*(1-16*u*u))**2)


def lift(f,p):
    for a in range(p):
        if f(a)%p:
            continue
        df = ((f(a+p)-f(a))//p)%p
        if df:
            yield a+p*((-f(a)//p*pow(df,-1,p))%p)


def rhs(i, u, s, m):
    a,b = 1+(1-2*i)*u, 1-2*i*u
    c = a*pow(1728*b-a,-1,m)%m
    x = s*pow(25,-1,m)%m
    return (x**3+3*c*x+2*c)%m


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    u = symbols("u")
    f = Poly(T(u),u,modulus=5)
    for i in (1,2):
        a,b = 1+(1-2*i)*u, 1-2*i*u
        bad = Poly(a*b*(1728*b-a),u,modulus=5)
        if f.gcd(bad).degree():
            raise RuntimeError("bad reduction at a branch over five")
    K = []
    for p in (131,443):
        if any(p%q == 0 for q in range(2,isqrt(p)+1)):
            raise RuntimeError("composite witness modulus")
        for root in lift(T,p):
            for s in lift(lambda t:t*t-3,p):
                values = [rhs(i,root,t,p*p) for i in (1,2) for t in (s,-s)]
                if 0 in values:
                    raise RuntimeError("valuation may exceed one")
                if any(v%p == 0 for v in values):
                    K.append((p,root,s,tuple(int(v%p == 0) for v in values)))
    if {row[-1] for row in K} != {tuple(int(i == j) for j in range(4))
                                   for i in range(4)}:
        raise RuntimeError("independent square classes not certified")
    if (131,5094,3368,(1,0,0,0)) not in K or (443,152699,148133,(0,0,1,0)) not in K:
        raise RuntimeError("displayed branches differ from Hensel lifts")
    print("Conjugate local branches separate the ordinate square classes. "
          "Both curves are good above five.")


if __name__ == "__main__":
    main()
