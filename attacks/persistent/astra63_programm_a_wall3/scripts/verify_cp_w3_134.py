#!/usr/bin/env python3
"""A septic field with a full four-bit unramified residue pattern."""
from itertools import combinations
from math import prod
from sys import argv

from sympy import Poly, factorint, symbols


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    z=symbols("z")
    X=z**2*(1+z)
    ds=[1+z,1+6*X,1+3*X,1+2*X]
    factors=[Poly(u,z) for u in ds+[1-z-6*X]]
    sep={p for f,g in combinations(factors,2)
         for p in factorint(abs(int(f.resultant(g))))}
    if not sep.issubset({2,3,7,23,73,109}):
        raise RuntimeError(("missing bad prime",sep))
    G=prod(factors)
    T=Poly(8+16*z**2-4*z**3-204*z**4-540*z**5-1105*z**6,z)
    H=(T*T-64*G).exquo(Poly(z**7,z))
    B=2**32*5*7*23*73*109
    D=10**30+57
    F=Poly(64*D**2*z**7,z)+16*B*D*T+B**2*H
    F=F.primitive()[1]
    a=list(map(int,F.all_coeffs()))
    if 128*sum(map(abs,a[1:]))>=a[0] or a[0]%3==0:
        raise RuntimeError("archimedean or 3-adic condition")
    for p in (2,5,7,23,73,109):
        if a[0]%p==0 or any(c%(p**(2*j+1 if p==2 else 1)) for j,c in enumerate(a[1:],1)):
            raise RuntimeError(("Newton polygon",p))
    if not a[-1]%25:
        raise RuntimeError("not Eisenstein at five")
    P=F.set_modulus(41)
    if sorted((g.degree(),e) for g,e in P.factor_list()[1])!=[(2,1),(5,1)]:
        raise RuntimeError("no transposition witness")
    Q=F.set_modulus(229)
    if Q.gcd(Q.diff()).degree()!=0:
        raise RuntimeError("bad Frobenius prime")
    R=(22,26,62,144,203)
    if any(Q.eval(u) for u in R):
        raise RuntimeError("lost residue")
    rows=[]
    for u in R:
        t=[pow(int(f.eval(u)),114,229) for f in factors[:4]]
        if 0 in t:
            raise RuntimeError("branch collision")
        rows.append(sum((1<<i) for i,a in enumerate(t) if a!=1))
    if rows!=[9,0,11,1,12]:
        raise RuntimeError(("wrong class pattern",rows))
    for ignore in [None,22]:
        span={0}
        for u,x in zip(R,rows):
            if u!=ignore:
                span|={y^x for y in span}
        if (len(span)==16)!=(ignore is None):
            raise RuntimeError("character separation failure")
    print("The septic has symmetric group, separated local square classes, "
          "and four independent unramified directions detected above 229.")


if __name__=="__main__":
    main()
