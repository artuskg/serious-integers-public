#!/usr/bin/env python3
"""An explicit simultaneous double cover with disjoint branch windows."""
from fractions import Fraction as Q
from math import isqrt, prod
from sys import argv

from sympy import Poly, symbols

z=symbols("z")
A=(1,2,3,4)


def check(twists,centres,rad=Q(1,8)):
    G=[]
    T=[]
    for s,c in zip(twists,centres):
        t=-6*s*s
        T.append(t)
        x=1+t*z**2*(1-z/c)
        v=Poly((x-z)*prod(x-b for b in A),z).exquo(Poly(z**2,z))
        if v.degree()!=13 or isqrt(int(v.eval(0)))**2!=v.eval(0):
            return "nonsplit"
        G.append(v)
    F=prod(G)
    if F.gcd(F.diff()).degree()>0:
        return "overlap"
    if any(F.eval(b)==0 for b in A):
        return "bad mark"
    for j,c in enumerate(centres):
        if abs(c)<=rad or abs(c)+rad>=10 or min(abs(c-a) for a in A)<=rad:
            return "bad centre"
        for k,d in enumerate(centres):
            dist=rad if k==j else abs(c-d)-rad
            if abs(T[k])*(abs(c)-rad)**2*dist/abs(d)<=11:
                return "weak window"
    return "certified"


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    C=[Q(-1),Q(-1,2)]
    S=[65538,65539]
    if check(S,C)!="certified":
        raise RuntimeError("invalid cycle windows")
    if check(S,[C[0],C[0]])!="overlap":
        raise RuntimeError("coincidence not detected")
    if check([1,2],C)!="weak window":
        raise RuntimeError("poor radius bound escaped")
    print("Simple disjoint branch divisors and rational split fibre certified. "
          "The uniform complex-disc inequalities reject the unscaled cubics.")


if __name__=="__main__":
    main()
