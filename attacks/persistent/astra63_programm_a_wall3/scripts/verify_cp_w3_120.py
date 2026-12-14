#!/usr/bin/env python3
"""Independent local tests on two constructed degree-eleven fields."""
from math import prod
from sys import argv

from sympy import Poly, nextprime, symbols
from sympy.ntheory.modular import crt

x = symbols("x")
Z = (124,142,22,90,114,13)
marks = range(1,9)


def primes():
    q = 2**33
    while True:
        q = int(nextprime(q))
        yield q


def construct(Q):
    eis,branch,long = Q[:3]
    f = x**11-eis
    g = (x**2-branch)*prod(x-j for j in range(9,18))
    c = next(j for j in range(1,1000)
             if Poly(x**10+x+j,x,modulus=long).is_irreducible)
    h = (x-9)*(x**10+x+c)
    L = [f,g,h]+[(x-a-q)*prod(x-j for j in range(9,19))
                 for a,q in zip(marks,Q[3:])]
    L.append(prod(x-j for j in Z+tuple(range(30,35))))
    moduli = [q*q for q in Q]+[257]
    C = [int(crt(moduli,row)[0]) for row in zip(*(Poly(t,x).all_coeffs() for t in L))]
    return Poly.from_list(C,gens=x)


def check(F,Q,other):
    if F.degree()!=11 or F.LC()!=1 or max(map(abs,F.all_coeffs()))>=2**(11*104):
        raise RuntimeError("coefficient budget exceeded")
    eis,branch,long = Q[:3]
    if F.TC()%(eis*eis)==0 or any(a%eis for a in F.all_coeffs()[1:]):
        raise RuntimeError("failure of total ramification")
    if any(F.eval(z)%257 or not F.diff().eval(z)%257 for z in Z):
        raise RuntimeError("lost residual-test embedding")
    D = int(F.discriminant())
    if D%branch or not D%(branch*branch):
        raise RuntimeError("transposition discriminant lost")
    R = F.set_modulus(branch)
    if R.gcd(R.diff()).degree()!=1:
        raise RuntimeError("nonisolated double root")
    H = F.set_modulus(long)
    lin = H.gcd(Poly(x-9,x,modulus=long))
    if lin.degree()!=1 or not H.exquo(lin).is_irreducible:
        raise RuntimeError("missing long Frobenius cycle")
    for a,q in zip(marks,Q[3:]):
        if not D%q or F.eval(a)%q or not F.eval(a)%(q*q):
            raise RuntimeError("branch lift lost")
        if F.eval(9)%q or any(not F.eval(j)%q for j in marks if j!=a):
            raise RuntimeError("failure of the second good embedding or separation")
    for q in other:
        if not D%q or any(not F.eval(a)%q for a in marks):
            raise RuntimeError("cross-field collision")


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    it = primes()
    Q,R = [[next(it) for j in range(11)] for i in range(2)]
    F,G = construct(Q),construct(R)
    check(F,Q,R)
    check(G,R,Q)
    print("Both degree-eleven fields have isolated transpositions and "
          "branch places and realize the shared residue test over 257.")


if __name__=="__main__":
    main()
