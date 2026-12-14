#!/usr/bin/env python3
"""Independent projection and inertia checks on w^2 = 1+z^3."""
from sys import argv

from sympy import Poly, expand, rem, symbols

t,v,z=symbols("t v z")
g=t*t+v


def norm(f,m=12):
    R=rem(f*f.subs(v,-v),v*v-t**4-t,v)
    return Poly(expand(z**m*R.subs(t,1/z)),z)


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    A=13*17*23
    B=17*23*pow(17*23,-1,13)
    C=13*23*pow(13*23,-1,17)
    f=1+A*g**6+B*g**5+C*t*g**2
    F=norm(f)
    D=int(F.discriminant())
    if F.degree()!=12 or not F.is_irreducible:
        raise RuntimeError("projected field failed")
    for q,k in [(23,12),(13,2),(17,7)]:
        X=F.set_modulus(q)
        if X.gcd(X.diff()).monic().as_expr()!=z**(k-1):
            raise RuntimeError(("uncontrolled residual collision",q))
        if D%q**(k-1) or not D%q**k:
            raise RuntimeError(("unexpected discriminant exponent",q))
    # With the leading coefficient divisible by 13 twice the same
    # residual polynomial need no longer give a single transposition.
    if norm(f+12*A*g**6).discriminant()%13**2:
        raise RuntimeError("an insufficient first jet went undetected")
    # Two distinct rational simple zeros can project to one residue.
    fold=norm((t-1)*g,3).set_modulus(7)
    ys={w for w in range(7) if (w*w-2)%7==0 and (1+w)%7!=0}
    if len(ys)!=2 or fold.gcd(fold.diff()).degree()!=1:
        raise RuntimeError("projection collision not detected")
    print("A single elliptic section produces the total, long-cycle and "
          "transposition contacts. The projection can identify simple zeros.")


if __name__=="__main__":
    main()
