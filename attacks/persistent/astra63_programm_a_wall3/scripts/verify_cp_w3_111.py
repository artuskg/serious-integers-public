#!/usr/bin/env python3
"""Independent point counts and a genus-three obstruction to using one power."""
from sys import argv

from sympy import Poly, symbols

x = symbols("x")


def frobenius(q,z):
    residues = {i*i%q for i in range(1,q)}
    d = next(i for i in range(2,q) if i not in residues)
    def chi(u):
        return 0 if u%q==0 else 1 if u%q in residues else -1
    s,t = 0,0
    for a in range(q):
        r = (a-z)*(a-2)*(a-4)*(a-6)*(a-8)
        s += chi(r)
        for b in range(q):
            # Character of F_(q^2) obtained by taking the norm.
            k = d*b*b
            t += chi(((a-z)**2-k)*((a-2)**2-k)*((a-4)**2-k)*
                     ((a-6)**2-k)*((a-8)**2-k))
    return x**4+s*x**3+((s*s+t)//2)*x*x+q*s*x+q*q


def power_degree(f,p,m):
    F = Poly(f,x,modulus=p)
    if not F.is_irreducible:
        return 0
    w = Poly(x**m,x,modulus=p).rem(F)
    z = w
    for k in range(1,F.degree()+1):
        z = (z**p).rem(F)
        if z==w:
            return k
    raise RuntimeError("unclosed residue orbit")


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    f = frobenius(193,78)
    if f!=x**4+8*x**3+334*x*x+1544*x+37249:
        raise RuntimeError("unexpected Frobenius at the selected branch")
    for p in (3,5,7,11):
        if power_degree(f,p,2)!=4:
            raise RuntimeError(f"lost irreducibility over a quadratic at {p}")
    g = x**6+x**3+1
    if [power_degree(g,5,m) for m in range(1,4)]!=[6,6,2]:
        raise RuntimeError("imprimitive eigenvalue example failed")
    print("The point counts at 193 certify the genus-two example. "
          "The cyclotomic example loses irreducibility at the third power.")


if __name__ == "__main__":
    main()
