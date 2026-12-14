#!/usr/bin/env python3
"""Construct paired-branch fields and test discriminant independence."""
from sys import argv

from sympy import Matrix, Poly, QQ, Rational, diff, isprime, symbols

x = symbols("x")
roots = (2,4,6,8)


def construct(m,theta):
    basis = [x**j for j in range(18)]
    R = x**(m-31)
    H = x**29*(x-1)**2
    rows = []
    values = []
    for c in (0,1):
        rows.append([f.subs(x,c) for f in basis])
        values.append(1-R.subs(x,c))
    for j,c in enumerate(roots,1):
        for w in (c,-c):
            for k,target in enumerate((4*m+j-theta,1)):
                rows.append([diff(H*f,x,k).subs(x,w) for f in basis])
                values.append(target-diff(H*R,x,k).subs(x,w))
    coeffs = Matrix(rows).inv()*Matrix(values)
    R = Poly(R+sum(c*f for c,f in zip(coeffs,basis)),x,domain=QQ)
    return R,Poly(theta+H*R.as_expr(),x,domain=QQ)


def legendre(f,q):
    den,F = f.clear_denoms(convert=True)
    if den%q==0:
        return 0
    d = int(F.set_modulus(q).discriminant())%q
    return 0 if d==0 else (1 if pow(d,(q-1)//2,q)==1 else -1)


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    labels = [-1,-2]+list(range(201,205))+list(range(205,209))
    b = 193
    table = dict(zip(labels,(97,43,13,23,19,39371,157,83,17,13381)))
    for a,q in table.items():
        if not isprime(q) or (1-b*a)%q or not (1-b*a)%(q*q):
            raise RuntimeError("simple value prime unavailable")
        if any((a-j)%q==0 for j in labels if j!=a):
            raise RuntimeError("two marked values coalesced")
    T = []
    for m,theta in [(50,-1),(51,-2)]:
        R,P = construct(m,theta)
        if not R.is_sqf or not (P+(3+theta)).is_sqf or R.eval(0)!=1 or R.eval(1)!=1:
            raise RuntimeError("auxiliary critical values no longer independent")
        for i,c in enumerate(roots,1):
            q = table[4*m+i]
            den,F = P.clear_denoms(convert=True)
            if not den%q or not den%b:
                raise RuntimeError("nonintegral marked fibre")
            for v in (c,-c):
                if not F.diff().eval(v)%q or (b*F.eval(v)-den)%(q*q)==0 or (b*F.eval(v)-den)%q:
                    raise RuntimeError("simple paired lift has wrong depth")
        T.append(P-Rational(1,b))
    if [[legendre(f,q) for f in T] for q in (13,29)] != [[-1,1],[1,-1]]:
        raise RuntimeError("independent discriminant witnesses lost")
    print("The degree-50 and degree-51 fibres have separate simple "
          "collision branches and independent discriminant square classes.")


if __name__ == "__main__":
    main()
