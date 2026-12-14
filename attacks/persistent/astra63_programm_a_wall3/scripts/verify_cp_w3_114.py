#!/usr/bin/env python3
"""Test disjoint tame ramification and isolated good branch lifts."""
from sys import argv

from sympy import Matrix, Poly, QQ, diff, isprime, symbols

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


def reduced(f,q):
    den,F = f.clear_denoms(convert=True)
    if not den%q:
        raise RuntimeError("nonintegral coefficients at the test prime")
    return F.set_modulus(q).monic()


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    b = 211
    table = {-1:53,-2:47,201:4241,202:14207,203:2677,204:43,
             205:89,206:8693,207:179,208:14629}
    fibres = {m:construct(m,49-m) for m in (50,51)}
    if not isprime(b) or any(reduced(f,b).degree()!=m for m,(_,f) in fibres.items()):
        raise RuntimeError("the denominator prime no longer gives full degree")
    for a,q in table.items():
        if not isprime(q) or q<=16 or (1-b*a)%q or not (1-b*a)%(q*q):
            raise RuntimeError("a specified value no longer has depth one")
        if any((a-j)%q==0 for j in table if j!=a):
            raise RuntimeError("marked values coincide")
        for m,(R,F) in fibres.items():
            g = reduced(F-a,q)
            if a==49-m:
                r = reduced(R,q)
                if q==29 or not r.is_sqf or not r.eval(0) or not r.eval(1):
                    raise RuntimeError("long and double roots are no longer isolated")
                if g != r*Poly(x**29*(x-1)**2,x,modulus=q):
                    raise RuntimeError("unexpected critical fibre")
                continue
            if not g.is_sqf:
                raise RuntimeError("unexpected ramification in a different sheet")
            if a>0:
                if not g.eval(0):
                    raise RuntimeError("zero root at a branch prime")
                actual = {v for c in roots for v in (c,-c) if not g.eval(v)}
                expected = {v for j,c in enumerate(roots,1) if 4*m+j==a for v in (c,-c)}
                if actual!=expected:
                    raise RuntimeError("unintended branch collision")
                for v in actual:
                    if F.eval(v)!=a or F.diff().eval(v)!=1:
                        raise RuntimeError("paired root does not have the prescribed lift")
    print("At t=1/211 the tame long cycles and transpositions separate the fields. "
          "Each positive mark has one paired lift and unramified splitting fields.")


if __name__ == "__main__":
    main()
