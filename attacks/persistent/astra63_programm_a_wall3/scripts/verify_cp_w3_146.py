#!/usr/bin/env python3
"""A binary norm pencil with a forced large prime of all multiple zeros."""
from sys import argv

from sympy import Matrix, Poly, expand, rem, symbols

t,v,x,y,u=symbols("t v x y u")
g=t**2+v
q=5003


def norm(f):
    F=rem(f*f.subs(v,-v),v*v-t**4-t,v)
    return expand(x**6*F.subs(t,y/x))


def sylvester(H):
    rows=[]
    for a in (x,y):
        for j in range(5):
            M=Poly(H.diff(a)*x**j*y**(4-j),x,y)
            rows.append([M.nth(i,9-i) for i in range(10)])
    return Matrix(rows)


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    f=(t-1)**2*g**2+q*(1+3*g+2*t*g+5*t*g**2)
    B=1+g**3+2*t*g+g
    H=norm(f+u*B)
    A=sylvester(H)
    F=Poly(A.det(method="domain-ge"),u)
    G=Poly((A+Matrix([2**i for i in range(10)])*Matrix([[3**i for i in range(10)]])).det(method="domain-ge"),u)-F
    R=int(F.resultant(G))
    if F.degree()!=20 or F.LC()%q==0 or R==0 or R%q:
        raise RuntimeError("resultant lost the large prime")
    if F.eval(0)%q or G.eval(0)%q or Poly(H.subs(u,0)-y**2*(x-y)**4,x,y,modulus=q):
        raise RuntimeError("wrong double-root fibre")
    if sylvester(norm((t-1)*g*(1+t*g))).rank()!=9:
        raise RuntimeError("one folded pair falsely charged")
    A=sylvester(norm((t-1)**2*g**2+q+u*(1+g**3)))
    F=Poly(A.det(method="domain-ge"),u)
    G=Poly((A+Matrix([2**i for i in range(10)])*Matrix([[3**i for i in range(10)]])).det(method="domain-ge"),u)-F
    if F.resultant(G)!=0:
        raise RuntimeError("degenerate pencil did not register")
    print("The nonzero resultant captures the forced prime at 5003. "
          "A single folded pair and a degenerate pencil are distinguished.")


if __name__=="__main__":
    main()
