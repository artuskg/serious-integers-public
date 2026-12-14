#!/usr/bin/env python3
"""An explicit degree-32 section on a genus-six point cover."""
from math import prod
from sys import argv

from sympy import Matrix, Poly, QQ, primerange, sqrt_mod, symbols
from sympy.ntheory.modular import crt

z=symbols("z")
m=32
X=z*z*(1+z)
x=1-6*X
g=Poly((x-z)*(1+z)*(1+6*X)*(1+3*X)*(1+2*X),z,domain=QQ)
T=[Poly(0,z,domain=QQ),Poly(1,z,domain=QQ)]
for k in range(1,m):
    T.append(T[-1]+Poly((g.nth(k)-(T[-1]**2).nth(k))*z**k/2,z,domain=QQ))


def norm(c):
    A=Poly(c[0]*z**m,z,domain=QQ)
    B=Poly(0,z,domain=QQ)
    for k,a in c.items():
        if k:
            A+=T[k]*Poly(a*z**(m-k),z,domain=QQ)
            B+=Poly(a*z**(m-k),z,domain=QQ)
    return (A*A-g*B*B).exquo(Poly(z**m,z,domain=QQ))


def mod(a,q):
    p,d=a.as_numer_denom()
    return int(p)*pow(int(d),-1,q)%q


def basis_value(u,k,q):
    w=sqrt_mod(int(g.eval(u)),q)
    if w is None or not w:return None
    return (int(w)+mod(T[k].eval(u),q))*pow(u,-k,q)%q


def reduced(F,q):
    return Poly.from_list([mod(a,q) for a in F.all_coeffs()],z,modulus=q)


def branch(a,used):
    for p in primerange(131,700):
        if p in used:continue
        y=basis_value(a+p,m,p*p)
        if y is None or not y%p:continue
        c={0:1,m:-pow(y,-1,p*p)}
        H=reduced(norm(c),p)
        if H.gcd(H.diff()).degree()==0 and all(H.eval(b) for b in range(5) if b!=a):
            return p,c[m]
    raise RuntimeError("branch search failed")


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    if g.gcd(g.diff()).degree()!=0:
        raise RuntimeError("singular cover")
    ell=65537
    Z=[3475,5989,32914,4593,4528,9054]
    W=Matrix([[basis_value(u,k,ell) for k in range(7,13)] for u in Z])
    V=W.inv_mod(ell)*Matrix([-1]*len(Z))
    tests={ell:{k:int(a)%ell for k,a in enumerate(V,7)}}
    for p,k in [(101,0),(103,30),(107,13)]:
        tests[p*p]={m:p}
        if k:tests[p*p][k]=1
    marks={}
    for a in range(1,5):
        p,h=branch(a,marks)
        tests[p*p]={m:h}
        marks[p]=a
    tests[2**200*3*7*23*73*109]={}
    M=prod(tests)
    c={0:1+M*2**2000}
    for k in range(7,m+1):
        c[k]=int(crt(list(tests),[t.get(k,0) for t in tests.values()])[0])
    F=norm(c)
    print(marks)
    a=F.all_coeffs()
    if (1<<m)*sum(map(abs,a[1:]))>=a[0]:
        raise RuntimeError("lost real control")
    for p in [2,3,7,23,73,109]:
        if not mod(a[0],p) or any(mod(w,p**(2*j+1 if p==2 else 1)) for j,w in enumerate(a[1:],1)):
            raise RuntimeError(("bad local condition",p))
    for p,k in [(101,32),(103,2),(107,19)]:
        H=reduced(F,p)
        if H.gcd(H.diff()).monic().as_expr()!=z**(k-1) or mod(F.eval(0),p*p)%p or not mod(F.eval(0),p*p):
            raise RuntimeError(("inertia",p))
    for p,b in marks.items():
        H=reduced(F,p)
        if H.gcd(H.diff()).degree() or mod(F.eval(b+p),p*p) or not mod(F.eval(b),p*p):
            raise RuntimeError(("branch",p))
    H=reduced(F,ell)
    words=[]
    for u in Z:
        if H.eval(u) or not H.diff().eval(u):
            raise RuntimeError(("non-simple point test",u))
        if any(pow(u-b,32768,ell)!=1 for b in range(1,5)):
            raise RuntimeError("moving character mismatch")
        w=int(x.subs(z,u))
        words.append(sum(1<<(b-1) for b in range(1,5) if pow(w-b,32768,ell)==ell-1))
    if words!=[0,0,1,2,4,8]:
        raise RuntimeError(("lost a point character",words))
    print("The projected section certifies coprime long inertia, independent "
          "class directions and the four separated branch primes.")


if __name__=="__main__":
    main()
