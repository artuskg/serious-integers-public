"""Finite rational projective pattern search and parity stress tests."""
from itertools import permutations,combinations,product
from fractions import Fraction as F
from math import prod
from sympy import Symbol,expand,factor,discriminant,Poly,cyclotomic_poly,resultant
X=Symbol('x'); T=Symbol('a'); Y=Symbol('u')
A=(0,1,2,3,None)
def vec(x):return (1,0) if x is None else (x,1)
def det(x,y):
    a,b=vec(x);c,d=vec(y);return a*d-b*c

def transform(a,b,c,u): # a maps to zero, b to 1, c to infinity
    p=det(u,a)*det(b,c);q=det(u,c)*det(b,a)
    return F(p,q) if q else None

def shape(S):
    def key(t):return tuple((v is not None,v or 0) for v in t)
    return min((tuple(sorted((transform(*abc,u) for u in S if u not in abc))) for abc in permutations(S,3)),key=key)
def square_search():
    # A quadratic quotient with two marked ramification points; test for harmonic output.
    out=[]
    for a,b,c in permutations(A,3):
        j=[transform(a,b,c,u) for u in A];k=set(t*t if t is not None else None for t in j)
        if len(k)<=3 or (len(k)==4 and shape(k)==shape([0,1,-1,None])):out.append((a,b,c,k))
    return out

def parity():
    F2=list(product(range(2),repeat=2)); U=F2[1:]; D=[]
    for v in product(U,repeat=5):
        if all(sum(t[i] for t in v)%2==0 for i in (0,1)):
            assert sorted(v.count(t) for t in U)==[1,1,3];D.append(v)
    print('rank two parity assignments',len(D),'unlabelled',len(D)//6)
    assert len(D)==60
    for z in product((0,1),repeat=6):
        if sum(z)%2: continue
        code=tuple(sum(z[i]*v for i,v in enumerate(row))%2 for row in [(1,0,0,0,1,0),(0,1,1,1,1,0)])
        if sum(z[:5])<=1:assert any(code)==bool(z[5])
    print('all even parity masks tested; sixth coordinate = moving mark')

def geometry():
    C=prod(X-i for i in (0,1,2,3))*(X-T); U=(X**2-T)**5-(X**2-T)
    B=(Y**2-1)*(Y**2-2)*(Y**2-3)
    for f in [C,B,U,X**3-X,(1+X**2)*(X**3+81*X+243),X**5-X]:
        x=Y if f==B else X
        print('disc',factor(discriminant(f,x)))
    print('coeffs',Poly(C,X).all_coeffs())
    for p in [5,7,11,13,17]:
        phi=cyclotomic_poly(p,T);v=[resultant(phi,j-T,T) for j in [1,2,3]]
        assert v==[p,2**p-1,(3**p-1)//2]; print('collision norms',p,v)
    s=(2*X-3)**2;w=s*(9-s)**8
    assert expand(w.diff(X)-9*(9-s)**7*(1-s)*s.diff(X))==0
    print('Belyi degree18',factor(w),factor(w-8**8))
if __name__=='__main__':
    print('cubic split',shape(A),shape([0,2,3,-1,None]));assert shape(A)!=shape([0,2,3,-1,None]);print('square search',square_search())
    parity();geometry()
