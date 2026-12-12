"""Collision masks and exact rational-point lift checks, not a Mordell search bound."""
from sympy import symbols,expand,factorint,binomial,Poly
from itertools import product,combinations
from math import isqrt,gcd,prod
Z=symbols('Z');cols=[(1,0),(1,1),(1,1),(0,1)]
for i,j in product(range(5),repeat=2):
    tot=sum(binomial(i,a)*binomial(j,b)*Z**(2*a+4*b) for a in range(i+1) for b in range(j+1))
    assert expand(tot-(1+Z**2)**i*(1+Z**4)**j)==0

def parity(n):return {p for p,t in factorint(abs(n)).items() if p>3 and t%2}
N=0;cnt=0;seen=set()
for a in range(-60,61):
    if a in range(4):continue
    for v in range(1,14):
        for u in range(-100,101):
            if gcd(u,v)!=1:continue
            z=prod(u-i*v for i in range(4))*v*(u-a*v)
            if z<=0 or isqrt(z)**2!=z:continue
            N+=1
            A=parity(v*u*(u-v)*(u-2*v)); B=parity(v*(u-v)*(u-2*v)*(u-3*v));S=parity(u-a*v)
            assert (A|B)==S
            for p in S:
                J=[i for i in range(4) if (a-i)%p==0];assert len(J)==1
                assert (int(p in A),int(p in B))==cols[J[0]]
                seen.add(J[0]);cnt+=1
print('nonbranch affine abscissae',N,'odd collision events',cnt,'labels',sorted(seen));assert seen==set(range(4))
# Height budget denominators, no approximations to logarithms
from fractions import Fraction as F
assert 6-F(13,12)*F(11,2)==F(1,24) and 24*F(13,12)==26
print('exact weighted mask polynomials verified')
