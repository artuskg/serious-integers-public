"""Exact marked-contact rounding, overlapping reduced marks and archimedean maximum tests."""

from itertools import combinations, product
from math import gcd, prod
from fractions import Fraction as F

def check(ok):
    if not ok:
        raise ArithmeticError("marked-contact regression")


def vp(x,p):
    if not x or p < 2:
        raise ValueError("vp needs a nonzero argument and a base above one")
    v=0
    while x%p==0:
        v+=1
        x//=p
    return v


def primes(n):
    q=2
    while n>1:
        if n%q==0:
            yield q
            while n%q==0:
                n//=q
        q+=1


try:
    vp(0, 3)
except ValueError:
    pass
else:
    raise ArithmeticError("zero valuation argument accepted")


for E in [4,5,9,17,128,384,1024]:
    for v in list(range(1,10*E+1))+[E**3-1,E**3,E**3+1]:
        j = max(1,v//E)
        e = v//j
        b = max(0,E*(e-1)-e)
        check(1<=e<=2*E and j*e<=v)
        check(j*b >= E*(v-1)-3*v)
    # Replacing the computed exponent by one capped at E loses real weight.
    if E>=9:
        capped = [min(v//max(1,v//E), E) for v in range(1,10*E+1)]
        check(any(max(1,v//E)*max(0,E*(e-1)-e) < E*(v-1)-3*v
                  for v,e in enumerate(capped,1)))
# Includes determinants divisible by 2 and 3, and nonprimitive coefficients.
overlap_witnesses=set()
marks = [(1,0),(0,1),(1,1),(1,-1),(2,4),(3,-6)]
for A,B in product(range(-25,26),range(1,28)):
    z=[a*A+b*B for a,b in marks]
    if 0 in z:
        continue
    det=[abs(a*d-b*c) for (a,b),(c,d) in combinations(marks,2)]
    D=prod(det)
    G=gcd(A,B)
    for p in primes(abs(prod(z))):
        g=vp(G,p)
        c=[vp(gcd(a,b),p) for a,b in marks]
        v=[vp(x,p)-g-ci for x,ci in zip(z,c)]
        check(min(v)>=0)
        check(sum(v)-max(v)<=vp(D,p))
        if sum(v)>max(v):
            overlap_witnesses.add(p)
    # Archimedean point bound in multiplicative form for each pair.
    for (i,j),delta in zip(combinations(range(len(z)),2),det):
        check(max(abs(A),abs(B))*delta<=12*max(abs(z[i]),abs(z[j])))
# Omitting all determinant costs misses overlaps in both residue characteristics.
check({2,3} <= overlap_witnesses)
# Exact lower budget at the largest allowed radical, including the
# discrepancy AH/E^4 between the companion sum and the actual maximum.
for r,N in product(range(3,21), (1,3,9,170)):
    E=128*r*N
    C1=7
    H=E**8*C1
    R=(r-2-F(1,N))*H
    bound=(1-F(3,E))*r*H-R-2*r*r*C1-F(H,E**4)
    check(bound >= (2+F(123*r,E))*H)

print("PASS: optimized integer valuation guard, contact rounding, determinant overlap and 123r/E margin")
