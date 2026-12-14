"""Homogeneous base-exponent counts and simultaneous power margins."""

from fractions import Fraction as F
from itertools import product

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


counts = residues = 0
for E,mul in product((4,5,8,13),(1,2,5)):
    D=4*E*mul
    L=D-2*mul
    for e in range(2,2*E+1):
        bound=(e-1)*D-3*e*mul
        for X in range(0,(e+2)*D+1,max(1,mul)):
            # X is the weighted positive part of G. For each possible i there is
            # a unique total degree in the other vector.
            lo=max(0,e*L-X)
            actual=[i for i in range(lo,min(bound,2*D*e-X+1)) if (X+i)%e==0]
            ceilbound=max(0,(X-D-e*mul+e-1)//e)
            check(len(actual)<=ceilbound)
            check(len(actual)*e<=max(0,X-D-e*mul+e))
            if actual:
                check(len({(X+i)//e for i in actual})==len(actual))
                if len(actual)>1:
                    kill(actual[1]==actual[0]+1)
                residues+=1
            counts+=1
print("power windows",counts,"nonempty",residues)
for r,E in product((3,4,11,101),(4,16,128,384)):
    # s >= 16E gives conservative rational estimates without expanding s^6.
    s=16*E
    sigma=F(1,4*E)
    A=s**6
    delta=F(s*(s-1),A)
    check((2*delta+F(1,A))*s*F(4,3)<=F(1,4))
    check(2*delta+F(2*E,A)<=sigma)
    check(F(3,2)+F(1,2*r-1)<2)
    check((2*E+s)*(4*s+1)<=2*sigma*A)
    for e in range(2,2*E+1):
        initial=A*(e-1-3*e*sigma)
        target=A*(e-1-4*e*sigma)
        check(initial-target>= (2*E+s)*(4*s+1))
        kill(initial<target)
# Length two multiplicative test at small primes, using exact integer residues.
for p in (3,5,7,11):
    for x,u,y,v in product(range(p),repeat=4):
        base=(x*y)%p
        hi=(x**p*v+y**p*u)%p
        check((base+p*hi-(x**p+p*u)*(y**p+p*v)-base+base**p)%(p**2)==0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
