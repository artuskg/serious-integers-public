"""Integral ceiling, subpower absorption, subgroup endpoint and all-invariant transfer."""
from math import ceil, isqrt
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


check(F(7,8)-F(1,3)-F(1,2)==F(1,24))
check(4*128*3*8==12288)
check(6**12288<2**36864)
check(512*3*8*3+3==36867)
cases=0
for d in list(range(1,40))+[200,2**200,10**500]:
    for k in sorted({1,d//2+1,d}):
        for Y in (F(1),F(k),F(3*k+1,4)):
            # Test through exact rational placeholders in [1,k] for Psi(k).
            for u in (64,128,200):
                O=2**u
                L=7+u+2*(d-1).bit_length()
                check(128*O*d*Y<=2**L)
                U=16*O*Y
                V=4*d*U
                check(2**71*V**2==2**83*O**2*d**2*Y**2)
                check(2**165*V**6==2**201*O**6*d**6*Y**6)
                A=2**205*O**6*d**7*Y**6*L**5
                B=ceil(A)
                check(A<=B<=2*A)
                check(B>=2**71*V**2*L**2)
                check(3*B>=48*d*2**165*V**6*L**5)
                kill(3*(B-1)>=48*d*2**165*V**6*L**5)
                for Bad,hit in product((0,1,2*k*d),(0,1,d,d**2)):
                    large=24*hit+81+Bad
                    small=O*Y*(1+hit+6*k)+9+Bad
                    check(max(large,small,9+Bad)<=U*(d+Bad+hit))
                cases+=1
print("field degree and rational factor tuples",cases)
# The two arithmetic branches of log absorption. When t=y^2 is large,
# exp(y/5) dominates y^2 by the third-order term for y >= 750.
for y in range(750,2000):
    check(F(y,5)**3/6>=y*y)
    check(y+1<=y*y)
    check(F(y**3,6)>y*y+3)
    kill(F(y,5)**2/2>=y*y)
for u in (64,65,100,128,1024):
    check((2*u)**5<=2**u)
    check((u+1)**5<2*u**5)
    check(206+7*u<=2**u)
check(2**(65536-36867)>206+7+3)
for t in (0,1,2,20,121):
    for B in (1,2,3,4,16,27,100,256,2**200):
        x=isqrt(B*t)
        m=x+1
        check(4*m*m>4*B*t)
        kill(4*x*x>4*B*t)
        for r in range(5):
            check(B*m**r>=B)
            if r:
                kill(B*x**r>=B*m**r)
for r in range(1,50):
    # The lattice cube at rank r cancels the regulator factor (Br)^r.
    check((F(16,7*r))**r*(7*r)**r==16**r)
    kill((F(16,7*r))**r*(6*r)**r>=16**r)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
