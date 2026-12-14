"""Signed place selection and unconditional inverse bounds for CP-W1-114."""
from math import log, ceil
from fractions import Fraction as F
from random import Random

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


rng = Random(114)
counts = [0,0,0,0]
for d in (1,2,3,5,11,17,199,2573,10007,1000003):
    for i in range(1000):
        A = 1+10**rng.uniform(-9,28)
        star = rng.uniform(A/d,A) if i%3 else A/d
        s = []
        N = 0
        C = 0
        for j in range(rng.randrange(40)):
            m = rng.choice([1,2,3,5,10**rng.randrange(2,25)])
            w = m*rng.randrange(1,d+1)*log(rng.choice([2,3,5,7,11,23]))/d
            k = i%5 if i%5 < 3 else rng.randrange(3)
            if k == 0:
                s.append((w,m))
            if k == 1:
                N += w
            if k == 2:
                C += w/m
        if i%7 == 0:
            C += 10**rng.uniform(0,40)
        Y, m0 = max(s,default=(0,1))
        B = sum(w for w,m in s)
        R = sum(w/m for w,m in s)
        W = sum(w/m**2 for w,m in s)
        H = A+B+N
        T = H+C
        Z = star+C+N+W+Y
        L = H+max(0,-log(Z))
        U = max(1,L/Z)
        M = 1+ceil(2**18*U)
        check(1/d*(1-1e-12) <= Z <= 2*T*(1+1e-12))
        check(M >= 7 and M <= 2**19*U)
        check((log(M)+14+H/6)/(M-1) < Z/2048)
        check(star/1024+C/96+N/24+Y/32+(W-Y/m0**2)/6 >= Z/1024*(1-1e-12))
        check(48*2**35*M < 2**60*U)
        check(U <= 2*(1+log(d))*T/Z*(1+1e-12))
        check(Z/(2**136*U**2*T) >= (Z/T)**3/(2**138*(1+log(d))**2)*(1-1e-12))
        check(R**2 <= B*W*(1+1e-11))
        check(T/Z <= d+1+(B/R)**2 if R else T/Z <= (d+1)*(1+1e-12))
        check(T/Z <= (d+1+len(s))*(1+1e-12))
        check((C+N+R)/T <= (Z/T)+(Z/T)**.5+1e-12)
        counts[(1 if B else 0)+(2 if U == 1 else 0)] += 1
print("profiles by split presence and unit sample parameter", counts)
check(min(counts) > 0)
check(F(1,32) >= F(2,1024))
kill(F(1,32) >= F(1,6)+F(1,1024))
kill(F(30,2**15) < F(1,2048))
kill(48*2**35*2**19 < 2**59)
# All poles nonsplit, or a huge ramified twist off the poles.
for k in (3,6,10,20,30):
    C = 10**k
    H = 1
    Z = 1+C
    if k >= 6:
        kill(1+ceil(2**18*H/Z) >= 7)
    check(max(1,H/Z) == 1)
    m = 10**k
    kill(F(m,6*m*m) >= F(m,24))

print(f"PASS {checks} exact or numerical checks, {kills} adversarial mutations killed")
