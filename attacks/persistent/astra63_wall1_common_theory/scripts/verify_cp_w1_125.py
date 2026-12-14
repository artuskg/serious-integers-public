"""Global loss accounting with exact rational coefficient comparisons."""

from fractions import Fraction as F
from math import isqrt, comb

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


# Direct products validate the dyadic prime bound on integer samples.
prime = bytearray(b"\x01")*8193
prime[:2] = b"\x00\x00"
for p in range(2,isqrt(8192)+1):
    if prime[p]:
        for q in range(p*p,8193,p):
            prime[q] = 0
for j in range(1,14):
    r = 2**(j-1)
    prod = 1
    for p in range(r+1,2*r+1):
        if prime[p]:
            prod *= p
    check(comb(2*r,r)%prod == 0)
    check(prod <= 4**r)
prod = 1
for d in range(1,8193):
    if prime[d]:
        prod *= d
    check(prod < 2**(4*d))
# L is bounded below by 2. Test the largest allowed fractions at and
# past the threshold. sqrt(512 L) >= 32.
boundary = 0
for d in [1,2,3,5,6,29,257,1024,2**64,2**300]:
    for U in [F(2),F(31,8),F(1001,2),F(2**180)]:
        V = 4*U*d
        for L in (2,3,7,42,300,2**60):
            X0 = 512*V*V*L
            check(2**62*L*X0 == 2**71*V**2*L**2)
            check(2**138*L**2*X0**3 == 2**165*V**6*L**5)
            check(2**165*V**6*L**5 <= 2**165*V**9*L**8)
            Mmax = 2**15*V*L
            check(8*Mmax**2 <= 2**71*V**2*L**2)
            check(128*V*Mmax**8 <= 2**165*V**9*L**8)
            for ratio in (1,2,31,12345):
                X = X0*ratio
                T = X/d
                Cmax = T/X
                # Conservative loss at the unweighted bad places.
                bad = 2*d*T/(32*V)
                Gnum = (T/U-5*d-Cmax-bad)/2
                check(Gnum >= T/(4*U))
                check(T >= 6*V*6*L)
                check(Gnum/d >= T/V)
                kill(Gnum/d >= 2*T/V)
                boundary += 1
print("threshold profiles",boundary)
# Normalize a marked place after base extension in all degree profiles.
profiles = 0
for k in range(1,16):
    for e in range(1,k+1):
        for f in range(1,k//e+1):
            for a in range(1,12):
                for b in range(1,12):
                    d = k*(a+2*b)
                    check(F(e*f,k) == F(e*f*(a+2*b),d))
                    check(F(e*f*(a+2*b),d) <= f*(1+2*b))
                    if a>1:
                        kill(F(e*f,k) == F(e*f*(1+2*b),d))
                    profiles += 1
print("place profiles",profiles)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
