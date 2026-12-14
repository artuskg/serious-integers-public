"""The signed elliptic criterion and the weight-five-sixths radical test."""
from fractions import Fraction as F
from math import gcd, isqrt
from sympy import factorint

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


def ordp(a,p):
    if not a:
        return 10**6
    a = abs(a)
    i = 0
    while a%p == 0:
        a //= p
        i += 1
    return i


# A short integral model and the rational number x=j/1728.
# Use the literal radical numerator of x,1-x. Bound the omitted
# small primes separately. Classify bad nonpoles away from 2,3.
num = bad = good = 0
for a in range(-44,45):
    for b in range(1,44):
        den = 4*a**3+27*b*b
        if not den or not a:
            continue
        x = F(4*a**3,den)
        n,m = x.numerator,x.denominator
        h = max(abs(n),m)
        primes = factorint(abs(n*m*(m-n)))
        causes = 1
        rad = 1
        for p in primes:
            rad *= int(p)
            if p <= 3:
                continue
            beta = F(min(3*ordp(a,p),ordp(den,p)),12)
            if m%p == 0 or beta.denominator > 1:
                causes *= int(p)
                bad += 1
            elif n%p == 0:
                check(ordp(n,p)%3 == 0)
                good += 1
            elif (m-n)%p == 0:
                check(ordp(m-n,p)%2 == 0)
                good += 1
        check(rad**6 <= (6*causes)**6 * abs(n)**2 * abs(m-n)**3)
        check(rad**6 <= (6*causes)**6 * 8*h**5)
        num += 1
print("models",num,"good contacts",good,"other tame contacts",bad)
# 2-adic excluded place. For a=1,b=1 the order of x at 2 is two.
kill(ordp(F(4,31).numerator,2)%3 == 0)
# At a=1,b=1 the order of 1-x at 3 is three.
kill(ordp(F(27,31).numerator,3)%2 == 0)
# These numerical coefficients are checked independently as fractions.
check(3*2**144 >= 16*2**138)
check(2**144 >= 2**62)
check(F(5,6)+F(5,4096) < F(17,20))
check(F(17,20)*F(8,7) == F(34,35))
check(F(8,9)-F(5,6) == F(1,18))
check(4+F(6,4096) < 5)
kill(F(5,6)*F(6,5) < 1)
kill(F(17,20)*F(6,5) < 1)
for d in (1,2,3,5,11,1009,10**8):
    for u in (0,1,2,3,11,42,400):
        X = 2**24*d*d*(2**u)
        T = F(X,d)
        check(T >= 4096*isqrt(X))
        check(T*(1-F(1,X))-9 >= T/2)
        check(3*2**144*d**3*X**3 >= 16*d*2**138*d**2*X**3)
        check(2**62*d*X < 2**144*d**3*X**3)
        for B in (1,5,19,256,301):
            for eta in (F(1,18),F(1,100),F(1,8192)):
                limit = max(2**24*d*d,F(100,1)/eta**2,4*d*B/eta)
                if X > limit:
                    check(100 < eta**2*X)
                    check(B < eta*T/4)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
