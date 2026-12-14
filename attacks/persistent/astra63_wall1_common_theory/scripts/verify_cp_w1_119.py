"""Exact arithmetic for the rational invariant descent and cutoff comparison."""
from fractions import Fraction as F
from math import gcd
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


def e_partitions(n,lo=1):
    if not n:
        yield []
    for i in range(lo,n+1):
        for tail in e_partitions(n-i,i):
            yield [i]+tail


def ordp(a,p):
    i = 0
    while a%p == 0:
        a //= p
        i += 1
    return i


part = 0
for d in range(1,30):
    for v in e_partitions(d):
        # Repeat e once per residue degree, so sum(v)=d.
        for r in (2,3):
            hidden = all(e%r == 0 for e in v)
            if hidden:
                check(d%r == 0)
                check(2*(d-len(v)) >= d)
            else:
                check(any(e%r for e in v))
            if gcd(d,6) == 1:
                kill(hidden)
            part += 1
print("local ramification profiles and exponents",part)
triples = 0
for a in range(2,145):
    for b in range(1,a):
        if gcd(a,b) != 1:
            continue
        c = a+b
        u = a*a+a*b+b*b
        h = a*b*c
        k = (a-b)*(2*a+b)*(a+2*b)
        check(4*u**3-27*h*h == k*k)
        check(gcd(u,h) == 1)
        x = F(4*u**3,27*h*h)
        m,n = x.numerator,x.denominator
        check(m > n)
        check(gcd(m-n,n) == 1)
        for p in factorint(m):
            if p > 3:
                check(ordp(m,p)%3 == 0)
        for p in factorint(m-n):
            if p > 3:
                check(ordp(m-n,p)%2 == 0)
        triples += 1
print("primitive Frey examples",triples)
check(F(5,6)+F(1,32)+F(4,4096)+F(6,2**24) < F(7,8))
kill(F(5,6)+F(1,16)+F(4,4096)+F(6,2**24) < F(7,8))
# Tower comparison by symbolically peeling outer powers of two.
a = 64000*8
b = 50*a
check(a == 512000 and b == 25600000)
check(65536 == 2**16 and 2**65536 > b+5)
check(2**5 > 3+4)
check((16-3)*2**4 > 147+3)
kill(2**16 > b+5)
kill(2**2 > 3+4)
for d in (1,2,3,5,11,64,1001,99991):
    for W in (2**24,2**65,2**300):
        L = max(2**24*d*d,2*d*W)
        check(L <= 2*W*d*d)
        check(2**144*d**3*L**3 <= 2**147*d**9*W**3)
        check(2**138*d*d*L**3 <= 2**141*d**8*W**3)
        check(2**62*d*L <= 2**63*d**3*W)
# x=5/4 has simple contact at five. A cubic totally ramified at five
# erases this failure of divisibility over the base.
check(ordp(5,5) == 1)
kill(3*ordp(5,5)%3 != 0)
# A quadratic totally ramified at five does the same at x=6.
kill(2*ordp(6-1,5)%2 != 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
