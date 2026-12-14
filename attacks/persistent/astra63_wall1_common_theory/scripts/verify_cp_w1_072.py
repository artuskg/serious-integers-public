"""Field change for a cubic and a symmetric octic, sign channels and common tuple loss."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, prod
from random import Random
from subprocess import run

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


# Concrete nonnormal solvable step followed by a primitive orbit step.
data = """
C=2610^2; P=x; for(j=1,3,P=P^2-C); f=P-350*x-2030;
B=x^3-2; M=polcompositum(B,x^2+x+1)[1];
J=polcompositum(B,f)[1]; K=polcompositum(M,f)[1];
for(i=1,5,z=[B,M,f,J,K][i]; print(poldegree(z)," ",polisirreducible(z)," ",nfdisc(z)));
"""
out = run(["gp", "-f", "-q", "-s", "256000000"], text=True,
          capture_output=True, input=data, check=True)
check(not out.stderr.strip())
records = [tuple(map(int, row.split())) for row in out.stdout.splitlines()]
check([t[:2] for t in records] == [(3, 1), (6, 1), (8, 1), (24, 1), (48, 1)])
B, M, F, J, K = (abs(t[2]) for t in records)
check(B == 108 and M == 34992)
check(J % B**8 == J % F**3 == 0)
check(K % M**8 == K % F**6 == K % J**2 == 0)
check(1 <= K//J**2 <= 3**24)
check(K <= J**4*24**(48*14))
kill(K < J**2)
# Compositum collapse can shorten a step. Only a prefix is needed.
for e in range(2, 257):
    for q in {1, 2, (e+1)//2, e}:
        check((2*q-1).bit_length() <= (2*e-1).bit_length())
        if e > 4 and q == 2:
            kill((2*q-1).bit_length() == (2*e-1).bit_length())

# Integer upper scales for the logarithms, including asymmetric discriminants.
for ell, delta, h, s in product((1, 2, 13, 5000), (0, 2, 10**9),
                                (0, 1, 10**7), (0, 3, 1000, 10**25)):
    price = (ell+s)**2*(ell+delta+h)
    check(price >= ell*(1+delta))
    # W <= 1+6 log_2(d_K)+s <= 281 ell+s, H <= 150 ell+4 delta+h.
    check((281*ell+s)**2*(150*ell+4*delta+h) <= 281**2*150*price)
    if h > ell+delta:
        kill(price <= (ell+s)**2*2*(ell+delta))
    if s > 100*ell:
        kill(price <= 10000*ell**2*(ell+delta+h))

rng = Random(720071)
for s, r in product((2, 3, 10**6), (1, 2, 17)):
    a = 1+(s-1)*max(2*s*(s-1), comb(r+s, r+1))
    S = max(10**10, 64*a, s+3)
    X, B0 = S**196, S**200
    Ymax = Q(S**214)*(1+Q(1, 8*a))
    check(4*a**3*X <= B0 and 4*a**3*Ymax <= S**20*B0)
    check(X >= 64*a*S**195 and S**214 >= 64*a*S**211)
    for C1, C2 in product((1, 7, 1000), repeat=2):
        k = 4*S**4*(C2+4*C1)
        f0 = 17
        for p in (1, 5, 27, 10**12):
            H = k*(1+f0)*p
            check(C2+C1*(3*Q(H, k)+p) <= Q(H, 4*S**4))
        kill(Q(C2+4*C1, k-1) <= Q(1, 4*S**4))
for f in range(1, 9):
    signs = list(product((-1, 1), repeat=f))
    for _ in range(35):
        x = [rng.randrange(-100, 101) for _ in range(f)]
        y = [sum(a*b for a, b in zip(x, row)) for row in signs]
        check(sum(z*z for z in y) == len(y)*sum(z*z for z in x))
        check(sum(z**4 for z in y) ==
              len(y)*(3*sum(z*z for z in x)**2-2*sum(z**4 for z in x)))
    if f >= 2:
        kill(sum(row[0]*row[1] for row in signs[:-1]) == 0)

# Validate the multiplicative inequalities behind the joint-height deduction.
def finite(x, p):
    a, b = x.numerator, x.denominator
    norm = Q(1)
    while a % p == 0:
        a //= p
        norm /= p
    while b % p == 0:
        b //= p
        norm *= p
    return norm


def prime_divisors(z):
    z = abs(z)
    p = 2
    while z > 1:
        if z % p == 0:
            yield p
            while z % p == 0:
                z //= p
        p += 1


for z in product((Q(1, 2), Q(5, 32), Q(3, 8), Q(-7, 9), Q(4), Q(27, 32)), repeat=3):
    vals = [x for u in z for x in (u, 1-u)]
    primes = {p for x in vals for d in (x.numerator, x.denominator)
              for p in prime_divisors(d)}
    H = loss = Q(1)
    for p in [0]+sorted(primes):
        pairs = [(finite(t, p), finite(1-t, p)) if p else (abs(t), abs(1-t)) for t in z]
        big = max([Q(1)]+[a for pair in pairs for a in pair])
        H *= big
        loss *= big**(len(z)+1)/prod(min(a, b) for a, b in pairs)
    h = prod(max(abs(x.numerator), x.denominator) for x in z)
    check(loss*2**len(z) >= H**(len(z)+1)*h)
    check(H <= 2*h)
    check(H**len(z) >= h)
    if all(t == Q(1, 2) for t in z):
        kill(loss >= H**(len(z)+1)*h)
    check(prod(primes) <= prod(prod(set(prime_divisors(x.numerator)) |
                                      set(prime_divisors(x.denominator))) for x in vals))

# A covector of traces can detect a conjugate missed at the chosen reduction.
for p in (7, 17, 23, 31, 41):
    t = next(j for j in range(p) if j*j % p == 2)
    for c in range(1, p):
        vals = [c*(u-t) for u in (t, -t)]
        check(sum(vals) % p == -2*c*t % p != 0)
        kill(vals[0] % p != 0)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill(p**3 <= 3)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
