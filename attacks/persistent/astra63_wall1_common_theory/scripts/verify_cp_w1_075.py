"""Exact ordinary models, divided defects, and independent PARI cyclotomic heights."""
from functools import lru_cache
from math import comb, gcd, prod
from subprocess import run
from sympy import factorint, primerange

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


def hasse(p, t):
    k = (p-1)//2
    total = 0
    for i in range((k+1)//2, (2*k)//3+1):
        j, h = 2*k-3*i, 2*i-k
        total += comb(k, i)*comb(k-i, j)*(-2)**j*(-2*t)**h
    return total % p


def good(p, t):
    return (-32+108*t*t) % p != 0 and hasse(p, t) != 0


def curves(N, primes):
    a, m = 0, 1
    for p in primes:
        v = next(t for t in range(p) if good(p, t))
        a += m*((v-a)*pow(m, -1, p) % p)
        m *= p
    t = N*N+a
    u = 1+N
    Y, Z = N**4-u**3, N**4-2*u**3
    b = t*Y*Z
    A, B = b*N*N-2*u, N*N-b*u*u
    return a, m, t, u, Y, Z, b, A, B

def htest(A, B, N, u, Y, p):
    return (f"E=ellinit([{A},{B}]);P=[{u*u}/{N*N},{Y}/{N**3}];p={p};"
            f"n={N};k=11;v=ellpadicheight(E,p,k,P);s=ellpadics2(E,p,k);h=v*[1,-s]~/(-2*p);"
            'print(ellisoncurve(E,P)," ",ellap(E,p)," ",valuation(h,p)," ",'
            'valuation(h+n/p,p)," ",padicprec(h,p)," ",lift(h));\n')

def vp(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def short_log(u, p, precision):
    # All terms of log(1+u) left after twice the precision vanish.
    m = p**precision
    a = 0
    for i in range(1, 2*precision+1):
        k = vp(i, p)
        a += (-1)**(i+1)*(u**i//p**k)*pow(i//p**k, -1, m)
    return a % m


def theta(N, p, e):
    # Compute C_p at one extra digit before the final division.
    m = p**(2*e+1)
    c = (pow(N, p, m)+1-pow(N+1, p, m)) % m
    check(c % p == 0)
    c //= p
    d = (c-pow(c, p, m//p)) % (m//p)
    check(d % p == 0)
    return d//p


# Independent Hasse traces by direct point counts.
for p0 in primerange(5, 142):
    p = int(p0)
    k = (p-1)//2
    vals = [hasse(p, t) for t in range(p)]
    check(sum(x == 0 for x in vals) <= k//3)
    check(any(good(p, t) for t in range(p)))
    if p % 4 == 3:
        kill(good(p, 0))
    for t in range(p):
        if (-32+108*t*t) % p == 0:
            kill(good(p, t))
            continue
        trace = -sum(pow((x**3-2*x-2*t) % p, k, p) for x in range(p)) % p
        check(trace == vals[t])
        check((trace != 0) == good(p, t))

for N in list(range(6, 1501, 6))+[6*5**a*7**b for a in range(1, 8) for b in (1, 2, 4)]:
    primes = [int(p) for p in factorint(N) if p >= 5]
    a, m, t, u, Y, Z, b, A, B = curves(N, primes)
    check(0 <= a < m and m == prod(primes) and 6*m <= N)
    check(Y > Z > 0 and gcd(N, Y) == gcd(N, u) == 1)
    check(Y**2 == u**6+A*u*u*N**4+B*N**6)
    check(A*u*u+B*N*N == Z and gcd(A, B) == 2)
    check(gcd(Y, 3*u**4+A*N**4) == 1)
    Delta = -16*(4*A**3+27*B**2)
    check(Delta < 0 and vp(Delta, 2) <= 9 and Delta % 3 != 0)
    check(vp(A, 2) == 1)
    for p in primes:
        check(good(p, t % p) and Delta % p != 0)
        check((A+2) % p == (B+2*t) % p == 0)
        e = vp(N, p)
        mod = p**(2*e)
        ratio = -u*u*pow(Y, -1, mod) % mod
        check((ratio-1+N) % mod == 0)
        h = short_log(ratio-1, p, 2*e)//p
        check(h == (-N//p) % (mod//p))
        check(theta(N, p, e) == h)
        check(vp(h, p) == e-1)
        kill(h == (N//p) % (mod//p))
        kill(h == 0)
        # An erroneous quadratic sigma coefficient changes the leading unit.
        tau = ratio*N % mod
        wrong = (ratio*(1+tau)) % mod
        kill(short_log(wrong-1, p, 2*e)//p == h)
        for c in (0, 1, p-1, 7**3):
            corrected = (ratio*(1+c*tau**2)) % mod
            check(short_log(corrected-1, p, 2*e)//p == h)

cases = []
commands = []
for N in (30, 42, 66, 78, 150, 210, 294, 750):
    primes = [int(p) for p in factorint(N) if p >= 5]
    a, m, t, u, Y, Z, b, A, B = curves(N, primes)
    # The theorem applies to both the smallest CRT choice and its N^2 shift.
    for param in ([a, t] if N in (30, 42, 66, 78, 210) else [a]):
        b = param*Y*Z
        A, B = b*N*N-2*u, N*N-b*u*u
        for p in primes:
            commands.append(htest(A, B, N, u, Y, p))
            cases.append((N, p, param))
gp = run(["gp", "-f", "-q", "-s", "256000000"], input="".join(commands),
         text=True, capture_output=True, check=True)
check(not gp.stderr.strip())
lines = gp.stdout.splitlines()
check(len(lines) == len(cases))
for line, (N, p, t) in zip(lines, cases):
    on, ap, valuation, remainder, precision, lift = map(int, line.split())
    e = vp(N, p)
    check(on == 1 and ap % p == hasse(p, t % p) != 0)
    check(precision >= 2*e-1 and valuation == e-1 and remainder >= 2*e-1)
    check((lift+N//p) % (p**(2*e-1)) == 0)
    kill((lift-N//p) % (p**(2*e-1)) == 0)
    kill(valuation == e)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
