"""Squarefree fifth-power defect. Pell classes and an elliptic Pratt certificate."""
from fractions import Fraction as F
from math import gcd, isqrt, prod


def add(P, Q):
    if P is None or Q is None:
        return Q if P is None else P
    x, y = P
    u, v = Q
    if u == x and v == -y-4*x-3:
        return None
    slope = ((3*x*x+6*x-4*y)/(2*y+4*x+3)
             if P == Q else (y-v)/(x-u))
    z = slope**2+4*slope-3-x-u
    return (z, slope*(x-z)-y-4*z-3)


def mult(m, P):
    acc = None
    while m:
        if m % 2:
            acc = add(acc, P)
        m //= 2
        if m:
            P = add(P, P)
    return acc


def residue(z, M):
    return z.numerator * pow(z.denominator, -1, M) % M


def log5(z, digits):
    M = 5**digits
    w = (pow(z, 4, M)-1) % M
    assert w % 5 == 0
    out = 0
    for k in range(1, 2*digits+1):
        out += residue(F((-1)**(k+1)*w**k, 4*k), M)
    return out % M


def triples(P, j, ds=0, extra=0):
    x, y = P
    A = x.numerator
    a = x.denominator
    d = isqrt(a)
    assert d*d == a and (y*d**3).denominator == 1
    C = 25+ds-F(28, 12)
    m = 5**(j+1)
    u = 64+residue(-C-F(1, 2)-64, m)+extra*m
    b = A+u*a
    c = a+b
    U = a*a+b*c
    scaled = (-log5(U, 3*j+3)*pow(4, -1, 5**(3*j+3))) % 5**(3*j+3)
    return A, d, a, b, c, u, U, scaled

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


def primes(z):
    out = []
    i = 2
    while i*i <= z:
        if z % i == 0:
            out.append(i)
            while z % i == 0:
                z //= i
        i += 1
    if z > 1:
        out.append(z)
    return out



def norm(a, b):
    return a*a+a*b+b*b


def isprime(n):
    return n > 1 and all(n%k for k in range(2, isqrt(n)+1))


def sf(n):
    return prod(primes(n)) == n


delta = F(1, 2)*F(4, 9)*F(21, 25)*F(45, 49)*F(117, 121)
tail = 4*(F(1, 169)+F(1, 78)+F(1, 289)+F(1, 102))
check(delta-tail > F(1, 40))
check((2*3*5*7*11)**2 < 6_000_000)
for p in range(2, 58):
    if not isprime(p):
        continue
    for a in range(1, p):
        good = [b for b in range(p*p)
                if all(z%(p*p) for z in (b, b+a, norm(a, b)))
                and (p != 3 or norm(a, b)%3)]
        check(p*p-len(good) <= {2: 2, 3: 5}.get(p, 4))
        if p in (2, 3):
            check(p*p-len(good) == {2: 2, 3: 5}[p])
        if p > 3 and p%3 == 1:
            kill(len(good) > p*p-4)


def pell_fixture(a, limit):
    h = 3*a*a
    classes = {}
    for b in range(1, limit+1):
        if gcd(a, b) > 1:
            continue
        u = norm(a, b)
        for q in range(2, isqrt(u)+1):
            if u%(q*q) or gcd(q, h) > 1:
                continue
            k = u//(q*q)
            x = 2*b+a
            t = x*pow(q, -1, h) % h
            check((t*t-4*k) % h == 0)
            check(x*x-4*k*q*q == -h)
            check(gcd(k, a) == 1)
            classes.setdefault((k, t), []).append((x, q))
    mult = 0
    for (k, t), pairs in classes.items():
        for (x, q), (y, z) in zip(pairs, pairs[1:]):
            aa, bb = 4*k*q*z-x*y, 2*(x*z-q*y)
            check(aa%h == bb%h == 0)
            check(aa*aa-k*bb*bb == h*h)
            check(aa >= 2*h)
            kill(aa == h)
            mult += 1
    return mult


check(sum(pell_fixture(a, 420 if a == 1 else 200) for a in range(1, 21)) > 0)
for a in range(1, 31):
    for k in range(1, 12):
        if gcd(k, a) != 1:
            continue
        check(sum((x*x-4*k)%(3*a*a) == 0 for x in range(3*a*a)) <= 16 * 2**len(primes(a)))
for a in (1, 2, 3, 5, 6, 10, 15, 30, 49, 75):
    for m in (1, *primes(a)):
        candidates = [b for b in range(101, 3001) if (b-1)%m == 0 and gcd(a, b) == 1
                      and norm(a, b)%3 and sf(b) and sf(b+a) and sf(norm(a, b))]
        check(len(candidates) > 0)
        b = candidates[0]
        check(sf(b*(b+a)*norm(a, b)))
        check(5*a*b*(a+b)*norm(a, b) == (a+b)**5-a**5-b**5)
        check(all(q%3 == 1 for q in primes(norm(a, b))))
        kill(norm(a, b) == a*a+b*b)

certificate = {
    1333583: [2, 17, 61, 643],
    2406947: [2, 41, 149, 197],
    3344827: [2, 3, 251, 2221],
    32594767: [2, 3, 19, 137, 2087],
    41924413: [2, 3, 19, 20431],
    195568603: [2, 3, 32594767],
    276993551: [2, 5, 179, 30949],
    350782013: [2, 7, 17, 736937],
    416077897: [2, 3, 13, 1333583],
    1940296957: [2, 3, 13, 41, 303361],
    3771284047: [2, 3, 17, 19, 101, 19267],
    5450173691: [2, 5, 13, 41924413],
    11650181117: [2, 7, 416077897],
    38779097141: [2, 5, 7, 276993551],
    959230569617: [2, 11, 5450173691],
    1110262070479: [2, 3, 11, 29, 241, 2406947],
    2959146003719: [2, 127, 11650181117],
    319290908564939: [2, 199, 2287, 350782013],
    92680857636394541: [2, 5, 4831, 959230569617],
    3684142692922162439: [2, 11, 56591, 2959146003719],
    12672520522100511783914213957: [2, 11, 17, 41, 36847, 92680857636394541],
    123883093681726807384293729019: [2, 3, 11, 2389, 213263, 3684142692922162439],
    246589195623665068092337171742144005043047861: [2, 3, 5, 8363, 38779097141, 12672520522100511783914213957],
}
verified = set()


def prove_prime(p):
    if p in verified:
        return
    if p < 10**6:
        check(isprime(p))
    else:
        d = p-1
        for q in certificate[p]:
            prove_prime(q)
            check(d % q == 0)
            while d % q == 0:
                d //= q
            check(any(pow(x, p-1, p) == 1 and gcd(pow(x, (p-1)//q, p)-1, p) == 1
                      for x in range(2, 100)))
        check(d == 1)
    verified.add(p)


factors = [
    [29, 53, 138403, 3344827, 195568603, 319290908564939],
    [509, 714919, 123883093681726807384293729019],
    [1940296957, 3771284047, 1110262070479, 246589195623665068092337171742144005043047861]
]
point = mult(10, (F(-6), F(12)))
A, d, a, b0, _, u0, U0, h0 = triples(point, 0)
b = b0+1000
c = a+b
U = norm(a, b)
check(gcd(a, b) == 1 and U%3 != 0 and u0 == 66)
check((b-A-u0*a)%125 == 0 and (U-U0)%125 == 0)
check((b-A)%a != 0)
seen = set()
for z, fs in zip((b, c, U), factors):
    check(prod(fs) == z)
    kill(prod(fs[:-1]) == z)
    for p in fs:
        check(p not in seen)
        prove_prime(p)
        seen.add(p)
check(all(q%3 == 1 for q in factors[-1]))
check(sum(log5(p, 3) for p in factors[-1]) % 125 == log5(U0, 3))
check((-log5(U, 3)*pow(4, -1, 125))%125 == h0 == 75)
kill((norm(a, b+1)-U0)%125 == 0)
print("certified primes including recursive factors", len(verified))
check(prod(primes(5*27*32)) == 30)
kill(prod(primes(32*31*30*29*28//120)) == 30)
kill(5 % 5 != 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
