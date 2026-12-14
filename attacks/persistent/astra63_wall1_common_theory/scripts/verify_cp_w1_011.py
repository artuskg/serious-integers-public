"""Integral tangent transport through three quadratic fifth-power maps."""
from math import prod, comb
from fractions import Fraction as F
from math import gcd, isqrt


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


def det(r, v):
    return r[0]*v[1]-r[1]*v[0]


def in_lattice(r, v):
    return sum(v) == 0 and all(t % (abs(z)//prod(primes(abs(z)))) == 0
                               for z, t in zip(r, v))



def orient(r):
    a, b, c = r
    return b-c, c-a, a-b


def quadratic(r):
    return (r[0]**2-r[1]*r[2])


def push(r, v, i):
    j, k = (i+1)%3, (i+2)%3
    out = (r[i]**2, -r[j]*r[k], -quadratic(r))
    ds, dt = 2*r[i]*v[i], -r[j]*v[k]-v[j]*r[k]
    return out, (ds, dt, -ds-dt)


count_powerful = 0
for a in range(1, 65):
    for b in range(1, 62):
        if gcd(a, b) != 1:
            continue
        c = a+b
        n = a*b*c
        r = a, b, -c
        d = n//prod(primes(n))
        x = (-d*pow(b, -1, a)) % a
        y = (d+b*x)//a
        v = x, y, -x-y
        check(det(r, v) == d and in_lattice(r, v))
        u = quadratic(r)
        t = orient(r)
        du = (2*a+b)*x+(a+2*b)*y
        index = u//prod(primes(u))
        check(orient(t) == tuple(-3*z for z in r))
        check(sum(z*z for z in t) == 6*u)
        check(gcd(*t) == gcd(3, a-b) == gcd(u, du))
        check(gcd(du, index) == 1 and gcd(index, n) == 1)
        check(5*n*u == c**5-a**5-b**5)
        if index > 1:
            count_powerful += 1
            kill(du % index == 0)
        if u % 3 == 0:
            kill(gcd(u, du) == 1)
        for i in range(3):
            out, vec = push(r, v, i)
            check(sum(out) == sum(vec) == 0)
            check(vec[2] == -du)
            check(det(out, vec) == r[i]*d*t[i])
            check(t[i]**2+3*r[i]**2 == 4*u)
            check(r[i]*du-2*v[i]*u == t[i]*d)
            check(gcd(index, t[i]) == 1)
            check(abs(prod(out))//prod(primes(abs(prod(out)))) == abs(r[i])*d*index)
            for k in (0, 1, index, index+1, -index):
                check(in_lattice(out, tuple(k*z for z in vec)) == (k % index == 0))
            if t[i]:
                kill(det(out, vec) == -r[i]*d*t[i])
        if (a, b) == (3, 5):
            check((u, index, t, v, du) == (49, 7, (13, -11, -2), (1, 3, -4), 50))
check(count_powerful > 40)
print("triples with nontrivial index", count_powerful)
point = mult(10, (F(-6), F(12)))
for j in range(3):
    _, _, a, b, c, u, norm, scaled = triples(point, j)
    triple = a, b, -c
    t = orient(triple)
    size = sum(z*z for z in t)
    check(size == 6*norm)
    check(orient(t) == tuple(-3*z for z in triple))
    check(norm % 5 != 0)
    check(scaled//5**(2*j+1) == (15, 90, 215)[j])
    modulus = 5**(3*j+3)
    check((-log5(size//6, 3*j+3)-4*scaled) % modulus == 0)
    kill((-log5(size, 3*j+3)-4*scaled) % modulus == 0)
    if j < 2:
        point = mult(5, point)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)
for e in (5, 25, 125):
    check(all(comb(e, j) % 5 == 0 for j in range(1, e)))
    kill(comb(e, 1) % 5 == 1)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
