"""Normalized power carries, simultaneous critical jets, and a trace reconstruction."""
from fractions import Fraction as Q
from math import comb, factorial, gcd, prod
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


rng = Random(2039)


def parts(n):
    f = {}
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        while n % p == 0:
            n //= p
            f[p] = f.get(p, 0)+1
    if n != 1:
        raise ValueError(n)
    return f


def binom(x, h):
    return prod((x-k for k in range(h)), start=Q(1))/factorial(h)


def coeff(s, m, t):
    return sum((-1)**(h-t)*comb(m, h)*comb(h, t) for h in range(t, s))


for D, a in ((2, 2), (3, -12), (5, 2**4*3**2), (7, 3**6),
             (11, 2**9*5**7), (12, 1), (13, -2**12), (41, 2**40*3**17)):
    factors = parts(abs(a))
    R = prod(factors)

    def A(j):
        return prod(p**(j*e//D) for p, e in factors.items())

    for j in range(3*D):
        check(A(j+D) == A(j)*abs(a))
        check(abs(a)**j % A(j)**D == 0)
        check(1 <= abs(a)**j // A(j)**D <= R**D)
        check(R*A(j)*A((-j) % D) % A(j+(-j) % D) == 0)
        for h in range(min(6, j+1)):
            check((R**h*A(j-h)) % A(j) == 0)
        for i in range(D):
            check(A(i+j) % (A(i)*A(j)) == 0)
            check(R*A(i)*A(j) % A(i+j) == 0)
    for p, e in factors.items():
        j = next(i for i in range(1, D) if (i*e) % D == gcd(e, D))
        check(0 < 2*((j*e) % D) <= D)

    for s in range(2, 7):
        C = R**(2*s)
        k = 1
        while k < D:
            for m in range(s, 2*s):
                for r in sorted(set([0, k-1, rng.randrange(k)])):
                    n = m*k+r
                    carries = [A(r+t*k)//(A(r)*A(k)**t) for t in range(m+1)]
                    check(all(R**t % x == 0 for t, x in enumerate(carries)))
                    for t in range(s):
                        term = Q(coeff(s, m, t)*carries[t]*C**(m-t), carries[m])
                        check(term.denominator == 1)
                        check(abs(term) <= 3**(2*s)*R**(5*s*s))
                        check(r+t*k < s*k)
                    for i in range(s):
                        for j in range(s-i):
                            target = comb(n, i) if not j else 0
                            value = sum(coeff(s, m, t)*comb(r+t*k, i)*comb(m-t, j)
                                        for t in range(s))
                            check(value == target)
                    kill(sum(coeff(s-1, m, t)*comb(m-t, s-1)
                             for t in range(s-1)) == 0)
                    if carries[m] > 2**(2*s):
                        kill(all(Q(coeff(s, m, t)*carries[t], carries[m]).denominator == 1
                                 for t in range(s)))
            k *= 2
        for l in range(D):
            H = [sum(binom(-Q(l, D), j)*comb(j, t)*(-1)**(j-t)
                     for j in range(t, s)) for t in range(s)]
            check(all((x*D**(s-1)*factorial(s-1)).denominator == 1 for x in H))
            for i in range(s):
                check(sum(x*comb(l+D*t, i) for t, x in enumerate(H)) == int(i == 0))
            if l:
                kill(sum(x*(l+D*t) for t, x in enumerate(H[:-1])) == 0)
        for B in (1, 2, 5, 10, D*R):
            coeffs = [(-1)**(k+1)*comb(s, k)*B**(k-1) for k in range(1, s+1)]
            for j in range(s):
                check(sum(c*comb(i, j)*Q(1, B)**(i-j)
                          for i, c in enumerate(coeffs, start=1) if i >= j)
                      == (Q(1, B) if j == 0 else 0))
            if B > 1:
                kill(sum(c*Q(1, B)**i for i, c in enumerate(coeffs, start=1)) == 1)


def reduce(poly, f):
    a = list(poly)
    d = len(f)-1
    while len(a) > d:
        lead = a.pop()
        for i in range(d):
            a[len(a)-d+i] -= lead*f[i]
    return a+[0]*(d-len(a))


def times(x, y, f):
    a = [Q(0)]*(len(x)+len(y)-1)
    for i, v in enumerate(x):
        for j, w in enumerate(y):
            a[i+j] += v*w
    return reduce(a, f)


def tr(z, f):
    return sum(reduce([0]*j+z, f)[j] for j in range(len(f)-1))


for f, D, a in (([1, 0, -1, 0, 1], 12, 1), ([1]*11, 11, 1),
                ([-2]+[0]*6+[1], 7, 2), ([12, 0, 0, 1], 3, -12)):
    d = len(f)-1
    R = prod(parts(abs(a)))
    check(reduce([0]*D+[1], f) == [a]+[0]*(d-1))
    for _ in range(7):
        z = [rng.randrange(-50, 51) for i in range(d)]
        total = [0]*d
        for i in range(D):
            v = prod(p**(i*e//D) for p, e in parts(abs(a)).items())
            ui = reduce([0]*i+[Q(1, v)], f)
            ui_inv = reduce([0]*(D-i)+[Q(v, a)], f)
            t = tr(times(z, ui_inv, f), f)
            check((t*R).denominator == 1)
            total = [b+t*u for b, u in zip(total, ui)]
        check(total == [D*x for x in z])
        if D != d:
            kill(total == [d*x for x in z])

for p in (2, 3, 5, 7, 11):
    check(all(comb(p, h) % p == 0 for h in range(1, p)))
    kill(gcd(p, p**3) == 1)
check(comb(32, 5) == 2**5*7*29*31)
kill(gcd(5*27*32, comb(32, 5)) == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
