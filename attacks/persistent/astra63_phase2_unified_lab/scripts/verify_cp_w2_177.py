"""Both Fourier axes and the primitive Gram matrix by exact integer remainders."""
from functools import lru_cache
from math import gcd, prod

Q = 1762


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n+1) if n % d == 0)


def primes(n):
    return (p for p in divisors(n) if len(divisors(p)) == 2)


@lru_cache(None)
def units(n):
    return tuple(x for x in range(n) if gcd(x, n) == 1)


def mu(n):
    p = list(primes(n))
    return (-1)**len(p) if prod(p) == n else 0


@lru_cache(None)
def cyclo(n):
    a = [-1]+[0]*(n-1)+[1]
    for d in divisors(n)[:-1]:
        g = cyclo(d)
        b = [0]*(len(a)-len(g)+1)
        for i in reversed(range(len(b))):
            b[i] = a[i+len(g)-1]
            for j, c in enumerate(g):
                a[i+j] -= b[i]*c
        if any(a):
            raise ArithmeticError((n, d))
        a = b
    return tuple(a)


def zero(v):
    p = cyclo(len(v))
    for k in reversed(range(len(v)-len(p)+1)):
        c = v[k+len(p)-1]
        if c:
            for j, a in enumerate(p):
                v[k+j] -= a*c
    return not any(v)


@lru_cache(None)
def counts(n):
    v = [0]*n
    for x in range(n):
        v[x*x % n] += 1
    return v


def roots_kernel(m, n, k, d, sig):
    D = Q*Q*k*k-4*sig*d*d*n
    y = 1
    for p in primes(m):
        b = p
        while m % (b*p) == 0:
            b *= p
        y *= len(units(b))*(counts(b)[D % b]-counts(b//p)[D % (b//p)])+int(b == p and k % p != 0)
    return y


@lru_cache(None)
def window(m, a, t, sig, fault):
    # coefficients of m * W at unit a
    if gcd(a*t, m) != 1:
        return ()
    out = [(0, 1)]
    for p in primes(m):
        v = p
        while m % (v*p) == 0:
            v *= p
        co = 1 if fault == 'CRT' else m//v
        j = (m//v)*sig*t*t*pow(a*Q*Q*co, -1, v)
        new = [((b+j) % m, c*len(units(v))) for b, c in out]
        if (p == v and fault != 'uncentered') or fault == 'extra mean':
            new.extend(out)
        out = new
    return tuple(out)


def check_dft(fault=None):
    seen = set()
    for m in (1, 3, 5, 9, 15, 21, 25, 27, 45, 63):
        for d, sig in ((1, 1), (2, -1), (881, 1)):
            support = [(n, k, roots_kernel(m, n, k, d, sig))
                       for n in (range(m) if fault == 'omit n sieve' else units(m))
                       for k in range(m)]
            for j in range(m):
                for h in range(m):
                    v = [0]*m
                    for n, k, val in support:
                        v[((n*j if fault == 'reverse' else -n*j)+k*h) % m] += val
                    for b, w in window(m, j, h if fault == 'omit d' else d*h, sig, fault):
                        v[b] -= m*w
                    if not zero(v):
                        raise AssertionError(('two-axis DFT', m, d, sig, j, h))
                    seen.add((gcd(j, m) == 1, gcd(h, m) == 1))
    if len(seen) != 4:
        raise RuntimeError('axis branch absent')


def check_gram(fault=None):
    seen = set()
    for m in (3, 9, 15, 25, 27, 45, 63):
        for h in units(m):
            for s in units(m):
                v = [0]*m
                for a in units(m):
                    for i, b in window(m, a, h, 1, None):
                        for j, c in window(m, a, s, 1, None):
                            v[(i-j) % m] += b*c
                gap = h-s if fault == 'linear' else h*h-s*s
                P = sum(len(units(l))*mu(m//l) for l in divisors(gcd(gap, m))
                        if fault != 'top' or l == m)
                if P and h != s:
                    seen.add(gap % m == 0)
                v[0] -= m*len(units(m))*P
                if not zero(v):
                    raise AssertionError(('primitive Gram', m, h, s))
    if seen != {False, True}:
        raise RuntimeError('off-diagonal coverage')


if __name__ == '__main__':
    for test, changes in ((check_dft, ('CRT', 'uncentered', 'extra mean', 'reverse', 'omit d', 'omit n sieve')),
                          (check_gram, ('linear', 'top'))):
        test()
        for change in changes:
            try:
                test(change)
            except AssertionError as witness:
                print('Detected', change, witness.args[0])
            else:
                raise RuntimeError(('survived', change))
    print('PASS CP-W2-177 two-axis transform and primitive Gram')
