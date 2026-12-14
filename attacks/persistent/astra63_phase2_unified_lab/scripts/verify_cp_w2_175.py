"""Compare full k-duals against literal root differences in integer cyclotomic rings."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, lcm, prod

Q = 1762


@lru_cache(None)
def divs(m):
    return tuple(d for d in range(1, m+1) if m % d == 0)


def primes(m):
    return (p for p in divs(m) if len(divs(p)) == 2)


def mu(m):
    pp = list(primes(m))
    return (-1)**len(pp) if prod(pp) == m else 0


def phi(m):
    return sum(gcd(a, m) == 1 for a in range(m))


@lru_cache(None)
def cyclo(m):
    a = [-1]+[0]*(m-1)+[1]
    for d in divs(m)[:-1]:
        f = cyclo(d)
        b = [0]*(len(a)-len(f)+1)
        for i in reversed(range(len(b))):
            b[i] = a[i+len(f)-1]
            for j, x in enumerate(f):
                a[i+j] -= b[i]*x
        if any(a):
            raise ArithmeticError('inexact division')
        a = b
    return tuple(a)


def residue(A, m):
    f = cyclo(m)
    t = [A[i] for i in range(m)]
    for i in reversed(range(m-len(f)+1)):
        k = t[i+len(f)-1]
        for j, x in enumerate(f):
            t[i+j] -= k*x
    return tuple(t[:len(f)-1])


def delta(m, D):
    def roots(b):
        return sum((x*x-D) % b == 0 for x in range(b))
    value = 1
    for p in primes(m):
        v = p
        while m % (p*v) == 0:
            v *= p
        value *= roots(v)-roots(v//p)
    return value


def literal(m, D, k):
    ans = 1
    for p in primes(m):
        v = p
        while m % (p*v) == 0:
            v *= p
        ans *= phi(v)*delta(v, D)+int(v == p and k % p != 0)
    return ans


def primitive(e, l, n, d, sig, h, fault):
    m = e*l
    left, right = Counter(), Counter()
    for k in range(m):
        if gcd(k, e) == 1:
            left[(k*h) % m] += delta(l, (Q*k)**2-4*sig*d*d*n)
    ram = sum(i*mu(e//i) for i in divs(gcd(e, h)))
    if fault == 'Ramanujan':
        ram = int(gcd(e, h) == 1)
    multiplier = pow(Q*(1 if fault == 'inverse e' else e), -2, l)
    for a in range(l):
        if gcd(a, l) == 1:
            b = (1 if fault == 'sign' else sig)*d*d*h*h*multiplier*pow(a, -1, l)
            if fault == 'drop nonunit' and gcd(h, l) != 1:
                continue
            right[((n*a+b)*e) % m] += ram
    if residue(left, m) != residue(right, m):
        raise AssertionError(('primitive DFT', e, l, n, d, sig, h))
    return any(residue(left, m))


def lifted(m, r, n, sig, shift, h, fault):
    # H(alpha) = exp(2 pi i shift alpha). Use the same period for the k-DFT.
    P = lcm(m, r*r)
    left, right = Counter(), Counter()
    for k in range(P):
        D = (Q*k)**2-4*sig*n+shift
        if D % (r*r) == 0:
            left[k*h % P] += P*literal(m, D, k)
    for e in divs(m):
        if not mu(e) or gcd(e, m//e) > 1:
            continue
        c2 = gcd(m//e, r*r)
        c = next((d for d in divs(r) if d*d == c2), None)
        if c is None:
            continue
        l = m//e//c2
        R = r*r*l
        gain = phi(m//e)*c//prod(p for p in primes(c) if l % p != 0)
        gain *= prod(p-1 for p in primes(c) if l % p != 0)
        if P % R:
            raise ArithmeticError('period')
        for v in divs(r*r):
            if gcd(l, r*r//v) > 1 or (fault == 'full denominator' and v != r*r):
                continue
            q = v*l
            for a in range(q):
                if gcd(a, q) != 1:
                    continue
                j = a*(r*r//v)
                for k in range(P):
                    if gcd(k, e) != 1:
                        continue
                    D = (Q*k)**2-4*sig*n+(0 if fault == 'translation' else shift)
                    for s in range(l):
                        b = a*D*(P//q)-j*s*s*(P//l)
                        right[(b+k*h) % P] += gain*(P//R)
    if residue(left, P) != residue(right, P):
        raise AssertionError(('lifted DFT', m, r, n, sig, shift, h))
    return any(residue(left, P))


def verify(fault=None):
    support = set()
    for e, l in ((1, 1), (3, 1), (1, 9), (3, 5), (5, 9), (3, 25), (15, 7)):
        for n, d, sig, h in product((1, 7, 11), (1, 2, 881), (-1, 1), (0, 1, 3, 5, 6, 10)):
            if gcd(n, e*l) == 1 and primitive(e, l, n, d, sig, h, fault):
                support.add(('unit' if gcd(h, l) == 1 else 'nonunit', sig))
    if support != set(product(('unit', 'nonunit'), (-1, 1))):
        raise RuntimeError('empty ordinary branch')
    for m, r in ((3, 2), (3, 3), (9, 3), (15, 3), (9, 2), (27, 3)):
        seen = False
        for n, sig, shift, h in product((1, 7), (-1, 1), (0, 1, -3), (0, 1, 4, 9)):
            seen |= lifted(m, r, n, sig, shift, h, fault)
        if not seen:
            raise RuntimeError(('empty lift', m, r))


if __name__ == '__main__':
    verify()
    for error in ('Ramanujan', 'inverse e', 'sign', 'drop nonunit', 'full denominator', 'translation'):
        try:
            verify(error)
        except AssertionError as witness:
            print('Detected', error, witness.args[0])
        else:
            raise RuntimeError(('survived', error))
    print('PASS CP-W2-175 integer DFT and lifts')
