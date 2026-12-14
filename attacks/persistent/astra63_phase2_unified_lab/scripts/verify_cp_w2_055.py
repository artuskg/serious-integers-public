#!/usr/bin/env python3
"""Exact finite lattice tests for CP-W2-055. No effective limiting claims."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
from pathlib import Path


def check(ok, reason):
    if not ok:
        raise AssertionError(reason)


def mobius(n):
    sign, d = 1, 2
    while d*d <= n:
        if n % d == 0:
            n //= d
            if n % d == 0:
                return 0
            sign = -sign
        d += 1
    return -sign if n > 1 else sign


def lift_count(k, c, d):
    # Primitive bottom rows congruent to (0,1) lift with one top row
    # modulo translations by k. Test in a fundamental range for 'a' or 'b'.
    if c == 0:
        return sum(int(d == 1 or (d == -1 and k <= 2)) for b in range(k) if b % k == 0)
    return sum(1 for a in range(0, k*abs(c), k)
               if ((a+1)*d-1) % (k*c) == 0)


def verify():
    boundary = small = odd = 0
    for k in range(1, 10):
        primitive = [(a, b) for a, b in product(range(k), repeat=2) if gcd(a, b, k) == 1]
        matrices = sum((a*d-b*c-1) % k == 0 for a, b in primitive
                       for c, d in product(range(k), repeat=2))
        check(matrices == k*len(primitive), 'matrix index')
        ratio = sum(F(mobius(j), j*j) for j in range(1, k+1) if k % j == 0)
        check(k*k*ratio == len(primitive), 'primitive density')
        self_inverse = sum((-a % k, -b % k) == (a, b) for a, b in primitive)
        check(self_inverse == len(primitive)*(k <= 2), 'projective sign boundary')
        if k <= 2:
            small += self_inverse
        for u, v, t in ((1, 1, 0), (2, 3, 1), (1, 4, 3), (1, 9, -2)):
            # Lattice (c*u/v, (d+c*t)*v/u). Count within a disk directly
            # and by independently generating translated rectangular grids.
            radius = 13
            xmax, ymax = radius*v//u, radius*u//v
            raw = []
            for c in range(-xmax, xmax+1):
                for y in range(-ymax, ymax+1):
                    d = y-c*t
                    if not (c or d) or c % k or (d-1) % k:
                        continue
                    if c*c*u**4+y*y*v**4 <= (radius*u*v)**2:
                        raw.append((c, d))
            unit = [(c, d) for c, d in raw if gcd(c, d) == 1]
            for c, d in unit:
                check(lift_count(k, c, d) == 1, 'top lift')
            total = 0
            for j in range(1, max(xmax, ymax)+1):
                if gcd(j, k) > 1:
                    continue
                target = pow(j, -1, k)
                for a in range(-xmax//(j*k), xmax//(j*k)+1):
                    c = j*k*a
                    disc = (radius*u*v)**2-c*c*u**4
                    if disc < 0:
                        continue
                    h = isqrt(disc)//(j*v*v)
                    res = (target+k*a*t) % k
                    cnt = (h-res)//k-(-h-1-res)//k
                    if h == 0 and res == 0:
                        boundary += 1
                    total += mobius(j)*(cnt-int(c == 0 and res == 0))
            check(total == len(unit), 'shifted grid count')
            if k == 3 and unit:
                odd += sum((-c, -d) not in unit for c, d in unit)
    check(small and boundary and odd, 'boundary cases visited')
    # Orthogonality and failure of replacing a joint cover by marginals.
    for a, b in ((2, 3), (3, 5), (5, 7)):
        f = lambda r: a*int(r % a == 0)-1
        g = lambda r: b*int(r % b == 0)-1
        pts = range(a*b)
        check(sum(f(i)*g(i) for i in pts) == 0, 'coprime support')
        check(sum((f(i)*g(i))**2 for i in pts) == a*b*(a-1)*(b-1),
              'mixed support norm')
        check(sum(f(i)**2 for i in pts) > 0, 'repeated support excluded')
        check(sum(f(i)*g(i) for i in pts if i % (a*b) == 0) != 0, 'one-fiber exclusion')
    # Exact reduction of a short lattice direction to an additive rational arc.
    for X in (64, 144, 625):
        Q = isqrt(X)//2
        for c in range(1, Q+1):
            for a in range(-c, 2*c+1):
                if gcd(a, c) > 1:
                    continue
                for w in (-Q, -1, 0, 1, Q):
                    x = F(a, c)+F(w, c*X)
                    norm = F(c*c, X)+X*(c*x-a)**2
                    check(X*norm == c*c+w*w, 'short-vector scaling')
                    if X*norm < Q*Q:
                        check(abs(x-F(a, c)) <= F(Q, c*X), 'arc width')
    return small, boundary, odd


# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered'}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__ == '__main__':
    print('Observed sign, boundary and odd cases', verify())
    mutations('verify', [
        ('erase projective boundary', 'len(primitive)*(k <= 2)', 'len(primitive)*(k < 2)'),
        ('wrong lift', '((a+1)*d-1)', '((a+1)*d+1)'),
        ('wrong residue', 'pow(j, -1, k)', 'j % k'),
        ('retain origin', 'cnt-int(c == 0 and res == 0)', 'cnt'),
        ('lose closed boundary', '(-h-1-res)//k', '(-h-res)//k'),
        ('incorrect lattice scale', 'F(c*c, X)+X*(c*x-a)**2', 'F(c*c, X)+(c*x-a)**2'),
    ])
    print('PASS grid, support and cusp calculations')
