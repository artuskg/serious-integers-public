#!/usr/bin/env python3
"""CP-W2-062. Finite phase orthogonality and mollified angular mass."""
from pathlib import Path
from itertools import product


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def sq(z):
    return int(z.real)**2 + int(z.imag)**2


def filter_test():
    # Polynomial frequencies in two variables with independent weights 1 and 2.
    wt = [3, -2, 5, 7]
    transform = [sum(val*(1j)**(-u*x) for x, val in enumerate(wt))
                 for u in range(4)]
    observed = set()
    for a, b in product((1, 1j, -1, -1j), repeat=2):
        c = [1, 2, -1]
        h = [1, 3, 4]
        exact = sum(c[r]*h[s]*a**r*b**s*wt[(r+2*s-1) % 4]
                    for r, s in product(range(3), repeat=2))
        lifted = 0j
        for u in range(4):
            x = a*(1j)**u
            y = b*(1j)**(2*u)
            lifted += transform[u]*(1j)**(-u)*sum(v*x**i for i, v in enumerate(c))*sum(
                v*y**i for i, v in enumerate(h))
        check(lifted == 4*exact, 'smooth log shift')
        observed.add(exact)
    check(len(observed) > 3, 'nonconstant filter')


def inverse_test():
    # Sum squares of a local series truncated after degree k. The
    # coefficient at k+1 contains the boundary term of the cancellation.
    for k in (2, 5, 7):
        x, y = 2+1j, -1+2j
        c = [sum(x**a*y**(r-a) for a in range(r+1)) for r in range(k+1)]
        den = [1, -x-y, x*y]
        out = [sum(z*c[r-i] for i, z in enumerate(den) if 0 <= r-i <= k)
               for r in range(k+3)]
        check(out[0] == 1 and all(z == 0 for z in out[1:k+1]), 'early inverse')
        check(out[-1] == x*y*c[-1] and out[-2] == -sum(
            x**a*y**(k+1-a) for a in range(k+2)), 'edge residue')
    roots = [1, 1j, -1, -1j]
    for shift in roots:
        # Two linear phases. Cauchy products have degree two, hence
        # discrete fourth roots give their exact full phase norm.
        lhs = sum(sq((4+z)*(4+shift*z)) for z in roots)
        rhs = 4*(256 + 16*sq(1+shift) + 1)
        check(lhs == rhs, 'distance-dependent covariance')


def annuli():
    n = 8
    for level in range(n+1):
        scale = 1 << (n-level)
        counts = [0]*(n+1)
        for v in range(1, scale+1):
            i = n-(v-1).bit_length()
            check(level <= i <= n, 'last core')
            counts[i] += 1
        for i in range(level, n+1):
            needed = 1 if i == n else 1 << (n-i-1)
            check(counts[i] == needed, 'annulus coverage')
            check(counts[i]*(1 << i) <= 1 << n, 'tilt compensated by length')
        check(sum(counts) == scale, 'ball partition')


def verify():
    filter_test()
    inverse_test()
    annuli()
    return 'Fourier extraction, inverse boundary, cross term, core partition'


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
    print('Verified', verify())
    mutations('verify', [
        ('opposite frequency shift', 'transform[u]*(1j)**(-u)', 'transform[u]*(1j)**u'),
        ('missing determinant', 'den = [1, -x-y, x*y]', 'den = [1, -x-y, 0]'),
        ('forgot boundary coefficient', 'range(k+3)', 'range(k+2)'),
        ('discarded phase pairing', '16*sq(1+shift)', '32'),
        ('annulus shifted by one', 'n-(v-1).bit_length()', 'n-v.bit_length()'),
    ])
    print('PASS CP-W2-062 finite controls')
