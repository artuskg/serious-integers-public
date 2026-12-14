#!/usr/bin/env python3
"""CP-W2-060. Integer complex amplitudes on a finite signed path space."""
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def norm(z):
    return int(z.real)**2 + int(z.imag)**2


def paths(n):
    for v in product((-1, 1), repeat=n):
        path = [0]
        for a in v:
            path.append(path[-1]+a)
        yield v, path


def basis(v, mask):
    value = 1
    for i, sign in enumerate(v):
        if (mask >> i) & 1:
            value *= sign
    return value


def data(v, path):
    # The direct columns have fixed total square. The opposite columns
    # include rotating orthogonal noise and an unobserved component.
    phase = (1j)**(sum(path) % 4)
    a, b = (3+4j)*phase, (1-2j)*phase
    noise = (sum(path) + 1j*(1+path[-1])) * (1+v[0])
    x, y = b.conjugate()*noise, -a.conjugate()*noise
    outside = 1j * (len(v)+2)
    return ((a, (-1+2j)*a+x), (b, (-1+2j)*b+y), (0j, outside))


def verify():
    n = 7
    space = list(paths(n))
    width = 1 << n
    dep, direct, lost, variation = [], [], [], []
    neg, imag, strict = False, False, False
    for v, path in space:
        columns = data(v, path)
        z = [u.conjugate()*(u-r) for u, r in columns]
        neg |= any(a.real < 0 for a in z)
        imag |= any(a.imag != 0 for a in z)
        dep.append(sum(z))
        direct.append(sum(norm(u) for u, _ in columns))
        lost.append(sum(norm(u-r) for u, r in columns))
        # L1 bound witness on subsets. Testing individual components
        # avoids floating-point modulus comparisons.
        variation.append(sum(abs(int(a.real)) for a in z))
    check(neg and imag, 'signed mass witness')
    check(sum(dep) == (2-2j)*sum(direct), 'orientation of total')
    for mask in range(width):
        terms = [basis(v, mask) for v, _ in space]
        z = sum(a*b for a, b in zip(dep, terms))
        w = sum(a*b for a, b in zip(direct, terms))
        check(z == (0 if mask else sum(dep)), 'signed centered moments')
        check(w == (0 if mask else sum(direct)), 'direct centered moments')
        fake = sum((a + basis(v, width-1)) * b
                   for a, b, (v, _) in zip(dep, terms, space))
        check(fake-z == (width if mask == width-1 else 0),
              'top degree invisible to lower masks')
    events = [[True]*width, [False]*width]
    for d in (1, 2, 3):
        for j in range(d+1, n+1):
            for level in (-1, 0, 1, 2):
                events.append([p[d] >= level and max(p[j:]) <= -1 for _, p in space])
    nontrivial = False
    for event in events:
        a = sum(event)
        nontrivial |= 0 < a < width
        def inside(arr):
            return sum(x for x, take in zip(arr, event) if take)
        check(width*inside(dep) == a*sum(dep), 'path selection')
        check(width*inside(direct) == a*sum(direct), 'direct selection')
        check(inside(variation)**2 <= inside(direct)*inside(lost), 'variation envelope')
        check(norm(inside(dep)) <= inside(direct)*inside(lost), 'conditional loss lower bound')
        strict |= norm(inside(dep)) < inside(direct)*inside(lost)
        # Invert using all centered products, including degree zero.
        reconstruction = []
        for mask in range(width):
            reconstruction.append(inside([basis(v, mask) for v, _ in space]))
        for keep, (v, _) in zip(event, space):
            check(sum(basis(v, mask)*s for mask, s in enumerate(reconstruction))
                  == width * int(keep), 'event inversion')
    check(nontrivial and strict, 'strict Cauchy and intermediate path')
    return 'complex signs, orthogonal loss, suffix and top-degree perturbation'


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
        ('lost conjugation', 'u.conjugate()*(u-r)', 'u*(u-r)'),
        ('reversed hand', 'u.conjugate()*(u-r)', 'u*(u-r).conjugate()'),
        ('visible first increment', '(-1+2j)*b+y', '(-1+2j+v[0])*b+y'),
        ('ignored residual energy', 'sum(norm(u-r) for u, r in columns)',
         'sum(norm(u) for u, r in columns)'),
        ('discarded highest mask', 'basis(v, mask)*s for mask, s',
         'basis(v, mask)*s*(mask != width-1) for mask, s'),
    ])
    print('PASS CP-W2-060 finite controls')
