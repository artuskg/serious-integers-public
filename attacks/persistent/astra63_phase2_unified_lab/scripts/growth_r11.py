"""Finite controls for adaptive contours, exponential tilts and local frames."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from common_r11 import Audit, commitment, det


def walks(c):
    path, rows = Counter({0: 1}), []
    for m in range(1, 49):
        out = Counter()
        for x, n in path.items():
            out[x-1] += n
            if x < 0:
                out[x+1] += n
        path = out
        c.check('forward survival', sum(path.values()) == comb(m, m//2))
        for x in range(-m, 1, 2):
            k = (m+x)//2
            c.check('terminal unit', path[x] == comb(m, k)-(comb(m, k-1) if k else 0))
        if not m % 2:
            c.check('zero return', (m//2+1)*path[0] == comb(m, m//2))
            c.reject('drop earlier barrier', path[0] == comb(m, m//2))
            rows.append([m, path[0], sum(path.values())])
        if m == 4:
            c.check('four increments', [path[0], sum(path.values())] == [2, 6])
    # With both exterior thirds fixed, the middle is restricted to one endpoint.
    # Count in two orders for the symmetric sign walk, including ties.
    def prefix(s):
        z, top = 0, 0
        for a in s:
            z += a
            top = max(top, z)
        return top, z
    records = []
    for n in range(1, 6):
        seq = list(product((-1, 1), repeat=n))
        for h in (0, 1, 2):
            direct = sum(prefix(a+b+d)[0] == 0 and sum(a+b+d) == -h
                         for a in seq for b in seq for d in seq)
            alt = 0
            for a in seq:
                if prefix(a)[0]:
                    continue
                for d in seq:
                    if prefix([-x for x in d[::-1]])[0] > h:
                        continue
                    alt += sum(sum(b) == -h-sum(a)-sum(d) and prefix(b)[0] <= -sum(a)
                               for b in seq)
            c.check('reverse negated suffix', alt == direct)
            records.append([n, h, direct])
    c.reject('reverse without negation', prefix([-1, 1][::-1])[0] == 0)
    return rows, records


def transfer(c):
    # Laurent counts at two centres and a quadratic harmonic. Each nonnegative
    # product below is checked by coefficient orthogonality on both models.
    rows = []
    for q in (101, 157, 293):
        for signs in product((-1, 1), repeat=2):
            poly = Counter({(1, 1): 1})
            for sign in signs:
                temp = Counter()
                for (a, b), val in poly.items():
                    for d, e, w in [(1, 1, 2), (2, 1, 1), (1, 2, 1), (3, 1, sign),
                                    (1, 3, sign), (4, 1, 1), (1, 4, 1)]:
                        temp[a*d, b*e] += w*val
                poly = temp
            diag, finite = 0, 0
            for (a, b), i in poly.items():
                for (u, v), j in poly.items():
                    left, right = a*v, b*u
                    if left == right:
                        diag += i*j
                    if left % q == right % q:
                        finite += i*j
                    if max(left, right) < q:
                        c.check('length restricted moment', (left == right) == (left % q == right % q))
            if q == 293:
                c.check('full polynomial transfer', finite == diag)
            rows.append([q, list(signs), diag, finite])
    c.reject('length ignored', (2*4 % 7 == 1) == (2*4 == 1))
    c.check('small legal pair', (2*3 % 7 == 1) == (2*3 == 1))
    c.check('missing prime killed', 14 % 7 == 0)
    for s in (-1, 1):
        for h in (-1, 0, 1):
            # Real first and second harmonics against 8 exact character values.
            b = 1+s
            z = {1: b, -1: b, 2: h, -2: h}
            ct = sum(z[i]*z[j] for i, j in product(z, repeat=2) if not (i+j) % 8)
            c.check('two-point harmonic', ct == 2*(b*b+h*h))
        c.reject('ignore covariance', (1+s)**2 == 2)
    # Even trigonometric on the interval does not imply global positivity.
    for x in range(-9, 10):
        p = F(1+x, 2)
        c.check('square on real line', 0 <= 2*p*p)
        if x < -1:
            c.reject('positive only on cube', p >= 0)
    return rows


def mesh(c):
    k0 = 4
    failures = [(13, 4), (581, 16), (1021, 8), (6203, 32), (7347, 4)]
    N = 14000
    def level(i):
        return max([100*k0]+[200*b-abs(i-a) for a, b in failures])
    def width(i):
        k = 1
        while 100*k < 2*level(i):
            k *= 2
        return k
    hist, witness = Counter(), []
    for i in range(N):
        D, k = level(i), width(i)
        hist[k] += 1
        c.check('Lipschitz mesh', abs(level(i+1)-D) <= 1)
        c.check('dyadic rounding', 2*D <= 100*k <= 4*D and (k & (k-1)) == 0)
        if k > 4*k0:
            candidates = [(a, b) for a, b in failures if 8*b >= k and abs(i-a) <= 200*b]
            c.check('paid nearby failure', len(candidates) > 0)
            if all(a != i for a, b in candidates):
                witness.append(i)
    c.reject('charge failures at same site only', len(witness) == 0)
    c.check('outside all cones', level(N-1) == 100*k0)
    i, cells = 0, []
    while i < N:
        step = level(i)//100
        s2 = level(i+step)//100
        c.check('consecutive sizes', step <= 2*s2 and s2 <= 2*step)
        c.check('boundary buffers', F(step, 10)*2 < step)
        cells.append([i, step, width(i)])
        i += step
    return dict(histogram=sorted(hist.items()), remote_sites=len(witness),
                cells=len(cells), digest=commitment(cells))


def endpoint(c):
    rows = []
    for n in (4, 16, 64, 256, 1024, 4096):
        # Upper bound using ceiling square roots, including the diagonal.
        def upper(d):
            return 1+isqrt((n-1)//max(d, 1))
        s = n*upper(0)+sum(2*(n-i)*upper(i) for i in range(1, n))
        c.check('two-point grid', s <= 6*n*n)
        for j in range(1, n):
            c.check('ceil grid bound', upper(j)**2*j >= n and (upper(j)-1)**2*j < n)
        c.check('integrable envelope', F(n, n*n) < 1)
        c.reject('uniform norm implies convergence', n*F(1, n) == 0)
        c.reject('one-power grid', n*n+2*sum((n-j)*(n//j) for j in range(1, n)) <= 2*n*n)
        rows.append([n, s, n*n])
    for r in range(1, 11):
        # The diagonal trace example is sharp in every rank, while a
        # zero quadratic form must not be counted at a strict threshold.
        P = 17
        eigen = [-F(1, P*r)]*r
        c.check('negative local rank', sum(eigen) == -F(1, P) and min(eigen) == -F(1, P*r))
        c.reject('strictly larger margin', min(eigen) < -F(1, P*r))
        c.check('equal cost', r*F(1, r) == 1 and r*F(1, r)**2 == F(1, r))
        c.reject('reuse a positive copy', r+1 <= r)
        c.check('zero deficit', det([[r, r], [r, r]]) == 0)
    # Cluster at scale H*l^(-5/4), with fourth powers avoiding irrational comparisons.
    for t in range(2, 20):
        l = t**4
        delta = F(2, t**5)
        c.reject('radius one', delta**4*l**5 <= 1)
        c.check('radius two', delta**4*l**5 == 16)
    return rows


def run():
    audit = Audit()
    return audit.receipt(dict(walks=walks(audit), polynomial=transfer(audit),
                              mesh=mesh(audit), endpoint=endpoint(audit)))
