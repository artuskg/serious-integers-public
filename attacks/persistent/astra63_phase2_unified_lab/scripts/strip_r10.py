"""Finite rational controls for the moving strip. No test for actual zeros."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json

from atg_r10 import ck
from motohashi_r10 import hash_rows


PREC = 10**16
DEGREES = tuple(range(1, 13))
SPANS = (4, 8, 12, 16, 20, 24, 32, 40, 48, 64)
ANGLES = tuple(range(-4, 5))


def mach():
    def atan(q):
        a = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(19))
        return a-F(1, 39*q**39), a
    l1, h1 = atan(5)
    l2, h2 = atan(239)
    lo, hi = 16*l1-4*h2, 16*h1-4*l2
    k = PREC//(2*hi)
    ck(k < PREC/(2*hi) < PREC/(2*lo) < k+1, 'Machin enclosure')
    return [PREC, k, k+1]


def powers(k):
    # S has length X^t. The left estimate is max(reflection, polynomial).
    # The right estimate is the largest primitive-sieve tail block.
    b = F(1, 2*k+4)
    left = 1+2*b
    rows = []
    saving = equality = loss = 0
    for j in range(1, 65):
        t = F(j, 16)
        l = max(left, t*(F(1, 2)+b)+max(0, t/2-1))
        r = max(0, t/2-1)-t*(F(1, 2)+b)
        for u in range(1, 32):
            sig = F(u, 32)
            interp = ((1+b-sig)*l+(sig+b)*r)/(1+2*b)
            excess = interp-(1-2*sig)
            ck(excess >= 0 and (excess == 0) == (j == 32), 'two-edge affine envelope')
            saving += interp < 0
            loss += excess > 0
            equality += excess == 0
            rows.append([j, u, str(interp), str(excess)])
    return [k, str(b), len(rows), equality, loss, saving, hash_rows(rows)]


def geometry(k):
    # k gives T=2k log 2, grid t=2n log 2 on the original edges.
    # d here is a finite parameter, independent of the test height.
    x = F(1, 8)
    slo, shi = x-x**3/6, x-x**3/6+x**5/120
    clo, chi = 1-x**2/2, 1-x**2/2+x**4/24
    ck(F(3, 400)/(1-F(1, 16)**2/2)**2 + F(1, 128) < F(1, 40), 'derivative')
    interior = tail = changed = weak = 0
    rows = []
    def cosh(n):
        return (F(2)**n+F(2)**(-n))/2
    for n in range(-2*k, 2*k+1):
        c = (cosh(n), cosh(n-k), cosh(n+k))
        bump_lo = slo*sum(1/(u+chi) for u in c)/100
        bump_hi = shi*sum(1/(u+clo) for u in c)/100
        shape = sum(F(2)**(-abs(n-j)) for j in (0, k, -k))
        ck(shape/1800 < bump_lo <= bump_hi < shape/400, 'three peaks')
        # In the model without the two end peaks the width there can collapse.
        core_hi = shi/(100*(c[0]+clo))
        for power in (7, 10, 16, 24, 32):
            d = F(1, 2**power)
            lo, hi = d/4+bump_lo, d/4+bump_hi
            ck(d/4 < lo <= hi < F(1, 100), 'side bounds')
            dist = max(0, k-abs(n))
            if abs(n) <= k:
                ck(lo > F(2)**(-dist)/1800, 'right profile')
                interior += 1
            else:
                ck(lo*2**(abs(n)-k) > F(1, 1800), 'damping profile')
                tail += 1
            changed += d/4+core_hi < lo
            weak += abs(n) == k and d/4+core_hi < F(1, 1800)
            rows.append([n, power, str(lo), str(hi)])
    return [k, len(rows), interior, tail, changed, weak, hash_rows(rows)]


def mul(a, b):
    x, y = a
    r, s = b
    return x*r-y*s, x*s+y*r


def conj(a):
    return a[0], -a[1]


def minus(a, b):
    return a[0]-b[0], a[1]-b[1]


def norm(a):
    return a[0]**2+a[1]**2


@lru_cache(None)
def point(i, n):
    # tan(pi(z-1/4)) with tan(pi(Re z-1/4))=i/5,
    # exp(2*pi*Im z)=2**n, using rational double-angle data.
    r, q = F(i, 5), F(2)**n
    sine, cosine = 2*r/(1+r*r), (1-r*r)/(1+r*r)
    sh, ch = (q-1/q)/2, (q+1/q)/2
    den = cosine+ch
    a = (sine/den, sh/den)
    ck(0 < 1-norm(a) == 2*cosine/den and 1-norm(a) <= 4*F(2)**(-abs(n)),
       'strip map')
    return a


def disks(i):
    total = wrong = collisions = coalesced = jets = 0
    rows = []
    for n, j, m in product(range(-8, 9), ANGLES, (-7, -1, 0, 1, 7)):
        a, u = point(i, n), point(j, m)
        A = norm(minus(u, a))
        D = norm(minus((1, 0), mul(conj(a), u)))
        ck(D > 0 and D-A == (1-norm(u))*(1-norm(a)), 'disk distance')
        wrong += D != norm(minus((1, 0), mul(a, u)))
        collisions += A == 0
        for h in range(1, 5):
            ratio = (A/D)**h
            ck(0 <= ratio < 1 and (ratio == 0) == (i == j and n == m), 'disk powers')
            coalesced += ratio != A/D
            jets += h > 1 and A == 0
            total += 1
            rows.append([n, j, m, h, str(ratio)])
    return [i, total, wrong, collisions, coalesced, jets, hash_rows(rows)]


def validate(v):
    ck(v['pi'] == [10**16, 1591549430918953, 1591549430918954], 'height coefficient')
    for name, labels in (('powers', DEGREES), ('geometry', SPANS), ('disks', ANGLES)):
        ck([a[0] for a in v[name]] == list(labels) and
           all(len(a[-1]) == 64 for a in v[name]), 'labels and digests')
    for k, b, n, e, loss, saving, _ in v['powers']:
        ck(b == str(F(1, 2*k+4)) and n == 64*31 and e == 31 and
           e+loss == n and 0 < saving <= n//2, 'exponent controls')
    for k, n, interior, tail, changed, weak, _ in v['geometry']:
        ck(n == (4*k+1)*5 == interior+tail and interior == (2*k+1)*5 and
           0 < changed <= n and 0 < weak <= 10, 'width controls')
    for i, n, wrong, collisions, coalesced, jets, _ in v['disks']:
        ck(n == 4*17*len(ANGLES)*5 and collisions == 5 and
           wrong == 16*len(ANGLES)*4 and coalesced == 3*(n//4-collisions)
           and jets == 3*collisions, 'disk controls')


def run():
    v = {'pi': mach(), 'powers': [powers(k) for k in DEGREES],
         'geometry': [geometry(k) for k in SPANS], 'disks': [disks(i) for i in ANGLES]}
    validate(v)
    return v


if __name__ == '__main__':
    print(json.dumps(run(), separators=(',', ':')))
