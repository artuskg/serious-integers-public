#!/usr/bin/env python3
"""Exact finite tests for the Round 10 paper proofs, Python 3.10+.

--selftest works offline. --math-root and --si-root bind optional sources.
--checkpoint DIR persists each suite. --resume requires that directory and
checks the script, input and receipt digests. Use only trusted local receipts.
No floating point, network, repository writes, or source execution.
"""
import argparse
import hashlib
import itertools as it
import json
import math
import os
import subprocess
import tarfile
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

COMMIT = '0a7d702ba75db81ba09de7600adeefcd637588c1'
PIN = '8e6650fe6abd1f1f8516899abb015aac229fbf718205e984151a4f3ed934dc95'
ARC = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
ABC = '3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af'
L = 'lean/OAI/NumberTheory/ABC/'
N = 'preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/'
STEMS = dict(A='The-abc-conjecture', V='Vojtas-conjecture-and-strong-Bombieri-Lang',
             T='Arithmetic-tensor-geometry', H='Adelic-comparison-for-tensors-and-Hodge-filtrations')
checks = 0
mutations = []


def sha(b):
    return hashlib.sha256(b).hexdigest()


def serial(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':')).encode()


def test(ok, label='invariant'):
    global checks
    checks += 1
    if not ok:
        raise AssertionError(label)


def mutate(name, rule, clean, wrong):
    test(rule(clean), 'baseline ' + name)
    test(not rule(wrong), 'mutation survived ' + name)
    test(name not in mutations)
    mutations.append(name)


def custody(args):
    result = {}
    if args.math_root:
        def git(*command, payload=None):
            return subprocess.check_output(['git', '-C', str(args.math_root), *command],
                                           input=payload, env=dict(os.environ, GIT_NO_LAZY_FETCH='1'))
        top = {'preprints/' + stem + '-December-11-2026/build/main.tex': key
               for key, stem in STEMS.items()}
        paths = {}
        for row in git('ls-tree', '-r', COMMIT, '--', L, N, *top).decode().splitlines():
            meta, path = row.split('\t')
            if path in top:
                tag = top[path]
            elif path.startswith(L) and path.endswith('.lean'):
                tag = 'L/' + path[len(L):]
            elif path.startswith(N) and path.endswith('.tex'):
                tag = 'N/' + path[len(N):]
            else:
                continue
            test(tag not in paths)
            paths[tag] = (meta.split()[2], path)
        inventory = ''.join(paths[t][0] + ' ' + t + '\n' for t in sorted(paths)).encode()
        test(sha(inventory) == PIN, 'pinned inventory')
        test(len(paths) == 360 and sum(t.startswith('L/') for t in paths) == 332)
        output = git('cat-file', '--batch', payload=''.join(v[0] + '\n' for v in paths.values()).encode())
        pos = 0
        for blob, path in paths.values():
            end = output.index(b'\n', pos)
            header = output[pos:end].decode().split()
            test(header[:2] == [blob, 'blob'])
            pos = end + 1
            size = int(header[2])
            data = output[pos:pos + size]
            test(hashlib.sha1(b'blob %d\0' % size + data).hexdigest() == blob)
            if path in top:
                test((args.math_root / path).read_bytes() == data)
            pos += size + 1
        test(pos == len(output))
        result['inventory'] = PIN
    if args.si_root:
        p = args.si_root / 'attacks/wave-15r/statements_only.tar'
        test(sha(p.read_bytes()) == ARC)
        with tarfile.open(p) as tf:
            members = [f for f in tf if f.name.endswith('.lean')]
            test(len(members) == 41)
            raw = tf.extractfile(next(f for f in members if f.name.endswith('/AbcInequalityRationals.lean'))).read()
        test(sha(raw) == ABC)
        test(raw == (args.si_root / 'statements_only/statements_only/AbcInequalityRationals.lean').read_bytes())
        result.update(archive=ARC, archive_member=ABC)
    return result


def rank(rows, p=0):
    a = [list(map(int if p else Q, row)) for row in rows]
    if not a:
        return 0
    n = len(a[0])
    test(all(len(row) == n for row in a))
    j = 0
    for k in range(n):
        i = next((i for i in range(j, len(a)) if (a[i][k] % p if p else a[i][k])), None)
        if i is None:
            continue
        a[i], a[j] = a[j], a[i]
        z = pow(a[j][k], -1, p) if p else 1 / a[j][k]
        for i in range(j + 1, len(a)):
            t = a[i][k] * z
            if t:
                row = [x - t * y for x, y in zip(a[i], a[j])]
                a[i] = [x % p for x in row] if p else row
        j += 1
    return j


def kron(x, y):
    return tuple(a * b for a in x for b in y)


def marked():
    # Column vectors are stored as rows. Non-coordinate subspaces over F_2.
    vec = list(it.product(range(2), repeat=3))[1:]
    spaces = [(a,) for a in vec] + list(it.combinations(vec, 2))
    for old in spaces:
        for target in spaces:
            r = rank(old, 2)
            d = rank(target, 2)
            ext = rank(old + target, 2) - r
            for m in (1, 2, 3):
                cols = []
                for j in range(m):
                    for word in it.product(*(target if i == j else old for i in range(m))):
                        a = (1,)
                        for b in word:
                            a = kron(a, b)
                        cols.append(a)
                actual = rank(cols, 2)
                formula = r**m - (r-d+ext)**m + m*ext*r**(m-1)
                test(actual == formula)
                if ext == 0:
                    test(actual <= r**m)
    for m in range(2, 15):
        ident = [[int(j == k) for k in range(m)] for j in range(m)]
        for p in [0, 2, 3, 5, 7]:
            test(rank(ident, p) == m)
        for j in range(m):
            test(sorted(k - (k > j) for k in range(m) if j != k) == list(range(m-1)))
    mutate('merge-identical-types', lambda a: rank(a, 2) == 2, [[1, 0], [0, 1]], [[1, 1], [1, 1]])
    mutate('average-mod-characteristic', lambda a: rank(a, 3) == 1, [[1]], [[3]])
    mutate('omit-outside-words', lambda n: n == rank([(1, 0, 0), (0, 1, 0)], 2), 2, 1)
    mutate('double-count-intersection', lambda n: n == len({(x, y) for x in range(2)
           for y in range(2) if x == 0 or y == 0}), 3, 4)
    mutate('two-groups-per-pair', lambda n: n == len({(j, k == j) for j in range(5)
           for k in range(5)}), 10, 25)
    mutate('forget-delete-shift', lambda v: sorted(v) == [0, 1, 2], [0, 1, 2], [0, 2, 3])
    return dict(ordered_space_pairs=len(spaces)**2, tensor_lengths=[1, 2, 3])


def activation():
    # Rational enclosures for sqrt(j^2+t^2)-j. Strict endpoints.
    for s in [10**10, 10**11+3, 10**20]:
        g, t = s**20, Q(1, s**40)
        lo = lambda j: t*t/(2*j) - t**4/(8*j**3)
        hi = lambda j: t*t/(2*j)
        for j in [1, 2, g]:
            test((j+lo(j))**2 < j*j+t*t < (j+hi(j))**2)
        dl, du = (lo(2)+lo(g))/2, (hi(2)+hi(g))/2
        test(dl >= t*t*(1+Q(1, g))/8)
        test(lo(1) > hi(2) and du == t*t*(1+Q(2, g))/8)
        wmax = g+2+t*t
        test(300*(g+3)*s > 2400*s**101*du)
        fee = 1+300*(wmax+1)*s
        for h in [1, s**60]:
            need = 3*h*s**120+(g+2)*h*s**5+fee+2*wmax+1
            test(24*h*s**200*dl > need)
            test(23*h*s**200*du < 3*h*s**120)
            test((24*h*s**200+1)*t*t+fee+3*wmax+1+3*h*s**120 < h*s**180)
    for n in range(1200):
        x, N0 = 12*n+90, n+2
        test(7+2667*N0 < Q(2**x, 400))
        test(Q(8000*N0, 3) > 200*N0 > x+1)
        test(2**(x+1) < 2**(200*N0))
    for u, c, v, b, e, m in it.product(range(4), range(4), range(3), range(3),
                                         range(-18, 1), range(12)):
        # Units with log 2 = 1 and arbitrary rational width inputs.
        D, W, w, F = 2, 4, 5, 1
        direct = c+W*m+D*b > F+max(u+D*m+D*v, e+w*(m+1))+2*w+1
        L0, U0 = Q(u-c+D*(v-b)+F+2*w+1, W-D), Q(c+D*b-e-F-3*w-1, w-W)
        test(direct == (L0 < m < U0))
    s = 10**20
    sep = lambda m: 1+64*s*m <= 1+64*s*7
    mutate('ignore-gap-plus-one', lambda a: 1+64*s*a <= 64*s*7, 6, 7)
    mutate('overshoot-integer-cap', sep, 7, 8)
    mutate('non-strict-lower', lambda u: 7 < u < 11, 8, 7)
    mutate('non-strict-upper', lambda u: 7 < u < 11, 10, 11)
    mutate('minimax-23', lambda coef: coef*s**200*du > 3*s**120, 24, 23)
    mutate('fold-one-sixth', lambda coef: 48*10 <= coef, 480, 80)
    mutate('pad-uses-target-height', lambda expo: 100+expo <= 995, 895, 900)
    mutate('ignore-rounding-far', lambda coef: 48*20 <= coef, 960, 480)
    mutate('missing-seven-leak', lambda factor: 2*7 <= factor, 14, 2)
    mutate('ambient-cheaper-than-packet', lambda z: z >= rank([[1, 0], [0, 1]]), 2, 1)
    return dict(n_checked=1200, sharp_multiplier=24, hub_floor_power=214)


def grid_moments(p, s, bound):
    # Counts, first and second moments of X, sum of first X slot.
    dp = [[0]*4 for _ in range(bound+1)]
    dp[0][0] = 1
    for j in range(1, s):
        for side in [0, 1]:
            wt = (1-side)*p**j
            cost = j*p**j
            for L0 in range(cost, bound+1):
                c, x, x2, a1 = dp[L0-cost]
                add = (c, x+wt*c, x2+2*wt*x+wt*wt*c, a1+wt*c*(j == 1))
                dp[L0] = [u+v for u, v in zip(dp[L0], add)]
    sums = [0]*4
    for row in dp:
        sums = [x+y for x, y in zip(sums, row)]
        yield sums


def moments():
    count = 0
    for p, s in it.product([2, 3, 5, 7], range(2, 10)):
        H1 = sum(Q(1, j) for j in range(1, s))
        for c, x, x2, a1 in grid_moments(p, s, 700):
            test(H1*a1 >= x)
            test(3*(x2*c-x*x) >= a1*a1)
            count += 1
    for p, s, lim in [(2, 3, 32), (3, 3, 42), (2, 4, 36)]:
        costs = [j*p**j for j in range(1, s) for i in range(2)]
        xs = [sum(a[2*j-2]*p**j for j in range(1, s))
              for a in it.product(*(range(lim//c+1) for c in costs))
              if sum(i*j for i, j in zip(a, costs)) <= lim]
        test([len(xs), sum(xs), sum(x*x for x in xs)] == list(grid_moments(p, s, lim))[-1][:3])
    for s in range(10, 90):
        d = 2*s-2
        H1 = sum(Q(1, j) for j in range(1, s))
        H2 = sum(Q(1, j*j) for j in range(1, s))
        alpha = ((d+1)*H2/H1**2-1)/(d+2)
        test(0 < alpha <= 1)
        test((1+Q(16, s**5))**d-1 <= Q(64, s**4))
        for K in [3, 4]:
            for eps in [Q(1, 100), Q(1, 1000), Q(1, 500000)]:
                lam, U = eps/(16*K), Q(1, 2)-eps/8
                mu = (U-lam)/(1+alpha)
                ell = mu*(d+1)/H1
                test(Q(1, 4) < ell < s)
                second = ell**2*(H1**2+H2)/((d+1)*(d+2))
                test(second-mu**2 == alpha*mu**2)
                opt = (lam*(1-2*U+lam)-alpha*(U**2-lam))/(1+alpha)
                test(lam*(1-2*mu) - (mu-U)**2-alpha*mu**2 == opt)
                test((U**2-lam)*eps**2 > 3*lam*(1-2*U+lam)*(3+eps)**2)
    for K, target, expected in [(3, Q(427, 50), Q(211, 60012288)), (4, 10, Q(97, 2560000))]:
        slack = Q(4*K+1, 256*K*K) - Q(329, 800)/target**2
        test(slack == expected and slack > Q(3, 10**6))
    test(Q(355, 113)**2/6 < Q(329, 200))
    # Directed rational pi bounds suffice to separate 8.53 and 8.54.
    test(Q(853, 100)**2 < Q(24**2, 78)*Q(333, 106)**2)
    test(Q(24**2, 78)*Q(355, 113)**2 < Q(854, 100)**2)
    mutate('witt-threshold-8.53', lambda t: t*t > Q(24**2, 78)*Q(333, 106)**2,
           Q(854, 100), Q(853, 100))
    mutate('drop-unit-weight-in-energy', lambda weights: weights == [j*3**j for j in (1, 2)],
           [3, 18], [3, 9])
    mutate('conditional-variance', lambda v: v == sum((Q(i)-2)**2 for i in range(5))/5, 2, Q(16, 12))
    mutate('lost-slack-coordinate', lambda mean: mean == Q(1, 3), Q(1, 3), Q(1, 2))
    mutate('strict-unknown-count', lambda k: 3*4 < k, 13, 12)
    mutate('wrong-second-moment', lambda v: v == Q(2, 3*4), Q(1, 6), Q(1, 9))
    mutate('cap-cell-tail', lambda A: A >= 2*sum(j*2**j for j in range(1, 8)), 4*8*2**7, 8*2**7)
    mutate('variance-proxy-is-exact', lambda v: v == list(grid_moments(2, 2, 0))[0][2], 0, 1)
    return dict(uniform_grids=count, K3_slack='211/60012288')


def direct_count():
    # Work in unnormalized weights. Rounding includes fractional eps*D.
    tests = 0
    for D, r in [(10000, Q(100)), (20201, Q(20123, 100)), (180000, Q(9001, 8))]:
        center = Q(D, 2)+r/8+1
        target = Q(D, 2)-r/4
        for X in range(D//2-1200, D//2+1200):
            z = X-center
            total = max(0, math.ceil(target-X))
            test(total <= max(0, -z-3*r/8))
            for e in range(2, max(3, 3+math.ceil(4*max(0, z)/(3*r)))):
                start = max(0, math.ceil(e*target-X))
                end = math.ceil(Q((e-1)*D, 2)-r*e)
                val = max(0, end-start)
                test(val <= max(0, z-3*(e-1)*r/4))
                total += val
            test(3*r*total <= 2*z*z)
            if 1 <= D-target-X and D-target-X >= 41*r/20:
                mid = math.floor(D-target-X)-max(0, math.ceil(target-X))+1
                test(3*mid <= max(0, math.ceil(target-X)))
            tests += 1
        for uD in range(math.ceil(target), math.floor(D-target)+1):
            test(2*uD >= 2*target)
            test(uD-(Q(D, 2)-Q(23, 10)*r) >= 41*r/20)
            test(2*uD-(Q(D, 2)+Q(5, 2)*r) <= Q(D, 2)-2*r)
    slack = Q(1, 8)-Q(329, 800)/Q(907, 500)**2
    test(slack == Q(149, 6581192) > Q(2, 100000))
    for n in [2, 3, 4, 5, 10]:
        # Sum of independent exponentials of rates 1..n and the
        # maximum of n rate-one exponentials have equal transforms.
        for t in [Q(1, 3), Q(2), Q(7, 2)]:
            test(math.prod(Q(i)/(i+t) for i in range(1, n+1))
                 == sum((-1)**j*n*math.comb(n-1, j)/(1+t+j) for j in range(n)))
    mu0, mu1 = Q(45, 100), Q(75, 100)
    variance = lambda m: Q(329, 200)*m*m/23**2
    test(variance(mu0)/(Q(484, 1000)-mu0)**2 < Q(55, 100))
    test(variance(mu1)/(mu1-Q(517, 1000))**2 < Q(4, 100))
    test(variance(mu1)/(Q(996, 1000)-mu1)**2 < Q(3, 100))
    test(Q(10**4*25**2, 10**10) < Q(1, 1000))
    test(1+Q(1, 10**4) < Q(37, 100)*sum(Q(1, math.factorial(j)) for j in range(10)))
    def band(c):
        width = Q(24, 5)*c*Q(24, 23)+Q(11, 1000)
        return Q(1001, 999)*Q(37, 97)*width/mu0
    test(band(Q(3, 20)) == Q(17550533, 27106650) < Q(13, 20))
    test(Q(20, 7)*Q(51, 155)+2 < Q(59, 20))
    for n in range(1200):
        x, N0 = 12*n+90, n+2
        test(Q(3, 200*N0)*(x+1)*Q(694, 1000)/214 < Q(3, 20))
        if n >= 20:
            test(Q(3, 200*N0)*((x+1)*Q(694, 1000)-10) < Q(3, 20))
    mutate('oversize-band', lambda c: band(c) < Q(2, 3), Q(3, 20), Q(1, 6))
    mutate('drop-e1-rounding', lambda c: math.ceil(Q(1, 2)) <= Q(1, 2)+c, 1, 0)
    mutate('e2-equality-is-good', lambda b: b < Q(1, 2)-2*Q(1, 100), Q(47, 100), Q(48, 100))
    mutate('power-ramp-factor', lambda z: z >= Q(1, 2)/Q(3, 4), Q(2, 3), Q(1, 3))
    mutate('quadratic-1.813', lambda v: v*v > Q(333, 106)**2/3, Q(907, 500), Q(1813, 1000))
    mutate('center-shift', lambda shift: shift >= Q(1, 8)+Q(1, 100),
           Q(1, 8)+Q(1, 100), Q(1, 8))
    mutate('reversed-log-cdf-ratio', lambda x: x[0] >= x[1],
           (Q(1), Q(1, 2)), (Q(1, 2), Q(1)))
    mutate('symmetric-middle-drop-side', lambda x: 2*3+x == 11, 5, 8)
    return dict(tail_tests=tests, upper_slack='149/6581192', band='17550533/27106650')


def packets():
    cases = 0
    for p in (2, 3, 5, 7):
        for l in range(2, min(4, p)+1):
            for b in range(1, p+3):
                # Hasse coefficient at y for X^n. Degree < lb is enough.
                rows = [[math.comb(n, j)*pow(y, n-j, p) % p if n >= j else 0
                         for n in range(l*b)] for y in range(l) for j in range(b)]
                test(rank(rows, p) == l*b)
                test(rank([r[:-1] for r in rows], p) == l*b-1)
                cases += 1
    for dim in range(1, 6):
        signs = list(it.product((-1, 1), repeat=dim))
        h = len(signs)
        for z in it.product(range(-2, 3), repeat=dim):
            if not any(z):
                continue
            y = [sum(a*b for a, b in zip(row, z)) for row in signs]
            sq = sum(i*i for i in z)
            test(sum(i*i for i in y) == h*sq)
            test(sum(i**4 for i in y) <= 3*h*sq**2)
            test(3*sum(i != 0 for i in y) >= h)
    # Exhaust transports on two masks over F_3, packet width 1 and ambient 2.
    p = 3
    inv = []
    for v in it.product(range(p), repeat=4):
        m = [v[:2], v[2:]]
        if rank(m, p) == 2:
            inv.append(m)
    test(len(inv) == 48)
    def discrepancy(m, xs, ys):
        return [[m[i][j]*(xs[j]-ys[i]) % p for j in range(2)] for i in range(2)]
    x = [0, 1]
    y0, y1 = [0, 1], [1, 0]
    best = 2
    for m, n in it.product(inv, repeat=2):
        e0 = rank(discrepancy(m, x, y0), p)
        e1 = rank(discrepancy(n, x, y1), p)
        dr = rank([[a-b for a, b in zip(u, v)] for u, v in zip(m, n)], p)
        test(2*dr >= 2-e0-e1)
        if e0+e1 == 0:
            best = min(best, dr)
    test(best == 1)
    # Divisibility of a maximal minor when the old vector is not primitive.
    det = lambda a, b: a[0]*b[1]-a[1]*b[0]
    for l in [2, 3, 5, 7, 11]:
        old, cheap, new = (2, 4), (1, 2), (1+l, 2+3*l)
        test(det(old, cheap) == 0)
        test(det(old, new) == det(old, [u-v for u, v in zip(new, cheap)]))
        test(det(old, new) % l == 0)
    mutate('ordinary-derivative-in-F2', lambda coeff: coeff % 2 == math.comb(2, 2) % 2, 1, 2)
    mutate('coincident-CRT-centers', lambda centers: rank([[1, y] for y in centers], 3) == 2,
           (0, 1), (0, 3))
    mutate('inclusive-jet-bound', lambda b: b > Q(14, 2), 8, 7)
    mutate('all-channels-coincide', lambda n: 3*n >= 16, 6, 0)
    mutate('omit-ambient-rank-factor', lambda x: x*best >= 2, 2, 1)
    mutate('arbitrary-input-basis-change', lambda m: rank(m, 3) >= 1, [[1, -1], [-1, 1]],
           [[0, 0], [0, 0]])
    mutate('reuse-one-CRT-divisor', lambda v: v % (2**3*3**3) == 0, 216, 8)
    mutate('missing-determinant-factor', lambda z: z % (5**2) == 0, 25, 5)
    return dict(hermite_matrices=cases, pairs_GL2=len(inv)**2, min_rank=best)



def det(a):
    # Fraction-free elimination with row exchanges.
    a = [list(r) for r in a]
    sign = prev = 1
    for i in range(len(a)-1):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if i != j:
            sign *= -1
            a[i], a[j] = a[j], a[i]
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                x = a[i][i]*a[j][k]-a[j][i]*a[i][k]
                test(x % prev == 0)
                a[j][k] = x//prev
        prev = a[i][i]
    return sign*a[-1][-1] if a else 1


def exterior(i, create, pos, unsigned=False):
    if bool(pos & (1 << i)) == create:
        return 0, pos
    sign = 1 if unsigned else (-1)**((pos % (1 << i)).bit_count())
    return sign, pos ^ (1 << i)


def car(i, j, word, unsigned=False):
    a = Counter()
    for ops in (((i, True), (j, False)), ((j, False), (i, True))):
        t, c = word, 1
        for index, op in ops:
            z, t = exterior(index, op, t, unsigned)
            c *= z
        a[t] += c
    return {t: c for t, c in a.items() if c}


def pascal(sets, compound):
    return [[det([[math.comb(i, j) if compound else math.comb(i+j, i)
                   for j in J] for i in I]) for J in sets] for I in sets]


def spectrum():
    for word, i, j in it.product(range(64), range(6), range(6)):
        test(car(i, j, word) == ({word: 1} if i == j else {}))
    blocks = 0
    for h in range(1, 10):
        for d in range(1, 5):
            sets = sorted((I for I in it.combinations(range(h), d)
                           if 2*sum(I)+d <= 2*h), key=lambda I: (sum(I), I))
            if not sets:
                continue
            p, g = pascal(sets, True), pascal(sets, False)
            test(det(p) == det(g) == 1)
            test(g == [[sum(x*y for x, y in zip(r, s)) for r in p] for s in p])
            test(rank(g, 2) == len(sets))
            blocks += 1
    width_tests = 0
    for q, r in it.product(range(2, 5), range(2, 5)):
        keep = set()
        for word in it.product(range(q), repeat=r+2):
            g, h, *v = word
            exp = g-h-sum(v[1:])+(r-1)*v[0]+r*(q-1)
            test(0 <= exp <= 2*r*(q-1))
            if exp != r*(q-1):
                continue
            w1 = g*g+h*h-2*h*(h+sum(v[1:])-(r-1)*v[0])
            test(w1 == (g-h)**2)
            if w1 == 0:
                w2 = sum(t*t for t in v[1:])-(r-1)*v[0]**2
                test(w2 == sum((t-v[0])**2 for t in v[1:]))
                if w2 == 0:
                    keep.add(word)
            width_tests += 1
        test(keep == {(a, a)+(b,)*r for a, b in it.product(range(q), repeat=2)})
    for f in it.product(range(-2, 3), repeat=4):
        a, b, c, d = f
        # Difference across the first coordinate, scaled by two.
        D = [2*(c-a), 2*(d-b)]
        cut = sum(D)//2
        for branch in [list(map(lambda t: min(t, cut), D)),
                       list(map(lambda t: max(t, cut), D))]:
            test(2*abs(branch[0]-branch[1]) == abs(D[0]-D[1]))
        # Minimum commutes with a common shift.
        t = min(2*a+cut, 2*c)-min(2*b+cut, 2*d)
        test(min(2*(a-b), 2*(c-d)) <= t <= max(2*(a-b), 2*(c-d)))
    for m, k in it.product(range(1, 9), repeat=2):
        u = 2**min(m, k)
        test(u*u <= 2**(m+k) and (u*u == 2**(m+k)) == (m == k))
    mutate('forget-exterior-sign', lambda unsigned: not car(0, 1, 2, unsigned), False, True)
    mutate('skip-Pascal-bottom', lambda sets: det(pascal(sets, False)) == 1,
           [(0,), (1,)], [(1,)])
    mutate('mod2-pairing', lambda x: rank(x, 2) == 2, [[1, 1], [1, 2]], [[1, 1], [1, 1]])
    mutate('shared-v-label', lambda words: len(set(words)) == 4,
           [(0, 0), (0, 1), (1, 0), (1, 1)], [(0, 0), (1, 1)])
    mutate('stop-after-first-weight', lambda v: sum((b-v[0])**2 for b in v[1:]) == 0,
           [1, 1, 1], [1, 0, 2])
    mutate('insufficient-interpolation', lambda points: points > 2*4*3, 25, 24)
    mutate('midpoint-rank', lambda k: k <= 2**min(1, 5), 2, 8)
    mutate('clip-wrong-side', lambda gap: 2*gap <= 10, 5, 6)
    return dict(anticommutators=64*36, integral_downsets=blocks, copy_support=width_tests)



def deal(counts, b, shift=True):
    k = len(counts)
    cols = [sum((w+k-1-i)//k for w in counts) for i in range(k)]
    test(max(cols)-min(cols) <= k)
    row = [int(j >= w) for j in range(b) for w in cols]
    for start in ([0, -b//2] if shift else [0]):
        for j in range(start, k*b, b):
            row[max(j, 0):j+b] = sorted(row[max(j, 0):j+b])
    return row


def align(prefix, suff, n):
    return (sorted(prefix+suff) == list(range(n)) and
            all(i < j for i, j in zip(suff, suff[1:])))


def routing():
    vectors = 0
    for k, b in [(2, 16), (4, 32)]:
        # After column sorts only the multiset of threshold counts matters.
        for counts in it.combinations_with_replacement(range(b+1), k):
            test(deal(counts, b) == [0]*sum(counts)+[1]*(k*b-sum(counts)))
            vectors += 1
    assignments = 0
    K = 12
    # A fixed illustrative graph. Each slot has its own primary and
    # three reserve edges. Colliding primaries use distinct reserve labels.
    for d in range(K//2+1):
        for active in it.combinations(range(18), d):
            used = set()
            missed = []
            for slot in active:
                if slot % 9 in used:
                    missed.append(slot)
                else:
                    used.add(slot % 9)
            test(len(missed) <= 3)
            for slot in missed:
                dest = next(t for t in range(9, 12) if t not in used)
                used.add(dest)
            test(len(used) == d)
            assignments += 1
    suffixes = 0
    for n in range(1, 7):
        for length in range(n+1):
            for prefix in it.permutations(range(n), length):
                missing = sorted(set(range(n))-set(prefix))
                test(sum(align(prefix, z, n) for z in it.permutations(missing)) == 1)
                suffixes += 1
    for keys in it.product(range(4), repeat=5):
        order = list(range(5))
        for digit in [0, 1]:
            order = sorted(order, key=lambda i: (keys[i] >> digit) & 1)
        test(order == sorted(range(5), key=lambda i: (keys[i], i)))
    for d in (2, 3, 4):
        for D in [4, 8]:
            m = D**(9*d)
            for _ in range(9*(d-1)):
                test(2*(D**9//(4*D**8)) <= D//2)
                m = 4*D**8*((m+D**9-1)//D**9)
            test(m == 4**(9*(d-1))*D**9)
    def singleton(edges):
        inc = Counter(it.chain.from_iterable(edges))
        return any(i == 1 for i in inc.values())
    mutate('parallel-incidences-as-one', singleton, [[1, 2, 2]], [[1, 1, 2, 2]])
    mutate('aligned-only', lambda shift: deal((21, 25, 25, 25), 32, shift)
           == sorted(deal((21, 25, 25, 25), 32, shift)), True, False)
    mutate('free-complement', lambda suff: align((2, 0), suff, 5), (1, 3, 4), (4, 1, 3))
    mutate('repeat-address', lambda prefix: align(prefix, (1, 3, 4), 5), (2, 0), (0, 0))
    mutate('unstable-sort', lambda z: z == sorted(range(3), key=lambda j: [1, 0, 1][j]),
           [1, 0, 2], [1, 2, 0])
    mutate('two-slots-one-target', lambda z: len(set(z)) == len(z), (2, 9), (2, 2))
    mutate('join-probability', lambda d: 2**(d//4) > 4, 12, 8)
    mutate('subdivision-omit-return', lambda l: l == 2*9*(3-1)+1, 37, 19)
    return dict(threshold_profiles=vectors, active_sets=assignments, suffixes=suffixes)


def traces():
    # Time is implicit in the list position, including the initial write.
    # Each tuple is (address, old, new). p and z are open input/output pins.
    def transcript(p, z, a, b, u, v, w, tail):
        return [(1, 0, p), (0, u, u), (1, v, v), (0, u, a ^ v),
                (0, w, w), (1, p, w ^ b), (2, 0, tail)]
    def coherent(rec):
        mem = {}
        for t, (addr, old, new) in sorted(enumerate(rec), key=lambda x: (x[1][0], x[0])):
            if old != mem.get(addr, 0):
                return False
            mem[addr] = new
        return True
    def accept(p, z, a, b, u, v, w, tail):
        rec = transcript(p, z, a, b, u, v, w, tail)
        return coherent(rec) and (w ^ b) == z and not tail
    free, total, good = 0, 0, 0
    for p, z in it.product(range(2), repeat=2):
        signed, paths = 0, 0
        for a, b in it.product(range(2), repeat=2):
            valids = []
            for guess in it.product(range(2), repeat=4):
                total += 1
                if not guess[-1] and (guess[2] ^ b) == z:
                    free += 1  # cut the memory consistency checks only
                if accept(p, z, a, b, *guess):
                    valids.append(guess)
            test(valids == ([(0, p, a ^ p, 0)] if p ^ a ^ b == z else []))
            paths += len(valids)
            signed += (-1)**a*len(valids)
        test(paths == 2 and signed == 0)
        good += paths
    test(free == 8*good and total == 4*free)
    # Histogram multiplicities include the order of the letters.
    for n in range(1, 11):
        cnt = Counter((w.count(0), w.count(1)) for w in it.product(range(3), repeat=n))
        test(sum(cnt.values()) == 3**n)
        for (a, b), num in cnt.items():
            test(num == math.comb(n, a)*math.comb(n-a, b))
        test(sum(v*(-1)**b for (a, b), v in cnt.items()) == 1)
    for C1 in [1, 31, 8192]:
        for E in [1, 9, 41]:
            for i in range(7):
                W = 8192**i*E
                test(8191*sum(8192**j*E for j in range(i+1)) <= 8192*W)
                for U in [W, 2*W]:
                    c = C1+4098
                    test(c*U-2048*E-(C1+2)*W >= 2048*E)
                    test(C1*W+2048*E-c*U <= -2048*E)
                    test(C1*W-2048*E-(C1+2)*W <= -2048*E-2*W)
                    if i == 0 and U == W:
                        test((c-1)*U-2048*E-(C1+2)*W < 2048*E)
    for D0, U in it.product(range(1, 33), range(1, 21)):
        test((D0 <= 2**U) == (D0*Q(1, 2)**(9*U) <= Q(1, 2)**(8*U)))
    ok = (1, 1, 0, 0, 0, 1, 1, 0)
    for index, name in [(0, 'input-pin'), (1, 'output-pin'), (4, 'unwritten-cell'),
                        (5, 'stale-pin'), (6, 'stale-write'), (7, 'noncanonical-idle')]:
        wrong = list(ok)
        wrong[index] ^= 1
        mutate(name, lambda args: accept(*args), ok, wrong)
    mutate('signed-path-as-mass', lambda c: c >= good, 8, 0)
    mutate('omit-cut-traces', lambda c: c >= free, 64, 8)
    mutate('forget-order-in-bin', lambda c: c == math.comb(8, 4), 70, 1)
    mutate('precision-one-short', lambda c: c-2048-(31+2) >= 2048, 31+4098, 31+4097)
    mutate('omit-low-margin', lambda b: 31-2048-b <= -2050, 33, 31)
    mutate('geometric-sum-trim', lambda b: b*8192 >= 8193, Q(8192, 8191), Q(1))
    mutate('unbounded-step-count', lambda d: d*Q(1, 2)**4 <= 1, 16, 17)
    return dict(all_guesses=total, open_cut=free, completions=good,
                high_threshold_increment=4098)



def main():
    global checks
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selftest', action='store_true', help='include adversarial mutations in the receipt')
    parser.add_argument('--math-root', type=Path)
    parser.add_argument('--si-root', type=Path)
    parser.add_argument('--checkpoint', type=Path)
    parser.add_argument('--resume', action='store_true')
    args = parser.parse_args()
    if args.resume and (args.checkpoint is None or not args.checkpoint.is_dir()):
        parser.error('--resume needs an existing --checkpoint directory')
    if args.checkpoint:
        args.checkpoint.mkdir(parents=True, exist_ok=True)
    source = custody(args)
    total = checks
    script = sha(Path(__file__).read_bytes())
    key = sha(serial([script, source, args.selftest]))
    report = dict(custody=source, source_checks=total, script=script, suites={})
    rejected = []
    for suite in [marked, activation, moments, direct_count, packets, spectrum, routing, traces]:
        name = suite.__name__
        target = args.checkpoint / (name+'.'+key+'.json') if args.checkpoint else None
        if target and target.exists():
            if not args.resume:
                parser.error('existing receipt, use --resume or fresh directory')
            saved = json.loads(target.read_bytes())
            data = saved['data']
            if saved['digest'] != sha(serial(data)) or data['key'] != key or data['suite'] != name:
                raise ValueError('mismatched receipt '+name)
        else:
            checks = 0
            mutations.clear()
            result = suite()
            data = dict(suite=name, key=key, checks=checks, rejected=list(mutations), result=result)
            if target:
                with target.open('xb') as stream:
                    stream.write(serial(dict(data=data, digest=sha(serial(data))))+b'\n')
                    stream.flush()
                    os.fsync(stream.fileno())
        total += data['checks']
        rejected.extend(data['rejected'])
        report['suites'][name] = dict(checks=data['checks'], rejected=len(data['rejected']),
                                      result=data['result'])
    if len(rejected) != len(set(rejected)) or len(rejected) < 40:
        raise AssertionError('mutation coverage')
    report.update(assertions=total, rejections=len(rejected), status='PASS')
    if args.selftest:
        report['mutations'] = rejected
    print(serial(report).decode())


if __name__ == '__main__':
    main()
