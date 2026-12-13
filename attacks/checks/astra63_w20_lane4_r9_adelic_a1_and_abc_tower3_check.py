#!/usr/bin/env python3
"""Lane 4, round 9. Exact finite falsification tests, not a formal proof.

Python 3.10+, standard library. --selftest needs no checkout. --math-root and
--si-root additionally pin input bytes. Optional --checkpoint DIR writes one
receipt per completed suite. --resume trusts existing, hash-checked receipts
from this exact source and invocation. Use a fresh directory for a fresh run.
"""
import argparse
import hashlib
import itertools as it
import json
import math
import os
import pathlib
import subprocess
import tarfile
from collections import Counter
from fractions import Fraction as Q

Path = pathlib.Path
SHA = lambda b: hashlib.sha256(b).hexdigest()
dump = lambda x: json.dumps(x, sort_keys=True, separators=(',', ':')).encode()
COMMIT = '0a7d702ba75db81ba09de7600adeefcd637588c1'
PINS = {
    'Arithmetic-tensor-geometry': ('0a77d073455e0aad605714aed0fc009598b633a6', [(925, 1437), (2675, 5532), (5560, 6071), (6991, 7398)]),
    'Adelic-comparison-for-tensors-and-Hodge-filtrations': ('c9f3e651efefe398c041b98ee0825b394d040f81', [(326, 1906)]),
    'The-abc-conjecture': ('c6e8f56d4b1fc5666b332365ca69c2824d4130ac', [(4962, 5073)]),
    'Vojtas-conjecture-and-strong-Bombieri-Lang': ('4db3eaad8ae5815550a79cc4557238422d28d919', [(7888, 8227)]),
}
LEAN = {
    'Scale': 'aa2f4f8eac4b61e92f601b8ff2233eadd52e93a1',
    'Effective/Statement': '18f97a6689dfd19ea6807e565b8d2634ac3fc8c9',
    'Effective/Params': '0dada509d426c87dd62ab36e798019ed4312a6b0',
    'Effective/Price/Budget': 'b84607e348bc1bf1d6b731a516794df9a2cb1ad8',
    'Effective/Rational/Case': '5436eb44d0811b723f4704f0806db443e3ef0744',
    'Effective/Rational/ParameterChoice': '2ec6b9f34212a68463128e6d3256c72c61fb0c32',
    'Effective/Rational/Deduction': '64f879bf314a552ed052a875c6ee2377f2d62238',
}
FRAME = [[-1, -1], [-1, -1], [1, 1], [1, 1], [-1, -1], [-1, -1], [-1, -1], [1, 1], [2, 2], [-1, -1], [1, 1], [-1, -1], [1, 1], [-1, -1], [-1, -1], [2, 2], [-1, -1], [-1, -1], [208, 68], [8, 8], [32, -8], [270, -90], [200, 70], [208, 68], [192, -48], [25, -35], [-4, 6], [208, 68], [270, -90], [192, 72], [270, -90], [208, 68], [4, 4], [264, -66], [198, 198], [270, -90], [184, 184], [416, 156], [180, 90], [360, 180], [276, 276], [270, -90], [832, -408], [-13, -13], [200, 70], [256, 96], [270, -90], [8, 8], [720, 360], [480, -120], [270, -90], [585, -195], [192, -48], [256, 96], [64, -16], [240, 240], [360, -720], [416, 136], [416, 156], [720, 360], [416, -104], [132, 132], [264, -66], [809, 149], [480, -720], [360, -120]]
rejects = []
checks = 0


def test(ok, tag='invariant'):
    global checks
    checks += 1
    if not ok:
        raise AssertionError(tag)


def attack(name, validator, valid, corrupt):
    test(validator(valid), 'baseline ' + name)
    test(not validator(corrupt), 'survived ' + name)
    test(name not in rejects, 'duplicate ' + name)
    rejects.append(name)


def blob(b):
    return hashlib.sha1(b'blob %d\0' % len(b) + b).hexdigest()


def pins(args):
    receipts = {}
    if args.math_root:
        def git(*parts):
            return subprocess.check_output(['git', '-C', str(args.math_root), *parts],
                                           env=dict(os.environ, GIT_NO_LAZY_FETCH='1'))
        def read(path, pin):
            test(git('rev-parse', COMMIT + ':' + path).strip().decode() == pin, path)
            data = git('cat-file', 'blob', pin)
            test(blob(data) == pin, path)
            return data
        for name, (pin, spans) in PINS.items():
            path = 'preprints/' + name + '-December-11-2026/build/main.tex'
            data = read(path, pin)
            test((args.math_root / path).read_bytes() == data)
            rows = data.splitlines(keepends=True)
            receipts[name] = [SHA(data)] + [SHA(b''.join(rows[a - 1:b])) for a, b in spans]
        for name, pin in LEAN.items():
            read('lean/OAI/NumberTheory/ABC/' + name + '.lean', pin)
        prefix = 'preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/'
        names = []
        for entry in git('ls-tree', '-r', COMMIT, prefix).decode().splitlines():
            _, _, pin, path = entry.split()
            if path.endswith('.tex'):
                read(path, pin)
                names.append(pin + ' ' + Path(path).name + '\n')
        digest = SHA(''.join(sorted(names)).encode())
        test(len(names) == 24 and digest == 'e5881452e9f4387007643faf856448299cacb389638d50d1800bf255645fe52f')
        receipts['november'] = digest
    if args.si_root:
        arc = args.si_root / 'attacks/wave-15r/statements_only.tar'
        test(SHA(arc.read_bytes()) == 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8')
        with tarfile.open(arc) as tf:
            members = [m for m in tf.getmembers() if m.name.endswith('.lean')]
            test(len(members) == 41)
            raw = tf.extractfile(next(m for m in members if m.name.endswith('/AbcInequalityRationals.lean'))).read()
        test(raw == (args.si_root / 'statements_only/statements_only/AbcInequalityRationals.lean').read_bytes())
        test(SHA(raw) == '3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af')
        frame = (args.si_root / 'attacks/persistent/astra63_phase2_unified_lab/frame_r9.json').read_bytes()
        test(blob(frame) == '88056d1eaf17f34e6438e71eec4b3107d464695b' and json.loads(frame)['terms'] == FRAME)
        receipts['archive'] = SHA(raw)
    return receipts


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def rank(a):
    a = [list(map(Q, row)) for row in a]
    r = 0
    for c in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][c]), None)
        if i is None:
            continue
        a[r], a[i] = a[i], a[r]
        for i in range(r + 1, len(a)):
            if a[i][c]:
                f = a[i][c] / a[r][c]
                a[i] = [x - f*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def rail(a, q, b):
    r = len(a)
    for i, j in it.product(range(r), repeat=2):
        v = Q(a[i][j])
        residue = (v - int(i == j)) % (1 << q)
        if (v * (1 << b)).denominator != 1 or min(residue, (1 << q)-residue) > Q(1, 1 << q):
            return False
    return rank(a)*(q+b) >= q*r


def terminals():
    count = 0
    for E in range(1, 6):
        r, q = 1 << E, 4*E
        for h in range(E+1):
            d = 1 << h
            z = [[Q(2)**(q*(j-i)) if i//d == j//d else Q(0) for j in range(r)] for i in range(r)]
            b = (d-1)*q
            test(rail(z, q, b) and (q+b)*rank(z) == q*r)
            test(Q(r*r, 2**q) <= Q(1, 4))
            count += 1
    z = [[1, 16], [Q(1, 16), 1]]
    attack('rank-one-budget', lambda b: rail(z, 4, b), 4, 3)
    attack('low-error-one-bit', lambda x: rail([[1, 16], [x, 1]], 4, 5), Q(1, 16), Q(3, 32))
    attack('high-error-odd', lambda x: rail([[1, x], [0, 1]], 4, 0), 16, 17)
    attack('absolute-vs-modular', lambda x: rail(x, 4, 0), eye(2), [[16, 0], [0, 16]])
    for r, q in it.product((2, 3, 9), (1, 2, 9)):
        test(rank([[(1 << q)*x for x in row] for row in eye(r)]) == r)
        test(rank([[(x << q) % (1 << q) for x in row] for row in eye(r)]) == 0)
    # Three placements. Sparse rank by disjoint pivot columns in each flattening.
    for d in range(2, 81):
        data = [tuple(j if l != i else 0 for l in range(3)) for j in range(1, d) for i in range(3)]
        for i in range(3):
            cols = {}
            for t in data:
                col = t[:i] + t[i+1:]
                test(col not in cols or cols[col] == t[i])
                cols[col] = t[i]
            test(len(set(cols.values())) == d)
        test((27*(d-1)**2 < d**3) == (d >= 25))
    attack('wrong-CW-crossover', lambda d: 27*(d-1)**2 < d**3, 25, 24)
    attack('cut-mean-is-additive', lambda sq: sq == (1+2)*(2+1), 9, 8)
    return dict(sharp_ranks=count, cw_cuts=3*79)


def exact_trace():
    # Joint finite integrality and two distinct archimedean lifts over a
    # Gaussian base with sqrt(2) adjoined. Conjugation here fixes the base.
    def mul(a, b):
        return (a[0]*b[0]+2*a[1]*b[1], a[1]*b[0]+a[0]*b[1])
    a = (1, 1)
    for _ in range(5):
        a = mul(a, a)
    u, v = a
    test(u*u-2*v*v == 1)
    attack('discard-unit-conjugate', lambda z: z > 0 and u*u-2*v*v == z, 1, 0)
    # Trace at a ramified quadratic example. At a half-integral input
    # Tr((1+i)/2)=1. Normalization alone would create a denominator.
    attack('normalized-trace', lambda x: Q(2, 2*x).denominator == 1, 1, 2)
    # Integral example at degree two, unramified/inert mod 2 in Q(sqrt(5)).
    # Tr(2^h*(1+sqrt(5))/2)=2^h.
    attack('divide-dyadic-CRT', lambda x: x % (2**8) == 0, 256, 128)
    attack('one-vs-two-complex-lifts', lambda c: 2*c == 1, Q(1, 2), 1)
    # Two finite places and a denominated local scalar, including a third prime.
    W = next(x for x in range(5*2**7*3**4) if x % 128 == 1 and x % 81 == 0 and x % 5 == 0)
    crt = lambda x: (x-1) % 128 == x % 81 == x % 5 == 0
    attack('omit-prime-in-CRT', crt, W, W + 128*81)
    attack('CRT-local-target', crt, W, W + 5*128)
    # Dyadic products of integral maps. Fix the outer loss before inner accuracy.
    def enough(inner, outer, goal, branches):
        return inner - outer >= goal and branches*(1 << outer)*(1 << goal) <= 1 << inner
    for n in range(1, 21):
        test(enough(10*n, 4*n, 3*n, 1 << (3*n)))
    attack('forget-branching', lambda k: enough(k, 4, 3, 8), 10, 9)
    attack('same-precision', lambda k: enough(k, 4, 3, 1), 7, 4)
    attack('quadratic-denominator', lambda b: enough(48, b, 12, 1), 24, 144)
    # Expansion after low grouping. Large opposite signed integer parts cancel.
    m, K, L = 4, 1 << 80, Q(1, 1 << 25)
    z = 1-K-L
    test((z+K+L)**m == 1)
    test(abs(L*z**3) > 2**100 and abs(L*(z+K)**3) <= L)
    attack('split-before-low-cut', lambda y: abs(L*y**3) <= L, z+K, z)
    # T2833,2848 including weights. At the endpoint both contributions fit.
    def precision(args):
        b, U, goal, q, delta, M, cl, ch = args
        return (1 <= goal <= b*U and cl*delta >= (5*b+1)*q and
                ch*delta >= ((cl+M)*b+3*b+2)*q and
                3*b*U+goal-cl*delta*U/q <= -goal-1 and
                ch*delta*U/q-(cl+M)*b*U-goal-(b+2)*U >= goal)
    b, q, delta, M = 3, 4, Q(1, 8), 7
    cl = (5*b+1)*q/delta
    ch = ((cl+M)*b+3*b+2)*q/delta
    a = (b, 1, b, q, delta, M, cl, ch)
    for i, val, label in [(6, cl-1, 'short-low'), (7, ch-1, 'short-high'), (3, q+1, 'wrong-weight'), (2, b+1, 'outside-window')]:
        attack(label, precision, a, a[:i]+(val,)+a[i+1:])
    # Unbiased rounding independently by coordinate, signs enumerate an RMS contraction.
    f = [[1, 2, 3], [-1, 4, 5]]
    def expect(shared):
        a = []
        for w in it.product((-1, 1), repeat=5):
            a.append(sum(f[i][j]*w[i]*w[2 if shared else 2+j] for i in range(2) for j in range(3))**2)
        return Q(sum(a), len(a))
    attack('correlated-columns', lambda x: expect(x) == 56, False, True)
    for num in range(-17, 17):
        x = Q(num, 7)
        r = x-math.floor(x)
        test((1-r)*math.floor(x) + r*(math.floor(x)+1) == x)
    attack('degree-before-precision', lambda d: (d-1)*Q(1, 10) > 5, 52, 51)
    # Chunk budgets: each exponential rate has a separate denominator d.
    d, length = 2**16, 2**18
    copies = length//d
    test(3**copies <= 2**(length//100))
    test((3*d+1)**(6*copies) <= 2**(length//100))
    test(52**(4*copies) <= 2**(length//100))
    attack('field-after-chunk', lambda r: r**(4*copies) <= 2**(length//100), 52, 1 << 600)
    # Full rational projection in a basis containing 1 is integral.
    # Multiplying chunk coefficients before projection matters.
    attack('early-basis-projection', lambda x: x == mul((1, 1), (2, 1))[0], 4, 2)
    return dict(outer_loss=4, weighted_rates=[int(cl), int(ch)], rms2=int(expect(False)))


def energy():
    # a = location of U along CM, h = combined weight on AC, AM.
    # Dual matrix [[1/3,1/sqrt(3)],[1/sqrt(3),5]] has polynomial
    # 3*lambda^2 - 16*lambda + 4. Test the optimum without floats.
    def safe(pair):
        a, h = pair
        return (0 < a < 1 and 2/h+a*a <= 3 and h*a*(1-a) <= 1 and
                3*(2+h*(1-a+a*a)) < 8)
    old = (Q(1, 3), Q(3, 4))
    new = (Q(2, 5), Q(50, 71))
    test(safe(old) and safe(new))
    a, h = new
    cost = lambda x, y: 3*(2+y*(1-x+x*x))/4
    test(cost(*old) == Q(31, 16) and cost(*new) == Q(135, 71))
    test([h*(1-a), h*a, 1-h*a*(1-a)] == [Q(i, 71) for i in (30, 20, 59)])
    attack('motif-weight', safe, new, (a, Q(49, 71)))
    # 4*(J-1) >= sqrt(13) necessary for every universal choice.
    attack('beat-planar-dual', lambda J: J >= 1 and (4*J-4)**2 >= 13, cost(*new), Q(19, 10))
    test(3*(Q(1, 3)+5) == 16 and Q(1, 3)*5-Q(1, 3) == Q(4, 3))
    # Quadratic integers a+b*sqrt(13), evaluated at t=4-sqrt(13).
    # (2 + 2(1-t+t^2)/(3-t^2))*3 = 4+sqrt(13).
    def prod(p, q):
        a, b = p
        c, d = q
        return a*c+13*b*d, a*d+b*c
    s, t = prod((4, -1), (4, -1))
    test((s, t) == (8*4-3, -8))
    test((6*(4-4), 6) == prod((4, 1), (3-s, -t)))
    # Exact triangle/CN test including noncollinear branch points.
    def dist(i, j):
        n = 0
        while i != j:
            i, j = max(i, j)//2, min(i, j)
            n += 1
        return n
    checks6 = 0
    D = [[dist(i, j)**2 for j in range(8)] for i in range(8)]
    for A, B, C, D0, M, N in it.product(range(1, 8), repeat=6):
        l = D[A][C]+D[B][C]
        r = D[A][M]+D[B][N]
        u = D[C][M]+D[C][N]
        v = D[D0][M]+D[D0][N]
        goal = D[A][B]+3*D[C][D0]
        test(4*goal <= 6*l+3*r+10*u+12*v)
        test(71*goal <= 3*(30*l+20*r+59*u+71*v))
        checks6 += 1
    # d=2 slots in a three-base graph. Two independent formulas for roles.
    K, d, J = 64, 2, 64
    arcs = [(x, y) for x in range(3) for y in range(3) if x != y]
    tag = {(x, y): (3*x+7*y+1) % J for x, y in arcs}
    L = [{0} | {tag[x, y] for y in range(3) if x != y} for x in range(3)]
    def ok(f):
        return all((f[x] ^ tag[i, j]) not in L[x] and
                   all((f[x] ^ f[y] ^ tag[i, j] ^ t) not in L[y] for t in L[x])
                   for i, j in arcs for x, y in [(i, j), (j, i)])
    phi = next(f for f in it.product(range(J), repeat=3) if ok(f))
    attack('coincident-roles', ok, phi, (0, 0, 0))
    def bundle(pos):
        x, l, j = pos
        y = [y for y in range(3) if y != x][l % 2]
        return ((x, j ^ phi[x]), (y, j ^ phi[x] ^ tag[x, y]))
    def thick(pos):
        x, l, _ = pos
        return bool((l >> (1+x)) & 1)
    roles = [Counter() for _ in range(4)]
    for x, y in arcs:
        for j, l in it.product(range(J), range(K)):
            c = (x, l, j)
            e = (y, l ^ ((5*x+7*y+13) % K), j ^ tag[x, y])
            if thick(c) and thick(e):
                roles[0][(x, j, y)] += 1
                continue
            if thick(c):
                e, c = c, e
            A, B = bundle(c)
            roles[1][A+(B[0],)] += 1
            for idx in (0, 1):
                other = (e[0], e[2]) if thick(e) else bundle(e)[idx]
                test(len({A, B, other}) == 3)
                roles[idx+2][other] += 1
    for stat, (n, q) in zip(roles, [(6*J, 16), (6*J, 48), (3*J, 96), (3*J, 96)]):
        test(len(stat) == n and set(stat.values()) == {q})
    for b, m in it.product(range(81), range(1, 52)):
        t, r = divmod(b, m)
        test(4*m*((m-r)*t*t+r*(t+1)**2) <= 4*b*b+m*m)
        test(b*b <= 2*m*b+max(0, b-m)**2)
    attack('energy-vs-width', lambda x: x >= (1+3)**2, 2*(1+3**2), 1+3**2)
    # Exhaust all affine permutations of F4 and all binary low shears to F2.
    loads = ((0, 9), (1, 0), (6, 7), (4, 13))
    mu = Q(sum(map(sum, loads)), 8)
    a2 = Q(sum(x*x for row in loads for x in row), 8)
    def mul(a0, b0):
        c = (a0 if b0 & 1 else 0) ^ (a0 << 1 if b0 & 2 else 0)
        return c ^ 7 if c & 4 else c
    for t in (2, 4):
        vals = []
        for a0, b0, shear in it.product(range(1, 4), range(4), range(4)):
            v = 0
            for start in range(0, 4, t):
                for l in (0, 1):
                    group = [loads[mul(a0, i) ^ b0][l ^ ((shear & i).bit_count() & 1)] for i in range(start, start+t)]
                    v += (sum(group)-t*mu)**2
            vals.append(v)
        test(sum(vals) <= len(vals)*16*a2)
    attack('biased-shear', lambda s: all(sum((-1)**((g & m).bit_count()) for m in s) == 0 for g in (1, 2, 3)), range(4), [0, 1])
    test(2-250+max(100, 8) == -148 and -50+2*2 < -30)
    return dict(trees6=checks6, slots=K*6*J, affines=96, loads=[16, 48, 96])


def paths():
    def path(x, y):
        left, right = [], []
        while x != y:
            if x > y:
                left.append(x)
                x //= 2
            else:
                right.append(y)
                y //= 2
        return left+[x]+right[::-1]
    def dist(x, y):
        return len(path(x, y))-1
    cols = [v for v in (path(a, b) for a, b in it.permutations(range(1, 32), 2)) if len(v) == 3]
    def legal(x, y):
        return all(dist(i, j) <= 1 for i, j in zip(x, y))
    triples = 0
    for x, y in it.product(cols, repeat=2):
        if not legal(x, y):
            continue
        d = dist(x[1], y[1])
        step = [max(0, dist(x[1], e)-1) for e in (y[0], y[2])]
        test(sum(step) == d and min(step) == 0)
        if step[1]:
            test(x[1] == y[0] and y[1] == x[2])
            for z in cols:
                if legal(y, z) and dist(y[1], z[2]) > 1:
                    test(dist(x[1], z[1]) == 2)
                    triples += 1
    test(triples > 0)
    attack('lose-signed-end', lambda y: legal([1, 2, 4], y), [2, 4, 8], [8, 4, 2])
    # Uniform scalar Poincare to tree comparison. Use all nonempty subsets
    # of the seven-vertex binary tree and the tree centroid condition.
    for mask in range(1, 128):
        sites = [i for i in range(1, 8) if mask & (1 << (i-1))]
        n = len(sites)
        c = min(range(1, 8), key=lambda a: sum(dist(a, x) for x in sites))
        tags = {x: (path(c, x)+[None])[1] for x in sites}
        sizes = Counter(tags[x] for x in sites if x != c)
        test(all(2*r <= n for r in sizes.values()))
        pairs = list(it.product(sites, repeat=2))
        def sq(i, j):
            a, b = dist(i, c), dist(j, c)
            return (a-b)**2 if tags[i] == tags[j] else a*a+b*b
        test(all(sq(i, j) <= dist(i, j)**2 for i, j in pairs))
        test(sum(dist(i, j)**2 for i, j in pairs) <= 4*sum(sq(i, j) for i, j in pairs))
    # Local derivative and probe payment (T4344,4527,4580).
    def hinge(x):
        return max(x-1, 0)
    for i, j in it.product(range(26), repeat=2):
        x, y = Q(i, 12), Q(j, 12)
        div = hinge(y)**2-hinge(x)**2-2*hinge(x)*(y-x)
        test(div >= (hinge(y)-hinge(x))**2)
    attack('reverse-divergence', lambda s: hinge(0)**2-hinge(2)**2-s*2*hinge(2)*(0-2) >= 1, 1, -1)
    W, eps, kappa, small = 2**25, Q(1, 65536), Q(1, 16384), Q(1, 1200)
    # W is a binary log. N<18*2^W, T0=2^-2W. Avoid 2^(2^W).
    test(13 < kappa*W and kappa < small/10 and eps < kappa/2)
    attack('no-probe-slack', lambda e: 2**int(e*W) > 64*18*W**4, eps, Q(0))
    test(32*(Q(1, 4)-Q(1, 100)) > 2)
    test(12*2+1 == 25 and 25 < 100 < 2**13 // 32)
    attack('forget-doubling', lambda r: 2*100*16 < r, 8192, 2048)
    # Sorted cap assignment to equal-size groups.
    for a in it.product(range(4), repeat=6):
        x = sorted(a, reverse=True)
        for r in (2, 3):
            test(max(sum(x[j::r]) for j in range(r)) <= max(x)+Q(sum(x), r))
    # Histogram expansion and deterministic radix padding.
    ids = list(it.permutations(range(5)))
    for p in ids:
        active = list(p[:3])
        good = sorted(set(range(5))-set(active))
        test(sum(list(z) == sorted(z) for z in it.permutations(good)) == 1)
        test(sorted(p, key=lambda i: i % 2) == [i for j in range(2) for i in p if i % 2 == j])
    attack('noncanonical-suffix', lambda p: sorted(p) == list(range(5)) and p[3:] == sorted(p[3:]), [2, 1, 4, 0, 3], [2, 1, 4, 3, 0])
    attack('histogram-as-word', lambda n: n == len(set(it.permutations('AAB'))), 3, 1)
    attack('tag-collision', lambda p: sorted(p) == list(range(3)), [2, 1, 0], [2, 1, 1])
    attack('controller-dedup', lambda s: s == sum(2**j * w for j, w in [(2, 1), (2, 1), (1, -1)]), 6, 2)
    attack('selector-closing', lambda y: y == (10-7)+(7-9), 1, 3)
    test(1+100+100 < 1000 and 30-1 > 21 and 20-1 > 18)
    test((Q(1, 256)+Q(1, 512)) < Q(1, 128))
    # L=L0*q, q=16 and k=1, no transverse excess. Unit rail length 2.
    events = [3*j for j in (-4, -1, 1, 2, 7)]
    connectors = sum(b-a for a, b in zip([-64]+[x+1 for x in events], [x-1 for x in events]+[64]))
    attack('catalyst-double-count', lambda c: c + 2*len(events) == 128, connectors, 128)
    return dict(segments=len(cols), forward_triples=triples, cap_tests=2*4**6)


def parity():
    # Binary parity on the abstract lattice of H1699. Project to the plane
    # only for the sweep and cut. External locations can then coincide.
    families = [([(0, 0)], [3]), ([(0, 0), (1, 0)], [2, 3]),
                ([(0, 0), (1, 0), (0, 1)], [2, 2, 1]),
                ([(0, 0), (1, 0), (0, 1), (1, 1)], [1, 1, 1, 1])]
    sweeps = 0
    for pts, sides in families:
        m = len(pts)
        box = list(it.product(*(range(n) for n in sides)))
        def shift(y, j, d):
            return tuple(a+d*(i == j) for i, a in enumerate(y))
        nodes = sorted({shift(x, i, 1) for x in box for i in range(m)})
        inputs = [(x, i) for x in nodes for i in range(m) if shift(x, i, -1) not in box]
        dim = len(box)+len(inputs)-len(nodes)
        idx = {port: 1 << j for j, port in enumerate(inputs)}
        eq = []
        for x in nodes:
            row = [0]*len(box)
            b = 0
            for i in range(m):
                if (x, i) in idx:
                    b ^= idx[x, i]
                else:
                    row[box.index(shift(x, i, -1))] ^= 1
            eq.append((row, b))
        code = []
        for internal in range(1 << len(box)):
            bits = [(internal >> i) & 1 for i in range(len(box))]
            constants = [sum(a*b for a, b in zip(row, bits)) % 2 for row, _ in eq]
            # At distinct checks the external variables are disjoint.
            choices = []
            for (_, mask), value in zip(eq, constants):
                u = [1 << j for j in range(len(inputs)) if mask >> j & 1]
                choices.append([sum(v) for q in range(value, len(u)+1, 2) for v in it.combinations(u, q)])
            code.extend(map(sum, it.product(*choices)))
        test(len(code) == len(set(code)) == 1 << dim)
        test(sum(m-1-sum((x, i) not in idx for i in range(m)) for x in nodes) == dim-len(box))
        for g in [(2, 1), (-1, 3), (-2, -1), (1, -3)]:
            u = [sum(a*b for a, b in zip(g, p)) for p in pts]
            level = lambda x: sum(a*b for a, b in zip(u, x))
            def incoming(sign):
                top = max(range(m), key=lambda i: sign*u[i])
                return sum(v for (x, i), v in idx.items() if i != top)
            plus, minus = incoming(1), incoming(-1)
            for mask in [plus, minus]:
                test(mask.bit_count() == dim and len({a & mask for a in code}) == len(code))
            def weight(mask):
                return sum(level(x) for (x, i), v in idx.items() if mask & v)
            test(weight(plus)-weight(minus) == len(box)*(max(u)-min(u)))
            for cut in {level(x) for x in nodes}:
                hi = sum(v for (x, _), v in idx.items() if level(x) > cut)
                n = sum(level(x)+min(u) <= cut < level(x)+max(u) for x in box)
                test((hi & plus).bit_count()-(hi & minus).bit_count() == n)
                test(len({a & hi for a in code})*len({a & ~hi for a in code}) == len(code)*(1 << n))
            sweeps += 1
    # All flips, signs and boundary strings on a ternary check with 2 internal ports.
    f = (1, 3, -2, 5)
    def e2(mode):
        energy = 0
        for flips, signs, out in it.product(range(4), range(4), range(2)):
            y = sum(x*(-1)**((v & signs).bit_count() if mode else 0)
                    for v, x in enumerate(f) if ((v ^ flips).bit_count()+out) % 2 == 0)
            energy += y*y
        return Q(energy, 16)
    attack('flips-without-signs', lambda mode: e2(mode) == sum(x*x for x in f), True, False)
    attack('boundary-is-interior', lambda exponent: 2**exponent == e2(True)/sum(x*x for x in f), 0, 1)
    attack('arch-norm-vs-square', lambda c: 2*c == 1, Q(1, 2), 1)
    attack('missing-singleton', lambda v: v == 1, sum(1 for x in range(2) if x == 0), 2)
    # Check the two degenerations for the copying inequality (N ew 47ff).
    survivors = []
    for h, g, v, w, z in it.product(range(4), repeat=5):
        if g != h+w+z-2*v:
            continue
        first = g*g-h*h-2*h*(w+z-2*v)
        test(first == (g-h)**2)
        if first:
            continue
        test(w*w+z*z-2*v*v == (w-v)**2+(z-v)**2)
        if w*w+z*z == 2*v*v:
            survivors.append((h, g, v, w, z))
    test(survivors == [(h, h, v, v, v) for h, v in it.product(range(4), repeat=2)])
    # H1042 squared CAT bound. Exact equality on the real line.
    for J, a in it.product(range(8, 58), range(-3, 4)):
        delta, w, x = Q(1, 4), 2, Q(a, 10)
        y, z, t = delta*w, x+Q(w, J), 1/(J*delta)
        f0 = abs(y-x)
        D = J*(f0-abs(y-z))
        test(J*J*(z-(1-t)*x-t*y)**2 == (1-t)*w*w-2*f0*D/delta+t*D*D+f0*f0/delta**2)
    # Same seed coarsening matters. Two short matchings may connect the full interval.
    small = [{2*i, 2*i+1} for i in range(5)]
    shifted = [{(2*i+1) % 10, (2*i+2) % 10} for i in range(5)]
    attack('crossed-seeds', lambda blocks: all(any(pair <= b for b in blocks) for pair in small), small, shifted)
    test(len({tuple(sum(a[j:j+3]) for j in range(0, 12, 3)) for a in it.product(range(2), repeat=12)}) == 4**4)
    # Gradient mixtures: neither point meets both inequalities, the half mix does.
    attack('one-maximizer-for-all', lambda p: min(2*p-1, 1-2*p) >= 0, Q(1, 2), 1)
    return dict(sweeps=sweeps, rms2=int(e2(True)), copy_survivors=len(survivors))


def invariants(cols):
    g = math.gcd(*(x for pair in cols for x in pair))
    minors = [a*d-b*c for (a, b), (c, d) in it.combinations(cols, 2)]
    D = math.gcd(*minors)
    test(D > 0 and D % (g*g) == 0)
    f = sum(x*x+y*y for x, y in cols)
    G = sum(m*m for m in minors)
    test(G == sum(x*x for x, y in cols)*sum(y*y for x, y in cols)-sum(x*y for x, y in cols)**2)
    return g, D, f, G


def local():
    g, D, f, G = invariants(FRAME)
    test((g, D, f, G) == (1, 10, 7692808, 11429720654800))
    g2, D2, f2, G2 = invariants([(32*x, 32*y) for x, y in FRAME])
    test((g2, D2, f2, G2) == (32, 10240, f*32**2, G*32**4))
    test(D2*g*g == D*g2*g2 and G2*f*f == G*f2*f2)
    attack('gap-detects-index', lambda d: d == D2, D*32**2, D)
    attack('content-is-smith', lambda d: d*g2 == D2, 320, 32)
    for d in range(2, 9):
        m = 2**(d-1)
        signs = [(1,)+row for row in it.product((-1, 1), repeat=d-1)]
        padded = eye(d)+signs
        for i, j in it.product(range(d), repeat=2):
            test(sum(v[i]*v[j] for v in padded) == (m+1)*int(i == j))
        test([sum(v[j] for v in [padded[0]]+signs) for j in range(d)] == [(m+1)]+[0]*(d-1))
        for k in (1, 2, 3):
            test(sum(x[0] for x in signs)**k < (m+1)**k)
    attack('padding-integral', lambda q: q >= 1, 1, Q(1, 33))
    attack('lose-support', lambda s: s*Q(1, 33**3) >= 1, 33**3, 33**3-1)
    # Rank-two integer matrices, raw height. Distance 1, lambda 2.
    # exp P_inf = f + 2 sqrt(G). exp P_p / exp H = (p^-2e+p^-2f)/2.
    # For a nonzero determinant its contributions are at least 1/|det| in product.
    cases = 0
    for a, b, c, d in it.product(range(-4, 5), repeat=4):
        if not (a*d-b*c):
            continue
        g, D, f, G = invariants([(a, b), (c, d)])
        test(G == D*D and f >= 2*D)
        n, prod = D, Q(1)
        for p in range(2, D+1):
            if n % p:
                continue
            r, s = 1, 1
            while n % p == 0:
                n //= p
                if g % (p*r) == 0:
                    r *= p
                else:
                    s *= p
            test(s % r == 0)
            factor = Q(1, 2*r*r)+Q(1, 2*s*s)
            test(Q(1, r*s) <= factor <= Q(1, r*r))
            prod *= factor
        test(n == 1 and D*prod >= 1 and (f+2*D)*prod >= 2)
        cases += 1
    attack('diagonal-only', lambda D: D == invariants([(2, 2), (2, 6)])[1], 8, 12)
    attack('oblique-is-contractive', lambda t: 1+t*t <= 1, 0, 1)
    attack('p-adic-oblique', lambda t: t.denominator % 2 != 0, Q(3), Q(1, 2))
    # OA-05 isolated factor, OA-09 two independent tangent directions.
    r, p = 67121, 463297
    c = r**16+16
    test(all(p % d for d in range(2, math.isqrt(p)+1)))
    test(c % p**2 == 0 and c % p**3 != 0 and p**128 > c**9)
    attack('OA05-order', lambda v: c % p**v == 0 and c % p**(v+1) != 0, 2, 1)
    test(all(min(u, v) in {u, v} for u, v in it.product(range(9), repeat=2)))
    attack('OA09-one-generator', lambda r: rank(eye(2)) <= r, 2, 1)
    return dict(frame_index=[10, 10240], smith=cases, oa05=p)


def thresholds():
    # Covering the log intervals for the required height obstruction.
    # y=2^(12n+90). ln(3(n+1)) <= 3(n+1) < y, by induction.
    test(3 < 2**90 and 2 < 2**12)
    test(2**17 > 20011)
    # A scalar lower bound check for T16.4 and the selected-only variant.
    # ell=log2(1/g) >= 2. 1+log2(e/a) <= 15+ell+log2(u+ell).
    samples = 0
    for ell, u in it.product(range(2, 161), (1, 2, 7, 64, 101, 8192)):
        g = Q(1, 2**ell)
        D = ell+u
        a = g/(4096*D)
        test(2*a*(u+g) <= g/2)
        test(2*a*(15+ell+(D-1).bit_length()) <= g/100)
        budget = 24/a
        test(a*budget/3-5-1 >= 2)
        test(3-2*a*budget/3 <= -13)
        if u == 1 and ell >= 12:
            test(budget <= 1/g**4)
        samples += 1
    attack('too-small-cover', lambda q: q/3-5 > 1, Q(24), Q(18))
    attack('tail-after-multiplier', lambda q: 3-2*q/3 < 0, Q(24), Q(4))
    attack('zero-saving', lambda z: 2*z*(1+Q(1, 8)) <= Q(1, 16), Q(1, 64), Q(1, 16))
    attack('forget-embedding-weight', lambda rho: rho*96 >= 24, Q(1, 4), Q(1, 8))
    # Small signed Laurent interpolation recovered from full specializations.
    lo, hi, cut = -5, 4, -2
    co = {i: (-1)**(i+7)*(i+8) for i in range(lo, hi+1)}
    nodes = range(1, hi-lo+2)
    V = [sum(co[i]*Q(x)**i for i in co) for x in nodes]
    total = 0
    for i, y in zip(nodes, V):
        poly = [Q(1)]
        for j in nodes:
            if j == i:
                continue
            poly = [((poly[k-1] if k else 0)-(poly[k]*j if k < len(poly) else 0))/(i-j)
                    for k in range(len(poly)+1)]
        total += y*i**(-lo)*sum(b*Q(2)**(k+lo) for k, b in enumerate(poly) if k+lo >= cut)
    test(total == sum(Q(2)**i*co[i] for i in co if i >= cut))
    attack('drop-truncation', lambda t: t == total, total, V[1])
    # Symbolic comparison on the logarithms. T3(x) has log-log < 2^x.
    # 3(n+1) ln(T3(x)), x=12n+90, is the height of the obstruction.
    for n in it.chain(range(2001), (10**6, 10**30)):
        N, x = n+2, 12*n+90
        beta = Q(3, 2*N)
        test(Q(1, 4) <= 1-beta < 1 and 3*(n+1)*(1-Q(N, n+1)*(1-beta)) == Q(3, 2))
        test(8000*N > 3*(x+1) and 3*(n+1) < 2**(10+(n+1).bit_length()))
        test(200*8000*N > 3*(x+1))
        test(64000*(n+3) > x and 10**15*N > x)
        # An explicit improved four-tier ceiling, s <= 2^(6000N).
        # ln 2 > 2/3, so exp(4000N) < 2^(6000N).
        test(300*6000*N+17 <= 1800009*N)
    def tiny(k):
        for _ in range(3):
            k = 1 << k
        return k
    attack('tower-base-shift', lambda k: tiny(k) == 16, 1, 0)
    attack('eta-shift', lambda k: Q(1, k) == Q(1, 8)/(1+2*Q(1, 8)), 10, 9)
    attack('natural-radical', lambda x: x == math.prod(p for p in (2, 3, 5) if 72 % p == 0), 6, 72)
    attack('ln-two-rounding', lambda x: x < 2*(Q(1, 3)+Q(1, 81)), Q(2, 3), Q(7, 10))
    # V8110-8227 requires distinct primes with log <= Hobs exp(-399X).
    # Integral count alone forces Hobs >= 901X exp(399X) for this list.
    def count_fits(x, log_cap, count_exponent):
        return log_cap >= x*count_exponent
    attack('helper-label-count', lambda cap: count_fits(7, cap, 901), 6307, 6306)
    # Exact small version of the grouped-contact loss (V7947-7952).
    for E in [2, 3, 5, 17, 1000]:
        for v in range(1, 8*E+1):
            j = max(1, v//E)
            e = v//j
            lost = v-1-j*(e-1)
            test(1 <= e <= 2*E and (lost == 0 if j == 1 else 0 <= lost*E <= 2*v))
    return dict(transfer=samples, heights=2003, upper_coefficient=1800009)


def exterior():
    # Arbitrary rank specialization of H(3). Start with Smith factors,
    # scramble both bases by integral transvections, and compute the compound
    # matrix independently. Include a kernel and a cokernel over the field.
    def det(a):
        if len(a) == 0:
            return 1
        return sum((-1)**j * x * det([row[:j]+row[j+1:] for row in a[1:]])
                   for j, x in enumerate(a[0]) if x)
    def scramble(a, seed):
        n = len(a)
        for i in range(3*n):
            j = i % n
            k = (j + 1 + (i+seed) % (n-1)) % n
            c = (1 + (i+seed) % 3)*(-1)**(i+seed)
            a[j] = [x+c*y for x, y in zip(a[j], a[k])]
        return list(map(list, zip(*a)))
    cases = 0
    for r in range(1, 7):
        for seed in range(4):
            num = r+1
            val = [[(i+seed) // 2, (i+2*seed) // 3, i // 3] for i in range(r)]
            ds = [2**a * 3**b * 5**c for a, b, c in val]
            vals = ds+[0]
            a = [[int(i == j)*vals[i] for j in range(num+1)] for i in range(num)]
            a = scramble(scramble(a, seed), seed+1)
            test(rank(a) == r)
            minors = [det([[row[j] for j in columns] for row in a[:i]+a[i+1:]])
                      for i in range(num) for columns in it.combinations(range(num+1), r)]
            index = math.gcd(*minors)
            test(index == math.prod(ds))
            test(math.gcd(*it.chain.from_iterable(a)) == ds[0])
            sq = sum(b*b for b in minors)
            f = sum(b*b for b in it.chain.from_iterable(a))
            test(index**2 <= sq and r**r*sq <= f**r)
            # d=1, lambda=2. Finite-place products after subtracting H.
            factor = Q(1)
            for j, p in enumerate((2, 3, 5)):
                x = [Q(1, p**(2*v[j])) for v in val]
                avg = sum(x)/r
                test(math.prod(x) <= avg**r and avg <= max(x))
                factor *= avg
            test(factor**r*index**2 >= 1)
            test(factor**r*sq >= 1)
            # A common multiplier cancels out of both projective ratios.
            for scalar in (2, 9, 35):
                test(Q((f*scalar**2)**r, sq*scalar**(2*r)) == Q(f**r, sq))
                test(Q(sq*scalar**(2*r), (index*scalar**r)**2) == Q(sq, index**2))
            cases += 1
    # 2 x 3, primitive, one Smith factor 2. Top minors (2, 2, -2).
    m = [2, 2, -2]
    attack('one-minor-as-volume', lambda y: sum(x*x for x in m) == y, 12, 4)
    attack('forget-exterior-degree', lambda y: math.gcd(*[x*3**2 for x in m]) == y, 18, 6)
    attack('local-normalization', lambda y: y**2 >= Q(1, 4) and y <= 1, Q(5, 8), Q(1, 4))
    # Trace budget after dimension, error and number-of-term charges.
    # Use logs, bounding log(2) by one where that only enlarges costs.
    for J in range(500, 1501):
        h = 5*J
        test(J*J >= 100*h)
        test(2*(10*J*J-J*J-2-3*J*J) > J*J//100 + 1)
        test(2*h < 3*J*J)
        test(2**(J.bit_length()) > J)
    # A test of the two-bin envelope using integer log comparisons.
    # For A=e^(4000N), upper endpoint coefficient of the penultimate
    # bin is >= 1/((N-1)*A*log A). The log denominator is <3 log A.
    for N in range(2, 4097):
        y = 4000*N
        test(N-1 < y and 3*y < 1000*(1+y-1))
        test(10 + 20000 < 2**(9*N)-1)
        test(3*(N-1)*4 < 2**(12*(N-2)+90))
    # A rational micro-model of the last two bins. Replace log A by
    # an ordered list of rational breakpoints and F by rapidly growing
    # exact integers. One cannot just select the final bin.
    def bins(z):
        return [Q(z-j, j)*2**(j*j) for j in range(1, math.ceil(z))]
    for z in (Q(600000001, 100000000), Q(699, 100)):
        b = bins(z)
        test(max(b) == max(b[-2:]))
    attack('last-bin-only', lambda j: bins(Q(600000001, 100000000))[j] ==
           max(bins(Q(600000001, 100000000))), -2, -1)
    attack('penultimate-only', lambda j: bins(Q(699, 100))[j] ==
           max(bins(Q(699, 100))), -1, -2)
    attack('allow-two-large-lifts', lambda m: (52-m)*Q(1, 10) > 5*m, 1, 2)
    # The exponent gap comes from X^1000/X^995 = H^(1/200).
    attack('height-separation-exponent', lambda j: (1000-995)*j == 1000, 200, 5)
    return dict(rectangular=cases, lift_tests=1001, bin_limits=4095)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--selftest', action='store_true')
    ap.add_argument('--checkpoint', type=Path)
    ap.add_argument('--resume', action='store_true')
    ap.add_argument('--math-root', type=Path)
    ap.add_argument('--si-root', type=Path)
    args = ap.parse_args()
    if args.resume and args.checkpoint is None:
        ap.error('--resume needs --checkpoint')
    inventory = pins(args)
    code = SHA(Path(__file__).read_bytes())
    print('source', code, 'pins', json.dumps(inventory, sort_keys=True), flush=True)
    if args.checkpoint:
        args.checkpoint.mkdir(parents=True, exist_ok=True)
    summary = {}
    for func in (terminals, exact_trace, energy, paths, parity, local, thresholds, exterior):
        name = func.__name__
        path = args.checkpoint / (code+'-'+name+'.json') if args.checkpoint else None
        if path and args.resume and path.exists():
            package = json.loads(path.read_bytes())
            row = package['row']
            test(SHA(dump(row)) == package['sha256'] and row['code'] == code and row['suite'] == name)
        else:
            before, index = checks, len(rejects)
            info = func()
            row = dict(code=code, suite=name, result=info, checks=checks-before, rejected=rejects[index:])
            if path:
                with path.open('xb') as stream:
                    stream.write(dump(dict(row=row, sha256=SHA(dump(row))))+b'\n')
        print(name, json.dumps(row['result'], sort_keys=True), 'checks', row['checks'], 'rejected', ','.join(row['rejected']), flush=True)
        summary[name] = row
    names = [item for row in summary.values() for item in row['rejected']]
    test(len(names) == len(set(names)) and len(names) >= 30)
    print('PASS', len(summary), 'suites', sum(item['checks'] for item in summary.values()),
          'checks', len(names), 'mutations rejected', SHA(dump(summary)))


if __name__ == '__main__':
    main()
