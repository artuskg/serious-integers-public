#!/usr/bin/env python3
"""Exact R11 tests. Python 3.10+. No source execution, no network, no floats.

--selftest works offline. A source-bound run also takes --si-root, --imports
(the directory containing MANIFEST.json), --math-root and --gp. Receipts under
--checkpoint are local trusted data. Repeat with --resume for identical output.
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
from fractions import Fraction as F
from pathlib import Path

COMMIT = '0a7d702ba75db81ba09de7600adeefcd637588c1'
MANIFEST = '723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92'
ARCHIVE = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
MEMBERS = dict(Rationals='3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af',
               Fields='6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9',
               Relative='1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185')
V = 'preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex'
VHASH = 'b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a'
names = ('EffectiveABC', 'SharpHigherABC', 'Schanuel', 'EffectiveVojta', 'UnboundedVojta')
checks = 0
mutations = []


def sha(x):
    return hashlib.sha256(x).hexdigest()


def serial(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':')).encode()


def test(ok, label='invariant'):
    global checks
    checks += 1
    if not ok:
        raise AssertionError(label)


def mutate(name, rule, clean, wrong):
    test(rule(clean), 'baseline '+name)
    test(not rule(wrong), 'survived '+name)
    test(name not in mutations)
    mutations.append(name)


def custody(args):
    out = {}
    if args.si_root:
        p = args.si_root / 'attacks/wave-15r/statements_only.tar'
        test(sha(p.read_bytes()) == ARCHIVE)
        with tarfile.open(p) as tf:
            files = [m for m in tf if m.name.endswith('.lean')]
            test(len(files) == 41)
            for nm, digest in MEMBERS.items():
                f = 'AbcInequality'+nm+'.lean'
                z, = [m for m in files if m.name.endswith('/'+f)]
                raw = tf.extractfile(z).read()
                test(sha(raw) == digest)
                test(raw == (args.si_root/'statements_only/statements_only'/f).read_bytes())
        out['archive'] = ARCHIVE
    if args.imports:
        raw = (args.imports/'MANIFEST.json').read_bytes()
        test(sha(raw) == MANIFEST)
        entries = json.loads(raw)['files']
        for nm in ['ComparatorChallenges/'+j+'.lean' for j in names]+['docs/383.md']:
            key = 'openai_math_0a7d702b/'+nm
            buf = (args.imports/key).read_bytes()
            test(sha(buf) == entries[key]['sha256'] and len(buf) == entries[key]['bytes'])
        out['manifest'] = MANIFEST
    if args.math_root:
        def blob(loc):
            return subprocess.check_output(['git', '-C', str(args.math_root), 'show', COMMIT+':'+loc],
                                           env=dict(os.environ, GIT_NO_LAZY_FETCH='1'))
        test(sha(blob(V)) == VHASH)
        if args.imports:
            for nm in names:
                rel = 'ComparatorChallenges/'+nm+'.lean'
                test(blob('lean/'+rel) == (args.imports/'openai_math_0a7d702b'/rel).read_bytes())
        out['commit'] = COMMIT
    return out


class P(tuple):
    """Dense ascending integral coefficients."""
    def __new__(cls, v):
        z = list(v) if not isinstance(v, int) else [v]
        while len(z) > 1 and not z[-1]:
            z.pop()
        return super().__new__(cls, z or [0])

    def __add__(self, v):
        return P(a+b for a, b in it.zip_longest(self, P(v), fillvalue=0))

    __radd__ = __add__

    def __neg__(self):
        return P(-a for a in self)

    def __sub__(self, v):
        return self+-P(v)

    def __rsub__(self, v):
        return P(v)+-self

    def __mul__(self, v):
        v = P(v)
        z = [0]*(len(self)+len(v)-1)
        for i, a in enumerate(self):
            for j, b in enumerate(v):
                z[i+j] += a*b
        return P(z)

    __rmul__ = __mul__

    def __pow__(self, e):
        a = P(1)
        for _ in range(e):
            a *= self
        return a

    def __call__(self, x):
        a = 0
        for c in reversed(self):
            a = a*x+c
        return a

    def form(self, u, v):
        return sum(a*u**i*v**(len(self)-1-i) for i, a in enumerate(self))

    def exact(self, v):
        z = list(self)
        q = [0]*(len(self)-len(v)+1)
        for i in reversed(range(len(q))):
            val, rem = divmod(z[len(v)-1+i], v[-1])
            test(not rem)
            q[i] = val
            for j, b in enumerate(v):
                z[i+j] -= val*b
        test(not any(z))
        return P(q)

    def sqfree(self, p):
        if self[-1] % p == 0:
            return False
        a, b = self, P(i*c % p for i, c in enumerate(self) if i)
        while b != (0,):
            while len(a) >= len(b) and a != (0,):
                c = a[-1]*pow(b[-1], -1, p) % p
                a = P(i % p for i in a-c*b*P([0]*(len(a)-len(b))+[1]))
            a, b = b, a
        return len(a) == 1


t = P([0, 1])
K = t*t-t+1
U, V0 = K**3, (t*(t-1))**2
M = (t+1)*(t-2)*(2*t-1)
quads = [(16, -288856, -1685159), (16, -52504, 389017),
         (16, -23224, -12167), (400, 1256, 2197)]
quartic = P([13997521, -9640064, 4976160, -822272, 73984])
base = (4*t-125)*(36*t-343)*quartic*math.prod(P([c, b, a]) for a, b, c in quads)
Z = t*(4*t-27)*base
S = (t-1)*K*M*base.form(U, V0)
D0 = (t**8-256)*(t-1)*(2*t-1)
branches = []
for f, b, e in [(2*t-1, -16*t*(t-1), 1-4*t*(t-1)), (t-2, 16*t*t*(t-1), t*t+4*(t-1))]:
    a = -f**4
    branches.append((a, b, e))
    D0 *= e*(-a-8*b)*(a+2*b)*(a-4*b)
lead = 34910031052800
credit = 2**29*3*5*17


def quotient():
    for a, b, e in branches:
        test(a-b == -e**2)
        test((a-b)**2*(a+8*b)+27*a*b**2 == (a+2*b)**3)
        test((a-b)*(a+8*b)**2-27*a*a*b == (a-4*b)**3)
    test(4*U-27*V0 == M**2)
    test(U(1-t) == U and V0(1-t) == V0)
    test(U.form(1, t) == U and t**2*V0.form(1, t) == V0)
    test(Z.form(U, V0)*V0 == (t*S)*K**2*M*t*(t-1))
    test([len(f) for f in (D0, S, Z)] == [39, 91, 17])
    test((t*D0).sqfree(13) and Z.sqfree(31) and (t*S).sqfree(31))
    # All non-branch target marks have at least one original preimage.
    f0, f1 = branches
    prod = lambda k: (f0[0]+k*f0[1])*(f1[0]+k*f1[1])
    pre = [f0[2]*f1[2], t+2, t**4+16, prod(8), prod(-4), prod(2), t*t+4]
    factors = [4*t-125, 36*t-343, quartic]+[P([c, b, a]) for a, b, c in quads]
    for factor, src in zip(factors, pre):
        rem = factor.form(U, V0)
        test(rem.exact(src)*src == rem)
        test(rem.sqfree(31))
    E = S.exact(D0)
    test(len(E) == 53 and E*D0 == S)
    test(S[-1] == lead and D0[-1] == -32768 and lead == credit*255)
    test(min(S(t+256)) > 0 and min((lead*K**45-S)(t+256)) > 0)
    test(max(D0(t+256)) < 0 and min((32768*K**19+D0)(t+256)) > 0)
    test(all(c % 2**29 == 0 for c in E(16*t+1)))
    test(E(1) % 2**30 == 2**29)
    for p in (2, 3, 5, 17):
        for r in range(p):
            if p != 2 or r:
                test(r*D0(r**4) % p == E(r**4) % p == 0)
    g = math.gcd(*(E(r**4) for r in range(5, 18, 2)))
    test(g == credit)
    for r in range(5, 305, 2):
        x = r**4
        y, v = U(x), V0(x)
        test(math.gcd(y, v) == 1)
        test(v*Z.form(y, v) == x*S(x)*K(x)**2*M(x)*x*(x-1))
        test(0 < S(x) < lead*K(x)**45 and E(x) % credit == 0)
        test(all(math.gcd(a(x), b(x)) == 1 and b(x) % 3 == 0 and a(x) % 6 in (1, 5)
                 for a, b, _ in branches))
    test(sum(F(6**i, math.factorial(i)) for i in range(8)) > 255)
    test(F(11, 4)**5 < 255)
    mutate('forgot-zero-branch', lambda z: z(0) == 0, Z, Z.exact(t))
    mutate('double-t-minus-2', lambda p: p.sqfree(13), t*D0, t*D0*(t-2))
    mutate('wrong-cubic-sign', lambda c: 4*U+c*V0 == M**2, -27, 27)
    mutate('lost-infinity', lambda b: b % 7 == 0, V0(7), U(7))
    mutate('ramified-extra', lambda p: p == S, D0*E, D0*E*K)
    mutate('missed-quotient-normalization', lambda n: n == lead//credit, 255, 1)
    mutate('one-extra-dyadic-bit', lambda n: g % n == 0, credit, 2*credit)
    mutate('expansion-domain', lambda a: min(S(t+a)) >= 0, 256, 81)
    mutate('reuse-1/16', lambda e: 1+24*e <= F(17, 16), F(1, 384), F(1, 16))
    mutate('reuse-1/64', lambda e: 1+24*e <= F(17, 16), F(1, 384), F(1, 64))
    mutate('omit-third-factor', lambda a: a == 17, len(Z), len(Z)-1)
    mutate('take-constant-minus-five', lambda n: F(11, 4)**n >= 255, 6, 5)
    return dict(degrees=[154, 40, 17], pulled=362, extra=52, fixed=g, odd_starts=150)


def prim(v):
    g = math.gcd(*v)
    if not g:
        return (0, 0, 0)
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(i//g for i in v)


def cross(x, y):
    return prim(tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def involutions():
    marks = [(1, 0), (0, 1), (27, 4), (125, 4), (343, 36)]
    rows = {str((i, j)): prim((a*d+b*c, b*d, -a*c)) for i, (a, b) in enumerate(marks)
            for j, (c, d) in enumerate(marks) if i <= j}
    for (a, b, c), m in zip(quads, [2, 3, 6, -1]):
        delta = b*b-4*a*c
        test(m*math.isqrt(delta//m)**2 == delta)
        rows[str(b)] = prim((-b, a, -c))
        rows['F'+str(b)] = prim((0, a, c))
        rows['G'+str(b)] = prim((2*a, 0, b))
        test(cross(rows['F'+str(b)], rows['G'+str(b)]) == prim((-b, -2*c, 2*a)))
    a, b, c, d, q = 3212, 1425, 3855, 1263, 1156
    re = a-q*t
    poly = (re**2+2*b*b+c*c+2*d*d)**2-2*(2*b*re+2*c*d)**2
    test(poly*quartic[-1] == quartic*q**4)
    for j, (r, s) in enumerate([(-1, 1), (1, -1), (-1, -1)]):
        rows['Q'+str(j)] = prim((2*a*q, q*q, -(a*a+r*2*b*b-s*c*c-r*s*2*d*d)))
        if r == 1:
            row = (2*b*q, 0, -2*(a*b-c*d*s))
        if s == 1:
            row = (2*c*q, 0, -2*(a*c+2*r*b*d))
        if r*s == 1:
            row = (2*d*q, 0, -2*(a*d+r*b*c))
        rows['R'+str(j)] = prim(row)
    test(len(set(rows.values())) == len(rows) == 33)

    def grade(v):
        A, B, C = v
        if A*A+B*C == 0:
            return -1
        hit = {name for name, row in rows.items() if not dot(v, row)}
        points = sum(name[0] not in 'FGQR' for name in hit)
        return points+2*sum(1 for name in hit if name[0] in 'FQ'
                            and ('G' if name[0] == 'F' else 'R')+name[1:] in hit)
    pairs = {cross(i, j) for i, j in it.combinations(rows.values(), 2)}
    counts = Counter(grade(v) for v in pairs)
    test(counts == {-1: 5, 0: 54, 1: 221, 2: 128})
    mutate('quartic-truncate', lambda poly: poly[-1] == q**4, poly, P(poly[:-1]))
    mutate('loss-of-i', lambda m: m < 0, -1, 1)
    mutate('fixed-vs-swapped', lambda v: grade(v) == 2,
           cross(rows['F1256'], rows['G1256']), (0, 0, 1))
    mutate('count-all-lines', lambda n: n == len(pairs), 408, math.comb(33, 2))
    mutate('rank-one-involution', lambda v: grade(v) >= 0, (1, 0, 0), (1, 1, -1))
    mutate('degree-16-by-two-pairs', lambda d: d == 17+2-max(counts), 17, 16)
    return dict(lines=len(rows), crossings=len(pairs), scores=sorted(counts.items()))


def action():
    # Exhaust every permutation on complete uniform hypergraphs up to size 7.
    # Then pass through transitive cyclic, dihedral and block-orbit examples.
    examples = 0
    def profile(edges, permutations):
        nonlocal examples
        n = len(permutations[0])
        signatures = [tuple(i for i, a in enumerate(edges) if j in a) for j in range(n)]
        q = {s: j for j, s in enumerate(sorted(set(signatures)))}
        color = [q[s] for s in signatures]
        sizes = set(Counter(color).values())
        test(len(sizes) == 1)
        c, = sizes
        z = len(edges[0])//c
        test(len(q) <= z*len(edges))
        reduced = {frozenset(color[j] for j in a) for a in edges}
        test(len(reduced) == len(edges) and all(len(a) == z for a in reduced))
        for i, j in it.permutations(range(len(q)), 2):
            inc = [e for e in reduced if i in e]
            test(z*sum(j not in e for e in inc) >= len(inc))
        for g in permutations:
            f = {color[i]: color[g[i]] for i in range(n)}
            test(all(color[g[i]] == f[color[i]] for i in range(n)))
            img = [frozenset(f[j] for j in e) for e in reduced]
            test(set(img) == reduced)
            mv = sum(f[j] != j for j in f)
            me = sum(a != b for a, b in zip(reduced, img))
            test(mv*len(edges) <= z*me*len(q))
            examples += 1
        return c, z

    for n in range(2, 8):
        perms = list(it.permutations(range(n)))
        for s in range(1, n+1):
            c, z = profile(list(it.combinations(range(n), s)), perms)
            test((c, z) == ((n, 1) if s == n else (1, s)))
    for n in range(3, 12):
        for c in [1, 2, 3]:
            edges = [tuple(i*c+j for i in [v, (v+1) % n] for j in range(c)) for v in range(n)]
            perms = [tuple(((a*i+b) % n)*c+(j+u*(i == 0)) % c for i in range(n) for j in range(c))
                     for a, b, u in it.product([-1, 1], range(n), range(c))]
            test(profile(edges, perms) == (c, 2))
    for r in range(2, 100):
        for c in range(1, r):
            if r % c == 0:
                z = r//c
                test((math.factorial(r+3)//math.factorial(c+3))**160 > z**2)
                test(36*(2*r**3)**2 < (math.factorial(r+3)//math.factorial(c+3))**160)
    for p in [2, 3, 5, 7, 17]:
        for e, f, wild in it.product(range(1, 10), range(1, 6), range(5)):
            for contact in (0, 1):
                old, new = contact*e*f, contact*f
                test(new+(e-1+wild)*f-old == f*(wild+(1-contact)*(e-1)))
    mutate('intersect-fields', lambda c: c <= 2, 1, 4)
    mutate('forget-twins', lambda mv: mv*3 <= 2*0*3, 0, 2)
    mutate('wrong-flag-direction', lambda r: dot(r, (1, 1, 1)) == 3, (2, 0, 1), (1, 0, 1))
    mutate('drop-wild-excess', lambda x: x == (6-1)-(4-1), 2, 0)
    mutate('omit-residue-degree', lambda a: a == 3*(5-1), 12, 4)
    mutate('wrong-relative-index', lambda n: n == 2*3, 6, 3)
    return dict(actions=examples)


def field_tests():
    source = """
for(i=1,4,f=[x^4-x-1,x^6+4*x^2-1,x^4-2*x-2,x^6+8*x^2-4][i];print(nfdisc(f)," ",polgalois(f)[1]))
for(i=1,2,f=[x^4-x-1,x^4-2*x-2][i];g=[x^6+4*x^2-1,x^6+8*x^2-4][i];print(polresultant(subst(f,x,y),subst(f,x,x-y),y)==16*subst(f,x,x/2)*g^2))
"""
    res = subprocess.run(['gp', '-qf'], input=source, text=True, capture_output=True, check=True)
    test(not res.stderr and res.stdout.splitlines() ==
         ['-283 24', '80089 24', '-2480 24', '1537600 24', '1', '1'])
    test(2480 == 2**4*5*31 and 1537600 == 2**6*5**2*31**2)
    return dict(log=sha(res.stdout.encode()))


def log_interval(x, depth=36):
    """Positive rational x >= 1, exact atanh sum and two-sided tail."""
    x = F(x)
    if x < 1:
        lo, hi = log_interval(1/x, depth)
        return -hi, -lo
    def series(z):
        v = (z-1)/(z+1)
        lo = 2*sum(v**(2*i+1)/(2*i+1) for i in range(depth))
        return lo, lo+2*v**(2*depth+1)/((2*depth+1)*(1-v*v))
    j = x.numerator.bit_length()-x.denominator.bit_length()
    if x < 2**j:
        j -= 1
    a, b = series(F(2))
    u, v = series(x/2**j)
    return j*a+u, j*b+v


def heights():
    lo, hi = log_interval(2)
    test(F(69, 100) < lo < hi < F(694, 1000))
    test(1+4*hi < F(38, 10))
    test(F(114, 10)+log_interval(46)[1] < F(46, 3))
    test(46+4*hi < 71*lo)
    test(log_interval(F(69, 100))[0] > -1)
    test(32*(10352*hi+863) < 2**20*lo)
    for n in range(1501):
        N, x = n+2, 12*n+90
        test(2**72+7*(x+2)+1 < 2**(x-15)*F(69, 100))
        test(864*(12+n) < 65536*N < 24**160*N**2)
        test(3*64000*N < 2**x and 50*64000*N > x)
        test(F(1, N-1)+1 == F(N, N-1))
        test((4096*(n+1))**864 == 2**10368*(n+1)**864)
        if n:
            m = 64000*N
            gain = (F(64000, m-1)*N-1)/(N-1)
            test(gain == F(1, (m-1)*(N-1)))
            test((m-1)*(N-1) < m*m < 2**64)
    for b in range(1, 1025):
        test(50*64000*12*b**3+4 < (b+3)**(80*(b+1)))
        if b > 1:
            test((12*b**3)**2 < (b+3)**160)
    for N, e in it.product(range(2, 100), range(1, 100)):
        eta = F(1, N*e)
        test((1-eta)*e-(e-1) == F(N-1, N))
        test((1-eta)*e+eta*e == e)
    # Nonincreasing slopes. Compare the adjacent crossing rule to brute minima.
    for slope in [1, 2]:
        for H in range(0, 12000, 3):
            costs = [2**(2*j+1)+2**j*11 for j in range(12)]
            scores = [F(H, j+1)+slope*H+C for j, C in enumerate(costs)]
            first = next((j for j in range(len(costs)-1)
                          if H <= (j+1)*(j+2)*(costs[j+1]-costs[j])), len(costs)-1)
            test(first == scores.index(min(scores)))
    for a in range(-60, 61):
        for b in range(1, 61):
            if a*(a-b) == 0 or math.gcd(a, b) > 1:
                continue
            x, y, z = sorted((abs(a), abs(a-b), b))
            test(x+y == z and abs(a*(a-b)*b) == x*y*z)
            M0 = max(abs(a), b)
            k = a*a-a*b+b*b
            u, v = 4*k**3, 27*a*a*(a-b)**2*b*b
            test(u-v == ((a+b)*(a-2*b)*(2*a-b))**2)
            test(108 % math.gcd(u, v) == 0)
            test(128*max(u, v) >= M0**6 and max(u, v) <= 108*M0**6)
            test(F(z, 2) <= M0 <= z)
    for j in range(1, 90):
        for b in range(1, 12):
            phi = sum(math.gcd(k, j) == 1 for k in range(1, j+1))
            if phi <= b:
                test(j <= 2*b*b)
    mutate('undercharge-slope', lambda c: (1-c)*6-5 >= F(3, 4), F(1, 24), F(1, 4))
    mutate('radical-double-proofs', lambda r: r == 2*3*5, 30, 60)
    mutate('missing-discriminant', lambda b: b >= 2, 2, 1)
    mutate('height-normalization', lambda h: 5*h == 7, F(7, 5), F(7))
    mutate('C-factorial-power', lambda c: c >= 2**160, 2**160, 2**80)
    mutate('interpolate-wrong-slope', lambda x: F(1, 5)+x <= F(1, 4), F(1, 20), F(1, 5))
    mutate('last-bin-ceiling', lambda k: k == 64000*3, 192000, 191999)
    mutate('strict-eta-half', lambda u: 0 < u < F(1, 2), F(64000, 128001), F(1, 2))
    mutate('C2-exponent-placement', lambda c: c == 2**10368, 4096**864, 4096*864)
    mutate('below-log-prime-cutoff', lambda n: F(114, 10)+log_interval(n)[1] < F(n, 3), 46, 44)
    mutate('wrong-third-norm', lambda p: 3*p <= 8+9+10, 8, 10)
    mutate('ignore-affine-two', lambda z: z+1 == 3, 2, 1)
    mutate('constant-formal-zero', lambda c: c > 0, 1, 0)
    mutate('omit-log-power', lambda v: v >= (1+3)**4, 256, 4**3)
    mutate('log-polynomial-cancellation', lambda v: v[0] != 0, (9, 1, 4), (0, 1, 4))
    mutate('quadratic-tower-cut', lambda c: c > 12*7+90, 65536*9, 12*7+90)
    return dict(n=1501, crossing_tests=8000, degrees=1024)


def main():
    global checks
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--selftest', action='store_true')
    cli.add_argument('--checkpoint', type=Path)
    cli.add_argument('--resume', action='store_true')
    cli.add_argument('--gp', action='store_true')
    for name in ['si-root', 'imports', 'math-root']:
        cli.add_argument('--'+name, type=Path)
    args = cli.parse_args()
    if args.resume and (args.checkpoint is None or not args.checkpoint.is_dir()):
        cli.error('--resume requires an existing --checkpoint')
    if args.checkpoint:
        args.checkpoint.mkdir(exist_ok=True, parents=True)
    pins = custody(args)
    script = sha(Path(__file__).read_bytes())
    key = sha(serial([pins, script, args.selftest, args.gp]))
    total = checks
    out = dict(pins=pins, source_checks=checks, verifier=script, suites={})
    rejected = []
    for fn in [quotient, involutions, action, heights]+([field_tests] if args.gp else []):
        name = fn.__name__
        path = args.checkpoint/(name+'.'+key+'.json') if args.checkpoint else None
        if path and path.exists():
            if not args.resume:
                cli.error('use --resume or fresh path')
            record = json.loads(path.read_bytes())
            data = record['data']
            if record['digest'] != sha(serial(data)) or data['key'] != key or data['name'] != name:
                raise ValueError('wrong receipt')
        else:
            checks = 0
            mutations.clear()
            answer = fn()
            data = dict(name=name, key=key, answer=answer, checks=checks, mutations=list(mutations))
            if path:
                with path.open('xb') as f:
                    f.write(serial(dict(data=data, digest=sha(serial(data))))+b'\n')
                    f.flush()
                    os.fsync(f.fileno())
        total += data['checks']
        rejected.extend(data['mutations'])
        out['suites'][name] = [data['checks'], len(data['mutations']), data['answer']]
    if len(rejected) < 40 or len(set(rejected)) != len(rejected):
        raise AssertionError('negative controls')
    out.update(assertions=total, rejected=len(rejected), status='PASS')
    if args.selftest:
        out['rejections'] = rejected
    print(serial(out).decode())


if __name__ == '__main__':
    main()
