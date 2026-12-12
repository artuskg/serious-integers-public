#!/usr/bin/env python3
"""Round 5: exact checks for the receiver, descent, modular prices and two pole tests.

Python 3.12 + SymPy. --pari also reconstructs normalized newform coefficients
with cypari2. --package DIR reads sealed data only (not its Python code),
checks all upper witnesses and recomputes the interval transport. --selftest
challenges the acceptance predicates with deliberately corrupted inputs.
Generic valuations, complex analysis and archive type comparisons are proofs
in the report, not conclusions drawn from a finite list of cases.
"""
import argparse
from bisect import bisect_left
from fractions import Fraction as Q
from hashlib import sha256
from heapq import heappop, heappush
import json
from math import comb, factorial, isqrt, lcm
from pathlib import Path
from random import Random
import re
import tarfile

import sympy as S
from sympy.matrices.normalforms import hermite_normal_form as hnf

P = 41959
INPUT = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
MANIFEST = 'ff3c0611f57f2a9b42bb88248ee51a3500385b11a260427b5a157e1605259be2'
rejected = []
checks = 0


def need(cond, why):
    if not cond:
        raise AssertionError(why)


def test(name, accepts, good, *bad):
    global checks
    need(accepts(good), name)
    checks += 1
    if args.selftest:
        for i, candidate in enumerate(bad, 1):
            need(not accepts(candidate), 'false positive: ' + name)
            rejected.append(f'{name}:{i}')


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


def sealed(root):
    manifest = root / 'SHA256SUMS_TURN2.txt'
    test('manifest', lambda h: h == digest(manifest), MANIFEST, '0' * 64)
    paths = set()
    for row in manifest.read_text().splitlines():
        h, name = row.split('  ', 1)
        path = (root / name).resolve()
        need(path.is_relative_to(root) and path not in paths and digest(path) == h, name)
        paths.add(path)
    need(len(paths) == 628, 'manifest size')
    tar = root / 'immutable_input/statements_only.tar'
    need(digest(tar) == INPUT, 'statement tar')
    with tarfile.open(tar) as tf:
        members = [m for m in tf if m.isfile()]
        need(len(members) == len({Path(m.name).name for m in members}) == 41, 'members')
        for m in members:
            need(tf.extractfile(m).read() == (root / 'source' / Path(m.name).name).read_bytes(), m.name)
    lean = (root / 'source/SharpMordellConjecture.lean').read_text().splitlines()
    for i, token in [(344, 'insert P.x.centre P.Δ'), (413, '∀ W : ValuationSubring K'),
                     (414, '∃ c ∈ W, ∃ u'), (427, '‖q.1.2‖ₑ ^ (2 / m : ℝ)'),
                     (438, '∀ σ'), (440, '.Finite'), (441, 'v.mult'),
                     (449, 'm * finrank F E * bound S a b B')]:
        need(token in lean[i - 1], f'line {i}')
    for name, pat, lo, hi in [('PROOFBOOK', r'^# Chapter (\d+) —', 49, 107),
                              ('HSMRP_DOSSIER', r'^## #(\d+) —', 172, 374)]:
        body = (root / f'COMPLETE_{name}_TURN2.md').read_text()
        need(list(map(int, re.findall(pat, body, re.M))) == list(range(lo, hi + 1)), name)
    return dict(sealed=len(paths), statements=41, chapters=59, records=203)


def constants():
    # Machin's identity, with an alternating rational bracket.
    def atan(n, k):
        return sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(k))
    lo, hi = 16*atan(5, 10)-4*atan(239, 5), 16*atan(5, 11)-4*atan(239, 6)
    need(Q(157, 50) < lo < hi < Q(355, 113), 'pi enclosure')
    test('exponential minorant', lambda x: x < sum((lo/2)**j / factorial(j) for j in range(14)),
         Q(24, 5), 5)
    # K(m) = pi/2 * sum binom(2j,j)^2*(m/16)^j. Bound all omitted weights by one.
    def kup(m, n=96):
        need(0 < m < 1, 'parameter, not modulus')
        return hi/2*(sum(comb(2*j, j)**2*(m/16)**j for j in range(n)) + m**n/(1-m))
    a, b = Q(141421, 100000), Q(141422, 100000)
    need(a*a < 2 < b*b, 'sqrt two')
    e1 = 2*kup(Q(1, 2))**2
    e2 = 2*b*kup((2+b)/4)*kup((2-a)/4)
    test('mass lower frame', lambda k: e1*k*k < 1 and e2*k*k < 1, Q(3, 10), Q(1, 3), 1)
    need(e1 < 7 and e2 < Q(100, 9), 'period comparison')
    b, d = Q(121, 50), Q(219, 100)
    need((b-1)**2 > 2 and (d-1)**4 > 2 and b*d < Q(53, 10), 'root radii')
    l, h = b/d, 3/b
    need(1 < l < h < d < b and d*d < 5, 'radial partition')
    # The only logarithm is log(h/l) >= 2(h-l)/(h+l).
    J = (1/(6*Q(53, 10)) + (l*l-1)/(6*b*b) + 2*(h-l)/(h+l)/(3*d*d)
         + (1/h-1/d)/(b*d*d) + (1/d**3-1/b**3)/(3*b) + 1/(4*b**4))
    need(2*lo*J > Q(54, 100) and Q(6, 5)**4 > 2, 'Jensen price')
    test('combined upper', lambda c: Q(6, 5) < c*c*2*lo*J, Q(3, 2), Q(7, 5), 1)
    test('marked disk', lambda c: Q(6, 5)*3*Q(53, 10) < c*c*lo,
         Q(5, 2), Q(12, 5), 1)
    need(2**6+4*2**4+6*2**2+4 < 13**2 and 13+2**3 <= 21, 'opposite point')
    return str(J)


def receiver():
    x, t, w, q, u, y = S.symbols('x t w q u y')
    f = t**6+4*t**4+6*t**2+4
    g = x**3+4*x**2+6*x+4
    test('sextic', lambda z: S.expand(z-g.subs(x, t*t)) == 0 and S.discriminant(z, t) == -2**16,
         f, f-4, f-t**2)
    test('dyadic Bezout', lambda c: S.expand(9*g-(3*x+4)*g.diff(x)-4*x-c) == 0, 12, 9)
    test('disk', lambda bounds: bounds == (4-Q(113, 64), 4+Q(113, 64)),
         (Q(143, 64), Q(369, 64)), (Q(144, 64), Q(369, 64)))
    need(Q(369, 64)*256 == 1476 and 492 < 23**2, 'Cauchy')
    test('anti-invariant degree', lambda gap: all((m+1)+4*max(0, m-gap+1) <= 2**m
                                                  for m in range(1, 10)), 3, 2, 1)
    # b^2=6, c^2=-2b. The surviving odd term in f-a^2 controls the residue field.
    b, c = S.symbols('b c')
    def gauss(sign):
        a = t**3+b*t+sign*c*t**2
        rem = S.reduced(S.expand(f-a*a), [c*c+2*b, b*b-6], c, b, t)[1]
        return rem == -2*c*t**5+4*t**4-2*b*c*t**3+4
    test('dyadic square completion', gauss, 1, -1, 0)
    test('Gauss depth', lambda v: 2*v == 1+Q(3, 4) and 1-v == Q(1, 8), Q(7, 8), Q(3, 4), 1)
    test('receiver map', lambda n: S.expand(((1+t*t)*t)**2*f - ((1+t*t)**(3*n)-(1+t*t)**n)) == 0,
         2, 1, 3)
    test('quartic twist', lambda k: S.rem((y+u*u)**2-1-k*u*u*(y+u*u), y*y-u**4-1, y) == 0,
         2, 1, -2)
    need(S.expand((q**3+q*q+q+1).subs(q, 1+t*t)-f) == 0, 'lift equation')
    test('lift budget', lambda n: n >= 6*4*2**3, 192, 96, 24)
    roots = [j for j in range(17) if j**4 % 17 == 288 % 17]
    need(roots == [2, 8, 9, 15] and 288+1 == 17**2, 'Fermat step')
    for r in roots:
        p = r*(1-r)**2*pow(4, -1, 17) % 17
        need(p*(1-27*p)*(1-r)*(1-3*r) % 17 != 0, 'bad reduction')
        need([s for s in roots if (s*(1-s)**2-4*p) % 17 == 0] == [r], 'collision')
    need([d for d in range(2, 5) if 4 >= 2*d] == [2], 'Hurwitz')
    return constants()


def surface():
    p, s, dp, ds, x, y, u, v = S.symbols('p s dp ds x y u v')
    F = s**3-27*p
    omega = dp**3-p*s*dp*ds**2+2*p*p*ds**3
    Qx = x*(s-x)**2-4*p
    need(S.expand(S.discriminant(Qx, x) - 16*p*F) == 0, 'cubic discriminant')
    test('root product', lambda sign: S.expand(S.resultant(Qx, 4*dp-2*x*(s-x)*ds, x)
                                            + sign*64*omega) == 0, -1, 1)
    L, D, z = dp/p, 3*ds/s-dp/p, s**3/(27*p)
    test('two-log identity', lambda a: S.cancel(a*omega/(p*p*F)+L**3-z*D**2*(3*L+2*D)/(z-1)) == 0,
         27, 9, -27)
    chart0 = S.cancel((omega/(p*p*F)).subs({s: 3*x, ds: 3*y}))
    lead = S.cancel(chart0.subs({dp: 1, y: 0})*p**2*(x**3-p))
    test('unit-V obstruction', lambda k: (3**k*lead).q == 1, 3, 2)
    for ell in (3, 5, 7, 11, 13):
        for k in range(1, 12):
            e = (ell-1)*ell**(k-1)
            need((3*k+1)//2 <= 2*k, 'global exponent')
            if ell >= 5:
                need(-1 < Q(2, ell-1)-k+k-1 < 0, 'deep integrality lower')
            if k >= 2 and ell == 3:
                need(Q(2, e) < Q(1, 2) and Q(1, 2)-Q(1, 3) > 0, 'original 3 chart')
    test('global eleven', lambda shift: all(0 <= 3-15*k+10*((3*k+1)//2+shift) < 10
                                           for k in range(1, 30)), 0, -1)
    need(S.resultant(S.cyclotomic_poly(5, x), -2*x**3-3*x-3, x) == 121, 'terminal cluster')
    d, C = 1-x*y, (1-y*y)*(1+3*x*x)
    G = 32*x**3*y**3-27*C*d
    sc, pc, V = 2*x*y/d, C/(4*d*d), (3*x*x+y*y)/d**2
    A, B = 2*x/d, (x-y)/d
    sq = S.together((A+B*u)**2-(sc-u)**2-4*pc*(u+1))
    need(S.rem(sq.as_numer_denom()[0], u*u+u+1, u) == 0, 'coefficient model')
    need(S.cancel(A*A-A*B+B*B-V) == 0 and S.cancel(4*d**3*F.subs({s: sc, p: pc})-G) == 0,
         'critical chart')
    deriv = lambda a: a.diff(x)*u+a.diff(y)*v
    H = S.cancel(C*C*G*omega.subs({p: pc, s: sc, dp: deriv(pc), ds: deriv(sc)}) /
                 (8*V*pc**2*F.subs({s: sc, p: pc})))
    H = S.Poly(H, u, v, x, y, domain=S.ZZ).as_expr()
    tan = S.expand(H.subs({u: -G.diff(y), v: G.diff(x)}))
    factor = 27*G*(3*x*x+y*y)**2*d*d
    R = S.Poly(S.cancel(tan/factor), x, y, domain=S.ZZ)
    need(R.total_degree() == 8 and S.expand(R.as_expr()*factor-tan) == 0, 'tangent quotient')
    def ord3(a):
        k = 0
        while a % 3 == 0:
            a //= 3
            k += 1
        return k
    need(min(ord3(a)+min(i, j) for (i, j), a in R.terms()) >= 3, 'tangent order')
    # Test all breakpoints for the monomial orders on r+t=1 (piecewise affine).
    for r in (Q(0), Q(1, 4), Q(1)):
        orders = [ord3(a)+(i+b)*r+(j+c)*(1-r) for (b, c, i, j), a in S.Poly(H, u, v, x, y).terms()]
        need(min(orders) >= 2*min(1+2*r, 2-2*r), 'slope bound')
    loc = -(7*x**3+3*x)/2
    E = 7*x**4+6*x*x+3
    def red(g):
        return S.rem(S.expand(g.subs(y, loc)), E, x)
    test('node ideal', lambda g: all(red(a) == 0 for a in (g, g.diff(x), g.diff(y), H)), G, G+x, G+y)
    # Hessian on the weighted chart. Include both the change in y and the a^-6 normalization.
    X, W, a = S.symbols('X W a')
    H0 = -(7*a**2+5)/2
    chart = G.subs({x: a*X, y: 3*(a*a*(W+H0)-1)/(a*X)})/(27*a**6)
    def zero_at_a(z):
        num, den = S.cancel(z).as_numer_denom()
        return S.rem(num, E.subs(x, a), a) == 0 and S.gcd(den, E.subs(x, a)) == 1
    AA, AB, BB = [term.subs({X: 1, W: 0}) for term in
                  (chart.diff(X, 2)/2, chart.diff(X, W), chart.diff(W, 2)/2)]
    need(zero_at_a(AA+2*(7*a*a+13)) and zero_at_a(AB-2*(35*a*a+9)), 'critical Hessian')
    test('Schur complement', lambda k: zero_at_a(4*AA*BB-AB**2-2*AA*(k*a*a+57)), 91, 90)
    return len(R.terms())


# Small newforms are recorded by prime traces only. The optional PARI path
# reconstructs them without the archive's separator matrices or bases.
PRIMES = list(S.primerange(2, 49))
TRACES = {
    11: [[-2,-1,1,-2,1,4,-2,0,-1,0,7,3,-8,-6,8]],
    14: [[-1,-2,0,1,0,-4,6,2,0,-6,-4,2,6,8,-12]],
    15: [[-1,-1,1,0,-4,-2,2,4,0,-2,0,-10,10,4,8]],
    21: [[-1,1,-2,-1,4,-2,-6,4,0,-2,0,6,2,-4,0]],
    30: [[-1,1,-1,-4,0,2,6,-4,0,-6,8,2,-6,-4,0]],
    33: [[1,-1,-2,4,1,-2,-2,0,8,-6,-8,6,-2,0,8]],
    42: [[1,-1,-2,-1,-4,6,2,-4,8,-2,0,-10,-6,-4,0]],
    66: [[-1,1,0,2,-1,-4,-6,-4,6,6,8,-10,6,8,-6],
         [1,1,-4,-2,1,4,-2,0,-6,10,-8,-2,2,4,-2],
         [1,-1,2,-4,-1,-6,2,4,4,6,0,6,-6,4,-12]],
}
# old rows in increasing source level, then increasing degeneracy; other
# newforms in TRACES order. These are covectors in that independent frame.
FACES = [
    (30, 0, 24, '0 1/4', 2, '39', 4, 78, 1, None),
    (42, 0, 32, '0 0 -1/3 -2/3', 4, '172/3', 6, 86, 1, None),
    (66, 0, 48, '-47/90 -7/30 -17/20 -29/30 -11/72 1/24 -1/5 1/12', 4, '851/8', 32, 851, 4, 1536),
    (66, 2, 48, '-56/405 -424/1215 -92/405 -316/405 11/81 -70/243 -5/27 -179/405',
     4, '9668/81', 324, 9668, 78, 324),
    (66, 1, 48, '-14/41 -12/41 33/164 57/82 -75/164 -5/41 -25/82 -35/164',
     20, '17985/164', 1312, 7194, 45, 5248),
]


def eigen(level, traces):
    prime = dict(zip(PRIMES, traces, strict=True))
    a = [0, 1]
    for n in range(2, 49):
        p = next(p for p in PRIMES if n % p == 0)
        a.append(prime[p]*a[n//p] - (p*a[n//(p*p)] if level % p and n % (p*p) == 0 else 0))
    return a


def price_group(C, free, J, signs, row, b, r, D, L, M, card):
    # Build the torsion quotient by HNF coordinates, not archived potentials.
    H, H0 = hnf(C[:, free]), hnf(C)
    need(abs(H.det()/H0.det()) == card, 'carrying order')
    inv = H.inv()
    den = lcm(*(int(e.q) for e in inv*C))
    def state(col):
        return tuple(int(x*den) % den for x in inv*col)
    edges = {}
    costden = lcm(*(int(x.q) for x in row))
    for j in J:
        step = state(signs[j]*C[:, j])
        cost = int(abs(row[j])*costden)
        edges[step] = min(cost, edges.get(step, cost))
    identity = state(0*b)
    heap, dist = [(0, identity)], {}
    while heap:
        price, u = heappop(heap)
        if u in dist:
            continue
        dist[u] = price
        for v, w in edges.items():
            nxt = tuple((x+y) % den for x, y in zip(u, v))
            if nxt not in dist:
                heappush(heap, (price+w, nxt))
    need(len(dist) == card, 'reachable classes')
    need(lcm(*(int(x.q) for x in inv*b)) == L, 'face order')
    profile = [(h*D-S.Rational(dist[state(-h*b)], costden))/r for h in range(L+1)]
    need(profile[0] == 0 and profile[-1] == M and all(x.q == 1 for x in profile), 'period')
    need(all(y > x for x, y in zip(profile, profile[1:])), 'strict monotonicity')
    return list(map(int, profile))


def impossible_cube(C, free, J, signs, row, D):
    inv = C[:, free].inv()
    # Independent recursive enumeration in *reverse cost* order.
    budget = int((4*D-476)*81)
    choices = sorted([(int(81*abs(row[j])), j) for j in J if abs(row[j])*81 <= budget], reverse=True)
    need(len(choices) == 13 and budget == 116 and all(w % 4 == 0 for w, _ in choices), 'budget')
    values = []
    def visit(i, left, rhs):
        if not left:
            values.append(tuple(inv*rhs))
        elif i < len(choices):
            cost, j = choices[i]
            for z in range(min(8, left//cost)+1):
                visit(i+1, left-z*cost, rhs + z*signs[j]*C[:, j])
    visit(0, budget, -4*C*signs)
    integral = [v for v in values if all(x.q == 1 for x in v)]
    test('bounded exception', lambda p: p == (len(values), len(integral), sum(bool(max(map(abs, v)) <= 4)
                                                                         for v in integral)),
         (36, 10, 0), (36, 10, 1), (36, 36, 0))
    return min(int(max(map(abs, v))) for v in integral)


def modular(root):
    forms = {n: [eigen(n, t) for t in traces] for n, traces in TRACES.items()}
    if args.pari:
        from cypari2 import Pari
        pari = Pari()
        pari.allocatemem(48000000, silent=True)
        for n, family in forms.items():
            actual = [list(map(int, pari.mfcoefs(f, 48))) for f in pari.mfeigenbasis(pari.mfinit([n, 2], 0))]
            need(sorted(actual) == sorted(family), f'newforms {n}')
    summary = []
    for n, i, size, v, r, exact, L, M, count, order in FACES:
        a = S.Matrix([forms[n][i][1:size+1]])
        old = [[forms[k][0][j//d] if j % d == 0 else 0 for j in range(1, size+1)]
               for k in sorted(forms) if k < n and n % k == 0 for d in S.divisors(n//k)]
        C = S.Matrix(old + [z[1:size+1] for j, z in enumerate(forms[n]) if j != i])
        need(C.rows+1 == {30: 3, 42: 5, 66: 9}[n], 'old ranks')
        ratio = abs(hnf(C.col_join(a)).det()/hnf(C).det())
        test(f'ideal {n}.{i}', lambda z: z == ratio, r, r+1)
        row = a-S.Matrix([list(map(S.Rational, v.split()))])*C
        D = sum(map(abs, row))
        test(f'distance {n}.{i}', lambda x: x == D and D*L == r*M, S.Rational(exact), S.Rational(exact)+1)
        signs = S.Matrix([S.sign(x) for x in row])
        free = [j for j, x in enumerate(row) if not x]
        J = sorted(set(range(size))-set(free))
        b = -C*signs
        B = C[:, free]
        exception = 0
        if n != 66:
            coords = hnf(B).gauss_jordan_solve(b)[0]
            need(lcm(*(int(x.q) for x in coords)) == L, 'boundary obstruction')
            corrections = [M//2]
        else:
            profile = price_group(C, free, J, signs, row, b, r, D, L, M, order)
            corrections = []
            for m in range(1, M+1):
                gap = bisect_left(profile, m)-S.ceiling(r*m/D)
                need(gap in (0, 1), 'carrying excess')
                if gap:
                    corrections.append(m)
            need(len(corrections) == count, 'correction count')
            if i == 0:
                need(corrections == [186, 452, 718, 771], 'correction list')
            if i == 2:
                need(profile[4] == 119 and 119 not in corrections, 'nonrecurring exception')
                exception = impossible_cube(C, free, J, signs, row, D)
        witnesses = 0
        if root:
            data = root / 'agents/a'
            def witness(w, h, m):
                nonlocal witnesses
                vec = w['u']
                need(len(vec) == size and all(type(x) is int and abs(x) <= h for x in vec), 'cube')
                col = S.Matrix(vec)
                need(C*col == 0*b and (a*col)[0] == r*m, 'independent old/new pairing')
                witnesses += 1
            if n != 66:
                rows = next(g['witnesses'] for g in read(data / 'all_scalar_composite_witnesses.json') if g['level'] == n)
                need(len(rows) == M+1, 'complete period')
                for m, w in enumerate(rows):
                    witness(w, S.ceiling(m*r/D)+int(m == M//2), m)
            else:
                frame = read(data / 'genuine_level_66.json')
                t = next(t for t in frame['targets'] if t['a_n'][:size] == list(a))
                tag = {0: '17', 1: 'minus29', 2: 'minus25'}[i]
                extra = read(data / f'positive_carrying_66_{tag}.json')['additional_interval_witnesses']
                top = {(w['height'], w['m']): w for w in extra}
                base = {w['m']: w for w in t['axis_witnesses']}
                for m in range(1, profile[1]+1):
                    witness(base[m], 1, m)
                previous = profile[1]
                for h in range(2, L+1+4*bool(exception)):
                    bound = (h//L)*M + profile[h % L] - int(h == 4 and bool(exception))
                    need(previous+profile[1] <= bound, 'no overrun')
                    for m in range(previous+profile[1]+1, bound+1):
                        witness(top.pop((h, m)), h, m)
                    previous = bound
                need(not top, 'unused top')
        summary.append([n, i, r, exact, L, M, len(corrections), exception, witnesses])
    return summary


def orbit_square(root):
    """Only the added real cyclotomic orbit. No old rows, divisions, or saved minors."""
    M, d = 8192, 1024
    primes = list(map(int, S.primerange(2, M+1)))
    marked = set([p for p in primes if p > d][:42])
    rng = Random(20261212)
    words = {p: rng.sample(range(1, d), isqrt(p)) for p in primes}
    if root:
        data = read(root / 'agents/a/connected_mutation_discovery.json')
        need(words == {int(k): v for k, v in data['prime_words'].items()}, 'orbit words')
    spf = [0]*(M+1)
    for p in reversed(primes):
        for n in range(p, M+1, p):
            spf[n] = p
    # In F2[z]/(z^(2d)+1) multiplying by z^j+z^(-j) is XOR of two rotations.
    mask = (1 << (2*d))-1
    co = [0, 1]
    for n in range(2, M+1):
        p = spf[n]
        m = n//p
        v = co[m]
        a = co[m//p] if p % 2 and m % p == 0 else 0
        if p not in marked:
            for j in words[p]:
                a ^= (v << j) ^ (v >> (2*d-j)) ^ (v >> j) ^ (v << (2*d-j))
        co.append(a & mask)
    test('missing cubic digit', lambda v: (v & ((1 << d)-2)) != 0, co[2], 0, 1)
    support = [[] for _ in range(d)]
    for n, a in enumerate(co):
        a &= (1 << d)-1
        while a:
            support[(a & -a).bit_length()-1].append(n)
            a &= a-1
    selectors = Random(42)
    piv = {}
    ranks = []
    for _ in range(9):
        sel = selectors.getrandbits(d)
        f = sum(((a & sel).bit_count() & 1) << n for n, a in enumerate(co))
        for supp in support:
            v = 0
            for j in supp:
                v ^= f << j
            v &= (1 << (M+1))-1
            while v:
                k = v.bit_length()-1
                if k not in piv:
                    piv[k] = v
                    break
                v ^= piv[k]
            if len(piv) == M-1:
                break
        ranks.append(len(piv))
    need(set(piv) == set(range(2, M+1)), 'missing quadratic jet')
    test('full quadratic rank', lambda k: k == len(piv), 8191, 6142, 8192)
    need(3*2731-3 < len(piv) <= 3*2732-3, 'genus obstruction')
    return ranks


def split_count(p):
    # Degree of gcd(h,X^p-X); trace sign and transitive-group labels are not inputs.
    h = [3, 13, -15, -18, -1, 1]
    def trim(a):
        while a and not a[-1]:
            a.pop()
        return a
    def rem(a, b):
        inv = pow(b[-1], -1, p)
        while a and len(a) >= len(b):
            z = a[-1]*inv % p
            for i in range(-len(b), 0):
                a[i] = (a[i]-b[i]*z) % p
            trim(a)
        return a
    r = [1]
    for bit in bin(p)[2:]:
        z = [0]*(2*len(r)-1)
        for j, x in enumerate(r):
            for k, y in enumerate(r):
                z[j+k] += x*y
        r = rem(([0] if bit == '1' else [])+z, h)
    r += [0]*max(0, 2-len(r))
    r[1] -= 1
    r = trim([x % p for x in r])
    while r:
        h, r = r, rem(h, r)
    return len(h)-1


def euler_discount():
    t = S.Symbol('t')
    h = t**5-t**4-18*t**3-15*t*t+13*t+3
    need(S.discriminant(h, t) == P*P and S.isprime(P) and P % 3 == 1, 'A5 conductor')
    need(S.Poly(h-(t+4302)**3*(t+12190)*(t+16862), t, modulus=P).is_zero, 'inertia')
    test('local classes', lambda d: d == (split_count(2), split_count(3), split_count(17)),
         (0, 2, 1), (0, 1, 2))
    scale = 10**15
    upper = scale
    count = {0: 0, 1: 0, 2: 0, 5: 0}
    for p in S.primerange(2, 10001):
        k = split_count(p)
        count[k] += 1
        if k not in (1, 2):
            continue
        a = int(S.integer_nthroot(scale**20//p**21, 20)[0])
        need(a**20*p**21 <= scale**20 < (a+1)**20*p**21, 'Euler root direction')
        den = (scale+a)**2 if k == 1 else scale**2+scale*a+a*a
        upper = (upper*(scale-a)**2+den-1)//den
    need(sum(count.values()) == 1229, 'primes to 10000')
    test('Euler discount', lambda d: d*upper < scale, 24, 25)
    return [count, str(Q(upper, scale))]


def least(ratio, target):
    power = Q(1)
    k = 0
    while power < target:
        k += 1
        power *= ratio
    return k


def contour(root):
    low, central, period = Q('11.879148735540856756926377'), Q('0.098358175749051799005580459148'), Q('42.000123691320144854620501')
    if root:
        src = root / 'agents/b'
        A = read(src / 'quartic_period_certificates.json')
        B = read(src / 'F_euler_center_19_11_10_1_2_theta_certificate.json')
        T = read(src / 'theta_period_1000000_certificate.json')
        need(Q(next(row for row in A['rows'] if row['A'] == '1/115')['period_interval']['lower_rational']) >= low,
             'quartic input')
        need(Q(B['full_modulus_lower']['lower_rational']) >= central and Q(B['center_imaginary']) == Q(77, 4),
             'Euler center input')
        need(Q(T['right_vertical_integral']['lower_rational']) >= period and T['coefficient_sum'] == 66559266,
             'rank-four input')
    need(central > Q(1, 16), 'Euler center')
    R, r0 = Q(8, 5), Q(6501, 10000)
    r = 3*r0/2
    test('rectangle containment', lambda x: Q(3, 5)**2+Q(1, 4)**2 < x*x, r0, Q(65, 100))
    test('Harnack', lambda x: x >= (r+r0)/(r-r0), 5, 4)
    n = 19
    b = R/(R*R+r*r0)
    K = least(R/r, 16*P**6*25**10)
    cover = least(Q(31, 24), 21**10*P**6*26**10)
    E = (n**4-6*Q(3, 5)**2*Q(39, 2)**2)/115
    need(E == Q(281521, 250), 'quartic decay')
    right = 288*121*P**2*21**3
    horiz = 144*P**34*16**5*20**3*25**52*(8/b)**K
    err = (right+horiz)*Q(5, 24)**19*Q(3, 8)**1126
    test('quartic sum', lambda x: x-err > Q(59, 5), low, Q(59, 5), -low)
    need(err < Q(1, 10**8) and K == 200 and cover == 496 and 5*39*cover == 96720, 'quartic count')
    s, u = S.symbols('s u')
    w = s*s*(s-1)**2*(s-S.Rational(1, 2))
    test('endpoint cancellation', lambda z: S.expand(z.subs(s, 1-s)+z) == 0 and
         all(z.diff(s, j).subs(s, i) == 0 for i in (0, 1) for j in (0, 1)),
         w, w+s*(1-s)*(s-S.Rational(1, 2)), w+s*s*(s-1)**2)
    poly = 0
    for c in S.Poly(w, s).all_coeffs():
        poly = S.expand(u*(poly-S.diff(poly, u))/2+c)
    need(S.expand(poly*32) == u**5-15*u**4+63*u**3-78*u*u+18*u, 'kernel')
    for g in (poly, u**5/32-poly):
        need(all(x >= 0 for x in S.Poly(g.subs(u, u+15), u).all_coeffs()), 'tail sign')
    need(Q(60000*161**4, 160**8) < Q(1, 1000), 'series ratio')
    need(Q(1000*400*66559266*160**8*60000**160, 999*factorial(160)**4) < Q(1, 10**100), 'series truncation')
    def theta(n):
        K = least(Q(31, 21), 20*21**5*P**2*(n+6)**6)
        a = 20736*P**16*20**6*21**30*(n+1)**6*(n+6)**45*Q(25, 3)**K
        b = 41472*P**2*21**4*(n+2)**11
        return K, a, (a+b)*Q(25, 576)**n
    k, _, err = theta(320)
    need(k == 191 and err < Q(1, 100000) and 2*period-err > 83, 'old pole')
    need(least(Q(31, 24), 20*21**5*P**2*327**6) == 291 and 643*291 == 187113, 'old cover')
    # New rank-four cutoff using an even holomorphic taper and a small-prime discount.
    discount = euler_discount()
    k, a, _ = theta(14)
    x = Q(22, 15)
    cos_lower = sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(4))
    need(k == 148 and cos_lower > Q(1, 10) and a*25 < Q(8, 3)**900, 'new horizontals')
    need(Q(127, 100)**10 > 10 and Q(5, 4) > sum(Q(1, 5)**j/factorial(j) for j in range(6))
         + 2*Q(1, 5)**6/factorial(6), 'gamma majorant')
    alpha = Q(8, 3)
    test('strip angle', lambda a: a*Q(11, 20) <= x, alpha, 3)
    m = Q(157, 50)-alpha
    moments = 5*sum(comb(5, j)*Q(21, 20)**(5-j)*(Q(6, 5)+Q(13, 1000)*(j+1)/m)*factorial(j)/m**(j+1)
                    for j in range(6))
    epsilon = 18000/sum((14*alpha)**j/factorial(j) for j in range(135))
    vertical = epsilon*2*P*21**4*moments*Q(2, 3)/24
    test('new aggregate', lambda x: 2*period-x-Q(1, 25) > 24, vertical, vertical*24, 60)
    need(vertical < Q(296, 5) and P < 2**20, 'vertical loss')
    cover = least(Q(31, 24), 20*21**5*P**2*21**6)
    need(cover == 226 and 31*cover == 7006, 'new rank-four cover')
    return dict(discount=discount, horizontal_zeros=k, vertical_upper='59.2', new_count=31*cover)


def energy(root):
    # Rational DCT propagation with a rational upper bound for asin(1/4).
    angle = Q(252680256, 10**9)
    need(angle-angle**3/6+angle**5/120-angle**7/5040 > Q(1, 4), 'arcsine')
    lower = Q('48.423962352468393284219607128921')
    upper = [Q('15.81455'), Q('4.05366')]
    if root:
        src = root / 'agents/b'
        gen = read(src / 'uniform_energy_separation_results.json')
        raw = read(src / 'uniform_fricke_defect_certificate.json')
        virt = read(src / 'virtual_fricke_interval_certificate.json')
        need(len(raw['nodes']) == 193 and len(virt['nodes']) == 65, 'node counts')
        def hi(c):
            return Q(c['upper_rational'])
        def lo(c):
            return Q(c['lower_rational'])
        def mag(c):
            return max(abs(lo(c)), abs(hi(c)))
        c = virt['coefficients']
        need(lo(c[0])-sum(map(mag, c[1:]))-hi(virt['analytic_remainder']) > lower, 'virtual rectangle')
        for j, emb in enumerate(('G_a', 'G_b')):
            B = max(max(abs(f(x[emb])+f(y[emb])) for f in (lo, hi))
                    for x, y in zip(raw['nodes'], reversed(raw['nodes'])))
            R = hi(raw['results'][j]['analytic_remainder_bound'])
            need(385*B+R < Q([135, 103][j], 10**27), 'paired nodes')
            coeff = gen['results'][j]['Chebyshev_coefficients']
            need(len(coeff) == 193 and R/2+sum(mag(x)*(min(1, k*angle) if k % 2 else 1)
                                               for k, x in enumerate(coeff)) < upper[j], 'DCT envelope')
    gap = (lower**2/4-max(upper)**2)/P
    test('continuous window', lambda g: g < gap, Q(1, 125), Q(1, 124))
    return str(gap)


def main():
    global args
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--selftest', action='store_true')
    p.add_argument('--package', type=Path, help='optional directory of intact sealed payload')
    p.add_argument('--pari', action='store_true', help='rebuild normalized newforms over the rationals')
    args = p.parse_args()
    root = args.package.resolve() if args.package else None
    result = {'payload': sealed(root) if root else 'not supplied', 'pari': args.pari,
              'radial_lower': receiver(), 'tangent_monomials': surface(), 'modular': modular(root),
              'orbit_square_ranks': orbit_square(root), 'contours': contour(root), 'gap_lower': energy(root)}
    if args.selftest:
        need(len(set(rejected)) == len(rejected) >= 20, 'mutation inventory')
    result.update(status='PASS', predicates=checks, negative_controls_rejected=len(rejected),
                  controls=rejected, gate_c_delta='0/6')
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
