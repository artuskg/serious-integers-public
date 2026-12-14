"""Exact finite controls for Round 10 §§1.12–1.17, using the standard library.

Cyclotomic comparisons reduce integer coefficient vectors by the full
cyclotomic polynomial. No floating-point trace or monodromy tests.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import factorial, prod

from atg_r10 import ck


def hash_rows(rows):
    return sha256(json.dumps(rows, separators=(',', ':')).encode()).hexdigest()


def divide(v, f):
    x = v[:]
    n = len(x)-len(f)+1
    for i in range(n-1, -1, -1):
        a = x[i+len(f)-1]
        if a:
            for j, b in enumerate(f[:-1]):
                x[i+j] -= a*b
    return x[len(f)-1:], x[:len(f)-1]


@lru_cache(None)
def phi(n):
    v = [-1]+[0]*(n-1)+[1]
    for d in range(1, n):
        if n % d == 0:
            v, rem = divide(v, phi(d))
            ck(not any(rem), 'cyclotomic division')
    return v


def canon(poly, n, scalar=1):
    v = [0]*n
    for e, c in poly.items():
        v[e % n] += scalar*c
    return divide(v, phi(n))[1]


def conv(a, b, n):
    z = Counter()
    for i, x in a.items():
        for j, y in b.items():
            z[(i+j) % n] += x*y
    return z


def shifted(poly, h, scalar=1):
    return {e+h: scalar*x for e, x in poly.items()}


def indices(n, exhaustive):
    if exhaustive:
        return list(range(n))
    return sorted({0, 1, 2, n//2, n//3, n-1, n//2+1, n//5})


class Field:
    """Polynomial basis x^f = sum rel_j x^j. Certify using a full generator."""
    def __init__(self, p, f):
        q = self.q = p**f
        n = self.n = q-1
        self.p, self.f = p, f
        self.digits = [[a//p**i % p for i in range(f)] for a in range(q)]
        self.add = [[sum((x+y) % p * p**i for i, (x, y) in enumerate(zip(u, v)))
                     for v in self.digits] for u in self.digits]
        self.neg = [u.index(0) for u in self.add]
        for rel in range(1, q):
            x, powers = 1, []
            while x != 0 and x not in powers:
                powers.append(x)
                x = self.add[p*x % q][sum(int(a*(x*p//q) % p)*p**i
                                           for i, a in enumerate(self.digits[rel]))]
            if len(powers) == n and x == 1:
                break
        ck(len(powers) == n and x == 1, 'primitive polynomial')
        self.rel = rel
        self.pow = powers
        self.log = [-1]*q
        for i, x in enumerate(powers):
            self.log[x] = i
        self.trace = [0]*q
        for i, x in enumerate(powers):
            w = 0
            for j in range(f):
                w = self.add[w][powers[(p**j*i) % n]]
            ck(w < p, 'trace to base')
            self.trace[x] = w
        self.norm = [0]+[self.pow[(self.log[x]*(n//(p-1))) % n] for x in range(1, q)]
        ck(all(0 < a < p for a in self.norm[1:]), 'norm to base')
        self.mul = [[self.pow[(self.log[x]+self.log[y]) % n] if x*y else 0
                     for y in range(q)] for x in range(q)]
        self.minus = [[self.add[x][self.neg[y]] for y in range(q)] for x in range(q)]
        self.inv = [0]+[self.pow[(-self.log[x]) % n] for x in range(1, q)]

    def gauss(self, e, sign=1):
        return Counter((e*i*self.p + sign*self.trace[x]*self.n) % (self.p*self.n)
                       for i, x in enumerate(self.pow))

    def jacobi(self, a, b):
        return Counter((a*i+b*self.log[self.minus[1][x]]) % self.n
                       for i, x in enumerate(self.pow) if x != 1)


def finite(p, f):
    E = Field(p, f)
    Q, n = E.q, E.n
    N = p*n
    logs, inv = E.log, E.inv
    plus, minus, mul = E.add, E.minus, E.mul
    phi_exp = n//2
    # The shared norm in finite field coordinates, including nonsplit primes.
    base = Field(p, 1)
    base_char = [0]+[base.log[E.norm[x]]*(n//(p-1)) for x in range(1, Q)]
    eta = base_char[E.pow[1]]
    ck(all((e-eta*logs[x]) % n == 0 for x, e in enumerate(base_char) if x),
       'norm character')
    for a in range(p-1):
        left = E.gauss(a*eta)
        right = {(e*(n//(p-1))): val for e, val in base.gauss(a).items()}
        z = {0: (-1)**(f-1)}
        for _ in range(f):
            z = conv(z, right, N)
        ck(canon(left, N) == canon(z, N), 'Hasse-Davenport including the trivial line')
    # Keep a direct enumeration of the two original unit coordinates.
    points = []
    for x, y in product(range(1, Q), repeat=2):
        t = plus[plus[1][x]][y]
        if x != E.neg[1] and y != E.neg[1] and t:
            idx = logs[plus[1][x]]+logs[plus[1][y]]-logs[x]-logs[y]
            points.append((t, idx % n))
    # Unramified dual, (4.4) k=l=0. Only target parity remains.
    for a in range(1, p-1):
        val = Counter((base_char[t]*a) % n for t, _ in points)
        ck(canon(val, n) == canon(Counter([0, base_char[E.neg[1]]*a]), n), 'parity')
    cases = indices(n, Q <= 19)
    xis = sorted(set(cases)-{0})
    nus = sorted(set(cases) | {(-a) % n for a in xis})
    probes = 0
    pole = n//2
    transformed, damaged = [], [0, 0, 0]
    for xi in xis:
        FF = [Counter() for _ in range(Q)]
        for t, idx in points:
            FF[t][idx*xi % n] += 1
        HH = [Counter() for _ in range(Q)]
        for z, v in product(range(1, Q), repeat=2):
            last = minus[1][mul[z][v]]
            if v != 1 and last:
                HH[z][(xi*(logs[minus[1][v]]-logs[v])+phi_exp*logs[last]) % n] += 1
        for t in range(1, Q):
            x, y = FF[t], FF[E.neg[t]]
            ck(canon(x, n) == canon(FF[inv[t]], n), 'reciprocity')
            ck(canon(x, n) == canon({-e: r for e, r in y.items()}, n), 'dual translate')
            damaged[0] += int(canon(x, n) != canon(y, n))
            if t == 1:
                ck(canon(x+Counter([0]), n) == canon(E.jacobi(pole, xi), n), 't=1')
            if t not in (1, E.neg[1]):
                z = E.pow[(logs[E.neg[4 % p]]+logs[t]-2*logs[minus[t][1]]) % n]
                ck(canon(x+Counter([0]), n) == canon(shifted(HH[z], xi*pole), n),
                   'quadratic pullback')
        for nu in nus:
            mellin = Counter()
            for z in range(1, Q):
                mellin.update(shifted(HH[z], nu*logs[z]))
            pair = conv(E.jacobi(-xi-nu, xi), E.jacobi(nu, phi_exp), n)
            ck(canon(mellin, n) == canon(pair, n), 'Jacobi product')
            # (55) before cancellation of Q^2. Use two-variable
            # additive and multiplicative characters in one cyclotomic ring.
            pot = {p*xi*phi_exp: 1}
            for e, s in [(xi, 1), (phi_exp, 1), (nu, 1), (nu, 1),
                         (-xi-nu, -1), (phi_exp-nu, -1)]:
                pot = conv(pot, E.gauss(e, s), N)
            left = {p*e: Q*Q*c for e, c in mellin.items()}
            ck(canon(left, N) == canon(pot, N), 'all Gauss factors')
            damaged[1] += int(canon(left, N) != canon(shifted(pot, p*xi*phi_exp), N))
            probes += 1
        for a in range(1, p-1):
            original = Counter((xi*idx+a*base_char[t]) % n for t, idx in points)
            via_sum = Counter()
            for t in range(1, Q):
                via_sum.update(shifted(FF[t]+Counter([0]), a*base_char[t]))
            ck(canon(original, n) == canon(via_sum, n), 'constant removal')
            wrong = Counter((xi*idx+a*logs[t]) % n for t, idx in points)
            damaged[2] += int(canon(original, n) != canon(wrong, n))
            transformed.append(canon(original, n))
    return [p, f, E.rel, len(points), len(xis), probes, len(transformed),
            damaged, hash_rows(transformed)]


def lattice_terms(p):
    census, slices, examples = [], 0, []
    for k in range(3):
        subs = set()
        for a in range(k+1):
            for b in range(k-a+1):
                c = k-a-b
                P = p**c
                units = [j for j in range(1, P) if j % p] or [1]
                g = next(g for g in units if len({pow(g, i, P)
                                                  for i in range(len(units))}) == len(units))
                ulog = {pow(g, i, P): i for i in range(len(units))}
                n = len(units)
                ps = p**k
                for u in units:
                    # Membership of all residue vectors decides each lattice.
                    sub = tuple((x, y) for x, y in product(range(ps), repeat=2)
                                if not x % p**a and not y % p**b
                                and not (x//p**a-u*(y//p**b)) % P)
                    ck(len(sub) == ps and sub not in subs, 'lattice parametrization')
                    subs.add(sub)
                    for e in range(n):
                        # Verify the integral on every nondeep shell by evaluating
                        # on a sufficiently fine quotient, reduced using ratios.
                        m = 0 if e == 0 else next(h for h in range(1, c+1)
                                                  if e*p**(h-1)*(p-1) % n == 0)
                        partial = Counter()
                        for j in range(c):
                            coeff = Counter((e*ulog[x]) % n for x in units
                                            if not (x-u) % (p**(c-j)))
                            ck(sum(coeff.values()) == p**j, 'ratio multiplicity')
                            val = canon(coeff, n)
                            want = canon({e*ulog[u]: p**j if m <= c-j else 0}, n)
                            ck(val == want, 'finite J shell')
                            partial.update({i: x*p**(c-j) for i, x in coeff.items()})
                            slices += 1
                        if c:
                            predicted = max(0, c-m+int(m > 0))*p**c
                            ck(canon(partial, n) == canon({e*ulog[u]: predicted}, n),
                               'linked shell coefficient')
                            if m == c and u == 1 and a+b == 0:
                                examples.append([k, e, predicted])
        # The triangular Hermite description gives the same count.
        ck(len(subs) == sum(p**j for j in range(k+1)), 'local index')
        if k == 2:
            chains = [sum(all((x-m*y) % p == 0 for x, y in sub)
                          for m in range(p)) + int(all(y % p == 0 for _, y in sub))
                      for sub in subs]
            ck(Counter(chains) == {1: p*p+p, p+1: 1}, 'T1 square')
        census.append(len(subs))
    return [p, census, slices, len(examples), hash_rows(examples)]


def cycles():
    out = []
    for f in range(1, 11):
        A = [[[i+2, (-1)**i], [i-1, 3-i]] for i in range(f)]
        # Trace of the permutation with linear maps along the cycle.
        first = sum(prod(A[i][w[i]][w[(i+1) % f]] for i in range(f))
                    for w in product(range(2), repeat=f))
        r = [[1, 0], [0, 1]]
        for b in A:
            r = [[sum(r[i][j]*b[j][k] for j in range(2))
                  for k in range(2)] for i in range(2)]
        direct = r[0][0]+r[1][1]
        ck(first == direct, 'cycle trace')
        out.append([f, first, prod(x[0][0]+x[1][1] for x in A)])
    return out


def cosets():
    # Actual ten local sums at a completely split q. Keep the integer
    # numerators up to a common Q^10. Include the principal term on both
    # sides only in this discrete inversion check.
    out = []
    for q, r in [(11, 5), (23, 11), (31, 5)]:
        E, n, D = Field(q, 1), q-1, (q-1)//r
        terms = []
        for x, y in product(range(1, q-1), repeat=2):
            t = (1+x+y) % q
            if t:
                u = (x+1)*(y+1)*pow(x*y, -1, q) % q
                terms.append((E.log[t], E.log[u]))
        labels = [1, 2, 2, 2, 3, 3, 3, 3, 3, 3]
        ck(all(2*(a-1) % n and 2*(a+1) % n for a in labels[1:]), 'isolated label')
        # Tables of offsets in the common character variable, and direct
        # products on the character side. These computations use different
        # contraction orders.
        grid = {(0, 0): 1}
        chi = [{0: 1} for _ in range(n)]
        for a in labels:
            src = Counter((t, u*a % n) for t, u in terms)
            dst = Counter()
            for (x, y), m in grid.items():
                for (i, j), b in src.items():
                    dst[((x+i) % n, (y+j) % n)] += m*b
            grid = dst
            for h in range(n):
                chi[h] = conv(chi[h], Counter((u*a+h*t) % n for t, u in terms), n)
        values, wrong = [], 0
        for c, z in product(range(D), range(n)):
            test, inverse, rhs = Counter(), Counter(), Counter()
            for h in range(c, n, D):
                test.update(shifted(chi[h], h*z))
                inverse.update(shifted(chi[h], -h*z))
            for (x, y), m in grid.items():
                if (x+z) % r == 0:
                    rhs[(y+(x+z)*c) % n] += m*r
            w = canon(test, n)
            ck(w == canon(rhs, n), 'coset orthogonality with twist')
            wrong += int(w != canon(inverse, n))
            values.append(w)
        out.append([q, r, D, len(values), wrong, hash_rows(values)])
    return out


def partitions():
    # Exhaust all pairs of characters of F_{q^f}^* in several residue algebras.
    # Work in discrete logs, using one generator for the splitting field.
    out = []
    for q, f in [(5, 2), (7, 2), (3, 3), (3, 4), (3, 5)]:
        n = q**f-1
        # In T(k) embeddings of a single residue x have logs x*q^j.
        # Its dual slot has log a*q^(-j) under the norm from split slots.
        pos = [pow(q, j, n) for j in range(f)]
        neg = [pow(q, -j, n) for j in range(f)]
        cache = {}
        bins, paired, rejects, exceptional = Counter(), 0, 0, 0
        for a, b in product(range(n), repeat=2):
            values = [z*c % n for z in (a, b) for c in neg]
            blocks = {}
            for i, u in enumerate(values):
                if 8*u % n:
                    w = min(2*u % n, -2*u % n)
                    blocks.setdefault(w, []).append((i, 1 if w == 2*u % n else -1))
            if any(len(v) < 2 for v in blocks.values()):
                rejects += 1
                continue
            v = len(blocks)
            ck(2*v <= 2*f, 'exception rank')
            paired += int(v == f)
            bins[v] += 1
            equations = tuple(sorted((sum(s*pos[i % f] for i, s in row if i < f) % n,
                                      sum(s*pos[i % f] for i, s in row if i >= f) % n)
                                     for row in blocks.values()))
            if equations not in cache:
                ker = [(x, y) for x, y in product(range(n), repeat=2)
                       if all((u*x+w*y) % n == 0 for u, w in equations)]
                # A subgroup is tested against generators by first fixing x=0
                # and then using the least positive attainable x.
                generators = [next(((x, y) for x, y in ker if not x and y), (0, 0)),
                              next(((x, y) for x, y in ker if x), (0, 0))]
                ck(n*n % len(ker) == 0 and n*n//len(ker) <= (q+1)**v, 'index')
                cache[equations] = (generators, len(ker))
            gs, order = cache[equations]
            ck(all(8*(a*x+b*y) % n == 0 for x, y in gs), 'annihilator coset')
            exceptional += int(any((a*x+b*y) % n for x, y in gs))
        ck(sum(bins.values())+rejects == n*n, 'partition total')
        out.append([q, f, rejects, sorted([i, x] for i, x in bins.items()),
                    paired, len(cache), exceptional])
    return out


def signed_pairs():
    # Split five pairs. The residue on a denominator slot is kept nonzero.
    cases = []
    for q in [7, 11, 13, 17, 19, 23, 29]:
        counts = []
        for s in [1, -1]:
            hits = singular = off = 0
            cayley = lambda a: (a-1)*pow(a+1, -1, q) % q
            for u in range(1, q):
                v = pow(u, s, q)
                if u == q-1:
                    ck(v == q-1, 'whole singular pair')
                    singular += 1
                    continue
                x, y = cayley(u), cayley(v)
                ck((x-s*y) % q == 0, 'linear image')
                if x:
                    ck((pow(x, -1, q)-s*pow(y, -1, q)) % q == 0, 'inverse stability')
                    off += int(x != y)
                hits += 1
            counts.append([hits, singular, off])
        cases.append([q, counts])
    return cases


def enclosure(a, b, precision=10**16):
    low = int(precision*a)
    high = -((-precision*b.numerator)//b.denominator)
    ck(high-low == 1 and F(low, precision) <= a <= b <= F(high, precision), 'directed bracket')
    return [low, high]


def powers():
    x = F('0.26096')/8
    lo = sum((-x)**j/factorial(j) for j in range(20))
    hi = lo + x**20/factorial(20)
    alpha = [3-F(12, 5)*p for p in (hi, lo)]
    def vector(a):
        l = (a-F(1, 2))/2
        d = F(3, 2)*(1+a)/(10-l+3*(1+a))
        y = (1+a)/(2*d)
        dual = F(10, 3)+F(25, 4)+F(5, 3)*l
        ck(7*l > 1-a and 8*l < 1 and F(1, 2)+l == a-l, 'amplifier')
        ck(dual < 10-l and 4 < y < 5 and 6*y*(F(1, 2)-d) == 10-l, 'escape')
        return [a, l, d, 1-d, y, 10-l, dual, (9-a)/10]
    ends = [vector(a) for a in alpha]
    brackets = [enclosure(min(v), max(v)) for v in zip(*ends)]
    low = F(2, 3)
    high = F(17, 25)
    for a in [low, high]:
        r = vector(a)
        ck(5+3*r[1] < F(25, 4), 'long height')
    # Exact optimization of both elementary count curves.
    torus = []
    for v in range(6):
        h = F(10*(10-v), 20-v)
        z = v+F(10-v, 10)*h
        ck(z == v+10-v-h == F(100, 20-v), 'intersection')
        torus.append([v, str(h), str(z)])
    ck(F(torus[4][2]) == F(25, 4) < F(torus[5][2]), 'unpaired tension')
    large = []
    for m in range(6, 11):
        a = F(3*m, 8)-(m-5)
        ck(a <= F(5, 4), 'short lattice')
        large.append(str(a))
    # Uniform inequalities in (40) and on both interpolation boundaries.
    tests = []
    for d0 in [F(1, 6), F('0.169')]:
        J = lambda t: F(5, 2)*d0-(2-5*d0)*(d0+t)
        bound = [J(F('.15')), J(F('-.04'))-F('.20'), J(F('-.08')),
                 3*F('.145')-2*d0, 6+d0/F('.145')]
        ck(bound[0] > F('.04') and bound[1] > 0 and bound[2] > F('.31')
           and bound[3] > 0 and bound[4] < F('7.2'), 'subharmonic slopes')
        tests.append(list(map(str, [d0]+bound)))
    return dict(precision=10**16, bracket=brackets, torus=torus, large=large,
                singular=str(5+F(16, 14)), slopes=tests)


FIELDS = [(5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1),
          (3, 2), (5, 2), (7, 2), (3, 3), (3, 4), (3, 5)]


def run():
    return dict(powers=powers(), fields=[finite(*z) for z in FIELDS],
                local=[lattice_terms(p) for p in (3, 5, 7)], cycle=cycles(),
                tori=partitions(), pairs=signed_pairs(), cosets=cosets())


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True, separators=(',', ':')))
