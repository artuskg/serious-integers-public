#!/usr/bin/env python3
"""H4 custodian, protocol 803fc2c. Run offline, Python -B, with SymPy.

Both submissions are JSON arrays (UTF-8; no repeated keys, floats or booleans as
numbers). Integers are JSON integers, rationals integers or strings "-3/5".
Indices of vectors and branch splits are zero-based. See H4_CUSTODIAN_RECEIPT.md.

Mode 1: {instance_id,window_id,M,K, ANSWER}. Mode 2: {N,triple,window_id,M,K,
C,a, ANSWER [,diagnostics]}. ANSWER is exactly one of u:[integers], dual:{z,w},
bnb:TREE or timeout:true. A TREE splits {j,at,left,right} at x[j]<=at vs >=at+1;
a Farkas leaf {y,mu} proves max_box (y C + mu A)x < mu b. A=a cleared to
primitive integral coordinates, b=1 by sign symmetry; mu>=0. For an equality
request (primitive-response minimum), use A=a,b=r_M, mu unrestricted.

Diagnostics may be partial. r_M, S_f; LP:{x,v,D_f}, D_f_over_S_f; t_f and
kappa_1:{lo,hi,u[,proof]} where proof is {dual:...} or {bnb:...} excluding
lo-1 unless the lower bound already follows; response_over_r, t_D_over_r,
t_over_ceil, loss (interval-derived quantities given as [lo,hi] or a scalar
for a point). covrad:{lower,point[,tree]} and/or {upper[,basis]}; projection:
{weights,v,norm2_sq,norm_inf,ratio}, weights on ceil(M/2)..M, v a full row
in C. Nonnegative radicals are {"sqrt": rational}. No external services.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from hmac import compare_digest
from itertools import combinations, product
import json
from math import gcd, isqrt, lcm, prod, ceil, floor
import os
from pathlib import Path
import re
from time import perf_counter

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form


A_COMMIT = 'dab11f2328b9c0e0326ccfb015a7abb6cbaba4f550393a2b9e23e9405797f035'
B_COMMIT = '6a9d264b63cf576bf9dba16a653d41821716c553a58241fb1a369f80c1191020'
TOYS = frozenset((30, 42, 66, 114))
MOD = 2147483647
CONVENTION = ('In (a,b,-c) take first odd A and even B. Negate both if A=1 mod 4. '
              'y^2=x(x-A)(x+B); minimal [1,(B-A-1)/4,0,-AB/16,0]. '
              'a_2=+1 iff B-A-1=0 mod 8, else -1. At odd p use negative '
              'Legendre sum, including bad primes. a_1=1; bad Euler factor linear.')
MASKED, OPEN, SEALED = ('masked_challenge.json', 'unmasked_challenge.json',
                        'custodian_sealed_keys.json')


class Invalid(ValueError):
    pass


def check(ok, message):
    if not ok:
        raise Invalid(message)


def digest(data):
    return sha256(data).hexdigest()


def fields(obj, required, optional=''):
    req = set(required.split())
    check(type(obj) is dict and req <= obj.keys() <= req.union(optional.split()),
          'unexpected or missing fields: expected ' + required)


def integer(x):
    check(type(x) is int, 'expected JSON integer')
    return x


def rational(x):
    if type(x) is int or type(x) is Q:
        return x
    check(type(x) is str and re.fullmatch(r'-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?', x),
          'expected exact rational')
    return Q(x)


def vec(v, m, parse=rational):
    check(type(v) is list and len(v) == m, 'vector length')
    return [parse(x) for x in v]


def matrix(c, d, m, parse=rational):
    return vec(c, d, lambda row: vec(row, m, parse))


def as_json(x):
    if isinstance(x, Q):
        return str(x) if x.denominator != 1 else x.numerator
    raise TypeError('non-rational object')


def encode(obj):
    return (json.dumps(obj, default=as_json, separators=(',', ':'), sort_keys=True) + '\n').encode('ascii')


def decode(data):
    def distinct(items):
        out = dict(items)
        check(len(out) == len(items), 'duplicate JSON key')
        return out

    def bad(_):
        raise Invalid('inexact JSON number')

    return json.loads(data.decode('utf8'), object_pairs_hook=distinct, parse_float=bad, parse_constant=bad)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def norm(x):
    return max(map(abs, x))


def l1(x):
    return sum(map(abs, x))


def clear(x):
    q = 1
    for a in x:
        if type(a) is not int:
            q = lcm(q, a.denominator)
    return [int(v*q) for v in x] if q != 1 else list(map(int, x)), q


def primitive(x):
    a = clear(x)[0]
    g = gcd(*a)
    check(g, 'zero row')
    return a if g == 1 else [t//g for t in a]


def transpose(c):
    return [list(t) for t in zip(*c, strict=True)]


# The eligibility code has no call path to modular symbols or window parameters.
@cache
def radical(x):
    k, y = 2, 1
    while k*k <= x:
        if x % k == 0:
            y *= k
            while x % k == 0:
                x //= k
        k += 1 if k == 2 else 2
    return y*x


def legendre_sum(p, a, b):
    # Table of quadratic characters, including chi(0)=0, not point sampling.
    chi = [-1]*p
    chi[0] = 0
    for x in range(1, (p+1)//2):
        chi[x*x % p] = 1
    return -sum(chi[x*(x-a)*(x+b) % p] for x in range(p))


def eligibility():
    X = sorted({i**j for i in range(1, 25) for j in range(1, 18) if i**j <= 10**6})
    triples = {(*sorted((a, b)), a+b) for x, y in combinations(X, 2) if gcd(x, y) == 1
               for a, b in ((x, y), (x, y-x)) if a+b <= 10**6 and a*b*(a+b) % 32 == 0}
    groups = defaultdict(dict)
    for t in sorted(triples):
        a, b, c = t
        n = prod(map(radical, t))  # pairwise coprime
        if 120 <= n <= 800 and (c >= 2*n or c <= n):
            groups[n][t] = tuple(abs(legendre_sum(p, a, b))
                                 for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31) if n % p)
    pool = {}
    for n, sig in groups.items():
        pairs = [(t, u) for t in sig for u in sig
                 if t[2] >= 2*n and u[2] <= n and sig[t] != sig[u]]
        if pairs:
            pool[n] = pairs
    counts = len(X), len(triples), len(pool), sum(map(len, pool.values()))
    check(counts == (116, 2907, 6, 29), 'eligibility census')
    return pool, counts


def select(pool, seed, count):
    def key(tag, text):
        data = text.encode('ascii')
        return sha256(seed + tag + data).digest(), data

    def pkey(n, pair):
        return key(b'P:', str(n) + ':' + ','.join(map(str, pair[0]+pair[1])))

    check(len(seed) == 32 and len(pool) >= count, 'seed or pool size')
    return [(n, min(pool[n], key=lambda pair: pkey(n, pair)))
            for n in sorted(pool, key=lambda n: key(b'L:', str(n)))[:count]]


def check_share(raw, expected, pin):
    check(type(expected) is str and compare_digest(expected, pin), 'unexpected commitment')
    if re.fullmatch(rb'[0-9a-f]{64}(?:\r?\n)?', raw):
        raw = bytes.fromhex(raw[:64].decode('ascii'))
    check(len(raw) == 32 and compare_digest(digest(raw), expected), 'share commitment mismatch')
    return raw


def committed(path, expected, pin):
    with open(path, 'rb') as f:
        return check_share(f.read(67), expected, pin)


def xor32(a, b):
    check(len(a) == len(b) == 32, 'share length')
    return bytes(x ^ y for x, y in zip(a, b))


# Only draw() constructs a production scope, after BOTH commitments. In particular
# there is no command-line arbitrary-level/seed override, nor a retry/redraw loop.
class Level:
    def __init__(self, n, allowed=TOYS):
        check(type(n) is int and n in allowed and n % 2 == 0, 'out-of-scope level')
        self.n = n
        self.ps = ps = tuple(int(p) for p in sp.factorint(n))
        check(prod(ps) == n, 'not squarefree')
        self.index = prod(p+1 for p in ps)
        e2, e3 = (prod(1 + int(sp.kronecker_symbol(a, p)) for p in ps) for a in (-4, -3))
        d12 = 12 + self.index - 3*e2 - 4*e3 - 6*(1 << len(ps))
        check(d12 > 0 and d12 % 12 == 0, 'genus')
        self.D, self.B = d12//12, self.index//6
        self.m0 = max(2*self.B, 4*self.D)
        self.k0 = (isqrt(self.m0-1)+2)//2
        self.m1 = int(sp.integer_nthroot(n**4-1, 3)[0])+1
        j = 0
        while 8*j**3 < (n-1).bit_length()**2:
            j += 1
        self.s = 1 << j
        self.windows = ((self.m0, self.s*self.k0), (self.m1, self.s))
        check(self.m1 >= self.m0 and 4*(self.k0-1)**2 < self.m0 <= 4*self.k0**2
              and (self.m1-1)**3 < n**4 <= self.m1**3, 'window arithmetic')

    def frey(self, triple, spf):
        a, b, c = triple
        check(0 < a < b and gcd(a, b) == 1 and a+b == c and a*b*c % 32 == 0
              and prod(map(radical, triple)) == self.n, 'Frey conductor')
        parts = (a, b, -c)
        A, B = (next(x for x in parts if x % 2 == parity) for parity in (1, 0))
        if A % 4 == 1:
            A, B = -A, -B
        check(A % 4 == 3 and B % 32 == 0 and gcd(A*A+A*B+B*B, self.n) == 1,
              'signed minimal model')
        out = [0, 1]
        for j in range(2, len(spf)):
            p, r = spf[j], j//spf[j]
            if j == 2:
                v = 1 if (B-A-1) % 8 == 0 else -1
            elif r == 1:
                v = legendre_sum(p, A % p, B % p)
                check((abs(v) == 1 if self.n % p == 0 else
                       v*v <= 4*p and (p+1-v) % 4 == 0), 'prime trace')
            else:
                v = out[p]*out[r] - (p*out[r//p] if r % p == 0 and self.n % p else 0)
            out.append(v)
        return (A, B), out[1:]


def sieve(m):
    spf = list(range(m+1))
    for p in range(2, isqrt(m)+1):
        if spf[p] == p:
            for i in range(p*p, m+1, p):
                if spf[i] == i:
                    spf[i] = p
    return spf


# Sparse exact elimination of the Manin presentation. A pivot expresses one
# symbol in later ones. Back substitution is over Q, not a modular guess.
def quotient(size, relations):
    piv = {}
    for rel in sorted(relations, key=lambda r: (len(r), r)):
        row = defaultdict(int)
        for j in rel:
            row[j if j >= 0 else ~j] += 1 if j >= 0 else -1
        row = {j: a for j, a in row.items() if a}
        while row:
            i = min(row)
            if i not in piv:
                g = gcd(*row.values())
                piv[i] = {j: v//g for j, v in row.items()}
                break
            b, c = piv[i], row[i]
            row = {j: val for j in row.keys() | b.keys()
                   if (val := b[i]*row.get(j, 0) - c*b.get(j, 0))}
    free = [i for i in range(size) if i not in piv]
    coords = {j: {i: Q(1)} for i, j in enumerate(free)}
    for i in sorted(piv, reverse=True):
        x = defaultdict(int)
        for j, v in piv[i].items():
            if i != j:
                for k, t in coords[j].items():
                    x[k] -= t*v/piv[i][i]
        coords[i] = {k: t for k, t in x.items() if t}
    h = lcm(*(v.denominator for row in coords.values() for v in row.values()))
    proj = [{j: int(v*h) for j, v in coords[i].items()} for i in range(size)]
    for rel in relations:
        r = defaultdict(int)
        for i in rel:
            for j, t in proj[i if i >= 0 else ~i].items():
                r[j] += t if i >= 0 else -t
        check(not any(r.values()), 'Manin projection')
    return free, proj, h


def mod_echelon(rows, width, prime=MOD, stop=None):
    # A nonzero minor mod a prime proves the corresponding Q-rank lower bound.
    piv = {}
    for row in rows:
        r = list(row)
        for j in sorted(piv):
            if r[j] % prime:
                u, c = piv[j], r[j] % prime
                for i in range(j, width):
                    r[i] -= c*u[i]
        for i, t in enumerate(r):
            if t % prime:
                q = pow(t, -1, prime)
                piv[i] = [a*q % prime for a in r]
                break
        if len(piv) == (stop or width):
            break
    return piv


def independent(c):
    if len(mod_echelon(c, len(c[0]))) != len(c):
        check(sp.Matrix(c).rank() == len(c), 'rank deficient matrix')


def lift_line(rows, d, final=False):
    """Reconstruct a primitive one-dimensional nullspace; certify over Z.

    Modular elimination only accelerates the proposal. Exact annihilation plus
    a rank d-1 minor suffices. Large entries/bad reduction fall back to Q.
    """
    piv = mod_echelon(rows, d, stop=d-1)
    if len(piv) == d-1:
        v = [int(i not in piv) for i in range(d)]
        for j in sorted(piv, reverse=True):
            v[j] = -dot(piv[j], v) % MOD
        def recover(t):
            a, b, x, y = MOD, t, 0, 1
            while 2*b*b > MOD:
                q = a//b
                a, b, x, y = b, a-q*b, y, x-q*y
            return Q(b, y)
        z = primitive([recover(t) for t in v])
        if all(dot(row, z) == 0 for row in rows):
            return z
    if not final:
        return None
    null = sp.Matrix(rows).nullspace()
    check(null, 'empty Frey eigenline')
    return primitive([Q(t) for t in null[0]]) if len(null) == 1 else None


def unpack(x, length, bits):
    half = 1 << (bits-1)
    mask = 2*half-1
    out = []
    for _ in range(length):
        t = ((x+half) & mask)-half
        x = (x-t) >> bits
        out.append(t)
    check(x == 0, 'packed vector overflow')
    return out


class Symbols:
    """Full cuspidal plus homology, *not* the primitive subspace.

    For a cyclic cusp v, F[:,j-1]=T_j v gives the complete rational Fourier
    space: the Hecke pairing identifies functionals on the algebra with forms.
    Surjectivity onto plus homology is CERTIFIED by D independent columns
    through Sturm. This keeps every old multiplicity (U_p, not T_p at p|N).
    No eigenfield factoring, projection to away-prime lines or database.
    """
    def __init__(self, level, m):
        self.L, self.m = level, m
        self.spf, self.ops = sieve(m), {}
        n, ps, size = level.n, level.ps, level.index
        # Precompute the whole P^1 lookup, avoiding gcd/inversions in hot paths.
        local = []
        for p in ps:
            local.append([[p if not c else d*pow(c, -1, p) % p for d in range(p)]
                          for c in range(p)])
        ids, reps, table = {}, {}, []
        for c in range(n):
            rows = [a[c % p] for p, a in zip(ps, local)]
            for d in range(n):
                if gcd(c, d, n) != 1:
                    table.append(-1)
                    continue
                key = tuple(row[d % p] for row, p in zip(rows, ps))
                k = ids.setdefault(key, len(ids))
                table.append(k)
                if k not in reps and gcd(c, d) == 1:
                    reps[k] = c, d
        check(len(ids) == len(reps) == size, 'projective classes')

        def ix(c, d):
            j = table[(c % n)*n+d % n]
            check(j >= 0, 'nonprimitive symbol')
            return j

        rel = set()
        for i, (c, d) in reps.items():
            rel.add(tuple(sorted((i, ix(d, -c)))))
            rel.add(tuple(sorted((i, ix(d, -c-d), ix(-c-d, c)))))
            j = ix(-c, d)
            if i < j:
                rel.add((i, ~j))
        free, proj, self.h = quotient(size, rel)
        self.width = len(free)
        cusps = sp.divisors(n)
        bd = sp.zeros(len(cusps), len(free))
        self.lifts = []
        for j, i in enumerate(free):
            c, d = reps[i]
            bd[cusps.index(gcd(c, n)), j] += 1
            bd[cusps.index(gcd(d, n)), j] -= 1
            a = pow(d, -1, c) if c else 1
            b = (a*d-1)//c if c else 0
            check(a*d-b*c == 1, 'SL2 lift')
            self.lifts.append(((a, c), (b, d)))
        rr, tree = bd.rref()
        self.idx = [i for i in range(len(free)) if i not in tree]
        check(len(tree) == len(cusps)-1 and len(self.idx) == level.D, 'cuspidal genus')
        self.cycles = []
        for j in self.idx:
            # The boundary is a graph incidence matrix. Fundamental cycles
            # have entries 0,+1,-1 and a left inverse given by idx.
            col = {j: 1}
            for i, k in enumerate(tree):
                if rr[i, j]:
                    check(abs(rr[i, j]) == 1, 'boundary not integral')
                    col[k] = -int(rr[i, j])
            self.cycles.append(col)
        self.boundary = [list(map(int, r)) for r in bd.tolist()]
        # Signed Kronecker packing. Each path has < 2*bit_length(den)+2
        # convergents and each image has <= m+1 paths per endpoint. Unpack
        # BEFORE combining different endpoints. No cross-digit carry.
        vmax = max(abs(x) for row in proj for x in row.values())
        self.bits = 2 + (vmax*(m+1)*(2*(m*n).bit_length()+2)).bit_length()
        values = [sum(v << (j*self.bits) for j, v in col.items()) for col in proj]
        self.table = [values[j] if j >= 0 else None for j in table]

    def endpoint(self, p, x, y):
        # Infinity -> x/y; the p+1st lift is omitted at bad primes. This
        # also works on unreduced fractions. p=1 denotes the identity.
        n, tab = self.L.n, self.table
        total = 0
        good = p > 1 and n % p != 0
        for r in range(p + good):
            u, v = (x+r*y, p*y) if r < p else (p*x, y)
            prev, cur, sign = 1, 0, -1
            while v:
                q, rem = divmod(u, v)
                prev, cur = cur, prev+q*cur
                total += tab[(sign*cur % n)*n + prev % n]
                u, v, sign = v, rem, -sign
        return unpack(total, self.width, self.bits)

    def cusp(self, col):
        check(all(dot(row, col) == 0 for row in self.boundary), 'noncuspidal Hecke image')
        return [col[j] for j in self.idx]

    def image(self, p, paths):
        col = [0]*self.width
        for xy, c in paths.items():
            if c:
                col = [a+c*b for a, b in zip(col, self.endpoint(p, *xy))]
        return self.cusp(col)

    def operator(self, p):
        # h*T_p, needed only for small primes in the multiplicative recurrence.
        if p not in self.ops:
            ends = {xy: self.endpoint(p, *xy) for xy in {v for lift in self.lifts for v in lift}}
            cols = []
            for cycle in self.cycles:
                col = [0]*self.width
                for j, c in cycle.items():
                    a, b = self.lifts[j]
                    col = [x+c*(u-v) for x, u, v in zip(col, ends[a], ends[b])]
                cols.append(self.cusp(col))
            self.ops[p] = transpose(cols)
        return self.ops[p]

    def apply(self, p, v):
        t = [dot(row, v) for row in self.operator(p)]
        if self.h != 1:
            check(all(x % self.h == 0 for x in t), 'projection denominator')
            t = [x//self.h for x in t]
        return t

    def extend(self, paths, cols, stop):
        # cols[j] is h*T_j v. Large primes require ONE path image rather
        # than a full D by D operator; all composites use a small factor.
        for j in range(len(cols), stop+1):
            p = self.spf[j]
            r = j//p
            if j == 1 or (r == 1 and p*p > self.m):
                col = self.image(j, paths)
            else:
                col = self.apply(p, cols[r])
                if r % p == 0 and self.L.n % p:
                    col = [x-p*y for x, y in zip(col, cols[r//p])]
            cols.append(col)

    def candidates(self):
        n = self.L.n
        # Single-endpoint loops are especially cheap for large primes.
        for a in range(2, min(n//2+1, 25)):
            if gcd(a, n) == 1:
                yield {(a, n): 1}
        # These span the entire cusp kernel if no single loop is cyclic.
        for cycle in self.cycles:
            paths = defaultdict(int)
            for j, c in cycle.items():
                a, b = self.lifts[j]
                paths[a] += c
                paths[b] -= c
            yield {t: b for t, b in paths.items() if b and t[1]}

    def full(self, exact=False):
        b, d = self.L.B, self.L.D
        def rank(rows):
            return sp.Matrix(rows).to_DM().rank() if exact else len(mod_echelon(rows, d))

        best, paths, cols = 0, {}, None
        for trial in self.candidates():
            initial = [None]
            self.extend(trial, initial, b)
            trial_rank = rank(initial[1:])
            if trial_rank == d:
                paths, cols, best = trial, initial, trial_rank
                break
            if trial_rank and not best:
                best, paths, cols = trial_rank, trial, initial
            elif trial_rank and (joint := rank(cols[1:]+initial[1:])) > best:
                # The Hecke module is cyclic. Over characteristic zero generic
                # sums combine supports. A nonzero minor has degree <= D.
                for k in range(1, d+2):
                    combo = [None] + [[a+k*t for a, t in zip(v, w)]
                                      for v, w in zip(cols[1:], initial[1:])]
                    r = rank(combo[1:])
                    if r == joint:
                        paths = {z: paths.get(z, 0)+k*trial.get(z, 0)
                                 for z in paths.keys() | trial.keys()}
                        best, cols = r, combo
                        break
                if best == d:
                    break
        if best < d and not exact:
            return self.full(exact=True)  # unlucky reduction, same selected level
        check(best == d, 'cyclic vector not certified through Sturm')
        self.extend(paths, cols, self.m)
        return transpose(cols[1:])

    def delete(self, full, triple):
        # Right eigenline in homology -> its annihilator consists precisely
        # of the functionals with no f component. Left eigenline -> signed
        # Fourier row, checked independently at EVERY index including U_p.
        model, a = self.L.frey(triple, self.spf)
        d = self.L.D
        left, right = [], []
        primes = [p for p in range(2, self.L.B+1) if self.spf[p] == p]
        for p in primes:
            diff = [[x - (self.h*a[p-1] if i == j else 0) for j, x in enumerate(row)]
                    for i, row in enumerate(self.operator(p))]
            right.extend(diff)
            left.extend(transpose(diff))
            if p < 5 and p < self.L.B:
                continue
            h = lift_line(right, d, p == primes[-1])
            if h is None:
                continue
            f = lift_line(left, d, p == primes[-1])
            if f is not None:
                break
        else:
            raise Invalid('Frey orbit not isolated')
        scale = sum(v*row[0] for v, row in zip(f, full))
        check(scale and dot(h, f) and all(dot(f, col) == scale*y for col, y in zip(zip(*full), a)),
              'signed orbit mismatch')
        i = min((j for j in range(d) if h[j]), key=lambda j: abs(h[j]))
        comp = [primitive([h[i]*x-h[j]*y for x, y in zip(row, full[i])])
                for j, row in enumerate(full) if j != i]
        independent([row[:self.L.B] for row in [a]+comp])
        return model, comp, a


class Stream:
    """Domain-separated SHA-256 counter stream, unbiased Fisher-Yates."""
    def __init__(self, seed, ident):
        self.root = sha256(seed+b'MASK:'+ident.encode('ascii')).digest()
        self.counter = 0
        self.buf = b''

    def below(self, n):
        check(0 < n < 2**32, 'stream range')
        while True:
            if not self.buf:
                self.buf = sha256(self.root+self.counter.to_bytes(8, 'big')).digest()
                self.counter += 1
            u, self.buf = int.from_bytes(self.buf[:4], 'big'), self.buf[4:]
            if u < (2**32//n)*n:
                return u % n

    def signed(self, n):
        return (1-2*self.below(2))*(1+self.below(n))

    def permutation(self, n):
        a = list(range(n))
        for j in range(n-1, 0, -1):
            i = self.below(j+1)
            a[i], a[j] = a[j], a[i]
        return a


def combination(coeff, c):
    row = [0]*len(c[0])
    for k, r in zip(coeff, c, strict=True):
        if k:
            row = [x+k*y for x, y in zip(row, r)]
    return row


def mask_spec(seed, ident, d, m):
    rng = Stream(seed, ident)
    # Signed permutation then three layers of disjoint unit shears. The
    # determinant stays +/-1, row l1 <= 3^3. Store the actual row matrix.
    rows = []
    for i in rng.permutation(d):
        v = [0]*d
        v[i] = rng.signed(1)
        rows.append(v)
    for _ in range(3):
        order = rng.permutation(d)
        for i, j in zip(order[::2], order[1::2]):
            k = rng.signed(2)
            rows[i] = [x+k*y for x, y in zip(rows[i], rows[j])]
    cols = [rng.signed(1)*(j+1) for j in rng.permutation(m)]
    return dict(rows=rows, columns=cols, shift=[rng.signed(3) for _ in range(d)],
                scale=rng.signed(5))


def signed(row, cols):
    return [row[j-1] if j > 0 else -row[-j-1] for j in cols]


def undo(v, cols):
    out = [None]*len(cols)
    for x, j in zip(v, cols, strict=True):
        out[abs(j)-1] = x if j > 0 else -x
    return out


def transform(c, a, mask):
    cols = mask['columns']
    mat = [signed(combination(t, c), cols) for t in mask['rows']]
    v = combination(mask['shift'], c)
    return mat, signed([mask['scale']*x+y for x, y in zip(a, v)], cols)


def chain(d, m, k):
    # u[j+1]=(2^(j+1)-1)u[0]. The last nonfree coordinate forces u[0]=0.
    q = (1 << d)-1
    check(d >= 1 and m > d and q > k, 'chain not strictly obstructed')
    c = []
    for i in range(d):
        row = [0]*m
        row[0], row[i+1] = 1, -1
        if i:
            row[i] = 2
        c.append(row)
    a = [1]+[0]*(m-1)
    w = a.copy()
    w[d] = Q(-1, q)
    check(combination([1 << i for i in reversed(range(d))], c) == [q*x for x in w]
          and k*sum(abs(x-y) for x, y in zip(a, w)) < 1, 'chain dual')
    return c, a, dict(z=a, w=w)


def public_spec(L, pair, windows):
    (a, b, c), (x, y, z) = pair
    return dict(N=L.n, a=a, b=b, c=c, a2=x, b2=y, c2=z, M_0=windows[0][0],
                K_0=windows[0][1], M_1=windows[1][0], K_1=windows[1][1], s=L.s)


def reconstruct(L, pair, length):
    symbols = Symbols(L, length)
    full = symbols.full()
    return {t: symbols.delete(full, t) for t in dict.fromkeys(pair)}


def make_batch(selection, seed, *, fixtures=None):
    toy = fixtures is not None
    allowed = frozenset(n for n, _ in selection)
    check(len(allowed) == len(selection) == (3 if toy else 4), 'distinct level count')
    check(allowed == {30, 42, 66} if toy else all(120 <= n <= 800 for n in allowed),
          'separated challenge domains')
    masked, specs, records = [], [], {}

    def issue(n, w, m, k, c, a, triple=None, model=None, certificate=None):
        label = 'real' if triple else 'decoy'
        tag = f'{n}:{w}:{label}:' + ','.join(map(str, triple or ()))
        ident = digest(seed+b'ID:'+tag.encode('ascii'))[:32]
        check(ident not in records, 'identifier collision')
        mask = mask_spec(seed, ident, len(c), m)
        cm, am = transform(c, a, mask)
        masked.append(dict(instance_id=ident, window_id=w, M=m, K=k, C_masked=cm, a_masked=am))
        records[ident] = dict(label=label, N=n, window_id=w, M=m, K=k, triple=triple,
                              model=model, C=c, a=a, S_f=l1(a), mask=mask, certificate=certificate)

    for n, pair in selection:
        L = Level(n, allowed)
        windows = L.windows
        if toy:
            targets = fixtures[n]
            # At 30, d=2 and 2^d-1=3. Exercise a valid toy chain at K=2;
            # NEVER silently change a production cap. Duplicate toy orbits
            # are deliberate (30 and 42 have only one new line each).
            if n == 30:
                windows = tuple((m, 2) for m, _ in windows)
        else:
            targets = reconstruct(L, pair, L.m1)
            check(len(targets) == 2 and targets[pair[0]][2][:L.B] != targets[pair[1]][2][:L.B],
                  'not two distinct signed orbits')
        specs.append(public_spec(L, pair, windows))
        for w, (m, k) in enumerate(windows):
            for t in dict.fromkeys(pair):
                model, c, a = targets[t]
                check(len(c) == L.D-1 and len(a) >= m and all(len(r) == len(a) for r in c),
                      'incomplete target')
                issue(n, w, m, k, [r[:m] for r in c], a[:m], t, model)
            c, a, dual = chain(L.D-1, m, k)
            issue(n, w, m, k, c, a, certificate=dual)
    masked.sort(key=lambda t: (digest(seed+b'ORDER:'+t['instance_id'].encode('ascii')), t['instance_id']))
    public = {MASKED: encode(masked), OPEN: encode(dict(draw=specs, convention=CONVENTION))}
    manifest = {name: digest(data) for name, data in public.items()}
    public[SEALED] = encode(dict(manifest=manifest, instances=records))
    return public


def draw(args):
    # Validate the two externally supplied digests against the frozen ones
    # as well as the contents. No alternate seed or user-defined pool.
    a = committed(args.share_a_file, args.expected_share_a_sha256, A_COMMIT)
    b = committed(args.share_b_file, args.expected_share_b_sha256, B_COMMIT)
    seed = xor32(a, b)
    out = args.out_dir
    out.mkdir(mode=0o700, parents=True, exist_ok=True)
    check(not out.is_symlink() and not any(out.iterdir()), 'output directory must be empty')
    files = make_batch(select(eligibility()[0], seed, 4), seed)
    # Never overwrite, never log the seed or labels; release only the selected
    # challenge, never this private directory, to each solver.
    for name in (SEALED, MASKED, OPEN):
        fd = os.open(out/name, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(fd, 'wb') as f:
            f.write(files[name])
            f.flush()
            os.fsync(f.fileno())
        check(digest((out/name).read_bytes()) == digest(files[name]), 'write verification')
    print(json.dumps({n: digest(v) for n, v in files.items()}, sort_keys=True))


# Verification starts here. No call to Symbols, no search for a positive answer,
# no reuse of the sealed decoy proof as the solver's answer.
def pivot_columns(rows):
    d, m = len(rows), len(rows[0])
    for width in sorted({min(m, 2*d+24), m}):
        piv = mod_echelon([r[:width] for r in rows], width)
        if len(piv) == d:
            return sorted(piv)
    piv = sp.Matrix(rows).rref()[1]
    check(len(piv) == d, 'rank deficient matrix')
    return list(piv)


def take(c, cols):
    return [[row[i] for i in cols] for row in c]


def inverse(c):
    num, den = sp.Matrix(c).to_DM().inv_den()
    return [[int(x) for x in r] for r in num.to_list()], int(den)


def verify_product(left, right, factor, expected):
    """Exact left*right == factor*expected; batch columns by integer packing.

    Each balanced digit of a DIFFERENCE has magnitude < base/2. Thus integer
    zero is equivalent to coefficientwise zero, without a random fingerprint.
    """
    if len(left) < 12:
        for row, target in zip(left, expected, strict=True):
            check(combination(row, right) == [factor*x for x in target], 'different row spaces')
        return
    bound = max(map(l1, left))*max(map(norm, right)) + abs(factor)*max(map(norm, expected))
    size = (bound.bit_length()+8)//8
    half = 1 << (8*size-1)
    m = len(right[0])
    bias = int.from_bytes(half.to_bytes(size, 'little')*m, 'little')

    def pack(row):
        return int.from_bytes(b''.join((x+half).to_bytes(size, 'little') for x in row), 'little')-bias
    packed_rows = list(map(pack, right))
    for row, target in zip(left, expected, strict=True):
        check(dot(row, packed_rows) == factor*pack(target), 'different row spaces')


class Truth:
    def __init__(self, record, level):
        self.record, self.L = record, level
        self.m, self.k, self.d = record['M'], record['K'], level.D-1
        self.c = matrix(record['C'], self.d, self.m, integer)
        self.a = vec(record['a'], self.m, integer)
        self.mass = l1(self.a)
        check(self.a[0] == 1 and integer(record['S_f']) == self.mass, 'invalid sealed mark')
        self.F = [self.a]+self.c
        self.piv = pivot_columns(self.F)
        self._inv = self._r = None

    def coordinates(self, x):
        if self._inv is None:
            self._inv = inverse(take(self.F, self.piv))
        num, den = self._inv
        v, b = clear(x)
        coeff = combination([v[i] for i in self.piv], num)
        g = gcd(den, *coeff)
        coeff, den = [z//g for z in coeff], den//g
        check(combination(coeff, self.F) == [den*t for t in v], 'row not in full space')
        return Q(coeff[0], den*b)

    def reconstruction(self, C, a):
        check(a == self.a, 'wrong signed Fourier row')
        c = [primitive(row) for row in C]
        # Same rank alone is insufficient. The invertible coordinate change
        # determined by a pivot minor MUST reproduce all M columns exactly.
        js = pivot_columns(self.c)
        sub = take(c, js)
        independent(sub)
        num, den = inverse(take(self.c, js))
        transition = [combination(row, num) for row in sub]
        verify_product(transition, self.c, den, c)

    def response(self):
        if self._r is None:
            # Image HNF of [a;C] Z^B. Its first column r*e1 supplies an
            # integral lift (no unsaturated rational-nullspace basis). The
            # first row of H^-1 is then checked on ALL M columns: since it
            # is integral there, every response is a multiple of r as well.
            block = sp.Matrix([row[:self.L.B][::-1] for row in self.F])
            # A full minor is a multiple of the image index. Bound HNF
            # coefficient growth on wide, dense systems by that modulus.
            js = pivot_columns([row[:self.L.B] for row in self.F])
            multiple = abs(int(sp.Matrix(take(self.F, js)).to_DM().det()))
            h = hermite_normal_form(block, D=multiple)
            check(h.shape == (self.d+1, self.d+1) and h.is_upper, 'image HNF')
            r = int(h[0, 0])
            check(r > 0, 'response index')
            t = [Q(1, r)]
            for j in range(1, self.d+1):
                t.append(-sum(t[i]*int(h[i, j]) for i in range(j))/int(h[j, j]))
            v, den = clear(t)
            check(all(x % den == 0 for x in combination(v, self.F)), 'response divisibility')
            self._r = r
        return self._r

    def lp(self, cert):
        fields(cert, 'x v D_f')
        x, v = vec(cert['x'], self.m), vec(cert['v'], self.m)
        D = rational(cert['D_f'])
        u, q = clear(x)
        check(D > 0 and norm(u) <= q and all(dot(row, u) == 0 for row in self.c)
              and dot(self.a, u) == D*q, 'LP primal')
        check(self.coordinates(v) == 0 and sum(abs(a-b) for a, b in zip(self.a, v)) == D,
              'LP dual or gap')
        return D

    def dual(self, cert, k, cols=None):
        fields(cert, 'z w')
        z, w = vec(cert['z'], self.m, integer), vec(cert['w'], self.m)
        if cols is not None:
            z, w = undo(z, cols), undo(w, cols)
        # Not just z outside C or dot(a,z)!=0! Require z = alpha*a + v
        # modulo the deleted rows, alpha nonzero, so z.u=0 forces a.u=0.
        check(k*sum(abs(x-y) for x, y in zip(z, w)) < 1, 'dual not strict')
        check(self.coordinates(w) == 0 and self.coordinates(z) != 0, 'dual target coset')


def witness(c, a, k, raw, response=None):
    u = vec(raw, len(a), integer)
    check(norm(u) <= k, 'witness exceeds cap')
    check(all(dot(row, u) == 0 for row in c), 'witness outside kernel')
    t = dot(a, u)
    check(t != 0 if response is None else t == response, 'wrong target response')
    return u, t


def exhaustive(c, a, bounds, tree, response=None):
    """Exact cover of the integer box with rational separating leaves.

    For nonzero response it suffices by symmetry to rule out A.u>=1.
    For kappa rule out a.u=r; for covering lower bounds just C.u=0.
    Support functions eliminate explicit nonnegative box multipliers.
    """
    m = len(bounds)
    target = None if a is None else (a if response is not None else primitive(a))
    rhs = response if response is not None else 1
    todo = [(tree, bounds)]
    while todo:
        node, box = todo.pop()
        check(type(node) is dict, 'malformed integer proof')
        if 'j' in node:
            fields(node, 'j at left right')
            j, k = integer(node['j']), integer(node['at'])
            check(0 <= j < m and box[j][0] <= k < box[j][1], 'invalid integer split')
            left, right = box.copy(), box.copy()
            left[j], right[j] = (box[j][0], k), (k+1, box[j][1])
            todo.extend(((node['right'], right), (node['left'], left)))
            continue
        fields(node, 'y mu')
        y, mu = vec(node['y'], len(c)), rational(node['mu'])
        check(mu == 0 if target is None else response is not None or mu >= 0,
              'wrong Farkas multiplier sign')
        v = combination(y, c)
        if target is not None:
            v = [s+mu*t for s, t in zip(v, target)]
        support = sum(x*(hi if x >= 0 else lo) for x, (lo, hi) in zip(v, box))
        check(support < mu*rhs, 'invalid Farkas leaf')


def refute(T, proof, k, *, c=None, a=None, cols=None, response=None):
    if 'dual' in proof:
        fields(proof, 'dual')
        T.dual(proof['dual'], k, cols)
    else:
        fields(proof, 'bnb')
        exhaustive(T.c if c is None else c, T.a if a is None else a,
                   [(-k, k)]*T.m, proof['bnb'], response)


def lp_certificate(T):
    """Fallback only for classifying a certified real B&B failure without LP.

    Exact bounded-variable simplex adapted from wave-20 short_hecke_frames.
    The independent primal/dual checker is authoritative, not the pivot rule.
    """
    m, c, a = T.m, T.c, T.a
    basis = pivot_columns(c)
    inv, scale = inverse(take(c, basis))
    inv = [row if scale > 0 else [-x for x in row] for row in inv]
    scale = abs(scale)
    tab = [combination(row, c) for row in inv]
    z = combination([a[j] for j in basis], tab)
    tab.append([scale*t-s for t, s in zip(a, z)])
    tab = [row+[-x for x in row] for row in tab]
    n = 2*m
    x = [0]*n
    # inv_den may have cancelled a common factor of det(B). Restore the
    # determinant before doing fraction-free basis exchanges.
    det = abs(int(sp.Matrix(take(c, basis)).det(method='domain-ge')))
    check(det % scale == 0, 'simplex scale')
    tab = [[v*(det//scale) for v in row] for row in tab]
    scale = det
    while True:
        moves = [(j+(n if x[j] else 0), j) for j, t in enumerate(tab[-1])
                 if (x[j] == 0 and t > 0) or (x[j] == scale and t < 0)]
        if not moves:
            break
        _, j = min(moves)  # Bland, including the upper-bound slacks
        sign = 1 if x[j] == 0 else -1
        choices = [(Q(1), j+(n if sign > 0 else 0), None)]
        for i, var in enumerate(basis):
            q = sign*tab[i][j]
            if q > 0:
                choices.append((Q(x[var], q), var, i))
            if q < 0:
                choices.append((Q(x[var]-scale, q), n+var, i))
        step, _, r = min(choices)
        if r is None:
            x[j] += sign*scale
            for i, var in enumerate(basis):
                x[var] -= sign*tab[i][j]
        else:
            pivot = tab[r]
            new = abs(pivot[j])
            check(new % step.denominator == 0, 'simplex exchange')
            inc = sign*step.numerator*(new//step.denominator)
            delta = {v: tab[i][j]*inc for i, v in enumerate(basis)}
            x = [(new*t-delta.get(i, 0))//scale for i, t in enumerate(x)]
            x[j] += inc
            row = pivot if pivot[j] > 0 else [-y for y in pivot]
            for i, u in enumerate(tab):
                tab[i] = row if i == r else [(new*t-u[j]*v)//scale for t, v in zip(u, row)]
            basis[r], scale = j, new
    u = [Q(t-v, scale) for t, v in zip(x[:m], x[m:])]
    v = [t-Q(b, scale) for t, b in zip(a, tab[-1])]
    cert = dict(x=u, v=v, D_f=dot(a, u))
    T.lp(cert)
    return cert


def classify(T, proof, D=None):
    # Integral Sturm generation for M>=B identifies r_M with the full Hecke
    # idempotent denominator. For squarefree N this equals m_f by ARS Thm 2.2
    # (wave-20 short_hecke_frames sections 3,4). Not used to build any key.
    r = T.response()
    if T.k*T.mass < r:
        return 'Mass'
    # z=alpha*a mod C integral implies alpha*r is a nonzero integer.
    # Strict dual therefore already proves K*D_f < 1/|alpha| <= r.
    if 'dual' in proof:
        return 'Real Cancellation'
    if D is None:
        D = lp_certificate(T)['D_f']
    return 'Real Cancellation' if T.k*D < r else 'Integral Lifting'


def radius(T, obj):
    fields(obj, '', 'lower point tree upper basis')
    result = {}
    if 'lower' in obj:
        lower = rational(obj['lower'])
        x = vec(obj.get('point'), T.m)
        check(lower >= 0 and all(dot(r, x) == 0 for r in T.F), 'covering test point')
        # Strictly closer points form an open box. A single impossible
        # coordinate suffices, otherwise require proof of lattice exclusion.
        bounds = [(floor(v-lower)+1, ceil(v+lower)-1) for v in x]
        if any(lo > hi for lo, hi in bounds):
            check('tree' not in obj, 'unneeded covering tree')
        else:
            exhaustive(T.F, None, bounds, obj.get('tree'))
        result['lower'] = lower
    else:
        check(not {'tree', 'point'} & obj.keys(), 'unbound covering point')
    if 'upper' in obj:
        # Any full-rank sublattice suffices. Nearest-integer rounding in
        # this basis costs at most half the largest coordinatewise l1 sum.
        upper = rational(obj['upper'])
        if 'basis' in obj:
            basis = matrix(obj['basis'], T.m-len(T.F), T.m, integer)
            independent(basis)
            check(all(dot(v, r) == 0 for v in basis for r in T.F), 'covering basis')
            need = max(l1(col) for col in zip(*basis))
        else:
            # Fundamental circuits scaled to primitive integral vectors.
            inv, den = inverse(take(T.F, T.piv))
            totals = [0]*len(T.F)
            need = 0
            for j, col in enumerate(zip(*T.F)):
                if j in T.piv:
                    continue
                nums = [dot(r, col) for r in inv]
                g = gcd(den, *nums)
                need = max(need, abs(den)//g)
                totals = [t+abs(v)//g for t, v in zip(totals, nums)]
            need = max(need, *totals)
        check(2*upper >= need and upper >= result.get('lower', 0), 'covering upper bound')
        result['upper'] = upper
    else:
        check('basis' not in obj, 'unbound covering basis')
    check(result, 'empty covering claim')
    return result


def radical_claim(value, square):
    if type(value) is dict:
        fields(value, 'sqrt')
        check(rational(value['sqrt']) == square, 'incorrect radical')
    else:
        x = rational(value)
        check(x >= 0 and x*x == square, 'incorrect norm')


def projection(T, obj):
    fields(obj, 'weights v norm2_sq norm_inf ratio')
    start = (T.m+1)//2-1
    weights = vec(obj['weights'], T.m-start)
    v = vec(obj['v'], T.m)
    check(min(weights) >= 0 and T.coordinates(v) == 0, 'projection weights or deleted row')
    diff = [a-b for a, b in zip(T.a[start:], v[start:])]
    scaled = [Q(w, n)*x for n, (w, x) in enumerate(zip(weights, diff), start+1)]
    check(all(dot(r[start:], scaled) == 0 for r in T.c), 'projection not orthogonal')
    sq = [x*y for x, y in zip(diff, scaled)]
    total, peak = sum(sq), max(sq)
    check(rational(obj['norm2_sq']) == total, 'projection norm squared')
    radical_claim(obj['norm_inf'], peak)
    if peak:
        radical_claim(obj['ratio'], Q(T.m, 2)*total*total/peak)
    else:
        check(obj['ratio'] is None, 'undefined zero-residual ratio')
    return {k: obj[k] for k in ('norm2_sq', 'norm_inf', 'ratio')}


def interval(T, obj, lower, c, response=None):
    fields(obj, 'lo hi u', 'proof')
    lo, hi = integer(obj['lo']), integer(obj['hi'])
    check(1 <= lo <= hi, 'invalid interval')
    u, _ = witness(T.c, T.a, hi, obj['u'], response)
    check(norm(u) == hi and hi >= lower, 'interval upper certificate')
    if 'proof' in obj:
        fields(obj['proof'], '', 'dual bnb')
        refute(T, obj['proof'], lo-1, c=c, response=response)
    else:
        check(lo <= lower, 'unsupported interval lower endpoint')
    return [lo, hi]


def compare_interval(obj, pair):
    actual = vec(obj, 2) if type(obj) is list else [rational(obj)]*2
    check(actual == pair, 'incorrect interval-derived diagnostic')


DIAGNOSTICS = 'r_M S_f LP D_f_over_S_f t_f kappa_1 response_over_r t_D_over_r t_over_ceil loss'


def diagnostics(T, obj, u, c):
    fields(obj, '', DIAGNOSTICS+' covrad projection')
    result = {}
    if not obj:
        return dict(missing=sorted(DIAGNOSTICS.split()), exact_minima=False)
    r = T.response()
    if 'r_M' in obj:
        check(integer(obj['r_M']) == r, 'incorrect response gcd')
        result['r_M'] = r
    if 'S_f' in obj:
        check(integer(obj['S_f']) == T.mass, 'incorrect mass')
        result['S_f'] = T.mass
    if 'response_over_r' in obj:
        check(u is not None and rational(obj['response_over_r']) == Q(abs(dot(T.a, u)), r),
              'incorrect response multiple')
        result['response_over_r'] = abs(dot(T.a, u))//r
    D = None
    if 'LP' in obj:
        D = T.lp(obj['LP'])
        result['D_f'] = D
    if 'D_f_over_S_f' in obj:
        check(D and rational(obj['D_f_over_S_f']) == Q(D, T.mass), 'incorrect LP ratio')
        result['D_f_over_S_f'] = Q(D, T.mass)
    lower = ceil(Q(r, D or T.mass))
    if 't_f' in obj:
        t = interval(T, obj['t_f'], lower, c)
        check(u is None or t[0] <= norm(u), 'minimum contradicts witness')
        result['t_f'] = t
        lower = max(lower, t[0])
    if 'kappa_1' in obj:
        kap = interval(T, obj['kappa_1'], lower, c, r)
        check(u is None or abs(dot(T.a, u)) != r or kap[0] <= norm(u),
              'primitive minimum contradicts witness')
        result['kappa_1'] = kap
    for name, source, calc in (
            ('t_D_over_r', 't_f', lambda x: Q(x*D, r)),
            ('t_over_ceil', 't_f', lambda x: Q(x, ceil(Q(r, D)))),
            ('loss', 'kappa_1', lambda x: x-Q(r, D))):
        if name in obj:
            check(D and source in result, 'missing ratio inputs')
            result[name] = list(map(calc, result[source]))
            compare_interval(obj[name], result[name])
    if 'covrad' in obj:
        result['covrad'] = radius(T, obj['covrad'])
    if 'projection' in obj:
        result['projection'] = projection(T, obj['projection'])
    result['missing'] = sorted(set(DIAGNOSTICS.split())-obj.keys())
    result['exact_minima'] = all(k in result and result[k][0] == result[k][1]
                                 for k in ('t_f', 'kappa_1'))
    return result


# Public input binding and per-window scoring. The sealed file, not a solver
# assertion, is the trust root. Hash the actual bytes, before parsing them.
def key_for(row, mode):
    check(type(row) is dict, 'submission row')
    if mode == 1:
        ident = row.get('instance_id')
        check(type(ident) is str and re.fullmatch('[0-9a-f]{32}', ident), 'instance identifier')
        return ident
    return integer(row.get('N')), tuple(vec(row.get('triple'), 3, integer)), integer(row.get('window_id'))


def validate_mask(T, row):
    fields(row, 'instance_id window_id M K C_masked a_masked')
    mask = T.record['mask']
    fields(mask, 'rows columns shift scale')
    rows = matrix(mask['rows'], T.d, T.d, integer)
    independent(rows)
    cols = vec(mask['columns'], T.m, integer)
    check(sorted(map(abs, cols)) == list(range(1, T.m+1)) and integer(mask['scale']) != 0,
          'invalid masking map')
    vec(mask['shift'], T.d, integer)
    cm, am = transform(T.c, T.a, mask)
    check(cm == matrix(row['C_masked'], T.d, T.m) and am == vec(row['a_masked'], T.m),
          'sealed transformation mismatch')
    return cm, am, cols


def bind(mode, challenge, keys, toy):
    fields(keys, 'manifest instances')
    check(type(keys['manifest']) is dict and set(keys['manifest']) == {MASKED, OPEN}, 'manifest')
    name = MASKED if mode == 1 else OPEN
    check(digest(challenge) == keys['manifest'][name], 'challenge hash mismatch')
    public = decode(challenge)
    records = keys['instances']
    check(type(records) is dict and len(records) == (16 if toy else 24), 'sealed cardinality')
    ns = {integer(v.get('N')) for v in records.values() if type(v) is dict}
    check(ns == {30, 42, 66} if toy else len(ns) == 4 and all(120 <= n <= 800 for n in ns),
          'wrong scoring domain')
    levels = {n: Level(n, ns) for n in ns}
    idmap, specs = {}, {}
    if mode == 1:
        check(type(public) is list and len(public) == len(records), 'masked cardinality')
        idmap = {key_for(row, 1): row for row in public}
        check(idmap.keys() == records.keys(), 'masked identifiers')
    else:
        fields(public, 'convention draw')
        check(public['convention'] == CONVENTION and type(public['draw']) is list
              and len(public['draw']) == len(ns), 'unmasked header')
        for row in public['draw']:
            fields(row, 'N a b c a2 b2 c2 M_0 K_0 M_1 K_1 s')
            for v in row.values():
                integer(v)
            specs[row['N']] = row
        check(specs.keys() == ns, 'unmasked levels')
    tasks = {}
    for n, L in levels.items():
        windows = tuple((m, 2) for m, _ in L.windows) if toy and n == 30 else L.windows
        pair = None
        if mode == 2:
            row = specs[n]
            pair = tuple(tuple(row[t+s] for t in 'abc') for s in ('', '2'))
            check(row == public_spec(L, pair, windows), 'window mismatch')
        before = None
        for w, (m, k) in enumerate(windows):
            triples, decoys = set(), 0
            for ident, r in records.items():
                fields(r, 'N window_id M K label triple model C a S_f mask certificate')
                if r['N'] != n or integer(r['window_id']) != w:
                    continue
                check(integer(r['M']) == m and integer(r['K']) == k, 'sealed cap or length')
                if r['label'] == 'real':
                    t = tuple(vec(r['triple'], 3, integer))
                    check(t not in triples and r['certificate'] is None, 'duplicate target')
                    triples.add(t)
                else:
                    check(r['label'] == 'decoy' and r['triple'] is None and r['model'] is None,
                          'invalid sealed label')
                    decoys += 1
                    if mode == 2:
                        continue
                T = Truth(r, L)
                if r['label'] == 'decoy':
                    c, a, cert = chain(T.d, m, k)
                    check(T.c == c and T.a == a and encode(cert) == encode(r['certificate']),
                          'wrong chain or sealed dual')
                    T.dual(r['certificate'], k)
                if mode == 1:
                    row = idmap[ident]
                    check(all(integer(row.get(j)) == r[j] for j in ('M', 'K', 'window_id')),
                          'masked cap or length')
                    tasks[ident] = T, validate_mask(T, row)
                else:
                    tasks[n, t, w] = T, None
            check(decoys == 1 and len(triples) == (1 if toy and n == 66 else 2)
                  and (before is None or before == triples)
                  and (pair is None or set(pair) == triples), 'target assignment')
            before = triples
    return tasks


def judge(mode, T, mask, row):
    common = 'window_id M K '
    ids = 'instance_id' if mode == 1 else 'N triple'
    allowed = 'u dual bnb timeout' + (' diagnostics C a' if mode == 2 else '')
    fields(row, common+ids, allowed)
    check(all(integer(row[j]) == T.record[j] for j in common.split()), 'wrong window, M or K')
    answers = set(row) & {'u', 'dual', 'bnb', 'timeout'}
    check(len(answers) == 1, 'exactly one answer required')
    answer, = answers
    decoy = T.record['label'] == 'decoy'
    check(not (decoy and answer == 'u'), 'accepted decoy')
    if mode == 2:
        if answer == 'timeout' and not {'C', 'a', 'diagnostics'} & row.keys():
            check(row['timeout'] is True, 'timeout must be true')
            return dict(status='Operational', reason='timeout')
        c = matrix(row.get('C'), T.d, T.m)
        a = vec(row.get('a'), T.m)
        T.reconstruction(c, a)
        cols = None
    else:
        c, a, cols = mask
    result, u, proof = {}, None, None
    if answer == 'timeout':
        check(row['timeout'] is True, 'timeout must be true')
        result.update(status='Operational', reason='timeout')
    elif answer == 'u':
        u, _ = witness(c, a, T.k, row['u'])
        if cols is not None:
            u = undo(u, cols)
        witness(T.c, T.a, T.k, u)
        result['status'] = 'real_pass'
    else:
        proof = {answer: row[answer]}
        refute(T, proof, T.k, c=c, a=a, cols=cols)
        if decoy:
            result['status'] = 'decoy_reject'
    if mode == 2:
        try:
            result['diagnostics'] = diagnostics(T, row.get('diagnostics', {}), u, c)
        except Invalid as exc:
            # A false diagnostic is rejected and flagged. A missing/timed-out
            # diagnostic alone cannot retire a law or invalidate a witness.
            result['diagnostic_error'] = str(exc)
    if proof and not decoy:
        result['status'] = classify(T, proof, result.get('diagnostics', {}).get('D_f'))
    return result


def contrasts(cases):
    """Descriptive high-minus-control differences for certified values only."""
    out = []
    for n in sorted({case['N'] for case in cases}):
        high = [v for v in cases if v['N'] == n and v['triple'][2] >= 2*n]
        low = [v for v in cases if v['N'] == n and v['triple'][2] <= n]
        if len(high) != 1 or len(low) != 1:  # unmatched toy orbits
            continue
        x, y = high[0].get('diagnostics', {}), low[0].get('diagnostics', {})
        delta = {}
        for field in ('r_M', 'S_f', 'D_f', 'D_f_over_S_f', 'response_over_r',
                      't_f', 'kappa_1', 't_D_over_r', 't_over_ceil', 'loss'):
            if field in x and field in y:
                a, b = x[field], y[field]
                delta[field] = [a[0]-b[1], a[1]-b[0]] if type(a) is list else a-b
        out.append(dict(N=n, high_minus_control=delta))
    return out


def score(mode, challenge, sealed, submission, *, toy=False):
    tasks = bind(mode, challenge, decode(sealed), toy)
    rows = decode(submission)
    check(type(rows) is list, 'submission must be an array')
    by_id = {}
    for row in rows:
        key = key_for(row, mode)
        check(key in tasks and key not in by_id, 'duplicate or unknown submission')
        by_id[key] = row
    windows = []
    for w in (0, 1):
        cases = []
        for key, (T, mask) in tasks.items():
            if T.record['window_id'] != w:
                continue
            try:
                check(key in by_id, 'missing answer')
                result = judge(mode, T, mask, by_id[key])
            except Invalid as exc:
                result = dict(status='Operational', reason=str(exc))
            if mode == 1:
                result['instance_id'] = key
            else:
                result.update(N=key[0], triple=key[1])
            cases.append(result)
        n = 5 if toy else 8
        nd = (3 if toy else 4) if mode == 1 else 0
        real = sum(x['status'] == 'real_pass' for x in cases)
        dec = sum(x['status'] == 'decoy_reject' for x in cases)
        check(len(cases) == n+nd, 'incomplete case set')
        summary = dict(window_id=w, real_pass=real, real_total=n, decoy_reject=dec,
                       decoy_total=nd, deployment_pass=(real == n and dec == nd),
                       operational=sum(x['status'] == 'Operational' for x in cases),
                       retire_law=any(x['status'] in ('Mass', 'Real Cancellation', 'Integral Lifting')
                                      for x in cases), cases=cases)
        if mode == 2:
            summary.update(contrasts=contrasts(cases),
                           diagnostics_complete=sum(x.get('diagnostics', {}).get('missing') == []
                                                    for x in cases),
                           exact_minima=sum(bool(x.get('diagnostics', {}).get('exact_minima'))
                                            for x in cases),
                           rejected_diagnostics=sum('diagnostic_error' in x for x in cases))
        windows.append(summary)
    return dict(mode=mode, submission_sha256=digest(submission), windows=windows,
                ok=all(w['deployment_pass'] and not w.get('rejected_diagnostics') for w in windows))


# Small-only calibration. Hash serialization is semicolon-separated rows of
# comma-separated str(rational), [a; rref(C)] through the original M0. Oracle:
# 7f00b8d short_hecke_frames_check.py, primitive/packets with ALL g(tz).
# Values after the triple(s) are (I,B,D,M0,K0,M1,s), r, LP at M0, SHA-256.
CALIBRATION = {
    30: (((3, 125, 128), (5, 27, 32)), (72, 12, 3, 24, 3, 94, 4), 2, Q(39),
         '529dd337135f3e7297c39d6919a65fc93208ff001ec61c98adc5bb461d3eec03'),
    42: (((1, 63, 64), (32, 49, 81)), (96, 16, 5, 32, 3, 146, 4), 4, Q(172, 3),
         '20ebf73f4bed4beb65b418171fde189f64a944821300a848dddfce74bf3d3ec0'),
    66: (((1, 32, 33),), (144, 24, 9, 48, 4, 267, 4), 4, Q(9668, 81),
         'a8facbac1ddf9c9e5c3dd36d0b6e8dff990af6814870f798170d86b3a762868a'),
    114: (((1, 512, 513),), (240, 40, 17, 80, 5, 553, 4), 60, Q(8290975, 42577),
          'f17b73ac1133cc18966c4a41f0f22db8c6385b716d31d2ae885176e775cda05b'),
}


def small_truth(L, c, a, k):
    check(L.n in TOYS, 'test fixture domain')
    return Truth(dict(C=c, a=a, M=len(a), K=k, S_f=l1(a), window_id=0, label='real'), L)


def ternary(T):
    # Search, not read, a primitive-response witness in a tiny initial box.
    check(T.L.n in (30, 42, 66), 'toy solve domain')
    for b in range(1, 8):
        lhs = {tuple(dot(row[:b], x) for row in T.F): x for x in product((-1, 0, 1), repeat=b)}
        for y in product((-1, 0, 1), repeat=b):
            key = tuple((T.response() if i == 0 else 0)-dot(row[b:2*b], y)
                        for i, row in enumerate(T.F))
            if key in lhs:
                return list(lhs[key]+y)+[0]*(T.m-2*b)
    raise Invalid('no ternary toy witness')


def toy_projection(T):
    # Exercise non-root rational data plus the algebraic radical convention.
    start = (T.m+1)//2-1
    c = sp.Matrix([row[start:] for row in T.c])
    y = (c*c.T).inv()*c*sp.Matrix(T.a[start:])
    v = combination([Q(t) for t in y], T.c)
    diff = [a-b for a, b in zip(T.a[start:], v[start:])]
    total, peak = dot(diff, diff), norm(diff)
    return dict(weights=list(range(start+1, T.m+1)), v=v, norm2_sq=total,
                norm_inf={'sqrt': peak**2}, ratio={'sqrt': Q(T.m, 2)*total**2/peak**2})


def toy_diagnostics(T, u):
    lp = lp_certificate(T)
    r, D = T.response(), lp['D_f']
    if T.m == T.L.m0:
        check(D == CALIBRATION[T.L.n][3], 'reference LP distance')
    minimum = dict(lo=1, hi=1, u=u)
    return dict(r_M=r, S_f=T.mass, LP=lp, D_f_over_S_f=Q(D, T.mass),
                t_f=minimum, kappa_1=minimum, response_over_r=1,
                t_D_over_r=Q(D, r), t_over_ceil=1, loss=1-Q(r, D))


def toy_submissions(files):
    keys = decode(files[SEALED])['instances']
    one, two, solved = [], [], {}
    for row in decode(files[MASKED]):
        ident = row['instance_id']
        rec = keys[ident]
        T = Truth(rec, Level(rec['N']))
        cols = rec['mask']['columns']
        common = dict(window_id=rec['window_id'], M=T.m, K=T.k)
        if rec['label'] == 'decoy':
            dual = {j: signed(vec(v, T.m), cols) for j, v in rec['certificate'].items()}
            one.append(dict(common, instance_id=ident, dual=dual))
        else:
            key = T.L.n, T.m
            if key not in solved:
                u = ternary(T)
                diag = toy_diagnostics(T, u)
                if T.L.n == 30 and T.m == T.L.m0:
                    diag['projection'] = toy_projection(T)
                    v = sp.Matrix([r[:4] for r in T.F]).nullspace()[0]
                    v = primitive([Q(z) for z in v])
                    point = [Q(x, 2) for x in v]+[0]*(T.m-len(v))
                    diag['covrad'] = dict(lower=Q(1, 2), point=point, upper=10**4)
                solved[key] = u, diag
            u, diag = solved[key]
            # In particular the toy N=30 witnesses also work at the two
            # unmodified caps, even though its chain would not obstruct them.
            witness(T.c, T.a, T.L.windows[rec['window_id']][1], u, T.response())
            one.append(dict(common, instance_id=ident, u=signed(u, cols)))
            # Deliberately nonidentical rational bases; full row equivalence
            # rather than equality of entries or mere rank must be checked.
            alt = T.c[::-1]
            alt[0] = [Q(x+2*y, 3) for x, y in zip(alt[0], alt[1])]
            two.append(dict(common, N=T.L.n, triple=rec['triple'], C=alt, a=T.a,
                            u=u, diagnostics=diag))
    return one, two


def proof_controls(reject):
    # Additional formal boxes; their rows are not claimed to be modular.
    L = Level(30)
    def r(*xs):
        return list(xs)+[0]*(L.m0-len(xs))
    def leaf(y, mu):
        return dict(y=[y, 0], mu=mu)
    mass = small_truth(L, [r(1, -2), r(0, 0, 1)], r(1), 1)
    real = small_truth(L, [r(2, -1), r(0, 0, 1)], r(1), 1)
    for T, z, w, label in ((mass, r(0, 1), r(Q(-1, 2), 1), 'Mass'),
                            (real, r(1), r(1, Q(-1, 2)), 'Real Cancellation')):
        proof = dict(dual=dict(z=z, w=w))
        refute(T, proof, 1)
        check(classify(T, proof) == label, 'wrong certified failure class')
    refute(real, dict(bnb=leaf(Q(-1, 2), 1)), 1)
    reject(real.dual, dict(z=r(1), w=r(0)), 1)  # equality, not strict
    reject(real.dual, dict(z=real.c[0], w=real.c[0]), 1)
    reject(real.dual, dict(z=r(1), w=r(1)), 1)
    reject(real.dual, dict(z=r(1, 0, 0, 1), w=r(0)), 0)  # outside marked coset
    reject(refute, real, dict(bnb=leaf(0, -1)), 1)
    # 2*x+5*y=1 has a real box point, no ternary solution, but lift (-2,1).
    lift = small_truth(L, [r(1, -2, -5), r(0, 0, 0, 1)], r(1), 1)
    split = dict(j=1, at=0, left=leaf(-1, 1), right=leaf(1, 0))
    tree = dict(j=2, at=-1, left=leaf(-1, 1), right=dict(j=2, at=0, left=split, right=leaf(1, 0)))
    proof = dict(bnb=tree)
    refute(lift, proof, 1)
    check(classify(lift, proof) == 'Integral Lifting', 'wrong integral class')
    cert = dict(lo=2, hi=2, u=r(1, -2, 1), proof=proof)
    for response in (None, 1):
        interval(lift, cert, 1, lift.c, response)
    reject(interval, lift, dict(lo=2, hi=2, u=r(1, -2, 1)), 1, lift.c)
    reject(refute, lift, dict(bnb=dict(tree, left=leaf(0, 0))), 1)
    reject(refute, lift, dict(bnb=dict(tree, at=1)), 1)
    reject(refute, lift, dict(bnb={'left': tree['left']}), 1)


def selftest():
    start, rejected = perf_counter(), 0
    def reject(fn, *args):
        nonlocal rejected
        try:
            fn(*args)
        except Invalid:
            rejected += 1
            return
        raise Invalid('negative control accepted: '+fn.__name__)

    _, counts = eligibility()
    print('PASS elementary only X=%d triples=%d eligible=%d ordered_pairs=%d' % counts)
    # No real path, commitment input, seed or selection is used in selftest.
    a, b = bytes(reversed(range(32))), bytes([31])*32
    check(check_share(a, digest(a), digest(a)) == a and
          check_share(b.hex().encode(), digest(b), digest(b)) == b, 'toy commitment decoding')
    reject(check_share, a, digest(b), digest(b))
    reject(check_share, b, digest(a), digest(a))
    reject(check_share, a, digest(a), digest(b))
    reject(check_share, b, digest(b), digest(a))
    reject(check_share, b+b'!', digest(b), digest(b))
    reject(decode, b'{"x":1,"x":2}')
    reject(decode, b'[1.0]')
    reject(integer, True)
    reject(rational, '2/0')
    seed = xor32(a, b)
    pool, fixtures = {}, {}
    for n, (ts, expected, r, D, fingerprint) in CALIBRATION.items():
        check(n in TOYS and n < 120, 'toy domain')
        L = Level(n)
        check((L.index, L.B, L.D, L.m0, L.k0, L.m1, L.s) == expected, 'calibration parameters')
        m = 1000 if n == 114 else L.m1
        t0 = perf_counter()
        targets = reconstruct(L, ts, m)
        elapsed = perf_counter()-t0
        for t, (_, c, a) in targets.items():
            T = small_truth(L, [row[:L.m0] for row in c], a[:L.m0], L.k0)
            rows = [T.a]+sp.Matrix(T.c).rref()[0].tolist()
            text = ';'.join(','.join(map(str, row)) for row in rows)
            check(digest(text.encode()) == fingerprint and T.response() == r, 'reference packet mismatch')
        if n == 114:
            check(lp_certificate(T)['D_f'] == D, '114 distance')
            # Exercise the packed all-column equivalence path and a late
            # mutation outside Sturm. The last index is NOT a level.
            wide = small_truth(L, c, a, L.s)
            wide.reconstruction(c[::-1], a)
            bad = [row[:] for row in c]
            bad[0][-1] += 1
            reject(wide.reconstruction, bad, a)
        else:
            pair = ts[0], ts[-1]
            pool[n] = [pair, pair[::-1]] if len(ts) > 1 else [pair]
            fixtures[n] = targets
        print(f'PASS N={n} I={L.index} B={L.B} D={L.D} M0={L.m0} K0={L.k0} M1={L.m1} '
              f's={L.s} old RREF+r={r} at M0; rank+signed through M={m} reconstruction={elapsed:.4f}s')
    for m, k in Level(30).windows:
        reject(chain, 2, m, k)
    reject(chain, 2, 24, 3)
    selection = select(pool, seed, 3)
    check(selection == [(66, pool[66][0]), (30, pool[30][1]), (42, pool[42][0])], 'toy tagged sort')
    files = make_batch(selection, seed, fixtures=fixtures)
    check(files == make_batch(selection, seed, fixtures=fixtures), 'mask replay')
    one, two = toy_submissions(files)

    def run(mode, rows, challenge=None, keys=None):
        return score(mode, challenge or files[MASKED if mode == 1 else OPEN], keys or files[SEALED],
                     encode(rows), toy=True)
    for mode, rows in ((1, one), (2, two)):
        report = run(mode, rows)
        check(report['ok'] and all(w['real_pass'] == 5 and
              (w['decoy_reject'] == 3 if mode == 1 else w['diagnostics_complete'] == w['exact_minima'] == 5)
              for w in report['windows']), 'toy scoring')
        reject(run, mode, rows, files[MASKED if mode == 1 else OPEN]+b' ')
        reject(run, mode, rows+[rows[0]])
    broken = decode(files[SEALED])
    next(iter(broken['instances'].values()))['K'] += 1
    reject(run, 1, one, None, encode(broken))
    print('PASS toy windows x2: Mode1 5/5 real + 3/3 decoys; Mode2 5/5 real + 5/5 exact diagnostics')

    def mutate(mode, rows, target, change, diagnostic=False):
        nonlocal rejected
        batch = decode(encode(rows))
        change(batch[rows.index(target)])
        result = run(mode, batch)
        w = result['windows'][target['window_id']]
        check(not result['ok'] and not w['retire_law'] and
              (w['rejected_diagnostics'] == 1 and w['deployment_pass'] if diagnostic else
               w['operational'] == 1 and not w['deployment_pass']), 'mutation accepted or misclassified')
        rejected += 1

    pos = next(v for v in one if 'u' in v)
    neg = next(v for v in one if 'dual' in v)
    real = next(v for v in two if 'projection' in v['diagnostics'])
    mutate(1, one, pos, lambda x: x.update(K=x['K']+1))
    mutate(1, one, pos, lambda x: x.update(u=[0]*x['M']))
    mutate(1, one, pos, lambda x: x.update(u=[(x['K']+1)*v for v in x['u']]))
    mutate(1, one, pos, lambda x: x['u'].__setitem__(0, '1/2'))
    mutate(1, one, pos, lambda x: x['u'].__setitem__(0, x['u'][0]+1))
    mutate(1, one, neg, lambda x: (x.pop('dual'), x.update(u=[1]*x['M'])))
    mutate(1, one, neg, lambda x: x['dual'].update(w=x['dual']['z']))
    mutate(1, one, neg, lambda x: x['dual'].update(z=[0]*x['M'], w=[0]*x['M']))
    mutate(1, one, neg, lambda x: (x.pop('dual'), x.update(timeout=True)))
    mutate(2, two, real, lambda x: x.update(K=x['K']+1))
    mutate(2, two, real, lambda x: x['C'].__setitem__(1, x['C'][0]))
    mutate(2, two, real, lambda x: x['C'][1].__setitem__(-1, x['C'][1][-1]+1))
    mutate(2, two, real, lambda x: x['a'].__setitem__(-1, x['a'][-1]+1))
    mutate(2, two, real, lambda x: x.update(u=[0]*x['M']))
    for name in ('r_M', 'S_f', 'loss', 'D_f_over_S_f', 'response_over_r', 't_D_over_r', 't_over_ceil'):
        mutate(2, two, real, lambda x: x['diagnostics'].update({name: -1}), True)
    for field, change in (('LP', {'D_f': 0}), ('t_f', {'lo': 2}), ('kappa_1', {'u': [0]*real['M']}),
                          ('projection', {'ratio': 0}), ('covrad', {'upper': 0})):
        mutate(2, two, real, lambda x: x['diagnostics'][field].update(change), True)
    partial = run(2, [{k: x for k, x in row.items() if k != 'diagnostics'} for row in two])
    check(partial['ok'] and not any(w['diagnostics_complete'] for w in partial['windows']),
          'nonblocking diagnostics')
    proof_controls(reject)
    print('PASS independent dual, integer Farkas tree, all four failure classes, optional diagnostics')
    print(f'PASS rejected {rejected} negative controls; no production selection or modular call; '
          f'total={perf_counter()-start:.4f}s')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
                                 allow_abbrev=False)
    commands = ap.add_mutually_exclusive_group(required=True)
    for cmd in ('selftest', 'draw', 'score-mode1', 'score-mode2'):
        commands.add_argument('--'+cmd, action='store_true')
    draw_args = ('share-a-file', 'share-b-file', 'expected-share-a-sha256', 'expected-share-b-sha256', 'out-dir')
    score_args = ('challenge', 'keys', 'submission')
    for name in draw_args+score_args:
        ap.add_argument('--'+name, type=str if name.startswith('expected') else Path)
    args = ap.parse_args()
    needed = draw_args if args.draw else () if args.selftest else score_args
    for name in draw_args+score_args:
        if (getattr(args, name.replace('-', '_')) is not None) != (name in needed):
            ap.error('required arguments for this command: '+' '.join('--'+n for n in needed))
    try:
        if args.selftest:
            selftest()
        elif args.draw:
            draw(args)
        else:
            result = score(1 if args.score_mode1 else 2, args.challenge.read_bytes(),
                           args.keys.read_bytes(), args.submission.read_bytes())
            print(encode(result).decode('ascii'), end='')
            return 0 if result['ok'] else 1
    except Invalid as exc:
        print(json.dumps(dict(ok=False, error=str(exc))))
        return 2
    except (OSError, ValueError, ArithmeticError, TypeError, RecursionError) as exc:
        # Do not echo raw input, share contents or echoed JSON fragments.
        print(json.dumps(dict(ok=False, error=type(exc).__name__)))
        return 2
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
