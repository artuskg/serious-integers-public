"""Exact ordinary character rings, monomial inductions, and Farkas certificates.

Run with --details to print the rational primal/dual certificates and their
inducing data. All arithmetic is integral, in a prime splitting field, or in Q.
"""
import argparse
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache, reduce
from hashlib import sha256
from itertools import permutations, product
from math import comb, gcd, isqrt, lcm
from pathlib import Path
import tarfile
from time import perf_counter

import sympy as sp

PRIME = 2521
ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = "attacks/wave-15r/statements_only.tar"
DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
GROUPS = ("A5", "S5", "2A5", "L2(7)", "A6", "Q8", "SL2(3)", "Dic3", "S3")
EXPECTED = {"A5": 60, "S5": 120, "2A5": 120, "L2(7)": 168, "A6": 360,
            "Q8": 8, "SL2(3)": 24, "Dic3": 12, "S3": 6}
PRIMITIVE = int(sp.primitive_root(PRIME))
DIM = {"A5": [1,3,3,4,5], "S5": [1,1,4,4,5,5,6],
       "2A5": [1,2,2,3,3,4,4,5,6], "L2(7)": [1,3,3,6,7,8],
       "A6": [1,5,5,8,8,9,10], "Q8": [1,1,1,1,2],
       "SL2(3)": [1,1,1,2,2,2,3], "Dic3": [1,1,1,1,2,2], "S3": [1,1,2]}


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def unit(n, j):
    return tuple(int(i == j) for i in range(n))


def primitive(x):
    d = reduce(gcd, x, 0)
    return tuple(v // d for v in x) if d else tuple(x)


def archive():
    path = ROOT / ARCHIVE
    assert path.stat().st_size == 346624 and sha256(path.read_bytes()).hexdigest() == DIGEST
    with tarfile.open(path, "r:") as f:
        assert sum(m.isfile() for m in f.getmembers()) == 41
        for name, anchor, line, digest in (
            ("ArtinHolomorphy", "def ArtinConjecture", 42,
             "0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84"),
            ("DedekindConjecture", "def Statement", 22,
             "80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4"),
        ):
            data = f.extractfile(f"statements_only/{name}.lean").read()
            assert sha256(data).hexdigest() == digest
            rows = data.decode().splitlines()
            assert rows[line-1].startswith(anchor)


def group_model(name):
    if name in ("A5", "S5", "A6", "S3"):
        n = int(name[-1])
        els = [a for a in permutations(range(n)) if name[0] == "S" or
               sum(a[i] > a[j] for i in range(n) for j in range(i+1, n)) % 2 == 0]
        return els, tuple(range(n)), lambda x, y: tuple(x[j] for j in y)
    if name in ("2A5", "SL2(3)", "L2(7)"):
        p = {"2A5": 5, "SL2(3)": 3, "L2(7)": 7}[name]

        def canon(x):
            return min(x, tuple(-a % p for a in x)) if name == "L2(7)" else x

        def mul(x, y):
            a,b,c,d = x
            e,f,g,h = y
            return canon(((a*e+b*g)%p, (a*f+b*h)%p, (c*e+d*g)%p, (c*f+d*h)%p))

        els = sorted({canon(x) for x in product(range(p), repeat=4)
                      if (x[0]*x[3]-x[1]*x[2]) % p == 1})
        return els, canon((1,0,0,1)), mul
    m = {"Q8": 2, "Dic3": 3}[name]
    return list(product(range(2*m), range(2))), (0,0), lambda x, y: (
        (x[0] + (-1)**x[1]*y[0] + m*x[1]*y[1]) % (2*m), (x[1]+y[1]) % 2)


class Group:
    def __init__(self, name):
        self.name = name
        els, one, mul = group_model(name)
        self.els = [one] + [x for x in els if x != one]
        index = {x:i for i,x in enumerate(self.els)}
        self.n = len(els)
        assert self.n == EXPECTED[name] and (PRIME-1) % self.n == 0
        self.mul = [[index[mul(x,y)] for y in self.els] for x in self.els]
        self.inv = [row.index(0) for row in self.mul]
        self.conj = [[self.mul[y][self.inv[x]] for y in row] for x,row in enumerate(self.mul)]
        self.powers = []
        for g in range(self.n):
            v, a = [0], g
            while a:
                v.append(a)
                a = self.mul[a][g]
            self.powers.append(tuple(v))
        todo = set(range(self.n))
        self.classes = []
        while todo:
            g = min(todo)
            c = sorted({row[g] for row in self.conj})
            self.classes.append(c)
            todo.difference_update(c)
        self.ci = {x:i for i,c in enumerate(self.classes) for x in c}
        self.reps = [c[0] for c in self.classes]
        self.sizes = [len(c) for c in self.classes]
        self.exponent = lcm(*(len(v) for v in self.powers))
        self.subgroups()

    def closure(self, gens):
        found, todo = {0}, [0]
        for a in todo:
            for g in gens:
                x = self.mul[a][g]
                if x not in found:
                    found.add(x)
                    todo.append(x)
        return frozenset(found)

    def subgroups(self):
        start = frozenset([0])
        seen = {start: 0}
        self.subs = [(start, ())]
        for h, gens in self.subs:
            unused = set(range(self.n)) - h
            normalizer = [row for row in self.conj if all(row[x] in h for x in gens)]
            while unused:
                x = min(unused)
                for a in {row[x] for row in normalizer}:
                    unused.difference_update(self.mul[a][y] for y in h)
                newgens = gens + (x,)
                k = self.closure(newgens)
                if k in seen:
                    continue
                idx = len(self.subs)
                self.subs.append((k, newgens))
                for row in self.conj:
                    seen[frozenset(row[y] for y in k)] = idx
        self.allsubs = seen


def eigenfunctional(matrix, lam):
    """One-dimensional right kernel modulo PRIME, normalized at the unit."""
    n = len(matrix)
    a = [[(x-lam*(i==j)) % PRIME for j,x in enumerate(row)] for i,row in enumerate(matrix)]
    pivots = []
    for col in range(n):
        k = len(pivots)
        pivot = next((i for i in range(k,n) if a[i][col]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        scale = pow(a[k][col], -1, PRIME)
        a[k] = [x*scale % PRIME for x in a[k]]
        for i in range(n):
            if i != k and a[i][col]:
                t = a[i][col]
                a[i] = [(x-t*y) % PRIME for x,y in zip(a[i],a[k])]
        pivots.append(col)
    assert len(pivots) == n-1
    free = next(i for i in range(n) if i not in pivots)
    v = [0]*n
    v[free] = 1
    for row, j in zip(a, pivots):
        v[j] = -row[free] % PRIME
    return tuple(x*pow(v[0], -1, PRIME) % PRIME for x in v)


def character_table(g):
    k = len(g.classes)
    structure = []
    for ci in g.classes:
        mat = []
        for cj in g.classes:
            counts = Counter(g.ci[g.mul[x][y]] for x in ci for y in cj)
            assert all(counts[q] % g.sizes[q] == 0 for q in range(k))
            mat.append([counts[q] // g.sizes[q] for q in range(k)])
        structure.append(mat)
    for seed in range(2, PRIME):
        matrix = [[sum(pow(seed,t,PRIME)*structure[t][i][j] for t in range(k)) % PRIME
                   for j in range(k)] for i in range(k)]
        poly = [int(c) % PRIME for c in sp.Matrix(matrix).charpoly().all_coeffs()]
        def val(x):
            v = 0
            for c in poly:
                v = (v*x+c) % PRIME
            return v
        roots = [x for x in range(PRIME) if val(x) == 0]
        if len(roots) == k:
            break
    assert len(roots) == k
    inv = [g.ci[g.inv[x]] for x in g.reps]
    rows = []
    for lam in roots:
        f = eigenfunctional(matrix, lam)
        assert all(dot(m[j],f) % PRIME == f[i]*f[j] % PRIME
                   for i,m in enumerate(structure) for j in range(k))
        norm = sum(f[i]*f[inv[i]]*pow(s,-1,PRIME) for i,s in enumerate(g.sizes)) % PRIME
        d, = [a for a in range(1,isqrt(g.n)+1) if (a*a*norm-g.n) % PRIME == 0]
        rows.append(tuple(d*f[i]*pow(s,-1,PRIME) % PRIME for i,s in enumerate(g.sizes)))

    def order(row):
        d = row[0]
        # Kernel via ALL powers avoids accidental trace coincidences after reduction.
        ker = sum(s for x,s in zip(g.reps,g.sizes)
                  if all(row[g.ci[y]] == d for y in g.powers[x]))
        trans = next((i for i,x in enumerate(g.reps) if g.name in ("S5","A6") and
                      sum(y!=j for j,y in enumerate(g.els[x])) == (2 if g.name=="S5" else 3)),0)
        tr = (row[trans]+PRIME//2) % PRIME - PRIME//2
        real = all(row[j] == row[inv[j]] for j in range(k))
        return d,-ker,-int(real),-tr,row
    return sorted(rows, key=order)


class Ring:
    def __init__(self, g):
        self.g = g
        self.ch = character_table(g)
        self.dims = tuple(row[0] for row in self.ch)
        self.k = len(self.ch)
        assert list(self.dims) == DIM[g.name]
        self.one = unit(self.k, 0)
        inv = [g.ci[g.inv[x]] for x in g.reps]
        self.dual = [self.ch.index(tuple(row[j] for j in inv)) for row in self.ch]
        self.transform = [[s*row[j]*pow(g.n,-1,PRIME) % PRIME for j,s in zip(inv,g.sizes)]
                          for row in self.ch]
        self.fusion = []
        for i,a in enumerate(self.ch):
            assert self.decompose(a) == unit(self.k,i)
            mult = [self.decompose([x*y % PRIME for x,y in zip(a,b)]) for b in self.ch]
            assert all(dot(v,self.dims)==a[0]*b[0] for v,b in zip(mult,self.ch))
            self.fusion.append(mult)
        self.spectra = [[self.spectrum(i,x) for x in g.reps] for i in range(self.k)]
        self.induce()

    def decompose(self, values):
        return tuple(dot(row,values) % PRIME for row in self.transform)

    def times(self, i, v):
        return tuple(sum(a*b for a,b in zip(v,col)) for col in zip(*self.fusion[i]))

    def spectrum(self, i, x):
        g, row = self.g, self.ch[i]
        pows = g.powers[x]
        n = len(pows)
        root = pow(PRIMITIVE,(PRIME-1)//n,PRIME)
        mult = tuple(sum(row[g.ci[y]]*pow(root,(-a*t)%n,PRIME) for t,y in enumerate(pows))
                     *pow(n,-1,PRIME) % PRIME for a in range(n))
        assert sum(mult) == row[0]
        return mult

    def induce(self):
        g = self.g
        self.inds = {}
        by_size = {}
        for a in g.allsubs:
            by_size.setdefault(len(a),[]).append(a)
        for hidx,(h,gens) in enumerate(g.subs):
            cyclic = any(len(g.powers[x]) == len(h) for x in h)
            abelian = all(g.mul[x][y] == g.mul[y][x] for x,y in product(gens, repeat=2))
            kind = 0 if cyclic else 1 if abelian else 2
            nlin = 0
            for sz,bucket in by_size.items():
                if len(h) % sz:
                    continue
                t = len(h)//sz
                for kernel in bucket:
                    if not kernel <= h or any(any(g.conj[x][y] not in kernel for y in kernel)
                                              for x in gens):
                        continue
                    x = next((x for x in sorted(h) if len(g.powers[x]) //
                              sum(y in kernel for y in g.powers[x]) == t), None)
                    if x is None:
                        continue
                    cosets = [[g.mul[a][b] for b in kernel] for a in g.powers[x][:t]]
                    assert len(set().union(*cosets)) == len(h)
                    sums = [[sum(row[g.ci[y]] for y in c) for c in cosets] for row in self.ch]
                    root = pow(PRIMITIVE, (PRIME-1)//t, PRIME)
                    for e in range(t):
                        if gcd(e,t) != 1:
                            continue
                        weights = [pow(root,(-e*j)%t,PRIME) for j in range(t)]
                        v = tuple(dot(row,weights)*pow(len(h),-1,PRIME) % PRIME for row in sums)
                        assert dot(v,self.dims) == g.n//len(h) and v[0] == (t==1)
                        self.inds.setdefault((kind,v), (hidx,tuple(sorted(kernel)),x,e))
                        nlin += 1
            # One-dimensional characters number the order of the abelianization.
            comm = {g.mul[g.mul[g.inv[x]][g.inv[y]]][g.mul[x][y]] for x,y in product(gens,repeat=2)}
            derived = g.closure({g.conj[a][b] for a in h for b in comm})
            assert nlin*len(derived) == len(h)

    def columns(self, kind=2, safe=False, raw=False):
        return tuple(sorted({v if raw else v[1:] for (k,v) in self.inds if k <= kind and
                             (not safe or not v[0]) and (raw or any(v[1:]))}))


def check_cert(cols, target, cert):
    side, den, nums = cert
    assert den > 0
    if side == "+":
        assert len(nums) == len(cols) and min(nums, default=0) >= 0
        assert all(sum(a*v[i] for a,v in zip(nums,cols)) == den*t for i,t in enumerate(target))
    else:
        assert side == "-" and len(nums) == len(target)
        assert all(dot(nums,v) >= 0 for v in cols) and dot(nums,target) < 0


@lru_cache(maxsize=20000)
def certificate(cols, target):
    """Phase I with artificial identity, Bland pivots and fraction-free tableau."""
    n, m = len(target), len(cols)
    assert min(target, default=0) >= 0
    if not any(target):
        return "+",1,(0,)*m
    direct = next((j for j,v in enumerate(cols) if primitive(v) == primitive(target)),None)
    if direct is not None:
        den = reduce(gcd, cols[direct])
        scale = reduce(gcd, target)
        out = "+",den,tuple(scale*int(j==direct) for j in range(m))
        check_cert(cols,target,out)
        return out
    basis = list(range(m,m+n))
    tab = [[v[i] for v in cols]+list(unit(n,i))+[target[i]] for i in range(n)]
    tab.append([-sum(v) for v in cols]+[0]*n+[-sum(target)])
    den = 1
    while True:
        col = next((j for j,c in enumerate(tab[-1][:-1]) if c<0),None)
        if col is None:
            break
        candidates = [i for i in range(n) if tab[i][col] > 0]
        leaving = min(candidates,key=lambda i:(Fraction(tab[i][-1],tab[i][col]),basis[i]))
        piv = tab[leaving][col]
        old = tab[leaving]
        for i,row in enumerate(tab):
            if i != leaving:
                c = row[col]
                tab[i] = [(piv*x-c*y)//den for x,y in zip(row,old)]
        basis[leaving] = col
        den = piv
    if tab[-1][-1] == 0:
        vals = [0]*m
        for i,j in enumerate(basis):
            if j < m:
                vals[j] = tab[i][-1]
        q = reduce(gcd,vals,den)
        out = "+", den//q, tuple(a//q for a in vals)
    else:
        out = "-",1,primitive([v-den for v in tab[-1][m:m+n]])
    check_cert(cols,target,out)
    return out


def describe(cert):
    side,den,vals = cert
    if side == "-":
        return f"dual {vals}"
    return "primal " + str([(j,str(Fraction(v,den))) for j,v in enumerate(vals) if v])


def extra_generators(base, rows):
    """Irredundant additions relative to a fixed base, retaining genuine rows."""
    outside = sorted(v for v in set(rows) if certificate(base,v)[0]=="-")
    extra = list(outside)
    for v in outside:
        other = base+tuple(x for x in extra if x!=v)
        if certificate(other,v)[0]=="+":
            extra.remove(v)
    return tuple(extra)


def central_size(R,i):
    g = R.g
    z = {x for c,spc in zip(g.classes,R.spectra[i]) if sum(a!=0 for a in spc)==1 for x in c}
    assert all(len(g.classes[g.ci[x]]) == 1 for x in z)
    cyclics = [set(p) for p in g.powers]
    assert all(any(z <= c and x in c for c in cyclics) for x in range(g.n))
    return len(z)


def power_tables(R, details):
    g = R.g
    keys = ("full","ab","cyc","Hecke","Hecke-ab","Hecke-cyc","raw")
    systems = ([R.columns(k) for k in (2,1,0)] +
               [R.columns(k,safe=True) for k in (2,1,0)] + [R.columns(raw=True)])
    tables, powers, cutoffs = [], {}, []
    for i,m in enumerate(R.dims):
        cur = R.one
        last = [0]*len(keys)
        if m == 1:
            limit = g.exponent
            z = None
        else:
            z = central_size(R,i)
        d = 0
        while True:
            d += 1
            cur = R.times(i,cur)
            assert dot(cur,R.dims) == m**d
            for col,(label,cols) in enumerate(zip(keys,systems)):
                target = cur if label=="raw" else cur[1:]
                cert = certificate(cols,target)
                if cert[0] == "-":
                    last[col] = d
                    if label == "full" and d>=2:
                        powers[i,d] = cur[1:]
                if details:
                    print("power",i,d,label,target,describe(cert))
            if m==1:
                if cur == R.one:
                    break
                assert d < limit
            else:
                # At exponent 2d the normalized off-scalar absolute moment
                # becomes small enough for the entire-Hecke cone. Check all
                # preceding exponents even when the moment test fires early.
                if d % 2 == 0:
                    half = R.one
                    for _ in range(d//2):
                        half = R.times(i,half)
                    error = g.n*dot(half,half)-z*m**d
                    if (1+g.n)*error <= z*m**d:
                        break
        tables.append(tuple(("inf" if m==1 and x else x+1) for x in last))
        cutoffs.append(d)
    return tables,extra_generators(R.columns(),powers.values()),cutoffs


def pole_threshold(R):
    dims, cols = R.dims,R.columns(raw=True)
    k = R.k
    if all(certificate(cols,unit(k,i))[0]=="+" for i in range(k)):
        return "inf",None
    # Heilbronn's cyclic norm bound. Search integral degrees in increasing order.
    order = sorted(range(k), key=lambda j:(-dims[j],j))
    weights = [dims[j] for j in order]
    taildims = [sum(a*a for a in weights[j:]) for j in range(k+1)]
    v = [0]*k
    def search(j,degree,budget,negative):
        if degree*degree > budget*taildims[j]:
            return None
        if j == k:
            if negative and degree == 0 and all(dot(v,c)>=0 for c in cols):
                return tuple(v)
            return None
        idx, w = order[j], weights[j]
        bound = isqrt(budget)
        choices = range(-bound,bound+1) if j+1<k else ([degree//w] if degree%w==0 else [])
        for x in choices:
            if x*x > budget or (x<0 and unit(k,idx) in axis):
                continue
            v[idx] = x
            ans = search(j+1,degree-w*x,budget-x*x,negative or x<0)
            if ans is not None:
                return ans
        return None
    axis = {primitive(c) for c in cols if sum(x!=0 for x in c)==1}
    m = 1
    while True:
        witness = search(0,m,m*m,False)
        if witness is not None:
            assert dot(dims,witness)==m and min(witness)<0 and all(dot(witness,c)>=0 for c in cols)
            return m-1,witness
        m += 1


def orbit_tests(R):
    raw, proj, k = R.columns(raw=True),R.columns(),R.k
    nonmon = [i for i in range(1,k) if unit(k,i) not in raw]
    # At real s over the rationals the trivial order is zero and conjugate
    # irreducibles have equal orders. A collapsed axis suffices and is necessary.
    real, duals = [],{}
    for i in nonmon:
        pair = {i,R.dual[i]}
        if any(any(v[j-1] for j in pair) and all(not v[j-1] for j in range(1,k) if j not in pair)
               for v in proj):
            real.append(i)
        else:
            m = max(sum(v[j-1] for j in pair) for v in proj)
            w = tuple(0 if j==0 else -1 if j in pair else m for j in range(k))
            assert all(dot(w,c)>=0 for c in raw)
            duals[i] = w
    return nonmon,real,duals


def sym_sequences(R, i):
    """Newton exterior characters then invert the exterior polynomial over R(G)."""
    g, k, n = R.g,R.k,R.dims[i]
    ext = []
    for x,spec in zip(g.reps,R.spectra[i]):
        root = pow(PRIMITIVE,(PRIME-1)//len(spec),PRIME)
        coeff = [1]
        for j,mult in enumerate(spec):
            a = pow(root,j,PRIME)
            for _ in range(mult):
                coeff = [(p+a*q)%PRIME for p,q in zip(coeff+[0],[0]+coeff)]
        ext.append(coeff)
    exterior = [R.decompose(row) for row in zip(*ext)]
    assert all(dot(v,R.dims)==comb(n,j) for j,v in enumerate(exterior))
    mats = []
    for j in range(1,n+1):
        mat = [[sum(a*R.fusion[t][h][l] for t,a in enumerate(exterior[j]) if a)*(-1)**(j+1)
                for h in range(k)] for l in range(k)]
        mats.append([[(h,x) for h,x in enumerate(row) if x] for row in mat])
    seq = [R.one]
    yield R.one
    d = 0
    while True:
        d += 1
        v = tuple(sum(c*seq[-j][h] for j,mat in enumerate(mats[:d],1) for h,c in mat[l])
                  for l in range(k))
        assert min(v)>=0 and dot(v,R.dims)==comb(n+d-1,n-1)
        seq.append(v)
        yield v


def sym_family(R, details, raw=False):
    # Each residue modulo the exponent is a polynomial of degree <= n-1.
    # Nonnegative forward differences give a finite containing cone. Keep the
    # samples separately: a difference need not itself be a symmetric power.
    samples, differences, certificates = set(),set(),[]
    for i,n in enumerate(R.dims):
        e = R.g.exponent
        gen = sym_sequences(R,i)
        start = 0 if raw else 1
        rows = [next(gen)[start:] for _ in range(2)]
        d = 2
        tails = {}
        while len(tails)<e:
            rows.append(next(gen)[start:])
            if any(rows[d]):
                samples.add(rows[d])
            if d>=2+(n-1)*e and d%e not in tails:
                col = [rows[d-j*e] for j in reversed(range(n))]
                leading = []
                while col:
                    leading.append(col[0])
                    col = [tuple(b-a for a,b in zip(x,y)) for x,y in zip(col,col[1:])]
                # Including all differences as bounds is useful only once every
                # nonzero difference is strictly positive on its eventual support.
                supp = {j for row in leading for j,a in enumerate(row) if a}
                if all(all(a>0 for j,a in enumerate(row) if j in supp)
                       for row in leading if any(row)):
                    tails[d%e] = d
                    differences.update(row for row in leading if any(row))
            d += 1
        certificates.append((i,e,max(tails.values())))
    if details:
        print("symmetric Newton tails (irrep,period,last sample)",certificates)
    return samples,differences


def mixed_family(R):
    """Enumerate products until they enter the tensor ideal of the raw cyclic cone."""
    cyclic = R.columns(0,raw=True)
    nonlinear = [i for i,d in enumerate(R.dims) if d>1]
    linear = [i for i,d in enumerate(R.dims) if d==1 and i]
    raw_words = set()
    todo = deque((unit(R.k,i),i,1) for i in nonlinear)
    while todo:
        v,low,length = todo.popleft()
        if length>=2:
            raw_words.add(v)
            if certificate(cyclic,v)[0]=="+":
                continue
        for i in nonlinear:
            if i>=low:
                todo.append((R.times(i,v),i,length+1))
    twists = {R.times(j,v) for j in linear for v in raw_words}
    twists.update(R.fusion[i][j] for i in range(1,R.k) for j in linear)
    # A product of nontrivial linear factors may be 1, then twisting returns
    # a single nonlinear irrep in length three. Already supplied by a pair
    # lambda times (lambda inverse times that irrep).
    return raw_words,raw_words|twists


def axes(base, possible, bounds):
    """Prove every isolation or give a uniform integral witness for all bounds."""
    k = len(base[0])
    positives, negatives = [],{}
    all_samples = set(base)|set(possible)
    all_bounds = all_samples|set(bounds)
    for idx in range(k):
        if any(v[idx] and sum(v)==v[idx] for v in all_samples):
            positives.append(idx+1)
            continue
        def needed(v):
            other = sum(v)-v[idx]
            return (v[idx]+other-1)//other
        scale = max((needed(v) for v in all_bounds if v[idx]), default=0)
        w = tuple(-1 if j==idx else scale for j in range(k))
        assert all(dot(w,v)>=0 for v in all_bounds)
        negatives[idx+1] = w
    return positives,negatives


# Irrep order is canonical for this program. Repeated equal rows in the
# mathematical tables can be interchanged within the labelled Galois pairs.
LABELS = {
    "A5": ("1","3a","3b","4","5"),
    "S5": ("1","sgn","4+","4-","5+","5-","6"),
    "2A5": ("1","2a","2b","3a","3b","4o","4s","5","6s"),
    "L2(7)": ("1","3a","3b","6","7","8"),
    "A6": ("1","5a","5b","8a","8b","9","10"),
    "Q8": ("1","la","lb","lc","2"),
    "SL2(3)": ("1","la","lb","2o","2a","2b","3"),
    "Dic3": ("1","sgn","la","lb","2o","2f"),
    "S3": ("1","sgn","2"),
}

# Independent, human-readable transcription of the reported first four systems.
EXPECTED_TABLES = {
    "A5": ("1 4 4 1 1","1 4 4 2 2","1 4 4 2 2","1 4 4 2 1"),
    "S5": ("1 1 1 2 2 1 1","1 inf 4 4 2 2 2","1 inf 4 4 2 2 3","1 1 4 2 2 2 1"),
    "2A5": ("1 12 12 4 4 1 2 1 1","1 12 12 4 4 2 2 2 1","1 12 12 4 4 2 2 2 1",
            "1 12 12 4 4 2 2 1 1"),
    "L2(7)": ("1 4 4 1 1 1","1 6 6 2 2 2","1 6 6 3 2 2","1 6 6 2 1 1"),
    "A6": ("1 1 1 3 3 1 1","1 4 4 3 3 2 2","1 4 4 3 3 2 3","1 5 5 3 3 2 3"),
    "Q8": ("1 1 1 1 1",)*4,
    "SL2(3)": ("1 1 1 2 2 2 1","1 inf inf 2 2 2 1","1 inf inf 2 2 2 1","1 1 1 2 2 2 1"),
    "Dic3": ("1 1 1 1 1 1","1 1 inf inf 1 1","1 1 inf inf 1 1","1 1 1 1 1 1"),
    "S3": ("1 1 1",)*4,
}
EXPECTED_POLES = (2,2,1,2,4,"inf",1,"inf","inf")
EXPECTED_SUBGROUPS = (59,156,76,179,501,6,15,8,6)


def validate_tables(name,tables):
    actual = tuple(" ".join(str(row[j]) for row in tables) for j in range(4))
    assert actual == EXPECTED_TABLES[name]


def lifted_cones(R,cutoffs,raw_mixed,raw_twists,details):
    # Embedding M in the full character space is a second literal reading.
    # The pure powers of the trivial irrep provide the separate trivial axis.
    embedded = (R.one,)+tuple((0,)+v for v in R.columns())
    pure = set()
    for i,end in enumerate(cutoffs):
        v = R.one
        for d in range(1,end+1):
            v = R.times(i,v)
            if d>=2:
                pure.add(v)
    sym,upper = sym_family(R,False,raw=True)
    for lab,base in (("embedded M",embedded),("ordinary U",R.columns(raw=True))):
        extras = extra_generators(base,pure)
        sym_extra = extra_generators(base,sym)
        for v in upper:
            if certificate(base,v)[0]=="-":
                assert certificate(base+sym_extra,v)[0]=="+"
        combined = extra_generators(base,set(extras)|set(sym_extra)|raw_mixed)
        twisted = extra_generators(base,set(extras)|set(sym_extra)|raw_twists)
        print("  raw powers on",lab,"additional pure vectors",extras)
        for mode,generated in (("pure",extras),("all nonlinear",combined),("with twists",twisted)):
            ids,negative = axes(base,generated,())
            print("   ",mode,"isolated nontrivial indices",[j-1 for j in ids if j>1])
            if details:
                print("  raw generators and all duals",lab,mode,generated,
                      {j-1:w for j,w in negative.items()})


def mutations():
    def rejects(fn,*args):
        try:
            fn(*args)
        except AssertionError:
            return
        raise AssertionError("altered certificate accepted")
    cols = ((2,0),(1,1))
    good = certificate(cols,(1,0))
    check_cert(cols,(1,0),good)
    rejects(check_cert,cols,(1,0),("+",1,(1,0)))
    bad = certificate(cols,(0,1))
    rejects(check_cert,cols,(0,1),("-",1,tuple(-v for v in bad[2])))
    a = Ring(Group("A5"))
    tab,_,_ = power_tables(a,False)
    # Importing the old Hecke threshold for the four-dimensional irrep
    # conflates its two cones.
    altered = tab.copy()
    altered[3] = (2,)+altered[3][1:]
    rejects(validate_tables,"A5",altered)
    assert unit(4,2) in a.columns() and certificate(a.columns(safe=True),unit(4,2))[0]=="-"
    p = Ring(Group("L2(7)"))
    assert p.dual[1]==2 and p.fusion[1][1][0]==0 and p.fusion[1][2][0]==1
    rejects(check_cert,p.columns(),unit(5,0),("+",1,(0,)*len(p.columns())))
    s = Ring(Group("S5"))
    # 1 + sign factors through C2; its d-th reduced power is 2^(d-1) sign.
    red = tuple(a+b for a,b in zip(s.one,unit(s.k,1)))
    for d in range(1,9):
        assert red[1:] == tuple(2**(d-1)*v for v in unit(s.k-1,0))
        assert certificate(s.columns(1),red[1:])[0]=="-"
        red = tuple(a+b for a,b in zip(red,s.times(1,red)))
    q = Ring(Group("Q8"))
    v = q.one
    for d in range(1,13):
        v = q.times(4,v)
        central_inv = 0 if d%2 else 2**d
        sw = Fraction(2**d-v[0]) + Fraction(2,4)*(2**d-central_inv)
        assert sw == 3*2**(d-1 if d%2 else d-2)
    print("mutation controls passed: primal scale, reversed dual, projected threshold, missing axis;"
          " complex duality, reducible obstruction and quaternion Swan controls passed")


def run(name,details):
    g = Group(name)
    R = Ring(g)
    idx = GROUPS.index(name)
    assert len(g.allsubs) == EXPECTED_SUBGROUPS[idx]
    tab,extra,cutoffs = power_tables(R,details)
    validate_tables(name,tab)
    m,w = pole_threshold(R)
    assert m==EXPECTED_POLES[idx]
    nonmon,real,real_duals = orbit_tests(R)
    base = R.columns()
    symmetric, upper = sym_family(R,details)
    raw_mixed,raw_twists = mixed_family(R)
    mixed = {v[1:] for v in raw_mixed}
    mixed_linear = {v[1:] for v in raw_twists}
    pure = set(extra)
    sym_extra = extra_generators(base,symmetric)
    # Newton coefficients that are not genuine characters may bound a cone
    # from outside. Here each is in the cone generated by actual samples.
    for v in upper:
        if certificate(base,v)[0]=="-":
            assert certificate(base+sym_extra,v)[0]=="+"
    exact_families = {
        "symmetric": sym_extra,
        "mixed nonlinear": extra_generators(base,mixed),
        "combined nonlinear": extra_generators(base,pure|set(sym_extra)|mixed),
        "combined with linear twists": extra_generators(base,pure|set(sym_extra)|mixed_linear),
    }
    families = (("P",pure,()),("P+S",pure|symmetric,upper),
                ("P+X",pure|mixed,()),("P+S+X",pure|symmetric|mixed,upper),
                ("P+S+X+linear",pure|symmetric|mixed_linear,upper))
    print(name, "irrep order", *LABELS[name], "subgroups",len(g.allsubs),
          "projected cols(full,ab,cyc)",*[len(R.columns(j)) for j in (2,1,0)])
    for lab,values in zip(("full","ab","cyc","Hecke","Hecke-ab","Hecke-cyc","raw"),zip(*tab)):
        print(" ",lab,*values)
    print("  residue period or proved tail",*cutoffs)
    print("  pole threshold",m,"next-degree integer witness",w)
    print("  nonmonomial",nonmon,"real-axis monomial certificates",real)
    print("  irredundant extra pure vectors",extra)
    print("  additional ray counts", {lab:len(vs) for lab,vs in exact_families.items()})
    for lab,new,bounds in families:
        positive,negative = axes(base,new,bounds)
        print(" ",lab,"isolated",positive,"witness",
              next(iter(negative.items()),None))
        if details:
            print("  all separating witnesses",negative)
    lifted_cones(R,cutoffs,raw_mixed,raw_twists,details)
    if details:
        for lab,vs in exact_families.items():
            print("exact additional generators",lab,vs)
            for v in vs:
                sep = certificate(base+tuple(u for u in vs if u!=v),v)
                assert sep[0]=="-"
                print("necessary generator",v,describe(sep))
        print("full, ab, cyc, Hecke, Hecke-ab, Hecke-cyc, raw column dictionaries")
        for cols in ([R.columns(j) for j in (2,1,0)]
                     +[R.columns(j,safe=True) for j in (2,1,0)]+[R.columns(raw=True)]):
            print(list(enumerate(cols)))
        for (kind,v),(h,ker,x,e) in sorted(R.inds.items()):
            print("induction",kind,v,"subgroup generators",g.subs[h][1],"kernel",ker,
                  "cyclic quotient generator",x,"character exponent",e)
        print("element model in index order",g.els)
        print("class representatives",g.reps,"class sizes",g.sizes,"splitting prime",PRIME)
        print("character table in splitting field",R.ch)
        print("real-axis exclusions within the specified inequalities",real_duals)
        for v in extra:
            other = base+tuple(u for u in extra if u!=v)
            sep = certificate(other,v)
            assert sep[0]=="-"
            print("necessary extra ray",v,describe(sep))


def main():
    if not __debug__:
        raise RuntimeError("exact checks require assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest",action="store_true")
    parser.add_argument("--details",action="store_true")
    parser.add_argument("--group",choices=GROUPS)
    args = parser.parse_args()
    t = perf_counter()
    assert sp.isprime(PRIME)
    archive()
    for name in (GROUPS if args.group is None else [args.group]):
        run(name,args.details)
    if args.selftest:
        mutations()
    print(f"PASS archive, character rings, inductions, LP, integer pole orders and infinite tails"
          f" ({perf_counter()-t:.3f} s)")


if __name__=="__main__":
    main()
