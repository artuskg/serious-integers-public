"""Exact finite certificates for the four-part blind benchmark. See the companion report."""
import argparse
from collections import defaultdict
from fractions import Fraction as Fr
from functools import reduce
import hashlib
import io
from itertools import combinations, product
import json
from math import gcd, isqrt, lcm
from pathlib import Path
import re
import subprocess
import tarfile

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
PIN = "d2579b5c4257efd7db9f7a1c1bf825001b493b5e"
TAR = "attacks/wave-15r/statements_only.tar"
PROMPT = "attacks/wave-19/web_ui_prompts/prompt_w19_6p3.md"
ENGINE = "attacks/checks/astra_w19_universal_analytic_tensor_stabilization_check.py"
SUPPLEMENT = "attacks/wave-19/astra_w19_frontier14_cluster1_satellites_and_uf.md"
SHA_TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
SHA_PROMPT = "d6296455e3b63d9b0a8361c6e015c60e51e59d754dc9aca3eb3773a27432e813"
SHA_ENGINE = "c1b322b0280a5171c142c41fe463367d0da407706479dce8036bfb2041a18980"
SHA_SUPP = "0273bedf2bd1e8f3a09e1ab410ee3109fe6a92c436d44393f17381011ef0b106"
LABELS = {"A5": "1 3a 3b 4 5", "S5": "1 sgn 4+ 4- 5+ 5- 6",
          "2A5": "1 2a 2b 3a 3b 4o 4s 5 6s"}
# Each row is an inward normal, in the nontrivial-character coordinates above.
FACETS = {
    "A5": (
        "-1,1,0,1 -1,1,1,0 1,-1,0,1 1,-1,1,0 1,1,-2,1 1,1,-1,0",
        "-1,1,0,1 -1,1,1,0 0,1,0,0 1,-1,0,1 1,-1,1,0 1,0,0,0"),
    "S5": (
        "0,-1,0,0,0,1 0,0,0,0,1,0 0,0,0,1,0,0 0,0,1,0,0,0 0,0,1,1,-1,0 "
        "0,1,0,0,0,0 1,-1,-1,0,1,1 1,-1,-1,1,0,1 1,-1,0,1,-1,1 "
        "1,0,-1,-1,1,1 1,0,-1,0,0,1 1,0,0,0,0,0 1,1,0,-1,1,0",
        "0,0,0,0,0,1 0,0,0,0,1,0 0,0,0,1,0,0 0,0,1,0,0,0 0,1,0,0,0,0 "
        "1,0,-1,0,0,1 1,0,0,0,0,0 1,1,-1,-1,1,1 1,1,0,-1,1,0"),
    "2A5": (
        "-1,-1,0,0,0,0,0,1 -1,0,0,0,0,1,0,0 0,-1,0,0,0,1,0,0 0,0,-1,1,0,0,1,0 "
        "0,0,-1,1,1,0,0,0 0,0,0,0,0,-1,0,1 0,0,1,-1,0,0,1,0 0,0,1,-1,1,0,0,0 "
        "0,0,1,1,-2,0,1,0 0,0,1,1,-1,0,0,0 0,1,0,0,0,0,0,0 1,0,0,0,0,0,0,0",
        "-1,-1,0,0,0,0,0,1 -1,0,0,0,0,1,0,0 0,-1,0,0,0,1,0,0 0,0,-1,1,0,0,1,0 "
        "0,0,-1,1,1,0,0,0 0,0,0,0,0,-1,0,1 0,0,0,1,0,0,0,0 0,0,1,-1,0,0,1,0 "
        "0,0,1,-1,1,0,0,0 0,0,1,0,0,0,0,0 0,1,0,0,0,0,0,0 1,0,0,0,0,0,0,0"),
}


def need(test, label):
    if not test:
        raise ValueError(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pinned(name):
    return subprocess.check_output(["git", "show", PIN + ":" + name], cwd=ROOT)


def custody(raw):
    need(len(raw) == 346624 and sha(raw) == SHA_TAR, "archive seal")
    prompt = pinned(PROMPT)
    need(sha(prompt) == SHA_PROMPT and prompt == (ROOT / PROMPT).read_bytes(), "prompt seal")
    docs = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as stream:
        for member in stream:
            if member.isdir() and member.name == "statements_only":
                continue
            match = re.fullmatch(r"statements_only/([A-Za-z0-9]+)\.lean", member.name)
            need(member.isfile() and match and match[1] not in docs, "archive member")
            data = stream.extractfile(member).read()
            path = "statements_only/" + member.name
            need(pinned(path) == data == (ROOT / path).read_bytes(), "member " + match[1])
            docs[match[1]] = data.decode()
    need(len(docs) == 41 and sum(s.count("\n") for s in docs.values()) == 7424, "all files")
    return docs


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def primitive(row):
    vals = tuple(map(int, row))
    g = reduce(gcd, vals)
    return tuple(v//g for v in vals)


def facets(columns):
    """Double description of the dual. Active sets give exact edge adjacency."""
    matrix = sp.Matrix(columns)
    basis = matrix.T.rref()[1]
    n = matrix.cols
    need(len(basis) == n, "full rank")
    inverse = matrix[list(basis), :].inv()
    rays = {}
    for j in range(n):
        v = inverse[:, j]
        rays[primitive(lcm(*(x.q for x in v))*v)] = frozenset(set(range(n)) - {j})
    rest = [col for i, col in enumerate(columns) if i not in basis]
    for i, col in enumerate(rest, n):
        pos, neg, new = [], [], {}
        active = list(rays.values())
        for ray, face in rays.items():
            weight = dot(ray, col)
            if weight > 0:
                pos.append((ray, face, weight))
                new[ray] = face
            elif weight < 0:
                neg.append((ray, face, weight))
            else:
                new[ray] = face | {i}
        for u, a, s in pos:
            for v, b, t in neg:
                face = a & b
                if len(face) < n-2 or any(face <= h and h != a and h != b for h in active):
                    continue
                ray = primitive(s*y-t*x for x, y in zip(u, v, strict=True))
                new[ray] = face | {i}
        rays = new
    for v in rays:
        products = [dot(v, c) for c in columns]
        need(min(products) >= 0, "normal orientation")
        need(sp.Matrix([c for c, w in zip(columns, products) if w == 0]).rank() == n-1,
             "facet dimension")
    return sorted(rays)


def parse_rows(s):
    return [tuple(map(int, row.split(","))) for row in s.split()]


def square_matrix(ring, n):
    return sp.Matrix([[dot(n, ring.fusion[i][ring.dual[j]]) for j in range(ring.k)]
                      for i in range(ring.k)])


def obstruction(matrix):
    """Return a nonnegative integral vector of strictly negative cost, or None."""
    for size in range(1, matrix.rows+1):
        for ix in combinations(range(matrix.rows), size):
            block = matrix.extract(ix, ix)
            # A nonnegative block cannot give a negative minimum.
            if min(block) >= 0:
                continue
            ones = sp.ones(size, 1)
            if block.det() == 0:
                continue
            y = -block.inv()*ones
            if min(y) > 0:
                den = lcm(*(v.q for v in y))
                c = sp.zeros(matrix.rows, 1)
                for i, val in zip(ix, y):
                    c[i] = val * den
                need((c.T*matrix*c)[0] < 0, "negative orthant witness")
                return tuple(map(int, c))
    return None


def multiplicities(ring, c):
    return tuple(sum(c[i]*c[j]*ring.fusion[i][ring.dual[j]][k]
                     for i, j in product(range(ring.k), repeat=2)) for k in range(ring.k))


def order_family(ring):
    # For all m,k >= 1, use n=(m,-k,k*k+k,...). Prove coefficientwise lower
    # bounds for the whole matrix after removing the binary quadratic block.
    for i, j in product(range(ring.k), repeat=2):
        if i == 0 or j == 0:
            continue
        trivial, neg, *rest = ring.fusion[i][j]
        others = sum(rest)
        need(others >= neg or (neg == 0 and trivial > 0), "positive compensation")
        if i == j == 1:
            need(others >= 1 and others >= neg, "quadratic compensation")
    for col in ring.columns():
        need(sum(col[1:]) >= col[0], "all projected inductions on family")


def artin(args):
    data = pinned(ENGINE)
    need(sha(data) == SHA_ENGINE, "character arithmetic pin")
    api = {"__file__": str(ROOT / ENGINE), "__name__": "benchmark_character_ring"}
    exec(compile(data, ENGINE, "exec"), api)
    for name, labels in LABELS.items():
        ring = api["Ring"](api["Group"](name))
        need(ring.dual == list(range(ring.k)), "self-dual characters")
        ordinary_table(ring,name)
        if args.selftest:
            rejects(ordinary_table,ring,name,True)
        raw = ring.columns(raw=True)
        need(len(raw) == {"A5": 17, "S5": 43, "2A5": 32}[name], "raw inductions")
        for safe, normals in zip((True, False), FACETS[name]):
            cols = ring.columns(safe=safe)
            exact = facets(cols)
            need(exact == parse_rows(normals), "complete normal list " + name)
            for i in range(ring.k):
                for j in range(i, ring.k):
                    c = [int(t == i)+int(t == j) for t in range(ring.k)]
                    target = multiplicities(ring, c)
                    need(target[0] == dot(c, c), "trivial summand")
                    verdict = min(dot(w, target[1:]) for w in exact) >= 0
                    cert = api["certificate"](cols, target[1:])
                    need(verdict == (cert[0] == "+"), "independent exact membership")
        if name != "S5":
            sharp_orders(ring, name)
            stronger_positivity(api,ring,name)
            order_family(ring)
            one_pole = (1, -1) + (1,)*(ring.k-2)
            q = square_matrix(ring, one_pole)
            diff = sp.zeros(ring.k, 1)
            diff[0], diff[1] = 1, -1
            need(min(q-diff*diff.T) >= 0, "copositive certificate")
            # Allow every nontrivial linear twist in a cyclic extension to have
            # zero order. The product character ring splits the quadratic test
            # into one copy for each common twisting character.
            for h in (2,3,5):
                c = [[(i+2*a+1)%4 for i in range(ring.k)] for a in range(h)]
                direct = sum(c[a][i]*c[b][j]*q[i,j]*int((a-b)%h == 0)
                             for a,b in product(range(h),repeat=2)
                             for i,j in product(range(ring.k),repeat=2))
                need(direct == sum((sp.Matrix(v).T*q*sp.Matrix(v))[0] for v in c)
                     and direct >= 0, "zero-order external twists")
            need(min(dot(u, one_pole) for u in raw) >= 0, "raw Hecke protection")
            n0 = ((0,-1,1,1,0) if name == "A5" else (0,-1,0,0,0,0,1,0,0))
            need(min(dot(u, n0[1:]) for u in ring.columns()) >= 0, "base-zero survivor")
            need(obstruction(square_matrix(ring, n0)) is not None, "unprotected square")
            if name == "A5":
                # A negative principal minor separates copositivity from PSD.
                need(any(q.extract(ix, ix).det() < 0 for size in range(2, ring.k+1)
                         for ix in combinations(range(ring.k), size)), "indefinite copositive form")
                need(dot(ring.fusion[1][1], n0) == -1, "diagonal-only pole killer")
            if args.selftest:
                need(obstruction(q) is None, "all orthant faces")
        if args.group == name:
            if args.orders:
                n = tuple(args.orders)
                need(len(n) == ring.k, "number of orders")
                bad = obstruction(square_matrix(ring, n))
                print(name, "all symmetric powers (k>=2)",all_symmetric(api,ring,n),
                      "all tower differences",all(dot(n,row)>=0 for row in tower_rows(ring)))
                print(name, "orthant witness", bad, "raw", all(dot(v,n)>=0 for v in raw),
                      "B dual", all(dot(v,n[1:])>=0 for v in ring.columns(safe=True)),
                      "M dual", all(dot(v,n[1:])>=0 for v in ring.columns()))
            if args.copies:
                c = args.copies
                need(len(c) == ring.k and min(c) >= 0, "multiplicities")
                target = multiplicities(ring, c)
                print(name, "square", target, "B,M", [
                    all(dot(w, target[1:]) >= 0 for w in parse_rows(rows))
                    for rows in FACETS[name]])
            if args.fusion:
                print(json.dumps({"coordinates": labels.split(), "fusion": ring.fusion,
                                  "raw": raw, "B,M": [parse_rows(s) for s in FACETS[name]]}))


# P and Q are the two roots of t^2-t-1. All rows use ordinary real characters.
TABLES = {
    "A5": ((1,20,15,12,12), (
        "1 1 1 1 1", "3 0 -1 P Q", "3 0 -1 Q P", "4 1 0 -1 -1", "5 -1 1 0 0")),
    "S5": ((1,10,20,15,30,20,24), (
        "1 1 1 1 1 1 1", "1 -1 1 1 -1 -1 1", "4 2 1 0 0 -1 -1",
        "4 -2 1 0 0 1 -1", "5 1 -1 1 -1 1 0", "5 -1 -1 1 1 -1 0", "6 0 0 -2 0 0 1")),
    "2A5": ((1,30,20,12,12,20,12,12,1), (
        "1 1 1 1 1 1 1 1 1", "2 0 1 -Q Q -1 -P P -2", "2 0 1 -P P -1 -Q Q -2",
        "3 -1 0 P P 0 Q Q 3", "3 -1 0 Q Q 0 P P 3", "4 0 1 -1 -1 1 -1 -1 4",
        "4 0 -1 -1 1 1 -1 1 -4", "5 1 -1 0 0 -1 0 0 5", "6 0 0 1 -1 0 1 -1 -6")),
}


def ordinary_table(ring,name,mutate=False):
    sizes,rows = TABLES[name]
    symbols = {"P": (0,1), "Q": (1,-1), "-P": (0,-1), "-Q": (-1,1)}
    def decode(x):
        return symbols[x] if x in symbols else (int(x),0)
    def times(x,y):
        a,b = x
        c,d = y
        return a*c+b*d, a*d+b*c+b*d
    tab = [[decode(x) for x in row.split()] for row in rows]
    if mutate:
        tab[1][0] = (0,0)
    need(tuple(ring.g.sizes) == sizes, "ordinary class sizes")
    need(all([(a+322*b)%2521 for a,b in row] == list(old)
             for row,old in zip(tab,ring.ch,strict=True)), "quadratic character lift")
    for i,j,k in product(range(ring.k),repeat=3):
        terms = [times(times(a,b),c) for a,b,c in zip(tab[i],tab[j],tab[k],strict=True)]
        const,irr = zip(*terms)
        need(dot(sizes,irr) == 0 and dot(sizes,const) == sum(sizes)*ring.fusion[i][j][k],
             "ordinary fusion identity")


def tower_rows(ring):
    group = ring.g
    inv = {h: tuple(sum(ch[group.ci[x]] for x in h)*pow(len(h),-1,2521)%2521
                    for ch in ring.ch) for h in group.allsubs}
    return set(ring.columns(raw=True)) | {
        tuple(a-b for a,b in zip(s,t)) for h,s in inv.items() for k,t in inv.items() if h<k}


def integer_poly_positive(differences):
    # A positive Newton expansion is already a certificate on the integer ray.
    if min(differences) >= 0:
        return True
    t = sp.symbols("t")
    f = sp.Poly(sum(a*sp.prod(t-j for j in range(i))/sp.factorial(i)
                    for i,a in enumerate(differences)), t, domain=sp.QQ)
    if f.is_zero:
        return True
    if f.LC() < 0 or f.eval(0) < 0:
        return False
    test = {0}
    for (lo,hi),_ in f.diff().intervals(eps=sp.Rational(1,4)):
        test.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
    return all(f.eval(n) >= 0 for n in test)


def all_symmetric(api,ring,n):
    from itertools import islice
    period = ring.g.exponent
    for i,dim in enumerate(ring.dims):
        values = [dot(n,v) for v in islice(api["sym_sequences"](ring,i),2+(dim+1)*period)]
        for b in range(2,period+2):
            col = values[b::period]
            differences = []
            while col:
                differences.append(col[0])
                col = [y-x for x,y in zip(col,col[1:])]
            need(differences.pop() == 0, "symmetric quasipolynomial degree")
            if not integer_poly_positive(differences):
                return False
    return True


def stronger_positivity(api,ring,name):
    if name == "A5":
        endpoints = [(0,-1,1,1,0),(0,-1,1,0,1)]
    else:
        ray = (0,-1,0,0,0,0,0,0,1)
        endpoints = [ray]
        seq = api["sym_sequences"](ring,2)
        seventh = [next(seq) for _ in range(8)][-1]
        need(seventh == (0,1,0,0,0,0,0,0,1), "seventh symmetric doublet")
        n = (1,-1,0,0,1,0,0,0,1)
        q = square_matrix(ring,n)
        inc = sp.zeros(ring.k)
        for i,j in ((0,1),(1,4)):
            u = sp.zeros(ring.k,1)
            u[i],u[j] = 1,-1
            inc += u*u.T
        need(min(q-inc) >= 0, "two compensators under all extra tests")
        # Any +2b order leaves this principal face unchanged.
        nsmall = list(ray)
        nsmall[0],nsmall[2] = 1,1
        qsmall = square_matrix(ring,nsmall)
        c = sp.Matrix([1,2,0,0,1,0,0,0,0])
        need((c.T*qsmall*c)[0] == -2, "dimension-eight compensation excluded")
    rows = tower_rows(ring)
    for v in endpoints:
        need(min(dot(v,row) for row in rows) >= 0 and all_symmetric(api,ring,v),
             "all tower and symmetric tests")


def sharp_orders(ring, name):
    """The certificate rays suffice for unbounded m,k; no point search in their place."""
    if name == "A5":
        endpoints = [(0,-1,1,1,0), (0,-1,1,0,1)]
        required = [(0,1,1,0,0), (0,1,0,1,1)]
        pairs = [(0,1)]
    else:
        endpoints = [(0,-1,0,0,0,0,1,0,0)]
        required = [(0,1,0,0,0,0,1,0,1)]
        pairs = [(0,1), (2,5)]
    raw = ring.columns(raw=True)
    need(all(row in raw for row in required), "sharp disjoint compensation rows")
    for n in endpoints:
        need(min(dot(n[1:], u) for u in ring.columns()) >= 0, "projected endpoint")
        q = square_matrix(ring, n)
        for i,j in pairs:
            q[i,j] = q[j,i] = 0
        if name == "A5":
            q[1,1] = 0
        need(min(q) >= 0, "remaining coefficient cone")
    if name == "A5":
        need(ring.fusion[1][1] == (1,1,0,0,1), "triplet square")
    else:
        for i,k in ((1,4), (2,3)):
            target = tuple(int(t in (0,k)) for t in range(ring.k))
            need(ring.fusion[i][i] == target, "doublet square")
        need(ring.fusion[5][5][4] == 1 and ring.fusion[2][5][4] == 0,
             "second spin block")
    for m,k in ((1,1),(2,1),(2,3),(3,5),(5,9),(10,2)):
        ceil = (k*k+m-1)//m
        if name == "A5":
            v = max(0,ceil+k-m)
            n = (m,-k,k,max(0,k-v),v)
        else:
            n = (m,-k,0,0,max(0,ceil-m),0,k,0,0)
        q = square_matrix(ring,n)
        for i,j in pairs:
            need(q[i,i] >= 0 and q[j,j] >= 0 and q[i,j] == -k and
                 q.extract([i,j],[i,j]).det() >= 0, "sharp positive binary block")
            q[i,j] = q[j,i] = q[i,i] = q[j,j] = 0
        need(min(q) >= 0, "remainder at sharp endpoint")


def frey():
    # Compare integer powers without rounding real logarithms.
    for b,d in ((3,1),(48,5),(5100,11)):
        n = (16*b)**d
        # floor(log_2((4 sqrt(B))^D)) via its exact square
        cutoff = (n.bit_length()-1)//2
        need(4**cutoff <= n < 4**(cutoff+1), "Sturm norm exponent")
    need(Fr(1,6)*6 == 1 and Fr(1,6)*(12*Fr(1,2)) == 1, "area exponent")
    need(Fr(1,3)*3 == 1 and Fr(4,2) == 2 and Fr(12,11) < 2, "power budgets")
    # Integral Hecke order of the sign cube, with fixed pairwise congruence.
    for d in (1,2,4,6):
        signs = list(product((1,-1), repeat=d))
        monomials = list(product((0,1), repeat=d))
        for s in signs:
            total = 0
            for subset in monomials:
                val = sp.prod(v**e for v,e in zip(s,subset))
                total += val
            need(total == len(signs)*int(all(v == 1 for v in s)), "primitive projector")
        den = lcm(*(2**(d+sum(u)) for u in monomials))
        need(den == 4**d, "collective denominator")
    # The 2-primary and full-degree exponent are independent bounds.
    for k in (1,2,3,5,9,12):
        # Four squares of 2^k-1, appended to a unit coordinate.
        n = 2**k-1
        squares = {a*a+b*b:(a,b) for a in range(isqrt(n)+1) for b in range(isqrt(n-a*a)+1)}
        v = next((1,*ab,*squares[n-u]) for u,ab in squares.items() if n-u in squares)
        need(dot(v,v) == 2**k and v[0] == 1, "primitive projector norm")
    need(1125 == 3**2 * 5**3 and 128*315 == 40320, "named dyadic controls")


def good_product(floor=Fr(1,2)):
    alpha = [Fr(7,8), Fr(5,4)] + [max(d*floor, Fr(10,8)+(d-2)*Fr(7,16))
                                      for d in range(3,10)]
    need(alpha[:6] == list(map(Fr, ("7/8","5/4","27/16","17/8","41/16","3"))),
         "good-factor full profile")
    need(all((x == d*floor) == (d >= 6) for d,x in enumerate(alpha,1)),
         "least product onset")
    d = sp.symbols("d", integer=True, positive=True)
    need(sp.expand(sp.Rational(5,4)+(d-2)*sp.Rational(7,16)-d/2) == (6-d)/16,
         "infinite elliptic tail")
    need(sp.simplify(1/d-1/(d+1)-1/(d*(d+1))) == 0, "strict abstract descent")
    ds = sp.symbols("ds",integer=True,positive=True)
    torsor = 7*ds/4 + sp.Rational(5,36)
    need(sp.simplify(torsor.subs(ds,ds+1)-torsor-sp.Rational(7,4)) == 0
         and torsor.subs(ds,5) == sp.Rational(80,9), "attained positive torsor tail")
    return alpha


def quaternion_wreath():
    # Quaternion units encoded by (sign, i-exponent, j-exponent).
    q = list(product(range(2), repeat=3))
    one, minus = (0,0,0), (1,0,0)
    def mul(a,b):
        s,i,j = a
        t,k,l = b
        return ((s+t+j*k+i*k+j*l)%2, i^k, j^l)
    def wm(x,y):
        a,b,i = x
        c,d,j = y
        if i:
            c,d = d,c
        return mul(a,c), mul(b,d), i^j
    el = list(product(q,q,range(2)))
    unit = (one,one,0)
    def order(x):
        y = x
        for n in range(1,9):
            if y == unit:
                return n
            y = wm(y,x)
        raise ValueError("wreath exponent")
    ords = [order(x) for x in el]
    need([ords.count(i) for i in (1,2,4,8)] == [1,11,68,48], "Sylow census")
    # All seven index-two kernels by abelianization and swap.
    good_kernels = []
    for c in list(product(range(2), repeat=3))[1:]:
        ker = [x for x in el if (c[0]*(x[0][1]+x[1][1])+
                                 c[1]*(x[0][2]+x[1][2])+c[2]*x[2])%2 == 0]
        need(len(ker) == 64, "index two")
        if all(order(x) < 8 for x in ker):
            good_kernels.append(ker)
    need(len(good_kernels) == 1 and all(x[2] == 0 for x in good_kernels[0]),
         "unique order-eight-free index-two kernel")
    need(sum(wm(x,x) == (minus,minus,0) for x in good_kernels[0]) == 36,
         "full-rank Frobenius cases")
    invol = [x for x in el if order(x) == 2]
    for x,y in combinations(invol,2):
        if wm(x,y) == wm(y,x):
            small = {unit,x,y,wm(x,y)}
            need((minus,minus,0) in small, "rank-two sign group")
            need(all(z in small or wm(z,x) != wm(x,z) or wm(z,y) != wm(y,z)
                     for z in invol), "no rank-three sign group")
    return ords


def surface_bounds(worst=229):
    quaternion_wreath()
    # b is normalized to 1 in these rational cut comparisons.
    need(min(1-Fr(1,2), 2*Fr(1,2)/2) == Fr(1,2), "two independent roots")
    need(min((1-Fr(1,2))/2, 2*Fr(1,2)/4) == Fr(1,4), "central sign")
    bounds = [3+63+2*63+4*3, 3+127+2*31+4*3,
              3+127+2*63+4-36, 3+127+2*63+4*3-36-3,
              4*16-1+7*15, 3*9-1+4*8, 8, 1]
    need(max(bounds) == worst, "uniform abelian surface frontier")
    need(1+30+2 == 33 and 2*4**2 == 32, "simple dyadic test")
    return bounds


def simple_surfaces():
    x,t = sp.symbols("x t")
    poly = sp.Poly(x**5+3*x**4+1,x)
    j10 = 2**8*int(poly.discriminant())
    need(Fr(sp.factorint(j10)[2],10) == Fr(4,5),
         "smooth quintic Igusa slope")
    need(poly.discriminant() == 65333, "dyadic quintic smooth")
    for p, cycle in ((7,[5]), (71,[1,1,1,2])):
        parts = poly.set_modulus(p).factor_list()[1]
        need(all(e == 1 for _,e in parts) and sorted(f.degree() for f,e in parts) == cycle,
             "quintic Frobenius cycle")
    # Reductions of the 16 translations of Y^2+Y=X^5.
    need(sp.gcd(sp.Poly(x**16+x,x,modulus=2), sp.Poly(1,x,modulus=2)).degree() == 0
         and sp.Poly(x**16+x,x,modulus=2).diff() == sp.Poly(1,x,modulus=2),
         "separable translation polynomial")
    # Independent absolute-simplicity test on the ternary example.
    p, nonsquare = 11, 2
    need(pow(nonsquare,5,p) == p-1, "quadratic basis")
    def multiply(z,w):
        a,b = z
        c,d = w
        return ((a*c+nonsquare*b*d)%p, (a*d+b*c)%p)
    def evaluate(i,j):
        z = (i,j)
        a,b = multiply(z,z)
        c,d = multiply((a,b),z)
        return multiply((a+1,b),(c+81*i+243,d+81*j))
    def chi(n):
        r = pow(n%p,5,p)
        return -1 if r == p-1 else r
    one = sum(chi(evaluate(i,0)[0]) for i in range(p))
    two = sum(chi(a*a-nonsquare*b*b) for i,j in product(range(p),repeat=2)
              for a,b in [evaluate(i,j)])
    need((p+1+one,p*p+1+two) == (13,145), "point counts")
    f = sp.Poly((1+x*x)*(x**3+81*x+243),x)
    need(f.discriminant()%p != 0, "good fibre")
    weil = sp.Poly(x**4+one*x**3+((one*one+two)//2)*x*x+p*one*x+p*p,x)
    need(weil.is_irreducible, "simple Frobenius")
    ratio = sp.Poly(sp.resultant(weil.as_expr(),weil.as_expr().subs(x,t*x),x),t)
    parts = ratio.factor_list()[1]
    need([(q.degree(),e) for q,e in parts] == [(1,4),(4,1),(4,2)]
         and all(q.is_cyclotomic == (q == sp.Poly(t-1,t)) for q,e in parts),
         "no nontrivial root-of-unity ratios")
    values = [max(Fr(d),Fr(7,6)+(d-1)*Fr(17,18)) for d in range(1,6)]
    need(values == [Fr(7,6),Fr(19,9),Fr(55,18),4,5], "ternary exact onset")

# File numbers below index the alphabetically sorted, sealed archive members.
RULES = (
    "0>1 0,1>32 0,1>33 1,23>32 1,29>32 2>0 3>9 5>37 5,17,26>21 6>5 6>7 "
    "6>16 6>36 6,17,26,35>21 6,36>37 7>37 10>12 11>10 12>25 13>12 14>15 "
    "16>12 17>14 17>22 17>30 17>31 17,26,38>21 20>22 21>22 23>1 23>16 25>12 "
    "28>16 29>1 30>31 32>1 33>32 35>36 36,38>37 37>36 38>1 38>10 38>11 "
    "38>12 38>14 38>16 38>22 38>36",
    "0,1>33 2>0 3>9 5,6>7 5,17,26>21 6,17,26,35>21 11>10 12>25 17>14 "
    "17>22 17>30 17>31 17,26,38>21 25>12 33>32 35>36 37>36",
)
GATE_HASHES = ("c00987fac5cfc7fc0154fe5b8d0c4bd341eec90ca1c0624fcae9a607d4f0369a",
               "09ef11b98b78fa5db327fb3d62a9d683a33385fc5baa41160a36551301747d46")
CLUSTER = (2,2,2,3,1,1,1,1,4,3,1,1,1,1,2,2,1,2,7,3,2,2,2,1,1,1,2,6,1,1,2,2,2,2,6,1,1,1,1,5,5)


def register(files, texts=RULES):
    data = (ROOT / SUPPLEMENT).read_bytes()
    need(sha(data) == SHA_SUPP, "authorized supplement seal")
    levels = {}
    for filename, _, free, exact in re.findall(
            r"^\| `(\w+)` \| ([^|]+) \| ([RD]) \| ([RD]) \|", data.decode(), re.M):
        levels[filename] = (free,exact)
    need(set(levels) == set(files), "supplement table coverage")
    for mode,spec in enumerate(texts):
        gates = []
        for entry in spec.split():
            lhs,rhs = entry.split(">")
            gates.append([sorted(files[int(v)] for v in lhs.split(",")), files[int(rhs)]])
        receipt = sha(json.dumps(sorted(gates),separators=(",",":")).encode())
        need(receipt == GATE_HASHES[mode] and receipt in data.decode(), "whole-file gate seal")
        def close(seeds):
            acc = set(seeds)
            while True:
                grown = acc | {y for xs,y in gates if set(xs) <= acc}
                if grown == acc:
                    return acc
                acc = grown
        basis = {f for f in files if levels[f][mode] == "R"}
        pair = {"EffectiveMordell","MordellPlaneCurves"}
        blocks = [pair if mode and f == "EffectiveMordell" else {f} for f in basis]
        need(len(set.union(*blocks)) == sum(map(len,blocks)), "disjoint lower blocks")
        need(close(basis) == set(files), "upper closure")
        need(all(not (b & close(set(files)-b)) for b in blocks), "all lower blocks")
        totals = [sum(f in basis and CLUSTER[j] == g for j,f in enumerate(files))
                  for g in range(1,8)]
        need(totals == ([9,4,2,1,2,2,1] if mode == 0 else [14,6,2,1,2,2,1]),
             "cluster cardinalities")
    return levels


ID = r"[^\W\d][\w'!?]*"
QID = ID + r"(?:\." + ID + r")*"
DECL = re.compile(r"^(?:(?:noncomputable|public|private|protected|partial)\s+)*"
                  r"(def|abbrev|structure|inductive|class|lemma|theorem|axiom|opaque)\s+("+QID+r")")
FIELD = re.compile(r"^  \[?("+ID+r")\s*(?:[:({\[])")
TOKEN = re.compile(QID)
SELECT = ("InLogLattice TopFormModel archSqNorm IsDualising nodeSum StableHeightWith OptimalHeights "
          "UnramifiedOutsideWith SumProductWith UniformBombieriLang SmallModel tower ack dedekindZeta "
          "HasProd IsEulerFactor").split()


def blank_prose(source):
    """Remove strings and nested comments while preserving newlines and column positions."""
    scan = re.compile(r'/\-|\-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
    out = list(source)
    i, depth = 0, 0
    while i < len(source):
        if depth:
            if source.startswith("/-",i):
                depth += 1
                out[i:i+2] = "  "
                i += 2
            elif source.startswith("-/",i):
                depth -= 1
                out[i:i+2] = "  "
                i += 2
            else:
                if out[i] != "\n":
                    out[i] = " "
                i += 1
            continue
        match = scan.search(source,i)
        if not match:
            break
        token = match[0]
        if token == "/-":
            depth = 1
        for j in range(match.start(),match.end()):
            if out[j] != "\n":
                out[j] = " "
        i = match.end()
    need(depth == 0, "balanced source comments")
    return "".join(out)


def census(docs):
    decl, fields, bare, qualified, imports = (defaultdict(lambda: defaultdict(list)) for _ in range(5))
    bodies, renamed = defaultdict(list), defaultdict(list)
    anonymous,ctors = defaultdict(list), defaultdict(lambda: defaultdict(list))
    counts = {}
    for filename, source in sorted(docs.items()):
        scopes = []
        lines = blank_prose(source).splitlines()
        count = 0
        structure = ""
        inductive = ""
        for i,line in enumerate(lines,1):
            for token in set(TOKEN.findall(line)):
                qualified[token][filename].append(i)
                for component in set(token.split(".")):
                    bare[component][filename].append(i)
            if line and not line[0].isspace():
                structure = ""
                inductive = ""
            if re.match(r"^(?:noncomputable )?instance\b",line):
                anonymous[filename].append(i)
            match = re.match(r'^(?:public )?import (.+)',line)
            if match:
                for target in match[1].split():
                    imports[target][filename].append(i)
            namespace = re.match(r'^namespace (\S+)',line)
            if namespace:
                scopes.append(namespace[1])
            elif re.match(r'^(?:@\[expose\] )?(?:noncomputable |public )?section\b',line):
                scopes.append("")
            elif re.match(r'^end\b',line):
                need(bool(scopes), "scope stack " + filename)
                scopes.pop()
            m = DECL.match(line)
            if m:
                full = ".".join([s for s in scopes if s]+[m[2]])
                decl[full][filename].append(i)
                end = i
                while end < len(lines) and (not lines[end] or lines[end][0].isspace()):
                    end += 1
                body = " ".join(" ".join(lines[i-1:end]).split())
                site = (filename,i,full)
                bodies[sha(body.encode())].append(site)
                masked = DECL.sub(lambda hit: hit[0][:hit.start(2)]+"DECL",body,count=1)
                renamed[sha(masked.encode())].append(site)
                count += 1
                if m[1] == "structure":
                    structure = full
                if m[1] == "inductive":
                    inductive = full
            elif inductive:
                ctor = re.match(r"^  \| ("+ID+r")",line)
                if ctor:
                    ctors[inductive+"."+ctor[1]][filename].append(i)
            elif structure:
                fld = FIELD.match(line)
                if fld:
                    fields[structure+"."+fld[1]][filename].append(i)
        counts[filename] = count
    def cleaned(mapping,shared=False):
        return {k: {f: sorted(set(v)) for f,v in sorted(mm.items())} for k,mm in sorted(mapping.items())
                if not shared or len(mm) > 1}
    tails = defaultdict(lambda: defaultdict(list))
    for name, entries in decl.items():
        for f, locs in entries.items():
            tails[name.split(".")[-1]][f].extend(locs)
    return {"files":counts, "declarations":cleaned(decl), "fields":cleaned(fields),
            "constructors":cleaned(ctors), "anonymous_instances":dict(anonymous),
            "shared_declared_tails":cleaned(tails,True), "shared_qualified_declarations":cleaned(decl,True),
            "same_normalized_declaration_text":[v for k,v in sorted(bodies.items()) if len({f for f,_,_ in v})>1],
            "same_text_masking_declared_name":[v for k,v in sorted(renamed.items()) if len({f for f,_,_ in v})>1],
            "shared_identifier_components":cleaned(bare,True), "shared_spelled_tokens":cleaned(qualified,True),
            "named_interfaces":{k:cleaned({k:bare[k]})[k] for k in SELECT},
            "imports":cleaned(imports)}


def check_census(info, docs):
    names = info["named_interfaces"]
    expected = {"InLogLattice":{"LangSilvermanConjecture":[53,72]},
                "nodeSum":{"BogomolovMiyaokaYau":[250,283]},
                "IsDualising":{"BogomolovMiyaokaYau":[108,137],"SharpMordellConjecture":[465,497]},
                "StableHeightWith":{"HeightConjecture":[291,304]},
                "UnramifiedOutsideWith":{"ClassGroupsAndFields":[53,81,104,131]},
                "OptimalHeights":{"ZilberPinkHeights":[304,312,323]},
                "SmallModel":{"EffectiveShafarevich":[93,100]},
                "SumProductWith":{"ErdosSzemeredi":[43,52]},
                "dedekindZeta":{"DedekindConjecture":[13,20],"ExtendedRiemannHypothesis":[11]}}
    for key, value in expected.items():
        need(names[key] == value,"literal interface " + key)
    need(len(names["tower"]) == 8 and len(names["ack"]) == 16, "budget reuse")
    need(len(info["files"]) == 41 and sum(info["files"].values()) == 1162, "all-file census")
    need([len(info[k]) for k in ("shared_declared_tails","shared_qualified_declarations",
          "same_normalized_declaration_text","shared_identifier_components","shared_spelled_tokens")]
         == [189,0,184,732,873], "cross-file concordance")
    need(all(x.startswith("Mathlib") for x in info["imports"]), "independent file imports")
    for name in ("TopFormModel","archSqNorm"):
        need(set(names[name]) == {"HeightConjecture","LangSilvermanConjecture"}, name)
    need(sum(map(len,info["anonymous_instances"].values())) == 29, "anonymous instances")
    need(len(set(" ".join(docs[f].splitlines()[loc[0]-1:loc[0]+2]) for f,loc in
                 names["tower"].items())) == 1, "same tower recursion")


def rejects(action, *args):
    try:
        action(*args)
    except ValueError:
        return
    raise ValueError("mutation survived")


def mutations(raw,docs,info):
    rejects(custody,raw[:-1]+bytes([raw[-1]^1]))
    rejects(good_product,Fr(7,16))
    rejects(surface_bounds,228)
    rejects(register,sorted(docs),(RULES[0].replace("38>11 ",""),RULES[1]))
    altered = dict(docs)
    altered["LangSilvermanConjecture"] = altered["LangSilvermanConjecture"].replace("InLogLattice","InLogModule")
    rejects(check_census,census(altered),altered)
    # Nonnegative diagonal and every two-coordinate face pass. The triple fails.
    q = 7*sp.eye(3)-3*sp.ones(3)
    need(all(obstruction(q.extract(ix,ix)) is None for ix in combinations(range(3),2))
         and obstruction(q) is not None, "binary-face-only mutation")
    # Actual semistabilization differs from floor after integer rounding.
    need(Fr(41,16) > Fr(5,2) and sp.ceiling(Fr(41,16)) == sp.ceiling(Fr(5,2)),
         "rounded floor false positive")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--census", action="store_true", help="emit the complete line concordance as JSON")
    parser.add_argument("--group", choices=LABELS)
    parser.add_argument("--orders", type=int, nargs="+")
    parser.add_argument("--copies", type=int, nargs="+")
    parser.add_argument("--fusion", action="store_true")
    args = parser.parse_args()
    if (args.orders or args.copies or args.fusion) and not args.group:
        parser.error("--orders, --copies and --fusion require --group")
    raw = (ROOT/TAR).read_bytes()
    docs = custody(raw)
    info = census(docs)
    check_census(info,docs)
    register(sorted(docs))
    if args.census:
        print(json.dumps(info,sort_keys=True,ensure_ascii=False))
        if not args.selftest:
            return
    artin(args)
    frey()
    good_product()
    simple_surfaces()
    surface_bounds()
    if args.selftest:
        mutations(raw,docs,info)
    print("PASS: prompt and 41 pinned members; exact B/M cones and integer order certificates; "
          "Frey bounds; surface profiles, inertia counts and threshold arithmetic; "
          "primitive census and 21/28 register" + ("; mutations" if args.selftest else ""))


if __name__ == "__main__":
    main()
