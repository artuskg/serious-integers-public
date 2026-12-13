#!/usr/bin/env python3
"""W21 21a4. Python 3.11+, no packages, no extraction, no approximate pass criteria.

Worker: python3 -B check.py --inputs inputs.tar --state run01
Repeat with --resume to consume verified, code- and input-bound receipts.
inputs.tar contains attacks/wave-15r/statements_only.tar and the 41 checkout
statements_only/statements_only/*.lean files. No repository required.
One fresh checkpoint per stage. Interrupted partial writes are left in place.
Finite identities and adversarial tests only. See the report for the proofs.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha1, sha256
from io import BytesIO
from itertools import combinations, permutations, product
import json
from math import comb, gcd, isqrt, lcm, prod
from pathlib import Path
import tarfile

PIN = "d67ac968e2deabb56807466e3d5f4700a90be2f1"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
ARCH = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"


def check(ok, why="identity"):
    global passed
    if not ok:
        raise ArithmeticError(why)
    passed += 1


def attack(name, predicate, good, *bad):
    """Check good and all mutated inputs against the same acceptance test."""
    check(predicate(good), name + ": original rejected")
    for x in bad:
        if predicate(x):
            raise ArithmeticError(name + ": mutant survived " + repr(x))
        killed.append(name + " " + repr(x))


def sha(b):
    return sha256(b).hexdigest()


def git_id(kind, b):
    return sha1(kind + b" " + str(len(b)).encode() + b"\0" + b).digest()


def tree(members):
    payload = b"".join(b"100644 " + n.encode() + b"\0" + git_id(b"blob", members[n])
                       for n in sorted(members))
    return git_id(b"tree", payload).hex()


def files(b):
    data = {}
    with tarfile.open(fileobj=BytesIO(b), mode="r:") as t:
        for m in t:
            if m.isdir():
                continue
            check(m.isfile() and m.name not in data, "link or duplicate")
            data[m.name] = t.extractfile(m).read()
    return data


def custody(b):
    outer = files(b)
    raw = outer.pop("attacks/wave-15r/statements_only.tar")
    check(len(raw) == 346624 and sha(raw) == ARCH)
    inner = files(raw)
    check({"statements_only/" + k: v for k, v in inner.items()} == outer)
    check(len(inner) == 41 and all(Path(k).parent == Path("statements_only")
                                   and k.endswith(".lean") for k in inner))
    m = {Path(k).name: v for k, v in inner.items()}
    check(tree(m) == TREE)
    key = "SkolemProblem.lean"
    attack("source byte", lambda repl: tree(dict(m, **{key: repl})) == TREE,
           m[key], b"altered")
    for name, mark in (("SkolemProblem", b"^[7]"), ("TorsionConjecture", b"ack 6 (g + 9)"),
                       ("LangSilvermanConjecture", b"ack 32 A.dim"),
                       ("EffectiveSubspace", b"4 ^ r * (r + 1) ^ 2")):
        check(mark in m[name + ".lean"])
    return {"files": len(inner), "bytes": sum(map(len, inner.values())), "tree": TREE}


def comp(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    return tuple(a.index(i) for i in range(len(a)))


def cycles(a):
    unseen, out = set(range(len(a))), []
    while unseen:
        n, i = 0, min(unseen)
        while i in unseen:
            unseen.remove(i)
            n, i = n + 1, a[i]
        out.append(n)
    return sorted(out)


def s01():
    p = list(permutations(range(4)))
    h, v = (1, 2, 3, 0), (0, 3, 2, 1)
    def comm(y):
        return comp(comp(h, y), inv(comp(y, h)))
    attack("two simple zeros", lambda y: cycles(comm(y)) == [2, 2], v, h, p[0])
    def canon(a, b):
        return min((comp(comp(z, a), inv(z)), comp(comp(z, b), inv(z))) for z in p)
    todo, seen = [canon(h, v)], set()
    while todo:
        a, b = todo.pop()
        if (a, b) not in seen:
            seen.add((a, b))
            todo.extend([canon(b, inv(a)), canon(a, comp(b, a))])
    check(len(seen) == 6)
    delta = 6 * sum(F(1, w) for a, _ in seen for w in cycles(a)) / len(seen)
    lam = delta / 10
    kap = 12 * lam - delta
    check((delta, lam, kap, kap + lam) == (F(15, 2), F(3, 4), F(3, 2), F(9, 4)))
    def rho(g, s):
        return 3*s if 3*s <= g-1 else 2*g-2-F((g-1)**2, 3*s)
    def parts(n, a=1):
        if n == 0:
            yield ()
        for i in range(a, n+1):
            for tail in parts(n-i, i):
                yield (i,) + tail
    gap = 10
    for g in range(2, 7):
        for n in range(1, 21):
            for t in parts(n):
                r = rho(g, sum(F(1, i) for i in t))
                check(r >= rho(g, F(1, n)) >= F(12-n, 13) + F(1, 26))
                gap = min(r - F(12-n, 13), gap)
    attack("aggregate before rho", lambda r: r == rho(2, F(2)), F(11, 6), 2*rho(2, F(1)))
    attack("gap", lambda x: gap >= x, F(1, 26), F(1, 25))
    attack("slope", lambda x: x >= kap + lam, F(9, 4), 2)
    return {"orbit": len(seen), "delta": str(delta), "gap": str(gap)}


def s02():
    for i, j in product(range(1, 31), repeat=2):
        u, x = F(1, i), F(j)
        check(u*x*x + 1/(4*u) - x == u*(x-1/(2*u))**2)
        check((1+u*j)/u >= j+1)
    attack("subpower optimum", lambda c: all(F(j*j, 2*j)+c*2*j >= j
                                              for j in range(1, 20)), F(1, 4), F(1, 5), 0)
    for n in range(2, 32):
        df = F((n-1)*2**(n-1), 2**(n-1))
        de = F(n*2**n, 2**n)
        charge = F(1, 2**n)
        check((de-df)/charge == 2**n and 0 < de-df-charge < 1)
    attack("wild different exponent", lambda delta: delta*charge == de-df, 2**n, 1)
    for r in range(1, 30):
        check(all(lcm(*range(1, r+1)) % e == 0 for e in range(1, r+1)))
    attack("product versus separated", lambda a: (1+100)*(1+101**4) <= a*(101**4+101**2),
           101, 1, 50)
    return "wild ratio 2^n through n=31"


def s03():
    def b(r, R, d, t):
        return (16*(r+R+1))**(3*r+70)*(d+1)**7*(t+1)**6*((d+1)*(t+1)).bit_length()**7
    attack("rank two exponent", lambda n: b(2, 3, 1, 0) == 96**76*2**n, 14, 7, 13)
    # log 2 = 2*atanh(1/3); the first two terms already suffice.
    check(210*2*(F(1, 3)+F(1, 81)) > 145 and 210 < b(2, 3, 1, 0))
    attack("normal", lambda y: y[0] == (2**210)*y[1], (2**210, 1), (1, 2**210))
    for r in range(2, 81):
        for p in range(1, r):
            c = comb(r, p)-1
            check((r-p)*c <= p*c*c and p*c*c*r < 4**r*(r+1)**2)
    check(max((5-p)*(comb(5, p)-1) for p in range(1, 5)) == 27)
    check(-4*(-3)**3-27 == 81 and all(x**3-3*x+1 for x in [-1, 1]))
    check(all(comb(5, j) % 5 == 0 for j in range(1, 5)))
    for n in (3, 4):
        for k in range(1, n):
            for I in combinations(range(n), k):
                orbit = [{(j+i) % n for i in I} for j in range(n)]
                check(len(set.union(*orbit)) == n and not set.intersection(*orbit))
    attack("three dependent leading axes", lambda vals: all(x % p == 0 for x, p in
           zip(vals, [2, 3, 5])), [2, 3, 5], [2, 3, 1])
    return {"normal5": 4**5*36, "HN5": 27}


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def bar(a):
    return a[0], -a[1]


def gp(a, n):
    if not n:
        return (1, 0)
    u = gp(a, n//2)
    return mul(mul(u, u), a if n % 2 else (1, 0))


def pmul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def rank_mod(seq, length, p):
    """An independent Hankel lower bound on the minimal recurrence order."""
    mat = [[seq[i+j] % p for j in range(length)] for i in range(length)]
    k = 0
    for j in range(length):
        pivot = next((i for i in range(k, length) if mat[i][j]), None)
        if pivot is None:
            continue
        mat[pivot], mat[k] = mat[k], mat[pivot]
        for i in range(k+1, length):
            c = mat[i][j]*pow(mat[k][j], -1, p)
            mat[i] = [(x-c*y) % p for x, y in zip(mat[i], mat[k])]
        k += 1
    return k


def s04():
    A, B, R = (39, 52), (25, 60), 4225
    roots = [mul(A, A), mul(B, B), mul(A, B), mul(A, bar(B))]
    check(roots == [(-1183, 4056), (-2975, 3000), (-2145, 3640), (4095, -1040)])
    check(len(set(roots + list(map(bar, roots)) + [(R, 0)])) == 9)
    pol = [-R, 1]
    for z in roots:
        check(mul(z, bar(z)) == (R*R, 0))
        pol = pmul(pol, [R*R, -2*z[0], 1])
    check(len(pol) == 10 and all(pol))
    def rec(co, seq):
        return all(sum(x*y for x, y in zip(co, seq[n:])) == 0
                   for n in range(len(seq)-len(co)+1))
    @cache
    def square(n, signs=(1, 1, -2, -2)):
        return 2*R**n + sum(c*gp(z, n)[0] for c, z in zip(signs, roots))
    S = [square(n) for n in range(96)]
    W = [2*gp(A, n)[0] + 4*gp(B, n)[0] for n in range(len(S))]
    for seq in [S, [x*x for x in W]]:
        for q in [0, 1, 2]:
            adjusted = [x-(q**i if q else 0) for i, x in enumerate(seq)]
            rank = max(rank_mod(adjusted, 11, p) for p in [101, 1009, 10007])
            check(rank == 9 + bool(q))
    attack("Hankel lower bound", lambda r: r == rank, 10, 8, 9)
    for n, x in enumerate(S):
        check(x == 2*(gp(A, n)[0]-gp(B, n)[0])**2 and (x == 0) == (n == 0))
        check(W[n] % 4 == 2 and W[n]**2-1 >= 3)
    attack("cross terms", lambda c: all(square(i, tuple(c)) == S[i] for i in range(7)),
           [1, 1, -2, -2], [1, 1, 2, -2], [1, 1, -2, 0])
    attack("ninth order versus tail", lambda s: rec(pol, s), S,
           [x-1 for x in S], [x-2**i for i, x in enumerate(S)])
    attack("smaller root", lambda t: rec(pmul(pol, [-t, 1]), [x*x-1 for x in W]), 1, -1, R)
    # Laurent coefficients in independent u=xy,v=x/y, including multiplicities.
    def corr(weights):
        result = Counter()
        for (x, y), a in weights.items():
            for (i, j), b in weights.items():
                result[x-i, y-j] += a*b
        return result
    for a in (-1, 2):
        c = corr({(0, 0): 1, (1, 0): a, (0, 1): a, (1, 1): 1})
        check(len(c) == 9 and c[1, 0] == c[0, 1] == 2*a and c[0, 0] == 2+2*a*a)
        check((1-a*a == 0) == (a == -1))
    check([((x + 2*y) % 5, (x - 2*y) % 5) for x, y in [A, B]] == [(3, 0), (0, 0)])
    for N in (1, 2, 8, 13, 37, 64):
        u = [(mul(gp(A, n), bar(gp(A, N)))[1] +
              2*mul(gp(B, n), bar(gp(B, N)))[1])**2-1 for n in range(N+22)]
        check(rec(pmul(pol, [-1, 1]), u) and not rec(pol, u))
        check(u[N] == -1 and min(u[:N]+u[N+1:]) >= 15)
        check((max(map(abs, u[:10]))+1)*(R+1)**8 >= F(5, 2)*R**N)
    def V(n, p, q):
        return q*square(n+2)+R**(n+2)*(q*(1-(-1)**n)-p*(1+(-1)**n))
    # 2*pi < 44/7. Use rational ceilings, no tower materialization.
    def first(p, q):
        cap = 2*isqrt(44**2*q//(49*p))
        seq = [V(n, p, q) for n in range(max(22, cap+1))]
        check(rec(pmul(pol, [R, 1]), seq))
        check(all(x > 0 for x in seq[1::2]))
        j = next(i for i, x in enumerate(seq) if x < 0)
        check(j % 2 == 0 and j <= cap < 2*q*R**3 <= seq[1])
        return j
    for q in range(2, 33):
        for p in range(1, q):
            first(p, q)
    seq = [V(n, 1, 100) for n in range(91)]
    check(seq[0] == 606551550 and 200*R**3 == 15083778125000)
    first100 = first(1, 100)
    attack("prefix before dip", lambda n: min(seq[:n+1]) >= 0, first100-1, first100, 90)
    attack("sign tower", lambda n: n == 7 and 9*8*7*6*120+490 == 363370, 7, 3)
    return {"first_1_100": first100, "first_value": seq[first100], "order9": pol}


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p)+1))


def valuation(a, p):
    check(a != 0)
    v = 0
    while a % p == 0:
        v += 1
        a //= p
    return v


def s05():
    a, b = 1871, 240197
    N = a*b
    t = 9*N
    M = 432*t+1
    factors = (1511, 17989, 64283)
    check(all(map(prime, factors+(a, b))) and M == prod(factors))
    check(N % 4 == 3 and 4*N == 1797634348 and N % 3 == 1)
    check([pow(N, (p-1)//2, p) for p in factors] == [1510, 1, 64282])
    check([p % 4 for p in factors] == [3, 1, 3])
    attack("second prime window", lambda q: prime(q) and 2048 < q < 4096, 2053, b)
    attack("rational specialization at q1", lambda m: m == 2*valuation(t*M, a), 2, 6)
    attack("Bernoulli component", lambda u: u*u-u+F(1, 6) == -F(1, 12),
           F(1, 2), 0, F(1, 3))
    X, U = 1726, 2
    # a=-X+1727 U beta, beta^2=1728 U beta-1727
    tr = -2*X+1727*1728*U**2
    norm = X**2-X*1727*1728*U**2+(1727*U)**2*1727
    check(norm == 1728**2 == X**2+1727*U**2)
    check(1727**2 < 1728**2-1727 < 1728**2 and gcd(1728, 1727) == 1)
    check((valuation(tr, 2), valuation(tr, 3)) == (2, 0))
    for p, ms in [(2, (2, 10)), (3, (0, 6))]:
        check(valuation(norm, p) == sum(ms) and valuation(tr, p) == min(ms))
        check(sum(-F(m, 24)+F(m, 12)+F(1, 2) for m in ms)/4 ==
              (F(3, 8) if p == 2 else F(5, 16)))
    for s in range(-20, 21):
        z = F(s-1, 864)
        check(-z*(1+432*z) == F(1-s*s, 1728))
    def dbl(x):
        return (x**4-8*t*x-t)/(4*x**3+x*x+4*t)
    check(dbl(F(0)) == -F(1, 4) and dbl(dbl(F(0))) == F(256*t+1, 1024*t))
    for p, seq in [(11, [(0, 3), (8, 4), (4, 9), (8, 10), (0, 8)]),
                   (13, [(0, 6), (3, 12), (3, 11), (0, 7)])]:
        z = seq[0][1]
        for i, (x, y) in enumerate(seq):
            check((y*y+x*y-x**3-t) % p == 0)
            if i+1 < len(seq):
                m = ((y-z)*pow(x, -1, p) if x else -z*pow(2*z, -1, p)) % p
                xx = (m*m+m-x) % p
                check((xx, (-(m+1)*xx-z) % p) == seq[i+1])
            else:
                check((x, y) == (0, p-z))
    # x^6 - 8t x^3 - t x^2 is x^2 times the quartic.
    check(pmul([0, 0, 1], [-t, -8*t, 0, 0, 1]) ==
          [0, 0, -t, -8*t, 0, 0, 1])
    def red(c, p):
        while len(c) > 4:
            v = c.pop()
            c[-4] += t*v
            c[-3] += 8*t*v
        return [v % p for v in c]
    def mon(n):
        if n == 1:
            return [0, 1, 0, 0]
        a = mon(n//2)
        return red(([0] if n % 2 else [])+pmul(a, a), 31)
    check(mon(31**4) == mon(1) and mon(31**2) == [18, 29, 10, 12])
    def rem(u, v):
        c = [-t, -8*t, 0, 0, 1]
        while len(c) > 2:
            z = c.pop()
            c[-2] -= z*v
            c[-1] -= z*u
        return tuple(x % 31 for x in c)
    check(all(rem(u, v) != (0, 0) for u, v in product(range(31), repeat=2)))
    for p, roots in [(5, [2]), (13, [3, 6])]:
        check([x for x in range(p) if (x**4-8*t*x-t) % p == 0] == roots)
        check(all((4*x**3-8*t) % p for x in roots))
    attack("point field", lambda d: d == 4*2, 8, 16)
    return {"quartic": [-t, -8*t, 0, 0, 1], "trace": tr, "norm": norm}


def s06():
    attack("cover degree", lambda deg: F(deg, 3) == 20, 60, 120)
    for e, q, r, n in product(range(1, 6), repeat=4):
        check(F(q*r, n*n)/(e*r) == F(q, e*n*n))
    for k in range(1, 90):
        b = F(k, 180)
        check((1-2*b)**2 == (1-4*b)+4*b*b)
        check(F(1, 20)*(11+2*k) > F(1, 20)*(11+2*(k-1)))
        check((k+1)**2-k*k > 1)
    attack("volume at 1/4", lambda z: z == (1-2*F(1, 4))**2, F(1, 4), 0)
    attack("big endpoint", lambda b: 1-2*b == 0, F(1, 2), F(1, 4))
    # Nrd(2+j)=1. The pair of unit translates sums to 4P.
    attack("unit pair", lambda x: x*x-3 == 1 and x+x == 4, 2, 1, 3)
    def quat(u, v):
        a, b, c, d = u
        w, x, y, z = v
        return (a*w-b*x+3*c*y+3*d*z, a*x+b*w-3*c*z+3*d*y,
                a*y+c*w-b*z+d*x, a*z+d*w+b*y-c*x)
    def star(u):
        a, b, c, d = u
        return (a, -2*b+3*c, -b+2*c, d)
    basis = [tuple(F(x, 2) for x in v) for v in
             [(2, 0, 0, 0), (0, 2, 0, 0), (1, 1, 1, 1), (-1, 1, 1, -1)]]
    dots = [[quat(star(u), v) for v in basis] for u in basis]
    for i, j in product(range(-6, 7), range(-4, 5)):
        x, y = F(i, 12), F(j, 12)
        if 2*abs(x)+3*abs(y) > 1:
            continue
        S = (1, x, x, y)
        gram = [[2*quat(S, v)[0] for v in row] for row in dots]
        det = sum((-1)**sum(p[a] > p[b] for a, b in combinations(range(4), 2)) *
                  prod(gram[t][p[t]] for t in range(4)) for p in permutations(range(4)))
        check(9 <= det == 36*(1-2*x*x-3*y*y)**2 <= 36)
        check(gram == [list(r) for r in zip(*gram)])
    attack("unit minimum endpoint", lambda z: z == det, 9, 36)
    attack("threshold with square-root error", lambda c: all(k*k-k >= c*k*k-1
           for k in range(1, 200)), F(1, 2), 1)
    # DS-RD sufficient numeric envelope at h >=44+6 log(1/eta).
    for n in range(1, 101):
        eta = F(1, n)
        A = 1+n
        # Check the exact coefficient loss for this choice of A.
        check(F(3, 2*A*(A+1))*(eta-F(1, 4*(A-1))) >= eta**3/11)
    return "division, endpoint, fixed degree and unbounded q, unit, DS-RD arithmetic"


def s07():
    for q in range(3, 300, 2):
        if prime(q):
            delta = 8*(q if q % 4 == 1 else 4*q)*8*q
            check(delta == (64 if q % 4 == 1 else 256)*q*q)
    # Normalized local coefficients in units of log Np, summing over w|p.
    for n, f, e, wild in product(range(1, 6), range(1, 5), range(1, 6), range(4)):
        D = n*e*f
        rad = F(f, D)
        ch = F((e-1)*f, D)
        diff = F((e-1+wild)*f, D)
        check(rad+ch == F(1, n) and rad+diff-F(1, n) == F(wild*f, D))
    # Q(zeta_8) / Q(sqrt(2)) has absolute discriminants 256 and 8.
    attack("on-mark charge", lambda x: x+F(1, 4) == F(1, 2),
           F(1, 4), F(8, 4)-F(3, 2), 0)
    attack("off-mark charge", lambda s: s == F(2-1, 4), F(1, 4), 0)
    attack("absorption", lambda C: 2*C*2*(2-1) < F(47, 48), F(1, 8), 1)
    return "fixed degree 4, wild different 1/2 versus charge 1/4"


def mm(x, y, p):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % p, (a*f+b*h) % p, (c*e+d*g) % p, (c*f+d*h) % p)


def matrices(p, special=False):
    return [x for x in product(range(p), repeat=4)
            if (x[0]*x[3]-x[1]*x[2]) % p in (range(1, 2) if special else range(1, p))]


def commgroup(p, c):
    S = matrices(p, True)
    def In(x):
        return (x[3], -x[1] % p, -x[2] % p, x[0])
    gs = {mm(mm(x, c, p), mm(In(x), c, p), p) for x in S}
    seen, todo = {(1, 0, 0, 1)}, [(1, 0, 0, 1)]
    while todo:
        x = todo.pop()
        for y in gs:
            z = mm(x, y, p)
            if z not in seen:
                seen.add(z)
                todo.append(z)
    fixed = [(u, v) for u, v in product(range(p), repeat=2)
             if all(((a*u+b*v) % p, (d*u+e*v) % p) == (u, v) for a, b, d, e in seen)]
    return len(seen), len(fixed)


def s08():
    # Ackermann rows are compared by certified small expressions. Never expand A_g.
    a3 = lambda n: (1 << (n+3))-3
    check(a3(1) == 13 and a3(13) == 65533 and 65533 >= 2**(2**3))
    for n in range(1, 200):
        check(2**(n+2) >= n+3 and 2**(n+3) > 2**(n+2)+1)
    for g in range(1, 501):
        C = 2684354560*g**10
        check(C == 160*(1 << 24)*g**10 and C < (1 << 32)*g**10 <= 1 << (32+10*g))
        check(2**(g+11) >= 2048*g >= 32+10*g)
        check(2**(g+11) > 64*g*g)
    for g in range(1, 32):
        for a in range(g+1):
            for d in range(1, 9):
                for D in range(1, d+1):
                    check(2*D <= (2**32*g**10)*d and 2684354560*a**10 <= 2**32*g**10)
    # Symbolic recurrence a(m+1,n)>=a(m,n+1); 26 shifts from row 32.
    attack("default shift beyond g+10", lambda m: m-6 > 10, 32, 6, 15)
    for t in range(5, 101):
        check(2**t > t*t and t*t > t*t.bit_length())
    attack("CM coefficient", lambda C: C == 160*2**24 and C < 2**32,
           2684354560, 2**32, 2**24)
    attack("rank zero", lambda r: 37*(isqrt(37*20)+1)**r == 37, 0, 1)
    attack("degree ceiling", lambda D: 1 <= D <= 4, 3, 0, 5)
    results = []
    for p in [3, 5, 7]:
        c = (1, 0, 0, p-1)
        out = commgroup(p, c)
        check(out == (p*(p*p-1), 1))
        results.append(out)
        for a in range(p):
            for x in [(1, a, 0, 1), (1, 0, a, 1)]:
                y = (1, -x[1] % p, -x[2] % p, 1)
                check(mm(mm(x, c, p), mm(y, c, p), p) == mm(x, x, p))
    attack("dyadic conjugation", lambda c: commgroup(2, c) == (3, 1),
           (1, 1, 0, 1), (1, 0, 0, 1))
    check(commgroup(2, (1, 0, 0, 1)) == (1, 4))
    check(-4*(-4)**3-27 == 229 and 15**2 < 229 < 16**2 and gcd(442368, 229) == 1)
    check(all(x**3-4*x+1 != 0 for x in [-1, 1]))
    for n in range(2, 27):
        for a in [0, 1]:
            pts = list(product(range(n), repeat=2))
            plus = {((2*x+a*y) % n, 0) for x, y in pts}
            minus = {(-a*y % n, 2*y % n) for x, y in pts}
            ker = [(x, y) for x, y in pts if (2*x+a*y) % n == a*y % n == 2*y % n == 0]
            check(len(plus) <= n and len(minus) <= n and len(plus & minus) <= 2)
            check(len(ker) <= 4 and len(ker)*len(plus & minus)**2 <= 8)
    attack("projection map kernel at 2", lambda k: k >= 4, 4, 1, 2)
    attack("cyclic quotient obstruction", lambda d: d == 8*163, 1304, 652)
    return {"(commutators,fixed including zero)": results, "Q_cap": 1304}


def s09():
    for g in range(2, 64):
        m = 64000*(4*g+1)
        check(50*m == 12800000*g+3200000)
    for M in range(4, 301):
        f = lambda x: x**3-M*x*x+(M-1)*x+1
        check((f(1), f(-1), f(M-2), f(M-1)) == (1, 1-2*M, -M*M+5*M-5, 1))
        check(f(M-2) < 0 and -f(0)+f(1) != 1)
    attack("Hurwitz slope", lambda D: 2-F(D, 9) > 0, 5, 18, 20)
    attack("Belyi minimum", lambda d: 2+2*d <= 3*(d-1), 5, 4, 3)
    attack("log versus size", lambda depth: depth+1 == 4, 3, 2)
    return "unit cubics, genus 2, degree 5 and degree 20"


# Characters are encoded in Z[phi] with phi^2=phi+1. Use zeta_60
# for all cyclic quotients of subgroups of SL2(F5).
P, Q = (0, 1), (1, -1)
ORD = [[1, 1, 1, 1, 1], [3, -1, 0, P, Q], [3, -1, 0, Q, P],
       [4, 0, 1, -1, -1], [5, 1, -1, 0, 0]]
BIN = [[r[j] for j in (0, 0, 2, 1, 3, 4, 2, 3, 4)] for r in ORD] + [
    [2, -2, -1, 0, (0, -1), (-1, 1), 1, P, Q],
    [2, -2, -1, 0, (-1, 1), (0, -1), 1, Q, P],
    [4, -4, 1, 0, -1, -1, -1, 1, 1],
    [6, -6, 0, 0, 1, 1, 0, -1, -1]]
SZ = [1, 15, 20, 12, 12]
BZ = [1, 1, 20, 30, 12, 12, 20, 12, 12]


def pair(x):
    return x if isinstance(x, tuple) else (x, 0)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def inner(x, y, size, order=None):
    order = order or sum(size)
    c = d = 0
    for w, (a, b), (e, f) in zip(size, map(pair, x), map(pair, y), strict=True):
        c += w*(a*e+b*f)
        d += w*(a*f+b*e+b*f)
    check(d == 0 and c % order == 0)
    return c//order


def values(co, table=ORD):
    out = []
    for row in zip(*table):
        a, b = zip(*map(pair, row))
        check(dot(co, b) == 0)
        out.append(dot(co, a))
    return out


def induction():
    """Exhaust subgroups and their linear characters by cyclic quotient kernels."""
    I = (1, 0, 0, 1)
    el = [I]+[x for x in matrices(5, True) if x != I]
    idx = {x: i for i, x in enumerate(el)}
    M = [[idx[mm(x, y, 5)] for y in el] for x in el]
    iv = [r.index(0) for r in M]
    G = set(range(120))
    def order(x):
        y, n = x, 1
        while y:
            n += 1
            y = M[x][y]
        return n
    orders = list(map(order, range(120)))
    f = orders.index(5)
    a5 = {M[M[x][f]][iv[x]] for x in G}
    z = orders.index(2)
    typ = [{1: 0, 2: 1, 3: 2, 4: 3, 5: 4+(i not in a5), 6: 6,
            10: 7+(M[z][i] not in a5)}[orders[i]] for i in range(len(el))]
    check([typ.count(i) for i in range(9)] == BZ)
    def extend(sub, x):
        s = set(sub)
        todo = [x]
        while todo:
            i = todo.pop()
            if i in s:
                continue
            new = [M[i][j] for j in sub]
            s.update(new)
            todo.extend(M[j][x] for j in new)
        return frozenset(s)
    stack = [frozenset({0})]
    groups = set(stack)
    while stack:
        A = stack.pop()
        left = G-A
        while left:
            x = next(iter(left))
            H = extend(A, x)
            left.difference_update(M[x][a] for a in A)
            if H not in groups:
                groups.add(H)
                stack.append(H)
    check(len(groups) == 76 and sum(z in H for H in groups) == 59,
          ("subgroups", len(groups), sum(z in H for H in groups)))
    # Reduce by Phi_60(x) = x^16+x^14-x^10-x^8-x^6+x^2+1.
    def coeff(counts, row):
        p = [0]*60
        m = len(counts)
        check(60 % m == 0)
        for j, cs in enumerate(counts):
            k = 60*j//m
            for t, n in cs.items():
                a, b = pair(row[t])
                p[k] += n*(a+b)
                p[(k+12) % 60] += n*b
                p[(k-12) % 60] += n*b
        for k in range(59, 15, -1):
            for h, s in [(2, -1), (6, 1), (8, 1), (10, 1), (14, -1), (16, -1)]:
                p[k-h] += p[k]*s
        check(not any(p[1:16]) and p[0] % len(H) == 0)
        return p[0]//len(H)
    induced = set()
    linear = 0
    for H in groups:
        for K in groups:
            if not K <= H:
                continue
            m = len(H)//len(K)
            for x in ([0] if m == 1 else H-K):
                if not all(M[M[x][i]][iv[x]] in K for i in K):
                    continue
                y, cs = 0, []
                for j in range(m):
                    if j and y in K:
                        break
                    cs.append(Counter(typ[M[y][i]] for i in K))
                    y = M[x][y]
                if len(cs) != m:
                    continue
                for r in range(m):
                    if gcd(m, r) == 1:
                        linear += 1
                        row = tuple(coeff([cs[j*r % m] for j in range(m)], v) for v in BIN)
                        check(min(row) >= 0 and dot(row, [v[0] for v in BIN])*len(H) == 120)
                        induced.add(row)
                break
    mins = []
    @cache
    def feasible(v, gs):
        if max(v) == 0:
            return True
        return any(feasible(tuple(a-b for a, b in zip(v, w)), gs)
                   for w in gs if all(a >= b for a, b in zip(v, w)))
    for v in sorted(induced, key=sum):
        if not feasible(v, tuple(mins)):
            mins.append(v)
    return linear, set(mins)


def s10():
    for table, size in [(BIN, BZ), (ORD, SZ)]:
        for i, j in product(range(len(table)), repeat=2):
            check(inner(table[i], table[j], size) == (i == j))
    lin, actual = induction()
    base = [(1, 0, 0, 0, 0), (0, 0, 0, 0, 1), (1, 0, 0, 1, 0), (0, 1, 1, 0, 0),
            (0, 1, 1, 1, 0), (0, 1, 0, 1, 1), (0, 0, 1, 1, 1)]
    spin = [(0, 0, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1), (1, 0, 1, 1), (1, 1, 1, 2)]
    gens = {x+(0,)*4 for x in base} | {(0,)*5+x for x in spin}
    check(gens == actual, "induced generator list: " + str(actual ^ gens))
    attack("monomial vs tetrahedral", lambda x: (0,)*5+x in actual,
           spin[-1], (1, 1, 0, 1))
    for x, row in [((1, 1, 1, 0, 1), (0, 0, 0, 1, 0)),
                   ((4, 3, 3, -3, 2), (0, 1, 1, 4, 3))]:
        check(min(dot(x, g) for g in base) > 0 and dot(x, row) == 0)
        check(min(values(row)) < 0)
    check(values([1, -1, -1, 0, 1]) == [0, 4, 0, 0, 0])
    rows = [(0, 1, 1, r, 3, 2, 2, t, 2) for r, t in [(0, 0), (1, 0), (2, 2), (4, 4)]]
    vals = [values(r, BIN) for r in rows]
    check([r[0] for r in vals] == [41, 45, 57, 73] and all(min(r) < 0 for r in vals))
    for x, target in [((2, 0, 0, 0, 0, -1, -1, 0, 1), [-2]*4),
                      ((4, 0, 0, 0, 0, -1, -1, -1, 2), [0, 0, -2, -4])]:
        check(min(values(x, BIN)) >= 0 and min(dot(x, g) for g in gens) >= 0)
        check([dot(x, r) for r in rows] == target)
    attack("tetrahedral input", lambda y: y[5]+y[6]+y[8] >= 0, x,
           (2, 0, 0, 0, 0, -1, -1, 0, 1))
    attack("degree 73 sign", lambda d: d == dot(x, rows[-1]), -4, 0, 4)
    return {"linear": lin, "generators": len(actual), "classes": vals}


def s11():
    x, t = [5, 3, 3, -3, 1], [16, 0, 1, 11, 11]
    attack("class nonnegativity data", lambda c: values(c) == t, x, [5, 3, 3, 3, 1])
    M = [[inner(r, s, [w*v for w, v in zip(SZ, t)], 60) for s in ORD] for r in ORD]
    # The class weights sum to 60 times theta_1, so divide by 60 explicitly.
    check(M == [[5, 3, 3, -3, 1], [3, 9, -2, 1, 4], [3, -2, 9, 1, 4],
                [-3, 1, 1, 9, 5], [1, 4, 4, 5, 7]])
    for v in (0, 1, 11, 16, 2, 3):
        def term(p):
            sign = (-1)**sum(p[i] > p[j] for i, j in combinations(range(5), 2))
            return sign*prod((v if i == j else 0)-M[i][j] for i, j in enumerate(p))
        check(sum(map(term, permutations(range(5)))) == v*(v-1)*(v-11)**2*(v-16))
    for p, c, want in [(2, 0, [8, 8]), (3, 1, [6, 5, 5]), (5, 11, [12, 1, 1, 1, 1])]:
        check([F(16+(p-1)*c, p)]+[F(16-c, p)]*(p-1) == want)
    sym = [[], []]
    for i, j, k in [(0, 0, 0), (1, 0, 1), (2, 2, 0), (3, 4, 4), (4, 3, 3)]:
        a, b, c = ORD[3][i], ORD[3][j], ORD[3][k]
        sym[0].append((a*a+b)//2)
        sym[1].append((a**3+3*a*b+2*c)//6)
    check([inner(t, v, SZ) for v in sym] == [3, 6])
    attack("S3 subfield deficit", lambda z: z == M[1][2] == x[3]+x[4], -2, -3, 3)
    attack("stronger quintic", lambda packet: packet[3] >= 0, [1, 1, 0, 0, 1],
           [1, 1, 0, -1, 1])
    check(60*6//4 == 90 and 90*16//60 == 24)
    return M


def lifted(a, b, k, L, target=1):
    """Solve the exact carry recursion by intervals (outer forced steps included)."""
    cap = [L*comb(k, i) for i in range(k+1)]
    # Compute reachable carries using a Bezout seed.
    u = pow(a, -1, b)
    v = (1-a*u)//b
    c = [target*comb(k, i)*u**(k-i)*v**i for i in range(k+1)]
    left, right, i, j = 0, 0, 0, k
    def ceil(x, y):
        return -((-x)//y)
    while i < j and 2*cap[i]+1 < a:
        lo, hi = ceil(a*left-c[i]-cap[i], b), (a*left-c[i]+cap[i])//b
        l2, h2 = ceil(c[j]+b*right-cap[j], a), (c[j]+b*right+cap[j])//a
        if lo > hi or l2 > h2:
            return False
        left, right = lo, l2
        i, j = i+1, j-1
    if i == j:
        return abs(c[i]+b*right-a*left) <= cap[i]
    lo = hi = left
    for h in range(i, j+1):
        lo, hi = ceil(a*lo-c[h]-cap[h], b), (a*hi-c[h]+cap[h])//b
        if lo > hi:
            return False
    return lo <= right <= hi


def pell_tests():
    # a+b*sqrt(2), represented exactly throughout both real embeddings.
    def mul2(x, y):
        a, b = x
        c, d = y
        return (a*c+2*b*d, a*d+b*c)
    @cache
    def eps(n):
        if n == 0:
            return (1, 0)
        return mul2((1, 1), eps(n-1)) if n > 0 else mul2((-1, 1), eps(n+1))
    def plus(x, y):
        return x[0]+y[0], x[1]+y[1]
    def times(q, x):
        return q*x[0], q*x[1]
    def ge(x, y):
        a, b = x[0]-y[0], x[1]-y[1]
        if a*b >= 0:
            return a >= 0 and b >= 0
        return a*a >= 2*b*b if a > 0 else a*a <= 2*b*b
    def house(x):
        return abs(x[0]), abs(x[1])
    def rounded(x):
        return tuple(round(z) for z in x)
    one = eps(0)
    rho = times(F(1, 2), eps(1))
    bound = mul2(rho, plus(times(5, eps(1)), (2, 0)))
    for N, k in product([1, 2, 4, 8, 16, 32], [2, 3, 4, 6, 11, 18]):
        Q = eps(N)
        f = max([0]+[m for m in range(N+1) if ge(Q, times(k, eps(2*m)))])
        alpha = times(2, Q)
        # Integral solution (u,0,...,0,v), then round each adjacent syzygy.
        u = times(pow(2, -k, 3**k), eps(-N*k))
        target = times(-F(1, 3), u)
        prev = (0, 0)
        total = (0, 0)
        for j in range(k+1):
            if j < k:
                h = -f if j < k-1 else f-N
                approx = mul2(eps(h), rounded(mul2(eps(-h), target)))
                err = plus(approx, times(-1, target))
                c = plus(times(3, err), times(-1, mul2(alpha, prev)))
                prev, target = err, times(F(1, 3), mul2(alpha, target))
            else:
                c = plus((F(1, 3**k), 0), times(-1, mul2(alpha, prev)))
            check(all(z.denominator == 1 for z in c))
            total = plus(total, mul2(c, times(2**(k-j)*3**j, eps(N*(k-j)))))
            # Split c into binomially many labelled integral coefficients.
            b = comb(k, j)
            av = times(F(1, b), c)
            check(ge(plus(times(2, rho), house(av)), house(rounded(av))))
            residual = plus(house(av), times(2 if 0 < j < k else 0, rho))
            residual = plus(residual, (-F(1, 3**k), 0))
            b2 = Q if ge(Q, (k, 0)) else (k, 0)
            check(ge(mul2(mul2(bound, bound), b2), times(k, mul2(residual, residual))))
        check(total == one)
    attack("Pell house at two embeddings", lambda z: ge(house(eps(-8)), z),
           eps(8), eps(9))


def s12():
    pell_tests()
    for b in range(2, 38):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            for k in range(2, 12):
                for y in (1, (a*b**(k-1))//2 if k >= 6 else 1):
                    i, j = y*pow(a, -k, b) % b, y*pow(b, -k, a) % a
                    D = max(min(i, b-i), min(j, a-j))
                    threshold = (b-1+2*k-1)//(2*k) if k >= 6 else ((a+b)//2+k-1)//k
                    check(lifted(a, b, k, max(D, threshold), y), (a, b, k, y, D))
                    if D:
                        check(not lifted(a, b, k, D-1, y))
            if b <= 6:
                for k, L in product((2, 3, 4), (1, 2)):
                    sums = {0}
                    for j in range(k+1):
                        w = L*comb(k, j)
                        sums = {x+a**(k-j)*b**j*h for x in sums for h in range(-w, w+1)}
                    for t in range(1, 14):
                        check(lifted(a, b, k, L, t) == (t in sums))
    attack("endpoints alone", lambda L: lifted(3, 8, 2, L), 2, 1)
    mins = []
    for k in range(2, 19):
        m = 10**k
        a, b = 3*m+1, 4*m+3
        want = (b-4*(-8)**k)//3
        L = {2: 108, 3: 1986}.get(k, want)
        check(a*a+b*b == 1+(5*m+3)**2)
        check(lifted(a, b, k, L) and not lifted(a, b, k, L-1))
        if k < 4:
            check(want != L)
        mins.append(L)
    x, y = 1, 0
    for n in range(1, 81):
        x, y = x+2*y, x+y
        check(x*x-2*y*y == (-1)**n)
        if n % 8 == 0:
            check((x % 3, y % 3) == (1, 0))
    for k in range(2, 18):
        h = 0
        for i in range(k):
            h = 2*h+k
        check(h == k*(2**k-1))
    attack("power weights", lambda z: z == h, k*(2**k-1), k*k)
    attack("odd dependence", lambda b: 15*(b-(-b)) == 90, 3, -3, 0)
    # Re-lift on exactly the tensor from the first moving case.
    a, b = 30001, 40003
    check(lifted(a, b, 64, (b-1)//2) and mins[2]**16 > (b-1)//2)
    return {"moving_minima": mins[:6], "last_k": 18}


def encoded(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":")).encode()


def main():
    global passed, killed
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--inputs", type=Path, required=True)
    ap.add_argument("--state", type=Path, required=True)
    ap.add_argument("--resume", action="store_true")
    a = ap.parse_args()
    data = a.inputs.read_bytes()
    ident = sha(encoded([PIN, sha(Path(__file__).read_bytes()), sha(data)]))
    a.state.mkdir(mode=0o700, exist_ok=a.resume)
    run = a.state/"identity"
    if run.exists():
        if run.read_text() != ident:
            raise ValueError("different input or program, use fresh --state")
    else:
        with run.open("x") as f:
            f.write(ident)
    records = []
    for i, fun in enumerate([lambda: custody(data), s01, s02, s03, s04, s05, s06, s07,
                             s08, s09, s10, s11, s12]):
        name = "inputs" if not i else f"S{i:02}"
        path = a.state/(name+".json")
        if a.resume and path.exists():
            rec, digest = json.loads(path.read_bytes())
            if rec["name"] != name or digest != sha(encoded([ident, rec])):
                raise ValueError("untrusted receipt " + name)
            origin = "resumed"
        else:
            passed, killed = 0, []
            result = fun()
            rec = dict(name=name, checks=passed, rejected=killed, result=result)
            payload = encoded([rec, sha(encoded([ident, rec]))])
            # A completed receipt is published by a same-directory rename.
            tmp = path.with_suffix(".partial")
            while tmp.exists():
                tmp = tmp.with_name(tmp.name+"x")
            with tmp.open("xb") as f:
                f.write(payload)
            tmp.rename(path)
            origin = "checked"
        print(name, origin, rec["checks"], len(rec["rejected"]), rec["result"], flush=True)
        records.append(rec)
    print(json.dumps(dict(pin=PIN, run=ident, records=sha(encoded(records)),
                          checks=sum(r["checks"] for r in records),
                          rejected=sum(len(r["rejected"]) for r in records))))


if __name__ == "__main__":
    main()
