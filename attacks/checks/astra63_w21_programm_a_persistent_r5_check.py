#!/usr/bin/env python3
"""Round 5 companion. Exact finite controls, not a proof of the quantified claims.

Python 3.10+, SymPy, PARI/GP. Use python3 -B ... --selftest.
Every suite and rejected input perturbation has a versioned JSON receipt.
A plant changes a fixture or a numerical threshold, never the solver source.
Counts describe work, including correlated cases and arithmetic boundary
controls. They quantify neither independent evidence nor proof coverage.
 --require-reuse reads completed receipts only. --suite NAME selects one family.
Results are deterministic, excluding tool versions, paths and checkpoint times
from stdout. Run on the designated worker. No network or repository operations.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
import inspect
import json
from math import comb, factorial, gcd, isqrt, lcm, prod
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path("local-replay")
if (ROOT / "deps").is_dir():
    sys.path.insert(0, str(ROOT / "deps"))
import sympy as sp

BASE = "7366b2dce3e70eee69bb5c67e7e1b14ea404cf5f"
PIN_R4 = "4c6356d496365f5cce9544cd47a6d628e0cacb016eaf9bad92454d73e3caa55c"
PIN_LS = "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1"
SUITES = {}


def require(predicate, label):
    if not predicate:
        raise AssertionError(label)


def pack(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=True, allow_nan=False,
                      separators=(",", ":")).encode("ascii")


def hash_wire(x):
    return sha256(pack(x)).hexdigest()


def gp(src):
    r = subprocess.run(["gp", "-fq"], input=src + "\n", capture_output=True,
                       text=True, timeout=180, check=True)
    require(not r.stderr, f"GP diagnostic {r.stderr[:300]}")
    return r.stdout


def unique(pairs):
    out = dict(pairs)
    require(len(out) == len(pairs), "duplicate JSON key")
    return out


def save(directory, name, data):
    directory.mkdir(parents=True, exist_ok=True)
    target = directory / f"{name}.{time.time_ns()}.{os.getpid()}"
    tmp = Path(str(target) + ".part")
    wire = pack(dict(data=data, checksum=hash_wire([name, data]))) + b"\n"
    with tmp.open("xb") as f:
        f.write(wire)
        f.flush()
        os.fsync(f.fileno())
    require(tmp.read_bytes() == wire, "receipt readback")
    tmp.rename(Path(str(target) + ".json"))
    d = os.open(directory, os.O_RDONLY)
    try:
        os.fsync(d)
    finally:
        os.close(d)


def cached(directory, name):
    found = None
    for path in sorted(directory.glob(f"{name}.*.json")):
        wire = path.read_bytes()
        receipt = json.loads(wire, object_pairs_hook=unique)
        require(wire == pack(receipt) + b"\n", "receipt encoding")
        data = receipt["data"]
        require(receipt["checksum"] == hash_wire([name, data]), "receipt checksum")
        require(found is None or found == data, "conflicting completed receipts")
        found = data
    return found


class Verify:
    def __init__(self, name, directory):
        self.name, self.directory = name, directory
        self.checks, self.mutations = 0, {}
        self.trace = sha256()

    def check(self, label, predicate, witness=None):
        require(predicate, f"{self.name}/{label} {witness}")
        self.checks += 1
        self.trace.update(pack([label, witness]) + b"\n")

    def plant(self, label, predicate, control, mutant):
        require(label.isidentifier() and label not in self.mutations, "mutation id")
        require(predicate(control), f"invalid control {label}")
        require(control != mutant and not predicate(mutant), f"survived {label}")
        result = dict(label=label, control=control, mutant=mutant, outcome="rejected")
        old = cached(self.directory, label)
        if old is None:
            save(self.directory, label, result)
        else:
            require(pack(old) == pack(result), "replayed mutation changed result")
        self.mutations[label] = hash_wire(result)

    def report(self, summary):
        require(self.checks and self.mutations, "empty suite")
        return dict(suite=self.name, checks=self.checks, mutations=self.mutations,
                    trace=self.trace.hexdigest(), summary=summary)


def suite(fn):
    require(fn.__name__ not in SUITES, "duplicate suite")
    SUITES[fn.__name__] = fn
    return fn


def val(x, p, cap):
    if not x:
        return cap
    k = 0
    while k < cap and x % p == 0:
        x //= p
        k += 1
    return k


def rank_mod(rows, p):
    if not rows:
        return 0
    a = [[e % p for e in row] for row in rows]
    n = len(a[0])
    pivot = 0
    for j in range(n):
        r = next((i for i in range(pivot, len(a)) if a[i][j]), None)
        if r is None:
            continue
        a[pivot], a[r] = a[r], a[pivot]
        m = pow(a[pivot][j], -1, p)
        a[pivot] = [(x*m) % p for x in a[pivot]]
        for i in range(pivot+1, len(a)):
            c = a[i][j]
            if c:
                a[i] = [(x-c*y) % p for x, y in zip(a[i], a[pivot])]
        pivot += 1
        if pivot == len(a):
            break
    return pivot


def dvr_smith(rows, p, cap):
    """Unimodular row/column pivots over Z/p^cap Z including nonunit pivots."""
    a = [list(r) for r in rows]
    mod = p**cap
    out = []
    while a and a[0]:
        d, i, j = min((val(x, p, cap), i, j)
                      for i, r in enumerate(a) for j, x in enumerate(r))
        if d == cap:
            out.extend([cap] * min(len(a), len(a[0])))
            break
        a[0], a[i] = a[i], a[0]
        for row in a:
            row[j], row[0] = row[0], row[j]
        g = p**d
        inv = pow(a[0][0] // g, -1, mod)
        a = [[(x - (row[0] // g) * inv * y) % mod
              for x, y in zip(row[1:], a[0][1:])] for row in a[1:]]
        out.append(d)
    return out


def eadd(P, Q0, p, a=-1):
    if P is None or Q0 is None:
        return Q0 if P is None else P
    x, y = P
    u, w = Q0
    if x == u and (w+y) % p == 0:
        return None
    slope = ((3*x*x+a)*pow(2*y, -1, p) if x == u else
             (w-y)*pow(u-x, -1, p)) % p
    z = (slope*slope-x-u) % p
    return z, (slope*(x-z)-y) % p


def stable_basis():
    u = sp.I
    sm = sp.Matrix([[0, 1+u], [1-u, 0]])
    km = sp.Matrix([[1, -1+u], [-1-u, -1]])
    im = (-(sm*km+sm)/2).expand()
    jm = sm-im
    return [sp.eye(2), im, (sp.eye(2)+sm+km)/2, (-sp.eye(2)+sm-km)/2], jm, km


def poly_rank(points, m, p):
    pw = [(i, j) for i in range(m+1) for j in range(m-i+1)]
    return rank_mod([[pow(x, i, p)*pow(y, j, p) % p for i, j in pw]
                     for x, y in points], p)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true", required=True)
    parser.add_argument("--suite", action="append", choices=sorted(SUITES))
    parser.add_argument("--require-reuse", action="store_true")
    args = parser.parse_args()
    names = sorted(set(args.suite or SUITES))
    versions = [sys.version.split()[0], sp.__version__, gp("print(version())").strip()]
    here = Path(__file__).read_text(encoding="utf-8")
    common = sha256(here.split("\n@suite\n", 1)[0].encode()).hexdigest()
    results = {}
    executed = []
    for name in names:
        fn = SUITES[name]
        tag = hash_wire([versions, common, name, inspect.getsource(fn)])
        directory = ROOT / "checks" / name / tag
        old = cached(directory, "suite")
        if old is None:
            require(not args.require_reuse, f"missing checkpoint {name}")
            executed.append(name)
            v = Verify(name, directory)
            summary = fn(v)
            save(directory, "suite", v.report(summary))
            old = cached(directory, "suite")
        require(old["suite"] == name and old["checks"] > 0, "suite binding")
        for label, digest in old["mutations"].items():
            fault = cached(directory, label)
            require(fault is not None and hash_wire(fault) == digest and
                    fault["label"] == label and fault["outcome"] == "rejected",
                    "mutation receipt binding")
        results[name] = old
    count = sum(r["checks"] for r in results.values())
    faults = sum(len(r["mutations"]) for r in results.values())
    if not args.suite:
        require(faults >= 32, "minimum mutation count")
    output = dict(suites=len(names), checks=count, rejected=faults,
                  sha256=hash_wire(results), names=names)
    stem = hash_wire([versions, common, names, output["sha256"]])
    agg = ROOT / "checks" / "aggregate"
    record = dict(output=output, versions=versions, common=common)
    if cached(agg, stem) is None:
        require(not args.require_reuse, "missing aggregate")
        save(agg, stem, record)
    require(cached(agg, stem) == record, "aggregate binding")
    print(pack(output).decode())
    print(f"executed {len(executed)} suites, reused {len(names)-len(executed)}", file=sys.stderr)


@suite
def marked_order(v):
    e, j, k = stable_basis()
    I, i, b, c = e
    vs = lambda mat: [int(u) for z in mat for u in z.expand().as_real_imag()]
    M = sp.Matrix.hstack(*(sp.Matrix(vs(z)) for z in e))
    mu = 3*i+j
    v.check("relations", all((A-B).expand().is_zero_matrix for A, B in [
        (i*i, -I), (i*j, k), (j*i, -k), (j*j, 3*I), (k*k, 3*I),
        (mu*mu, -6*I), (b*b, I+b), (b.H, b), (c.H, c), (c*c, I-c)]))
    v.check("first_columns", abs(M[[0, 1, 4, 5], :].det()) == 1)
    v.check("involution", all((x.H - mu.inv()*(x.trace()*I-x)*mu).expand().is_zero_matrix
                              for x in e))
    v.plant("right_mu", lambda flag: all(
        (x.H-mu.inv()*(x.trace()*I-x)*(mu if flag else I)).expand().is_zero_matrix
        for x in e), True, False)
    G = [[int((x.H*y).trace().expand()) for y in e] for x in e]
    gram = sp.Matrix(G)
    v.check("positive", [int(gram[:r, :r].det()) for r in range(1, 5)] == [2, 8, 18, 36], G)
    for x, y in product(e, repeat=2):
        z = x*y
        target = sp.Matrix(vs(z))
        coeffs = M.gauss_jordan_solve(target)[0]
        v.check("order", all(a.is_Integer for a in coeffs) and
                (sum((a*b0 for a, b0 in zip(coeffs, e)), sp.zeros(2))-z).expand().is_zero_matrix)
    for t in product(range(-3, 4), repeat=4):
        if not any(t):
            continue
        x, y, z, w = t
        nr4 = (2*x+z-w)**2+(2*y+z+w)**2-3*((z+w)**2+(z-w)**2)
        norm2 = sum(G[i0][j0]*t[i0]*t[j0] for i0, j0 in product(range(4), repeat=2))
        v.check("q_ge_abs_nrd", nr4 % 4 == 0 and nr4 and abs(nr4) <= 2*norm2, t)
    v.plant("trace_sign", lambda x: x == G[1][2], -1, 1)
    v.plant("full_vs_half", lambda x: sp.Rational(x, 4) == gram.det()/16, 9, 144)
    v.plant("scalar_relation", lambda x: ((2*b-I)**2-x*I).expand().is_zero_matrix, 5, 4)
    v.plant("trace_budget", lambda x: x >= int(gram.trace()), 12, 11)
    v.plant("beta_unit", lambda x: x == int(b.det()), -1, 1)
    return dict(gram=G, trace_det=int(gram.det()), order_products=16)


@suite
def product_contact(v):
    docs = []
    for a in [1, 2, 3, 4, 7, 11, 19]:
        cap = 8*a+5
        p = 5
        t = p**a
        mod = p**cap
        def root(value, x):
            for _ in range(cap.bit_length()+1):
                x = (x-(x*x-value)*pow(2*x, -1, mod)) % mod
            require((x*x-value) % mod == 0, "root lift")
            return x
        i = root(-1, 2)
        w = root(1-t**4, 1)
        x = (1+t*t)*pow(1-t*t, -1, mod) % mod
        y = -2*t*w*pow(1-t*t, -2, mod) % mod
        d = (1-i)*y*pow(2*x, -1, mod) % mod
        z = pow(d, 2, mod)
        pts = [(x, y), (-x % mod, i*y % mod), (z, (d*(x-z)-y) % mod)]
        for X, Y in pts:
            v.check("curve", (Y*Y-X**3+X) % mod == 0 and val(Y, p, cap) == a, a)
        v.check("distinct", {X % p for X, _ in pts} == {0, 1, 4})
        E = [[0, 0, 0, 1]] + [[1, X, Y, X**2 % mod] for X, Y in pts]
        A = [[b*c % mod for b, c in product(row, col)] for row, col in product(E, E)]
        smith = dvr_smith(A, p, cap)
        exact = val(int(sp.Matrix(A).det(method="domain-ge")), p, cap)
        v.check("elliptic_det", val(int(sp.Matrix(E).det()), p, cap) == a, a)
        v.check("product_det", exact == sum(smith) == 8*a, [a, exact])
        v.check("smith", smith == [0]*9 + [a]*6 + [2*a], smith)
        v.check("special_rank", rank_mod(A, p) == 9)
        docs.append([a, exact, smith])
    v.plant("drop_crossing", lambda x: x == docs[1][1], 16, 12)
    v.plant("linear_crossing", lambda x: x == docs[2][1], 24, 21)
    v.plant("quadratic_cap", lambda x: x == docs[3][2][-1], 8, 9)
    v.plant("count_coincidences_only", lambda x: x == docs[0][1], 8, 0)
    v.plant("full_rank_at_equality", lambda x: x == docs[0][2].count(0), 9, 16)
    return docs


@suite
def r4_examples(v):
    cmd = ("for(k=1,3,my(j=[1753,2017,2803][k],a=j/(1728-j),"
           "E=ellinit([3*a,2*a]));print([j,ellap(E,7),ellap(E,11),"
           "ellap(E,31),elllocalred(E,43)[2]]))")
    raw = gp(cmd)
    rows = [json.loads(line) for line in raw.splitlines()]
    v.check("kernel_stdout", sha256(raw.encode()).hexdigest() ==
            "3102d1b0be6928f526f45ad6d0df174b10e9374cb5c665e6a2c76baf8ee5bf1b")
    v.check("pari", rows == [[1753, -1, -3, -8, 1], [2017, -3, -3, 0, 1],
                             [2803, -1, 2, -8, -3]])
    for j, *fields in rows:
        for p, tr in zip((7, 11, 31), fields):
            b = j*pow(1728-j, -1, p) % p
            ap = p-sum(1 for x, y in product(range(p), repeat=2)
                       if (x**3+3*b*x+2*b-y*y) % p == 0)
            v.check("brute_traces", ap == tr, [j, p, ap])
    diffs = [abs(x*x-y*y) for x, y in zip(rows[0][1:4], rows[1][1:4])]
    v.check("pair", diffs == [8, 0, 64])
    v.plant("zero_lower", lambda x: not (x <= diffs[1] <= 8), 1, 0)
    v.plant("inclusive_bound", lambda x: diffs[0] <= x, 8, 7)
    v.plant("kodaira", lambda x: x == rows[2][-1], -3, 3)
    v.plant("square_free_trace", lambda x: x == gcd(*diffs), 8, 64)
    return rows


@suite
def residue_orbits(v):
    histogram = Counter()
    witnessed = set()
    exact = []
    for p in [5, 13, 17, 29, 37, 41, 53, 61]:
        i = next(k for k in range(p) if (k*k+1) % p == 0)
        points = [None] + [(x, y) for x, y in product(range(p), repeat=2)
                          if (y*y-x**3+x) % p == 0]
        idx = {P: j for j, P in enumerate(points)}
        r = len(points)
        add = [[idx[eadd(P, Q0, p)] for Q0 in points] for P in points]
        neg = [0] + [idx[x, -y % p] for x, y in points[1:]]
        cm = [0] + [idx[-x % p, i*y % p] for x, y in points[1:]]
        def orbit(x, y):
            gen = [(x, y), (cm[x], add[add[neg[x]][cm[x]]][neg[cm[y]]]),
                   (add[x][cm[y]], neg[cm[x]]), (add[neg[x]][y], x)]
            reached = {(0, 0)}
            for h, t0 in gen:
                if (h, t0) in reached:
                    continue
                prev = list(reached)
                u, w = h, t0
                while (u, w) not in reached:
                    reached.update((add[u][a], add[w][b]) for a, b in prev)
                    u, w = add[u][h], add[w][t0]
            return tuple(sorted(reached))
        def basis(n, P):
            if P is None:
                return [0]*(n-1)+[1]
            x, y = P
            return [1]+[(pow(x, j//2, p) if j % 2 == 0 else
                         y*pow(x, (j-3)//2, p) % p) for j in range(2, n+1)]
        def rank(T, n):
            rows = {}
            E = [basis(n, point) for point in points]
            for x, y in T:
                z = [a*b % p for a, b in product(E[x], E[y])]
                for l in range(n*n):
                    if z[l] == 0:
                        continue
                    if l in rows:
                        t = z[l]
                        z = [(e-t*h) % p for e, h in zip(z, rows[l])]
                    else:
                        inv = pow(z[l], -1, p)
                        rows[l] = [inv*h % p for h in z]
                        break
                if len(rows) == n*n:
                    break
            return len(rows)
        inspected = set()
        for x, y in product(range(r), repeat=2):
            if r > 22 and (x*43+y*7) % 31 != 0 and y != 0:
                continue
            T = orbit(x, y)
            D = len(T)
            s = isqrt(D)
            v.check("square", s*s == D, [p, x, y, D])
            if T in inspected:
                continue
            inspected.add(T)
            for n in [4, 8]:
                rr = rank(T, n)
                v.check("rank", rr == min(D, n*n) if D != n*n else rr <= D-6,
                        [p, n, D, rr])
                tag = "under" if s < n else "over" if s > n else "equal"
                histogram[tag] += 1
                if s == n:
                    exact.append([p, n, D, rr])
                witnessed.add((n, D, rr))
    v.check("all_strata", set(histogram) == {"under", "over", "equal"})
    v.check("product_critical", (4, 16, 9) in witnessed)
    v.plant("threshold_inclusive", lambda eq: all((rr < n*n) == (D <= n*n if eq else D < n*n)
                                                for n, D, rr in witnessed), True, False)
    v.plant("critical_rank", lambda k: (4, 16, k) in witnessed, 9, 10)
    v.plant("trivial_orbit", lambda k: (4, 1, k) in witnessed, 1, 0)
    v.plant("saturation", lambda k: all(rr == k for n, D, rr in witnessed
                                       if n == 8 and D > 64), 64, 63)
    return dict(totals=dict(histogram), critical=exact, sizes=sorted(witnessed))


@suite
def tangent_and_ideals(v):
    def q2(t):
        a, b, c, d = t
        return 2*a*a+4*b*b+3*c*c+3*d*d+2*(a*c-a*d-b*c-b*d-c*d)
    def nrd(t):
        a, b, c, d = t
        return ((2*a+c-d)**2 + (2*b+c+d)**2-3*((c+d)**2+(c-d)**2))//4
    short = sorted((q2(t), t) for t in product(range(-9, 10), repeat=4) if q2(t) <= 256)
    stats = []
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        a, b = next((a, b) for a, b in product(range(p), repeat=2) if (a*a+b*b-3) % p == 0)
        h = (p+1)//2
        e = [(1, 0, 0, 1), (0, 1, -1, 0),
             tuple(x*h % p for x in (1+a+b, 1+b-a, -1+b-a, 1-a-b)),
             tuple(x*h % p for x in (-1+a-b, 1+b+a, -1+b+a, -1-a+b))]
        v.check("span", rank_mod(e, p) == 4, p)
        def image(g, u):
            x, y = u
            return (g[0]*x+g[1]*y) % p, (g[2]*x+g[3]*y) % p
        for u in [(x, 1) for x in range(p)] + [(1, 0)]:
            columns = [image(z, u) for z in e]
            x, y = next((x, y) for x, y in combinations(columns, 2)
                        if (x[0]*y[1]-x[1]*y[0]) % p)
            for t0, s0 in product((-1, 1), repeat=2):
                pts = [(0, 0), x, y, tuple(-u0 for u0 in x), tuple(-u0 for u0 in y),
                       tuple(t0*x0+s0*y0 for x0, y0 in zip(x, y))]
                v.check("jet_rank", poly_rank(pts, 2, p) == 6, [p, u, t0, s0])
            seen = {}
            kernel = None
            for length, t in short:
                pt = (sum(t[i]*columns[i][0] for i in range(4)) % p,
                      sum(t[i]*columns[i][1] for i in range(4)) % p)
                seen.setdefault(pt, length)
                if length and pt == (0, 0) and kernel is None:
                    kernel = length, nrd(t)
                if kernel and len(seen) == p*p:
                    break
            v.check("min_generator", kernel and kernel[0] < 4*p and abs(kernel[1]) == p,
                    [p, u, kernel])
            v.check("bounded_reps", len(seen) == p*p and max(seen.values()) <= 12*p,
                    [p, u, len(seen)])
            for m in range(1, min(6, p)):
                pts = [z for z, l in seen.items() if l <= 128*m]
                v.check("short_zeros", poly_rank(pts, m, p) == comb(m+2, 2), [p, u, m])
            stats.append([p, u, kernel, max(seen.values())])
    v.plant("mixed_jet", lambda pts: poly_rank(pts, 2, 5) == 6,
            [(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (1, 1)],
            [(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (2, 0)])
    v.plant("char_two", lambda p: poly_rank([(0, 0), (1, 0), (0, 1), (-1, 0),
                                              (0, -1), (1, 1)], 2, p) == 6, 5, 2)
    v.plant("norm_not_index", lambda power: all(abs(k[1])**power == p*p
            for p, u, k, _ in stats), 2, 1)
    v.plant("order_boundary", lambda m: poly_rank(product(range(5), repeat=2), m, 5)
            == comb(m+2, 2), 4, 5)
    v.plant("norm_budget", lambda q: q**2 >= max(k[0] for _, _, k, _ in stats), 20, 2)
    return dict(lines=len(stats), max_q2=max(x[-1] for x in stats), digest=hash_wire(stats))


@suite
def intersection_constants(v):
    a, b, m, u, o, x, y, z = sp.symbols("a b m u o x y z", positive=True)
    def intersection(f):
        p = sp.Poly(sp.expand(f), x, y, z)
        return sp.factor(2*o*p.coeff_monomial(x**2*y) + o*m*p.coeff_monomial(x*y*z))
    cut = (a*u**2*x+b*y)**2
    H = intersection(y*cut)
    A = intersection(z*cut)
    deg = intersection((a*x+b*y)*cut)
    v.check("omega", sp.simplify(H-2*a*a*u**4*o) == 0)
    v.check("height", sp.simplify(A/H-b*m/(a*u**2)) == 0)
    v.check("degree", sp.simplify(deg-2*a*a*b*o*u**2*(u**2+2)) == 0)
    v.check("lcm", lcm(*range(1, 17)) == 720720)
    # Bounds in the Gaussian integration, Blichfeldt, and layer induction.
    pi_lo = Q(314, 100)
    pi_hi = Q(22, 7)
    rt2 = Q(1414, 1000)
    rt5 = Q(2236, 1000)
    v.check("radical_bounds", rt2**2 < 2 and rt5**2 < 5)
    v.check("ball", 2/(4*pi_lo) < Q(1, 5) and Q(4, 5)**2 < Q(2, 3))
    v.check("mass", sum(Q(2**j, factorial(j)) for j in range(5)) > 6)
    v.check("volume", pi_lo**2 / 3 > 2 and 6/pi_lo < 2)
    v.check("integral", 2*pi_hi < sum(Q(2**j, factorial(j)) for j in range(6)))
    price = pi_lo*(2*rt2/3-Q(1, 2))/64
    v.check("price", price > Q(1, 48) and price*Q(4, 5) > Q(1, 60))
    v.check("norm_sum", 3+7/(1-1/rt5)+23 < 40)
    v.check("calibration", Q(2, 3) < 2*rt2/3-Q(1, 4))
    for n in range(4, 160, 4):
        for s in range(1, 3*n):
            r = n*n
            d = s*s
            def total(k):
                j = (isqrt(8*k+1)-1)//2
                return j*(j+1)*(j-1)//3 + j*(k-j*(j+1)//2)
            q, rem = divmod(r, d)
            paid = (d-rem)*total(q)+rem*total(q+1)
            v.check("taylor", 9*(paid+r)**2*d >= 8*r**3, [n, s, paid])
            if s*4 <= n:
                v.check("eligible", 3*paid*s >= 2*n*r, [n, s])
            if s == n:
                v.check("collision_boundary", paid == 0, n)
    v.plant("wrong_pullback", lambda k: sp.simplify(A/H - b*m/(a*u**k)) == 0, 2, 4)
    v.plant("lose_mixed_term", lambda k: sp.simplify(deg-2*a*a*b*o*u**2*(u**2+k)) == 0,
            2, 0)
    v.plant("period_unit", lambda vol: Q(vol, 10)**2 < Q(2, 3), 8, 9)
    v.plant("price_round", lambda k: price >= Q(1, k), 48, 44)
    v.plant("small_n_ball", lambda n: 2/(n*pi_lo) < Q(1, 5), 4, 3)
    return dict(degree=str(deg), ratio=str(sp.factor(A/H)), height=str(H))


@suite
def depth_layers(v):
    counts = Counter()
    for p in (5, 7, 11, 13):
        for n in (4, 8, 12, 16, 32, 64, 256, 1024):
            for s in sorted({1, 2, 3, n//4, n-1, n, n+1}):
                for jumps in product([1, 2], repeat=3):
                    for lengths in ((1, 1, 1, 1), (3, 1, 1, 1), (1, 5, 3, 1), (7, 2, 29, 5)):
                        ss = [s]
                        for k in jumps:
                            ss.append(ss[-1]*p**k)
                        order = 2*n//s
                        price = 0
                        for k, length in zip((0,)+jumps, lengths):
                            order //= p**k
                            price += order*length
                        total = sum((Q(length, t) for t, length in zip(ss, lengths)
                                     if t <= 2*n), Q())
                        v.check("reverse_bound", price <= 2*n*total, [p, n, s, jumps, lengths])
                        if lengths[1:] == (1, 1, 1):
                            v.check("unramified", total <= Q(5*lengths[0], 4*s))
                        if s == n:
                            v.check("critical_exponent", price == 2*lengths[0])
                        counts[p] += 1
    # Exact multiplicity-vs-degree inequality for translated bivariate samples.
    for p in (5, 7):
        for m in range(1, 15):
            poly = {(m, 0): 1, (0, m): 2, (0, 0): -3}
            values = []
            for x, y in product(range(p), repeat=2):
                h = next(r for r in range(m+1) if any(
                    sum(c*comb(i, a)*comb(j, r-a)*pow(x, i-a, p)*pow(y, j-r+a, p)
                        for (i, j), c in poly.items() if i >= a and j >= r-a) % p
                    for a in range(r+1)))
                values.append(h)
            v.check("hasse_orders", sum(values) <= m*p and min(values)*p <= m, [m, p])
    v.plant("upper_sign", lambda q: Q(1, 5)+Q(1, 25)+Q(1, 125) <= Q(1, q), 4, 5)
    return dict(cases=[[p, z] for p, z in sorted(counts.items())])


@suite
def signed_filters(v):
    def mu(n):
        return int(sp.mobius(n))
    def J(n):
        return int(prod(p**(2*k-2)*(p*p-1) for p, k in sp.factorint(n).items()))
    def B(z):
        w = z % 1
        return w*w-w+Q(1, 6)
    for n in range(1, 97):
        div = sp.divisors(n)
        v.check("jordan", sum(J(d) for d in div) == n*n and 16*J(n) > 9*n*n, n)
        v.check("mobius", sum(mu(n//d)*d*d for d in div) == J(n), n)
        v.check("coefficient_bound", sum(abs(mu(n//d)) for d in div) <= 2*J(n))
    for d in [6, 12, 24, 48, 90, 128]:
        L = [0]+[(n*(n+1)+d) % 11 for n in range(1, d+1)]
        coeff = [0]+[sum(mu(l)*L[n*l] for l in range(1, d//n+1))
                     for n in range(1, d+1)]
        v.check("inverse", all(sum(coeff[n::n]) == L[n] for n in range(1, d+1)), d)
        price = sum(n*n*a for n, a in enumerate(coeff))
        v.check("cost", price == sum(J(n)*L[n] for n in range(1, d+1)) > 0)
        R = [0]+[Q(n*n+3, n+1) for n in range(1, d+1)]
        g = [0]+[-sum(Q(mu(l), l*l)*R[n*l] for l in range(1, d//n+1))
                 for n in range(1, d+1)]
        for k in range(1, d+1):
            v.check("fourier_inverse", sum(g[k*l]/(l*l) for l in range(1, d//k+1)) == -R[k], k)
    def legal(c):
        return all(sum(c[d::d]) >= 0 for d in range(1, len(c))) and any(c)
    v.plant("negative_partial", legal, [0, 0, -1, 0, 0, 0, 1], [0, 0, -2, 0, 0, 0, 1])
    v.plant("small_cost", lambda x: x == J(3)+J(6), 32, 36)
    v.plant("unpaid_diagonal", lambda x: x == J(6), 24, 23)
    for M in (2, 4, 8, 16, 32, 64, 128):
        for k in range(1, 2*M+1):
            mean = sum(B(Q(k*(2*j+1), 2*M)) for j in range(M))/M
            d = gcd(k, M)
            v.check("midpoint", mean == Q(d*d, M*M)*B(Q(k, 2*d)), [M, k])
    v.plant("midpoint_half", lambda x: Q(*x) == sum(B(Q(j, 8)) for j in [1, 3, 5, 7])/4,
            [-1, 192], [1, 96])
    v.plant("late_resonance", lambda x: Q(*x) == B(Q(8*3, 8)), [1, 6], [0, 1])
    for r in range(1, 13):
        cuts = {0, 1}
        M = 2048
        cuts.update((2*M*j+k)//(2*k) for k in range(1, r+1) for j in range(k+1))
        edges = sorted(cuts | {M})
        for lo, hi in zip(edges, edges[1:]):
            for k in range(1, r+1):
                a0, a1 = Q((2*lo+1)*k, 2*M), Q((2*hi-1)*k, 2*M)
                v.check("one_piece", a1.__ceil__()-a0.__floor__() <= 1, [r, k, lo, hi])
    for p in (5, 7, 11, 13, 17, 29, 47, 79):
        for k in range(1, p):
            av = sum(B(Q(j*k, p)) for j in range(1, p))/(p-1)
            v.check("window_pattern", av == Q(-1, 6*p), [p, k])
            v.check("window_weight", sum((p*p+j)*B(Q(k*j, p)) for j in range(1, p))
                    == av*sum(p*p+j for j in range(1, p)))
    return dict(bounds="multiples inversion, midpoints, prime windows", max_filter=128)


@suite
def finite_sieve(v):
    # Elementary conditional projection identities on all residues,
    # and the local admissibility of the final norm factor.
    for p in list(sp.primerange(1730, 3400)) + [65537]:
        for j in (1, 3, 5, 10, 12, 15, 16, 17, 32):
            r = 2**j
            d = gcd(p-1, r)
            if 3*d <= p-1:
                v.check("density", 5*(2+2*d) < 4*p, [p, d])
            else:
                v.check("fermat", (p-1) & (p-2) == 0 and
                        (1727*1729) % p != 0 and (2*r) % (p-1) == 0, [p, d])
    for p in [5, 7, 11, 13, 17, 29, 37]:
        for k in (1, p, 2*p, p+2):
            for a in range(p):
                lifts = sum((p*a+k*p*i) % p**3 == 0 for i in range(p*p))
                v.check("high_depth", lifts <= p, [p, k, a, lifts])
    a = [5, 7, 11, 13]
    old = {}
    for p in a:
        old[p] = {x for x in range(p) if (1+x*x) % p != 0}
    m = prod(a)
    chosen = [j for j in range(m) if all(j % p in old[p] for p in a)]
    v.check("product", len(chosen) == prod(len(t) for t in old.values()))
    for p, q in combinations(a, 2):
        H = Counter((j % p, j % q) for j in chosen)
        v.check("pair", len(H) == len(old[p])*len(old[q]) and len(set(H.values())) == 1, [p, q])
    # The exponents are integer multiples of 1/2000, including log X.
    constraints = [(3840, 4000), (3840, 4500), (3840, 3900), (24, 26),
                   (24+1, 30), (6+1, 40), (2+3, 12), (3840, 10000)]
    for x, y in constraints:
        v.check("power_margin", x < y, [x, y])
    v.plant("modulus_density", lambda p: (1727*1729) % p != 0, 257, 157)
    v.plant("lifting_p", lambda k: sum((k*5*i) % 125 == 0 for i in range(25)) <= 5, 5, 25)
    return dict(crt=m, allowed=len(chosen), powers=constraints)


@suite
def phase_energy(v):
    def B(x):
        return (x % 1)**2-(x % 1)+Q(1, 6)
    def E(x, y):
        return (B(x+y)+B(x-y))/2
    def S(r, s):
        return sum(E(x, y) for x, y in product(r, s))
    for j in range(1, 31):
        phases = [Q(i, 2*j) for i in range(j+1)]
        for x, y in product(phases, repeat=2):
            v.check("min_identity", Q(1, 6)-B(x)-B(y)+E(x, y) == min(x, y))
    for e in range(1, 17):
        b = 96*e*e
        grids = [[Q(2*j+1, 4*e) for j in range(e)], [Q(0)]*e, [Q(1, 2)]*e,
                 [Q((j**2+5*j+1) % 49, 96) for j in range(e)]]
        for l, g in enumerate(grids):
            q = [Q(int(x*b), b) for x in g]
            v.check("signed_floor", S(g, g) >= Q(1, 24) and S(g, q) >= Q(1, 32), [e, l])
            if l == 0:
                v.check("sharp", S(g, g) == Q(1, 24))
            for x in g:
                qsort = sorted(q)
                vals = [sum(qsort[:k], Q())+(e-k)*x for k in range(e+1)]
                v.check("newton", min(vals) == sum(min(y, x) for y in q))
    for d, e in product([1, 2, 4, 16, 123, 10**5], [1, 2, 4, 37, 91]):
        t = d*e**2
        L = 2**14*t
        H = 2**32*t**2
        h = Q(H, 2**56*t**3)
        err = Q(L*(L+1), 3)*h + 100*t + Q(H, 6*(L-1))
        v.check("propagate", err <= Q(H, 2**15*t))
        price = e*(d*(e+1)+e+d*(e+1)+(e+1)+7*d*e*err)
        v.check("extract", price <= Q(H, 256))
        v.check("uniqueness", 4*Q(H, 136)+46*e*e < Q(H-1, 32))
    v.plant("wrong_sign_min", lambda sign: Q(1, 6)-B(Q(1, 4))-B(Q(1, 4))
            + sign*E(Q(1, 4), Q(1, 4)) == Q(1, 4), 1, -1)
    v.plant("lose_diagonal", lambda m: S([Q(1, 4)], [Q(1, 4)])-m*Q(1, 6) >= Q(1, 24), 0, 1)
    v.plant("coarse_bins", lambda c: Q(1, 24)-Q(1, c) > 0, 96, 24)
    v.plant("price_direction", lambda k: Q(4, k) < Q(1, 32), 136, 128)
    v.plant("drop_signed_symmetry", lambda k: Q(1, k) == S([Q(1, 8), Q(3, 8)],
                                                              [Q(1, 8), Q(3, 8)]), 24, 6)
    return dict(margin="1/32", high_degree=91)




@suite
def abscissae(v):
    """Weierstrass invariants and exact rank-two extraction, including denominators."""
    t, x, s, a = sp.symbols("t x s a")
    B = lambda q: q*q-q+Q(1, 6)
    geo = lambda t: 1+(t-1)**3/4
    tors = lambda t: (3*t-t**3)/2
    v.check("origin_equation", (t**3-3*t+2*geo(t) -
                               3*(t-1)**2*(t+1)/2).expand() == 0)
    v.check("node", (1-geo(t)**2+(t-1)**3*(t+1)*(t**2-4*t+7)/16).expand() == 0)
    v.check("separate", (1-tors(t)**2+(t*t-1)**2*(t*t-4)/4).expand() == 0)
    v.check("torsion", (t**3-3*t+2*tors(t)).expand() == 0)
    a6 = (s-1)/864
    v.check("disc", (-a6-27*(4*a6)**2 - (1-s*s)/1728).expand() == 0)
    c6 = -1-216*4*(s-1)/864
    v.check("minimal_invariant", (c6+s).expand() == 0)
    v.check("coordinate", (1728*((x+Q(1, 12))**3-(x+Q(1, 12))/48+s/864)
                            - ((12*x+1)**3-3*(12*x+1)+2*s)).expand() == 0)
    v.check("duplication", (sp.resultant(x**4-2*a*x*x-8*s*x+a*a,
                                           4*(x**3+a*x+s), x)
                            - 256*(4*a**3+27*s**2)**2).expand() == 0)
    ratio = (3*B(Q(1, 3))+B(Q(1, 2))+2*B(Q()))/12
    v.plant("normalization", lambda d: ratio == Q(1, d), 144, 72)
    v.plant("exceptional_sign", lambda c: (t**3-3*t+c*tors(t)).expand() == 0, 2, -2)
    v.plant("multiple_model", lambda c: (c6-c*s).expand() == 0, -1, 1)

    def dot(u, w):
        return sum(a*b for a, b in zip(u, w))
    def gaussian(u, w):
        while True:
            if dot(u, u) > dot(w, w):
                u, w = w, u
            r = dot(u, w)
            d = dot(u, u)
            if 2*abs(r) <= d:
                return u, w
            k = round(Q(r, d))
            w = [j-k*i for j, i in zip(w, u)]
    docs = []
    for m in (2, 3, 4, 5, 9, 12, 16, 31, 49, 82, 131, 251):
        T = 5**(2*m)-1
        for order2 in (0, 1):
            S = (tors if order2 else geo)(Q(T))
            j = 1728/(1-S*S)
            v.check("guard", j < 0 and abs(j) < 1 and T % 24 == 0)
            # A_infty >= R, rounded down. Replacing A by R costs less than 2.
            R = int(sp.integer_nthroot((-1/j).__floor__(), 6)[0])
            v.check("scale", R**6 <= -1/j < (R+1)**6 and R > 2)
            M = T*T-1 if order2 else (T-1)*5**m
            a0 = -2*S.numerator*pow(S.denominator, -1, M) % M
            v.check("pole_congruence", (a0+2*T) % M == 0 and gcd(M, 6) == 1)
            v.check("fractional_ideal", j.numerator in (-2**6*27, -2**10*27))
            f, g = gaussian([2*R, a0], [0, M])
            if f[0] < 0:
                f = [-i for i in f]
            v.check("unimodular", abs(f[0]*g[1]-f[1]*g[0]) == 2*R*M)
            v.check("successive_minima", dot(f, f) < dot(g, g)
                    and 2*abs(dot(f, g)) <= dot(f, f))
            v.check("extract_z_minus_T", f == [2*R, -2*T], [m, order2])
            v.check("determinant_lower", dot(f, f) < 2*R*M)
            docs.append([m, order2, M.bit_length(), f[0].bit_length()])
            if m == 3 and not order2:
                v.plant("ceil_contact", lambda b: (a0-b) % M == 0, -2*T, 1-2*T)
                v.plant("weight_index", lambda b: dot(f, f) == (2*R)**2+(b*T)**2, 2, 1)
    # Independent PARI calculation of all torsion and nontorsion equations.
    out = gp("for(m=1,20,my(T=5^(2*m)-1,S=1+(T-1)^3/4,U=T^3-3*T+2*S,"
             "V=(3*T-T^3)/2,E=ellinit([-3*U^2,2*S*U^3]),F=ellinit([-3,2*V]));"
             "print([E.j==1728/(1-S^2),ellisoncurve(E,[T*U,U^2]),ellorder(F,[T,0])==2]))")
    v.check("pari_models", out.splitlines() == ["[1, 1, 1]"]*20)
    return dict(gauss=docs, pari=20, witness="1/144")


@suite
def cubic_recovery(v):
    """Full lattice for irreducible order-two abscissae over the rational field."""
    cases = []
    programs = []
    for m in (5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 22, 26):
        s = 6*(5**m+2)
        v.check("no_linear_factor", all((r**3-3*r+2*s) % 5 for r in range(5)))
        M = s*s-1
        R = int(sp.integer_nthroot(M//1728, 6)[0])
        v.check("cube_scale", R**6*1728 <= M < (R+1)**6*1728)
        factors = sp.factorint(M)
        N = int(prod(p**((j+1)//2) for p, j in factors.items()))
        v.check("half_valuation", M % N == 0 and N*N % M == 0 and gcd(M, 6) == 1)
        # Rows in degree order 3,2,1,0. Columns clear denominators separately.
        den = [1, 2, 12, 24]
        mat = []
        for i, k in enumerate([1, 1, N, M]):
            w = [k*int(i == j) for j in range(4)]
            # Z+s expansion in the original coefficient basis.
            if i < 2:
                w[2] = -(3*s*s*w[0]*den[2]+s*w[1]*den[2]) % N
            if i < 3:
                w[3] = -sum(w[j]*(den[3]//den[j])*s**(3-j) for j in range(3)) % M
            mat.append(w)
        v.check("index", sp.Matrix(mat).det() == M*N)
        def accept(w):
            return ((3*s*s*w[0]*12+s*w[1]*12+w[2]) % N == 0
                    and sum(w[j]*(24//den[j])*s**(3-j) for j in range(4)) % M == 0)
        v.check("shifted", all(accept(w) for w in mat))
        expect = [1, 0, -36, 48*s]
        v.check("root_polynomial", accept(expect))
        scale = [24*R**3, 12*R**2, 2*R, 1]
        A = sp.Matrix(mat)*sp.diag(*scale)
        init = "["+";".join(",".join(str(c) for c in row) for row in A.T.tolist())+"]"
        programs.append("A="+init+";V=qflll(A);print(Vec(A*V[,1]));print(matdet(V))")
        cases.append((m, s, N, R, [a*b for a, b in zip(expect, scale)]))
        if m == 9:
            v.plant("missing_constant", accept, expect, [1, 0, -36, 48*s-1])
            v.plant("wrong_shift", accept, expect, [1, 0, 36, 48*s])
            v.plant("drop_last_pole", lambda c: abs(int(sp.Matrix(mat).det())) == M*c,
                    N, N//min(factors))
    ans = gp("\n".join(programs)).splitlines()
    v.check("reducer", len(ans) == len(cases)*2)
    for i, (m, s, N, R, target) in enumerate(cases):
        f = json.loads(ans[2*i])
        v.check("lll_unimodular", abs(int(ans[2*i+1])) == 1)
        if f[0] < 0:
            f = [-u for u in f]
        v.check("cubic_extract", f == target, [m, f])
    v.plant("prime_filter", lambda r: all((n**3-3*n+2*r) % 5 for n in range(5)), 2, 0)
    return dict(probes=[a[0] for a in cases], degree=3, rank=4, common_denominator=24)


@suite
def branch_prices(v):
    x, s, u = sp.symbols("x s u")
    A = x**6-21*x**4-21*x*x+1
    B = x**6+9*x**4-9*x*x-1
    C = x*(3*x**4-2*x*x+3)
    f = -4*A+3*s*B+2*u*C
    relation = u**2-9*s*s+32
    co = sp.Poly(f, x).all_coeffs()
    J = sum((-1)**j*co[j]*co[6-j]/comb(6, j) for j in range(7))
    def reduce(z):
        return sp.rem(z.expand(), relation, u).expand()
    v.check("invariant", reduce(J) == sp.Rational(1152, 5)*(6-s*s).expand()
            or reduce(J-1152*sp.Rational(1, 5)*(6-s*s)) == 0)
    disc = reduce(sp.discriminant(f, x))
    v.check("binary_disc", disc == 2**39*3**12*s**6, str(disc))
    j6 = -s*s/6
    v.check("absolute_ratio", reduce(12500*J**5*j6**3+(1+j6)**5*disc) == 0)
    # Determinant weight of the quadratic invariant after shears and similarity.
    for a, b, c, d in [(1, 2, 0, 1), (3, -2, 1, 0), (0, -1, 1, 0), (1, 1, 3, -5)]:
        F = sum(r*(a*x+b)**(6-i)*(c*x+d)**i for i, r in enumerate(co))
        cc = [sp.expand(F).coeff(x, 6-i) for i in range(7)]
        JJ = sum((-1)**j*cc[j]*cc[6-j]/comb(6, j) for j in range(7))
        v.check("brackets", (JJ-(a*d-b*c)**6*J).expand() == 0)
    r = sp.symbols("r")
    D = x*x-2*r*x+1
    v.check("finite_cubic", sp.rem(-4*A+8*r*C+4*D**3, r**2+2, r) == 0)
    v.check("finite_B", sp.rem(B-(x*x-1)*D*D.subs(x, -x), r*r+2, r) == 0)
    v.check("resultants", sorted(abs(int(sp.rem(sp.resultant(D, y, x), r*r+2, r)))
                               for y in [x*x-1, x]) == [1, 12])
    for eps in [-1, 1]:
        E = x*x+2*eps*x-1
        v.check("infinite_cubic", (3*B+6*eps*C-3*E**3).expand() == 0)
        v.check("first_error", sp.rem(A+16*x*x*(x*x+1), E, x) == 0)
        v.check("norm_unit", abs(sp.resultant(E, x*x+1, x)) == 8)
    for m in (2, 4, 6):
        for k in range(1, 65):
            e = m//gcd(k, m)
            v.check("ramification", e == next(i for i in range(1, 7) if i*k % m == 0))
            v.check("tame_price", Q(1)-Q(gcd(k, m), m) == Q(e-1, e), [m,k])
            for f0 in range(1, 16):
                v.check("ramified_pullback", e//gcd(e, f0) == m//gcd(m, k*f0))
    M = 4*15**16
    def exp_lower(x, n=260):
        return sum((Q(x)**i/factorial(i) for i in range(n)), Q())
    v.check("wild_price", 30*M**3 < exp_lower(140))
    v.check("orbifold_price", 151*141*M**1000 < 2**70000)
    v.check("disc_coefficient", max(420**5, 60**5*factorial(11)*6**6) < exp_lower(52))
    v.check("arch_logs", (4*Q(22, 7))**24*16 < exp_lower(64))
    v.check("affine_price", 2**5*12500*54**5 < exp_lower(750-640-52))
    v.plant("order4_is_not_two", lambda e: 4//gcd(4, 2) == e, 2, 1)
    v.plant("pole_index", lambda e: 6//gcd(6, 3) == e, 2, 3)
    v.plant("binary_disc_power", lambda e: disc == 2**e*3**12*s**6, 39, 40)
    v.plant("scale_constant", lambda c: reduce(c*J**5*j6**3+(1+j6)**5*disc) == 0,
            12500, -12500)
    v.plant("degree_cost", lambda c: 151*141*M**1000 < 2**c, 70000, 64000)
    return dict(weight=[2, 4, 6], absolute_ratio="-1/12500", M=M)


@suite
def branch_fibres(v):
    tests = [(2, 73, 3, -283), (2, 97, 9, -307), (7, 79, 11, -195), (7, 127, 21, -67)]
    commands = []
    for t, p, c, field in tests:
        a = -32*(t-1)*pow(9, -1, p) % p
        b = -32*t % p
        roots = [[k for k in range(p) if k*k % p == z] for z in [a, b]]
        v.check("local_field", all(len(S) == 2 for S in roots))
        v.check("ordinary", gcd(c, p) == 1 and c*c-4*p == field)
        for s, u in product(*roots):
            def value(x):
                return (-4*(x**6-21*x**4-21*x*x+1)+3*s*(x**6+9*x**4-9*x*x-1)
                        +2*u*x*(3*x**4-2*x*x+3)) % p
            def chi(x):
                m = pow(x, (p-1)//2, p)
                return -1 if m == p-1 else m
            tr = -sum(chi(value(x)) for x in range(p))-chi(-4+3*s)
            v.check("first_trace", abs(tr) == 2*c, [t, p, tr])
            commands.append(f"f=Mod(1,{p})*(-4*A+{3*s}*B+{2*u}*C);"
                            f"print(hyperellcharpoly(f)==(x^2-({tr//2})*x+{p})^2)")
    ans = gp("A=x^6-21*x^4-21*x^2+1;B=x^6+9*x^4-9*x^2-1;C=x*(3*x^4-2*x^2+3);\n"
             + "\n".join(commands))
    v.check("ordinary_squares", ans.splitlines() == ["1"]*16)
    def det3(i, j, o):
        return int(sp.Matrix([[a*a, a*b, b*b] for a, b in [i, j, o]]).det())
    def wedge(i, j):
        return i[0]*j[1]-i[1]*j[0]
    pts = [(1, 0), (0, 1), (1, 1), (1, 3), (7, -5), (4, 13), (-21, 8)]
    for S in combinations(pts, 5):
        for j0 in range(5):
            i, j, k, l, o = S[j0:]+S[:j0]
            d1 = det3(i, j, o)*det3(k, l, o)
            d2 = det3(i, k, o)*det3(j, l, o)
            v.check("cross_ratio", Q(d1, d2) ==
                    Q(wedge(i, j)*wedge(k, l), wedge(i, k)*wedge(j, l)))
    v.plant("CM_centre", lambda b: not sp.integer_nthroot(283*b, 2)[1], 307, 283)
    v.plant("zero_case", lambda t: (t-1)*t % 7 != 0, 2, 7)
    v.plant("same_fifth", lambda k: det3(pts[0], pts[1], pts[k]) != 0, 3, 0)
    return dict(cases=tests, frobenius=16, brackets=105)


@suite
def theta_prices(v):
    """Two combinatorial invariants of branch partitions, tested at split fibres."""
    from itertools import permutations
    nodes = frozenset(range(6))
    splits = []
    sid = {}
    for tri in combinations(range(1, 6), 2):
        p = frozenset((0,)+tri)
        sid[p] = sid[nodes-p] = len(splits)
        splits.append(p)
    def match(X):
        if not X:
            yield ()
            return
        i = min(X)
        for j in sorted(X-{i}):
            for tail in match(X-{i, j}):
                yield ((i, j),)+tail
    sixes = []
    edges = []
    for A in splits:
        edges.append([(i, j) for i, j in combinations(range(6), 2) if (i in A) == (j in A)])
    for m in match(nodes):
        l = [i for i in range(10) if len(set(m) & set(edges[i])) == 2]
        c = Counter(p for i in l for p in edges[i])
        v.check("edge_product", len(l) == 6 and all(c[p] == 2+2*(p in m)
                for p in combinations(range(6), 2)), m)
        sixes.append(l)
    v.check("matching_count", len(set(tuple(q) for q in sixes)) == len(sixes) == 15)
    def heights(w, modulus=None):
        z = lambda i, j: w[i][0]*w[j][1]-w[i][1]*w[j][0]
        D = [prod(z(i, j) for i, j in d) for d in edges]
        if modulus:
            D = [e % modulus for e in D]
        S = sum(e*e for e in D)
        U = sum(prod(D[t] for t in e) for e in sixes)
        return D, S, U
    pts = [(1, 0), (0, 1), (1, 1), (5, 1), (-2, 1), (1, 7)]
    d, s0, u0 = heights(pts)
    combos = set()
    for a, b, c, e, j, k in permutations(range(6)):
        p, q = sid[frozenset((a, b, c))], sid[frozenset((a, e, j))]
        def bracket(i, h):
            return pts[i][0]*pts[h][1]-pts[i][1]*pts[h][0]
        cr = Q(bracket(a, b)*bracket(a, c)*bracket(k, e)*bracket(k, j),
               bracket(k, b)*bracket(k, c)*bracket(a, e)*bracket(a, j))
        v.check("theta_translation", Q(d[p], d[q])**2 == cr**2, [p, q])
        combos.add((p, q))
    v.check("all_ratios", len(combos) == 90)
    ell = [[(1, 0)]*3+[(0, 1)]*3, pts]
    for W in ell:
        match_sum = sum(prod((W[i][0]*W[j][1]-W[i][1]*W[j][0])**2 for i, j in m)
                        for m in match(nodes))
        x, y = sp.symbols("x y")
        pol = sp.Poly(prod(a*x+b*y for a, b in W), x, y)
        cc = [int(pol.coeff_monomial(x**(6-i)*y**i)) for i in range(7)]
        I = sum(Q((-1)**j*cc[j]*cc[6-j], comb(6, j)) for j in range(7))
        v.check("matching_invariant", match_sum == -120*I)
    found = []
    for p in sp.primerange(7, 251):
        a = [(-4*(x**6-21*x**4-21*x*x+1)) % p for x in range(p)]
        b = [(3*(x**6+9*x**4-9*x*x-1)) % p for x in range(p)]
        c = [(2*x*(3*x**4-2*x*x+3)) % p for x in range(p)]
        roots = {u*u % p: u for u in range(p)}
        for s in range(1, p):
            U = (9*s*s-32) % p
            if U not in roots:
                continue
            u = roots[U]
            r = [x for x in range(p) if (a[x]+s*b[x]+u*c[x]) % p == 0]
            c0 = (3*s-4) % p
            if not c0 or len(r) != 6:
                continue
            D, S0, U0 = heights([(x, 1) for x in r], p)
            S, T = c0**4*S0 % p, c0**12*U0 % p
            v.check("S", S == (-2**17*3**7*s*s) % p, [p, u, s, S])
            v.check("U", (4*3**6*T-(6-s*s)*S**3) % p == 0, [p, u, s])
            t = (1-9*s*s*pow(32, -1, p)) % p
            v.check("parameter", (16*t*S**3-13122*T+11*S**3) % p == 0)
            found.append([p, s, u, t, S, T])
    v.check("many_primes", len({t[0] for t in found}) >= 4, len(found))
    # Bounding coefficient sums, ball integrals and the coefficient 1/12.
    for i in range(1, 11):
        v.check("circle", comb(10, i)*(4*i+1)*2**(46*i) <= 2**(53*i))
    v.check("ball", 1-Q(3, 2)/sum(Q(1, 2**i*factorial(i)) for i in range(5)) > Q(1, 16))
    v.check("lift_height", 13122*15+11*1000 < sum(Q(13**i, factorial(i)) for i in range(31)))
    v.check("gauss", 64*300**2 < 2**23 and 7*111**2 < 300**2)
    # Character projectors of A[2] with the integral denominator 16.
    h = [[(-1)**((i & j).bit_count()) for i in range(16)] for j in range(16)]
    v.check("fourier", sp.Matrix(h)**2 == 16*sp.eye(16))
    v.plant("insufficient_fourier", lambda n: all((n*u) % 16 == 0 for u in h[0]), 16, 8)
    v.plant("match_missing", lambda U: U == u0, u0, u0-prod(d[i] for i in sixes[0]))
    v.plant("mixed_sign_S", lambda a: all((S-a*2**17*3**7*s*s) % p == 0
            for p, s, u, t, S, T in found), -1, 1)
    v.plant("wrong_chi12", lambda a: all((16*t*S**3-a*T+11*S**3) % p == 0
            for p, s, u, t, S, T in found), 13122, 13121)
    v.plant("switched_pair", lambda pair: pair in combos, (0, 1), (1, 1))
    return dict(splits=10, matchings=15, split_fibres=len(found),
                primes=sorted({s[0] for s in found}), samples=found[:4])


@suite
def six_estimates(v):
    """Sections 1.37-41. Cover indices, flex quartic, good coordinate cost."""
    z, u, a, b = sp.symbols("z u a b")
    t = (z**6+1)**2/(4*z**6)
    v.check("second_branch", sp.cancel(t-1-(z**6-1)**2/(4*z**6)) == 0)
    v.check("branch_derivative", sp.cancel(t.diff(z)-3*(z**12-1)/(2*z**7)) == 0)
    v.check("RH_genus_two", 2 == -48+12+18+20)
    for m in (2, 4, 6):
        for j in range(1, 91):
            divisibility = [e for e in range(1, 30) if e*j % m == 0]
            first = m//gcd(j, m)
            v.check("least_cost", divisibility == list(range(first, 30, first)))
            for n in divisibility:
                v.check("different_lower", Q(n-1, n) >= Q(first-1, first))
    p3 = z**4+2*a*z**2+4*b*z-a*a/3
    v.check("flex_condition", sp.expand((3*z*z+a)**2-12*z*(z**3+a*z+b)+3*p3) == 0)
    d = u**3-1
    s = 3*u*u/4
    A = -3*u*(u**3+8)/16
    B = -(u**6-20*u**3-8)/32
    H = (z-s)*((u*(z-s)+d)**3-(z-s)**3)/d
    v.check("hesse_identity", sp.cancel(H-p3.subs({a:A, b:B})) == 0)
    discr = -16*(4*A**3+27*B**2)
    v.check("hesse_delta", sp.expand(discr-27*d**3) == 0)
    v.check("hesse_j", sp.cancel((-48*A)**3/discr-27*u**3*(u**3+8)**3/d**3) == 0)
    v.check("simple_roots", sp.cancel(sp.discriminant(p3, z)
                                     + 256*(4*a**3+27*b**2)**2/27) == 0)
    v.check("e0_dup", sp.expand((3*z**2)**2-8*z*(z**3-1)-(z**4+8*z)) == 0)
    p, q = (z*z-u)**2, 4*z*(z-1)*(z-u)
    v.check("legendre", sp.expand(sp.resultant(p, q, z)-256*u**4*(u-1)**4) == 0)
    v.check("multiplier", sum([70002, 4200, 11000, 2100, 13000, 5000, 1010]) < 120000)
    v.check("five_marks", 5*1002 == 5010 and 28+2*1002 <= 2100)
    for x in [Q(2), Q(-1, 3), Q(1, 25), Q(3, 7), Q(1, 5**4), Q(1, 6)]:
        w = (x**6+1)**2/(4*x**6)
        ht = lambda j: max(abs(j.numerator), j.denominator)
        v.check("height_12", ht(w) <= 16*ht(x)**12 <= 16**2*ht(w))
    v.check("dup_7", Q(4**4+8*4, 4*(4**3-1)) == Q(8, 7))
    v.check("j3", Q(256*(1-3+9)**3, 9*4) == Q(21952, 9))
    v.plant("drop_extra_branch", lambda e: -48+12+(e-1)*(24//e)+20 == 2, 4, 2)
    v.plant("bad_Hesse_sign", lambda c: sp.expand(
        discr-27*(u**3+c)**3) == 0, -1, 1)
    v.plant("missing_ordinate", lambda m: m >= 48*9*4, 1728, 864)
    v.plant("wrong_odd", lambda k: k % 2 == val(2**6-1, 7, 5) % 2, 1, 2)
    v.plant("wrong_dup", lambda c: Q(4**4+c*4, 4*63) == Q(8, 7), 8, -8)
    return dict(triangle=[2, 4, 6], quintuple=True, flex_degree=4, point_degree=1728)


@suite
def pointed_model(v):
    """Sections 1.44-45. Work modulo a quadratic and independently in PARI."""
    X, a, b, y = sp.symbols("X a b y")
    A = X**6-21*X**4-21*X**2+1
    B = X**6+9*X**4-9*X**2-1
    C = X*(3*X**4-2*X**2+3)
    R, S = (X**2+2*X-1)**3, (X**2-2*X-1)**3
    h = X**2-4*X+1
    rem = lambda p: sp.rem(sp.expand(p), h, X)
    v.check("pole_charts", (R-B-2*C).expand() == (S-B+2*C).expand() == 0)
    v.check("root", rem(A+32*X**3) == 0 and rem(A**2-2*R*S) == 0)
    v.check("ord_zero", rem((R-S)**2-50*R*S) == 0)
    v.check("not_the_zero", sp.gcd(h, (R-S)*(R+S)*R*S) == 1)
    v.check("norm_S", abs(sp.resultant(h, R, X)) == 8**3)
    v.check("square", rem(-8*a*a*R*R-8*y*R*A*a+8*R*S-
                          (2*y*R*a-2*A)**2).subs(y**2,-2).expand() == 0)
    aa = (1+b*b)/(1-b*b)
    b0 = b-b**5
    v.check("vector", sp.cancel(b0**2/(1-b*b)**4-aa**2*(aa-1)/(aa+1)) == 0)
    t = sp.cancel((aa+1/aa)**2/4)
    v.check("t_curve", sp.cancel(t-(1+b**4)**2/(1-b**4)**2) == 0)
    v.check("one", sp.cancel(t-1-4*b**4/(1-b**4)**2) == 0)
    v.check("Kummer", sorted((i,j) for i in [1,3] for j in [1,3]
                              if (4+i+j) % 4 == 0) == [(1,3),(3,1)])
    # Right multiplication on the radical line F_9 with i^2=-1.
    norm = lambda x: (x[0]**2+x[1]**2) % 3
    mu4 = [x for x in product(range(3), repeat=2) if norm(x) == 1]
    mt = lambda x,y: ((x[0]*y[0]-x[1]*y[1])%3,(x[0]*y[1]+x[1]*y[0])%3)
    v.check("mu", len(mu4) == 4 and sum(mt(x,x) == (2,0) for x in mu4) == 2)
    for x in product(range(3), repeat=2):
        fix = [g for g in mu4 if mt(g,x) == x]
        v.check("sign", len(fix) == (1 if any(x) else 4), x)
    code = """
K=bnfinit(polcyclo(24)); z=Mod(x,polcyclo(24)); r=z^3+z^(-3); s=z^2+z^(-2);
print([K.no,K.disc,K.tu[1],r^2==2,s^2==3]);
a=z^8+z^6*r; b=z^8-z^6*r;
print([norm(1-z^3),norm(a),norm(b),idealadd(K,a,b)==matid(8)]);
print([norm(z),norm(1-z),norm(1+r),norm(r+s)]);
M=Mat([bnfisunit(K,u) | u <- [z,1-z,1+r,r+s]]);print(matrank(Mod(M,2)));
"""
    lines = gp(code).splitlines()
    v.check("cyclotomic", json.loads(lines[0]) == [1, 5308416, 24, 1, 1])
    v.check("both_primes", json.loads(lines[1]) == [4, 9, 9, 1])
    v.check("units", json.loads(lines[2]) == [1,1,1,1] and lines[3] == "4", lines)
    v.check("minkowski", (4/Q(314,100))**4*factorial(8)*2304 < 15*8**8)
    v.plant("wrong_cubic_twist", lambda c: rem(A*A-c*R*S) == 0, 2, 1)
    v.plant("wrong_zero_fibre", lambda c: rem((R-S)**2+2*c*R*S) == 0,
            -25, -50)
    v.plant("square_class_sign", lambda c: sp.cancel(
        b0**2/(1-b*b)**4-aa**2*(aa+c)/(aa+1)) == 0, -1, 1)
    v.plant("two_primes_three", lambda m: prod(m) == 81, [9,9], [9])
    v.plant("zero_vector", lambda x: len([g for g in mu4 if mt(g,x) == tuple(x)]) == 1,
            [1,0], [0,0])
    return dict(order=4, pole_order=2, class_number=1, local_data=lines)



@suite
def bolza(v):
    """The smooth-index map, all local tests and the formal pole invariant."""
    b, z, h, V = sp.symbols("b z h V")
    lfun = 1/b-b**3
    v.check("critical", sp.cancel(lfun.diff(b)+(1+3*b**4)/b**2) == 0)
    crit = sp.rem((27*(1-b**4)**4+256*b**4).expand(), 1+3*b**4, b)
    v.check("normalizer", crit == 0)
    v.check("RH", 8+2-2*4 == 2)
    v.check("reciprocal", sp.cancel(lfun.subs(b,1/b)+lfun/b**2) == 0)
    w = 2*z/(1+z*z)
    raw = lambda u: (((u-1)**2-3)**2-4)**2
    VV = raw(w)
    v.check("two_crit", sp.cancel(w.diff(z)-2*(1-z*z)/(1+z*z)**2) == 0)
    v.check("invariance", sp.cancel(VV.subs(z,1/z)-VV) == 0)
    v.check("expansion", sp.series(VV,z,0,6).removeO() == 256*z**2-1536*z**4+512*z**5)
    v.check("eighth_roots", sp.rem(sp.cancel(w**2-2).as_numer_denom()[0],
                                   z**4+1, z) == 0)
    image = {0, 1, -1, sp.sqrt(2), -sp.sqrt(2)}
    for a in [1,3,4]:
        image = {sp.expand((e-a)**2) for e in image} | {0}
    v.check("successive_values", image == {0,9,16,25})
    S = [0,9,16,25,18,21]
    n = [-2,25,-270,27,400,-180]
    den = [prod(a-b for b in S if b != a) for a in S]
    v.check("vandermonde", n == [lcm(*den)//d for d in den])
    v.check("logdiff", sp.cancel(sum(m/(V-a) for m,a in zip(n,S)) -
            2721600/prod(V-a for a in S)) == 0)
    v.check("smooth", all(set(sp.factorint(abs(m))) <= {2,3,5} for m in n))
    dgr = sum(m for m in n if m > 0)
    v.check("rational_RH", sum(abs(m)-1 for m in n)+4 == 2*dgr-2 and sum(n) == 0)
    c2 = -6*n[0]-256*sum(Q(m,a) for m,a in zip(n[1:],S[1:]))
    c3 = 2*n[0]
    v.check("formal", c2 == Q(-26284,175) and c3 == -4)
    # v(z)=k>0. At 5 and 7 at least one of the auxiliary shifts is not a unit.
    records = {}
    for p in (5,7,11,13,17,23,29,31):
        for k in range(1, 10):
            for unit in range(1,p):
                VV0 = raw(2*Q(unit*p**k, 1+(unit*p**k)**2))
                def nu(r):
                    return val(abs(r.numerator),p,100)-val(r.denominator,p,100)
                d = sum(m*nu(VV0-a) for m,a in zip(n,S))
                v.check("pole_payment", (d % 3 == 0) == (4*k % 12 == 0)
                        and nu(VV0) == 2*k and (d+4*k) % 3 == 0, [p,k,unit,d])
                records.setdefault(str(p), [k,d])
    T = h+1/h
    G = (2-T)**3*(T+2)/27
    v.check("cube_map", sp.cancel(G+(h-1)**6*(h+1)**2/(27*h**4)) == 0)
    v.check("cube_discriminator", sp.factor((G-1).as_numer_denom()[0]).subs(h,0) != 0
            and sp.rem(sp.cancel(G-1).as_numer_denom()[0],h*h+h+1,h) == 0)
    v.check("asymmetry", sp.series((-27*G/h**4).subs(h,1/z),z,0,2).removeO() == 1-4*z)
    for k in range(1,25):
        v.check("rotations", ((2*k)%24==0 and (3*k)%24==0) == (k==24))
    v.plant("wrong_pole", lambda c: sp.rem(27*(1-b**4)**4+c*b**4,1+3*b**4,b)==0,
            256, -256)
    v.plant("constant_numerator", lambda m: len({a*b for a,b in zip(m,den)}) == 1,
            n, [-3,26,-270,27,400,-180])
    v.plant("critical_7", lambda P: all(set(sp.factorint(abs(a))) <= {2,3,5}
            for a in P), n, [7, *n[1:]])
    v.plant("cubic_needed", lambda e: (4*e)%6==0, 3, 2)
    v.plant("sign_expansion", lambda k: k==c3, -4, 0)
    v.plant("singularity_boundary", lambda e: Q(8,e)<2, 5, 4)
    return dict(degree=dgr, exponents=n, edge=records, expansion=[str(c2),c3])


@suite
def contractions(v):
    """Critical values in the constant decorations and the C5 cover."""
    x = sp.symbols("x")
    T = sp.Rational
    def smooth(d):
        return not set(sp.factorint(int(d)))-{2,3,5}
    def ram(P, required, name):
        p = sp.Poly(P, x)
        v.check("degree_"+name, smooth(p.degree()))
        v.check("finite_ramification_"+name, sp.rem(P*(P-1), sp.diff(P,x), x)==0)
        for a in required:
            v.check("image_"+name, sp.expand(P.subs(x,a)) in (0,1), str(a))
        for e in [0,1]:
            for fact, m in sp.factor_list(P-e,x)[1]:
                v.check("indices_"+name,smooth(m),[str(fact),int(m)])
    b = (x+8)/9
    ram(27*(x/3)*(1-x/3)**2/4,[0,1,3],"three")
    ram(x*(2-x),[0,1,2],"two")
    ram(27*x*x*(1-x)/4,[0,1,T(2,3)],"fraction")
    ram(b**8*(1-b)*9*(T(9,8))**8,[0,1,-8],"minus_eight")
    for k in (8,24):
        v.check("cyclo", sp.rem((1-(1-x))**k-1,sp.cyclotomic_poly(k,x),x)==0)
    # Inserted constants remain recoverable from the centred right factor.
    for d,k in [(96,1),(8,3),(4,24),(4,8),(4,4),(4,6),(4,54)]:
        for a in (T(2,3), T(-2), T(4)):
            p = sp.Poly((1-(1+a)*x)**d,x)
            v.check("constant_critical", sp.LC(p)*(-1/(1+a))**d == 1)
            v.check("coefficient", k*p.nth(d-1)/p.nth(d) == -d*k/(1+a))
    phi = sp.cyclotomic_poly(5,x)
    v.check("fifth_roots", sp.rem((x*x+1)**2+x*(x*x+1)-x*x,phi,x)==0)
    vals = {T(1,2),T(-1,2),0}
    vals = {-4*(q*q+q-1) for q in vals} | {0,5}
    v.check("five_stage1", vals=={0,1,4,5})
    vals = {(2*q-5)**2 for q in vals} | {0}
    v.check("five_stage2", vals=={0,9,25})
    vals = {(q+T(225,q)+30)/4 for q in vals if q} | {0,15}
    v.check("five_stage3", vals=={0,15,16})
    vals = {T(q,q-15) for q in vals if q!=15} | {1}
    v.check("five_stage4", vals=={0,1,16})
    f = (x-1)**32*(x-16)**3/(x**27*(x-10)**8)
    v.check("fifth_logdiff", sp.cancel(f.diff(x)/f-4320/(x*(x-1)*(x-10)*(x-16)))==0)
    for m in range(1, 80):
        for n in range(1, 80):
            needed = next(j for j in range(1, n+1) if j*m % n == 0)
            v.check("local_degree", needed == n//gcd(n,m), [m,n])
    for n in sorted({k*2**i for k in (1,2,3,4,8,27,32) for i in range(6)}):
        v.check("five_chain", (2**10*27)%n == 0, n)
    v.plant("exclude_two", lambda d: (6*d)%4==0,2,1)
    v.plant("lost_power", lambda r: (r*27)%(32*2**5)==0, 1024,512)
    v.plant("reciprocal_constant", lambda c: c==sp.LC(sp.Poly(sp.cancel(f.diff(x)/f)
            .as_numer_denom()[0],x)),4320,-4320)
    v.plant("ramification_direction",lambda e: e==lcm(2,8)//2,4,1)
    return dict(critical_values=[0,1], last_five=4320, max_local=1024*27)



@suite
def automatic_contacts(v):
    """The two cusp ideals, their exceptional rigid sextic and division polynomials."""
    s, u = sp.symbols("s u")
    def valuation(F, sig):
        return sp.Poly(F.subs({u:u+sig, s:s+sig}).expand(), u, s, domain=sp.QQ).monoms()
    def T(table, r):
        return min(i*r+j for i,j in table)
    def degree(F):
        return max(i+3*j for i,j in sp.Poly(F,u,s).monoms())
    def B(r):
        r = r % 1
        return r*r-r+Q(1,6)
    def price(F, p):
        n = sp.degree(F,u)
        tables = [valuation(F,sig) for sig in (-1,1)]
        return Q(sum(T(t, Q(min(i,p-i),p)) for t in tables for i in range(1,p)),
                 int(2*(p-1)*n))-Q(degree(F),int(6*n))-Q(1,6*p)
    R = (-8*s**3-20*s**2*u**3+12*s**2*u+s*u**6+15*s*u**4+15*s*u**2+
         9*s-6*u**5-18*u)
    F = u**4-6*u*u+8*s*u-3
    v.check("six_weights", degree(R)==9 and degree(F)==4)
    v.check("content", sp.Poly(R,u).content()==1)
    for sig in [1,-1]:
        table6,table4=valuation(R,sig),valuation(F,sig)
        for k in range(1,49):
            for i in range(k//2+1):
                r = Q(i,k)
                v.check("exact6", T(table6,r)==min(6*r,2))
                v.check("exact4", T(table4,r)==min(3*r,1))
    mons = [(i,j) for i in range(7) for j in range((9-i)//3+1)]
    def rows():
        for sig in (-1,1):
            for a,b in mons:
                if a+3*b>=6:
                    continue
                yield [comb(i,a)*comb(j,b)*sig**(i+j-a-b)
                       if i>=a and j>=b else 0 for i,j in mons]
    M=sp.Matrix(list(rows()))
    sol=sp.Matrix([R.coeff(u,i).coeff(s,j) for i,j in mons])
    v.check("rigid", M.shape==(18,19) and M.rank()==18 and M*sol==sp.zeros(18,1))
    v.plant("independent_companion", lambda d: d==len(M.nullspace()), 1, 2)
    v.plant("cubic_contact", lambda j: T(valuation(F,1),Q(1,4))==Q(j,4),3,4)
    v.plant("node_shift", lambda a: price(R+a,3)==Q(1,36),0,1)
    v.plant("d_equals_n", lambda a: Q(degree(R)-6,36)==Q(a,12),1,0)
    v.plant("division_height",lambda a: price(F,3)==Q(1,a),36,18)
    # Odd division polynomials on y^2=u^3-3u+2s. Even ones divided by 2y.
    Y=4*(u**3-3*u+2*s)
    div={1:sp.Integer(1),2:sp.Integer(1),3:3*F,
         4:2*(u**6-15*u**4+40*s*u**3-45*u*u+24*s*u-32*s*s+27)}
    for d in range(5,12):
        m=d//2
        if d%2:
            L=div[m+2]*div[m]**3
            U=div[m-1]*div[m+1]**3
            div[d]=sp.expand(Y**2*L-U if m%2==0 else L-Y**2*U)
        else:
            div[d]=sp.expand(div[m]*(div[m+2]*div[m-1]**2-div[m-2]*div[m+1]**2))
    polys=[u-2,u-3,u-s,u**2-s, R, F, u**3-3*u+2*s]
    for d in range(3,12,2):
        H=div[d]
        n=(d*d-1)//2
        v.check("degree", degree(H)==n==sp.degree(H,u),d)
        v.check("monic", H.coeff(u,n)==d,d)
        v.check("attained", price(H,d)==Q(1,6*d*(d-1)),d)
        for sig in [1,-1]:
            table=valuation(H,sig)
            for j in range(1,2*d+1):
                r=Q(j,4*d)
                v.check("torsion_slope", T(table,r)==
                        d*sum(min(r,Q(k,d)) for k in range(1,(d+1)//2)), [d,j,sig])
        if d in (5,7):
            polys.append(H)
    for A,B0 in combinations(polys,2):
        D=sp.resultant(A,B0,u)
        if not D:
            continue
        n,n0=sp.degree(A,u),sp.degree(B0,u)
        v.check("degree_of_res",3*sp.degree(D,s)<=n0*degree(A)+n*degree(B0)-n*n0)
    for p in range(3,28,2):
        test=[Q(i,p) for i in range(1,p)]
        v.check("nonzero_energy", sum(B(x-y) for x,y in product(test,repeat=2))/(p-1)**2
                == Q(1,3*p*(p-1)), p)
        for A in polys:
            v.check("automatic", price(A,p)<=Q(1,3*p*(p-1)),p)
    return dict(weights=[9,6],division=[3,5,7,9,11],rigid=[18,19])


@suite
def isogeny_energy(v):
    """Pole reweighting, symbolic cyclic paths, the atomic energy and the last constants."""
    t,a,b,X = sp.symbols("t a b X")
    j=lambda a,b:256*(a*a-3*b)**3/(b*b*(a*a-4*b))
    new=lambda a,b:(-2*a,a*a-4*b)
    v.check("degree_three",sp.cancel(j(a,b)-(256*(t-3)**3/(t-4)).subs(t,a*a/b))==0)
    v.check("quotient",sp.cancel(j(*new(a,b))-(16*(t+12)**3/(t-4)**2).subs(t,a*a/b))==0)
    v.check("dual",sp.cancel(j(*new(*new(a,b)))-j(a,b))==0)
    for p in (5,7,11,13,17,19):
        for U,V in [(256*(t-3)**3,t-4),(16*(t+12)**3,(t-4)**2)]:
            v.check("no_reduction",int(sp.resultant(U,V,t))%p!=0,p)
    # Lines in (Z/n)^2, monodromy coordinate is the second one.
    for n, expected in [(2,[2,1]),(4,[4,1,1]),(8,[8,2,1,1])]:
        seen=set()
        weights=Counter()
        for x,y in product(range(n),repeat=2):
            if gcd(n,x,y)!=1:
                continue
            orbit=frozenset(((i*x)%n,(i*y)%n) for i in range(n))
            if orbit in seen:
                continue
            seen.add(orbit)
            m=gcd(y,n)
            weights[n//m]+=Q(m*m,n)
        data=[int(weights[2**i]) for i in range(n.bit_length())]
        v.check("cusp_reweight",data==expected and sum(weights.values())==len(seen),data)
    v.check("remove_backtracks",sp.expand((2+X)**2-3*X)==4+X+X**2)
    symbol=13*(2+2*X)+3*(4+2*X+4*(2*X*X-1))
    v.check("optimal",sp.expand(symbol-24*(X+sp.Rational(2,3))**2)==sp.Rational(46,3))
    v.plant("height_error",lambda a: Q(*a)*Q(46,3)>=207, [27,2],[26,2])
    v.plant("cyclic_paths",lambda d: 3*3-d==6,3,1)
    v.plant("reciprocal_weight",lambda d: Q(2)+2*Q(*d)==3,[1,2],[2,1])
    v.plant("wrong_cosine",lambda n: symbol.subs(X,-sp.Rational(2,3))>=sp.Rational(n,3),46,47)
    def B(t):
        f=t%1
        return f*f-f+Q(1,6)
    for k in range(1,31):
        for d in [1,3,5,13,73,117]:
            z=Counter(Q((j*(j+d)+k)%k,k) for j in range(k))
            values=sorted(z)
            b={x:Q(n,k) for x,n in z.items()}
            energy=sum(b[x]*b[y]*B(x-y) for x,y in product(values,repeat=2))
            mean=sum(b[x]*(1-x) for x in values)-Q(1,2)
            total=Q()
            mass=Q()
            for x in values:
                start=mass-x-mean
                total+=(start+b[x])**3-start**3
                mass+=b[x]
            v.check("jump", Q(2,3)*total==energy and 6*energy>=sum(t**3 for t in b.values()),[k,d])
        v.check("grid",sum(B(Q(j,k)) for j in range(k))/k==Q(1,6*k*k),k)
    for D in range(1,201):
        M=0
        while (M+1)**3<=D:
            M+=1
        if M**3 == D:
            v.check("farey",sum(sp.totient(j) for j in range(1,M+1))<=M*M,M)
        phases = Counter()
        for e in (D//3, D//4, D-D//3-D//4):
            if e:
                phase=Q(1,2) if e%3==1 else Q(e//3,e)
                for x in [phase,(-phase)%1]:
                    phases[x]+=Q(e,2*D)
        v.check("phase_weight", all(b>=Q(x.denominator,2*D)
                                       for x,b in phases.items()) and sum(phases.values())==1,D)
        v.check("jensen", (8*sum(b**3 for b in phases.values()))**3*D**4>=1,D)
    return dict(majorant=[27,2],two=[2,1],four=[4,1,1],atom=648)


@suite
def geometric_transfer(v):
    """A supersingular place, local blocks, and the change in the two Newton functions."""
    z,s,u=sp.symbols("z s u")
    nb=1+sum((1728*y*y-x**3+3*x)%7==0 for x,y in product(range(7),repeat=2))
    v.check("trace_zero",nb==8)
    p=7
    # Test the Frobenius relation as actual group arithmetic over F_49.
    def A(a,b):
        return ((a[0]+b[0])%p,(a[1]+b[1])%p)
    def N(a):
        return (-a[0]%p,-a[1]%p)
    def B(a,b):
        return ((a[0]*b[0]-a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
    def inv(a):
        h=pow((a[0]*a[0]+a[1]*a[1])%p,-1,p)
        return (h*a[0]%p,-h*a[1]%p)
    def add(P,T):
        if P is None:
            return T
        if T is None:
            return P
        (x,y),(x1,y1)=P,T
        if x==x1 and y==N(y1):
            return None
        if P==T:
            l=B(A(B((3,0),B(x,x)),(-3,0)),inv(A(y,y)))
        else:
            l=B(A(y1,N(y)),inv(A(x1,N(x))))
        xs=A(B(l,l),N(A(x,x1)))
        return xs,A(B(l,A(x,N(xs))),N(y))
    def mul(P,m):
        S=None
        for _ in range(abs(m)):
            S=add(S,P)
        return (S[0],N(S[1])) if S and m<0 else S
    elements=list(product(range(7),repeat=2))
    pts=[(x,y) for x,y in product(elements,repeat=2) if B(y,y)==A(B(x,B(x,x)),B((-3,0),x))]
    v.check("order49",len(pts)==63)
    for P in pts:
        v.check("minus_seven",mul(P,-7)==P,P)
    v.plant("Frobenius_sign",lambda k:all(mul(P,k)==P for P in pts),-7,7)
    v.plant("half_cusp",lambda t: 4*(50+Q(27,2)*7)<=t,580,577)
    v.plant("minus_I",lambda t: B(tuple(t),tuple(t))==N((1,0)),[0,1],[1,0])
    # Gauss/Taylor minima in Q and F_7. Integrate exactly by all breakpoints.
    def table(G,sign,p):
        a=sp.Poly(G.subs({s:s+sign,u:u+sign}).expand(),s,u,domain=sp.ZZ)
        return [(i,j) for (j,i),m in a.terms() if not p or m%p!=0]
    def val(a,x):
        return min(i*x+j for i,j in a)
    def integ(a):
        split={Q(),Q(1,2)}
        for (i,j),(k,l) in combinations(a,2):
            if i!=k:
                r=Q(l-j,i-k)
                if 0<r<Q(1,2):
                    split.add(r)
        xs=sorted(split)
        return sum((r-l)*(val(a,l)+val(a,r)) for l,r in zip(xs,xs[1:]))
    def height(G,p):
        d=max(i+3*j for (i,j),x in sp.Poly(G,u,s).terms() if not p or x%p!=0)
        return Q(d,6)-sum(integ(table(G,e,p)) for e in [-1,1])/2
    T=u**4-6*u**2+8*s*u-3
    H=u**3-3*u+2*s
    data=[]
    for C in [s-1,s+1,s-2,u,u-s,T,H,T*H,T*(s*s-1)]:
        for A0 in [7,7*u,7*s,7*s*s*u*u,7*u**5,7*u**11+49*s**3]:
            G=(C+A0).expand()
            h0,h1=height(G,0),height(G,7)
            v.check("semicontinuous",h0>=h1==height(C,0)>=0)
            for sig in [-1,1]:
                raw,red=table(G,sig,0),table(G,sig,7)
                for a in range(13):
                    v.check("monotone",val(raw,Q(a,24))<=val(red,Q(a,24)))
            data.append([str(h0),str(h1)])
    v.check("vertical_loss",height(7*u+s-1,7)==0 and height(7*u+s-1,0)>0)
    v.plant("vertical_miss",lambda d:height(7*u+s-2,7)==Q(d,2),1,0)
    return dict(field=49,trace=0,orders=[len(pts)+1],vertical=data)


@suite
def integer_spectrum(v):
    """Direct projection of mixed torsion lists and inversion of the Fourier coefficients."""
    def mu(k):
        return int(sp.mobius(k))
    def divs(d):
        return list(map(int,sp.divisors(d)))
    def jordan(b):
        return sum(mu(b//r)*r*r for r in divs(b))
    def prim(b):
        return Counter(y for x,y in product(range(b),repeat=2) if gcd(x,y,b)==1)
    def charsevens(b,q):
        L=b*q
        H=prim(b)
        phases=Counter()
        for z in range(q):
            if gcd(z,q)==1:
                for y,k in H.items():
                    phases[(y*q+z*b)%L]+=q*k
        return phases
    total=0
    for b in (1,2,3,4,5,6,8,9,10,12,15,18,24,30,36,60):
        for q in [1,7,49]:
            L=b*q
            lt=charsevens(b,q)
            N=sum(lt.values())
            v.check("dimension",N==q*int(sp.totient(q))*jordan(b) and N>=L,[b,q,N])
            c=Counter()
            for d in divs(b):
                c[q*d]+=mu(b//d)
                if q>1:
                    c[(q//7)*d]-=7*mu(b//d)
            row=Counter()
            for d,h in c.items():
                for y in range(d):
                    row[y*(L//d)]+=d*h
            v.check("full_grid",all(row[i]==lt[i] for i in range(L)),[b,q])
            A=lambda m:sum(d*d*h for d,h in c.items() if m%d==0)
            v.check("zeroth",A(0)==N,[b,q])
            for r in range(1,79):
                z=Q(sum(mu(r//m)*A(m) for m in divs(r)),r*r)
                v.check("inversion",z==c[r],[b,q,r])
            total+=N
    v.plant("no_inseparability",lambda k:k*sum(1 for i in range(7) if i%7)==42,7,1)
    v.plant("mobius_unweighted",lambda k:sum(mu(12//d)*d**k for d in divs(12))==jordan(12),2,1)
    up=Q(22,7)
    v.check("closeness",8*up**4/(600*6)<Q(1,2))
    v.check("height_bound",64**2*16*up**2*Q(27,2)<2**24)
    v.plant("denominator_perturbation",lambda x:8*up**4/(6*x)<Q(1,2),600,240)
    for M in list(range(1,81))+[120,144,180,210,360,420,840,969,1155,1848]:
        a=[0]+[(31*j*j-7*j+3)%67-33 for j in range(1,M+1)]
        b=[Q(x) for x in a]
        for p in sp.primerange(2,M+1):
            for x in range(M//p,0,-1):
                b[p*x]-=b[x]/p
        for m in range(1,M+1):
            v.check("Euler",b[m]==sum(Q(int(mu(k))*a[m//k],k) for k in divs(m)),[M,m])
    return dict(mixed=48,phases=total,last_cut=1848)



@suite
def mixed_determinant(v):
    """Bracket index at 2, sharp integral gluing and connected quotients at odd primes."""
    def row(M):
        return [int(x) for x in M]
    def bracket(A,B):
        return A*B-B*A
    def diagonal_tensors(T,C):
        return sp.diag(T,T,C)
    Id=sp.eye(2)
    J=sp.Matrix([[0,-1],[1,0]])
    K=sp.diag(1,-1)
    for p in (2,3,5,7):
        for a,b,c in product(range(3),repeat=3):
            A=p**a*sp.diag(1,0)+p**c*sp.Matrix([[0,0],[1,0]])
            B=p**b*sp.Matrix([[0,1],[0,0]])+p**a*sp.diag(1,0)
            C=p**c*sp.Matrix([[0,0],[1,0]])
            D,E,F=bracket(A,B),bracket(A,C),bracket(B,C)
            I=abs(int(sp.Matrix([row(X) for X in (Id,A,B,C)]).det()))
            H=abs(int(sp.Matrix([row(X) for X in (D,E,F,A*F)]).det()))
            v.check("joint_span",I==p**(a+b+c) and H==I**3,[p,a,b,c,I,H])
            v.check("trace",abs(int((A*F).trace()))==I,[p,a,b,c])
    count=0
    for m in range(1,15):
        for a in range(7):
            for b in range(a+1):
                for t in range(a+b+1):
                    costs=[(u-j)*a+(m-u-j)*b+2*j*t
                           for u in range(m//2+1) for j in range(u+1)]
                    predicted=m//2*max(a+b,2*t)+(m%2)*b
                    v.check("blocks",max(costs)==predicted,[m,a,b,t,predicted])
                    count+=1
    E=sp.diag(-J,-J,-J)
    cases=[]
    for p,a in [(3,1),(3,2),(5,1),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)]:
        h=p**a
        q=h*h
        squares={t*t%q:t for t in range(q)}
        c,d=next((x,squares[(-2-x*x)%q]) for x in range(q) if (-2-x*x)%q in squares)
        L=sp.Matrix([[1,0,h,0,0,0],[0,1,0,h,0,0],[0,1,0,-h,0,0],
                     [-1,0,h,0,0,0],[c,-d,0,0,q,0],[d,c,0,0,0,q]])
        f=L.T*E*L
        v.check("principal",all(u%q==0 for u in f) and int(f.det())==16*q**6,
                [p,a,c,d])
        v.check("indices",val(int(L.det()),p,9*a)==6*a and
                val(int(L[:4,:4].det()),p,9*a)==2*a and
                sorted(dvr_smith(L.tolist(),p,3*a))==[0,0,a,a,2*a,2*a],[p,a])
        for G in (diagonal_tensors(J,J),diagonal_tensors(Id+h*K,Id),
                  diagonal_tensors(Id+h*J*K,Id)):
            T=L.inv()*G*L
            v.check("stable",all(int(u.as_numer_denom()[1])%p for u in T),[p,a,row(G)])
        v.check("glue_required",(L[:4,:].T*E[:4,:4]*L[:4,:])[0,1]==2,[p,a])
        for x,y in product(range(-12,13),repeat=2):
            if gcd(x,y)!=1:
                continue
            Z=x*L[:2,:4]+y*L[2:4,:4]
            index=sum(dvr_smith(Z.tolist(),p,a+1))
            norm=x*x+y*y
            v.check("row",index==min(a,val(norm,p,a+1)) and
                    norm*q//p**index>=q,[p,a,x,y,index])
        O=[Id,J,h*K,h*J*K]
        D=[q*Id,q*J,h*K,h*J*K]
        loc=lambda mats:val(int(sp.Matrix([row(X) for X in mats]).det()),p,12*a)
        v.check("saturation",loc(O)==2*a and loc(D)==6*a,[p,a])
        cases.append((p,a,c,d))
    v.plant("pure_half",lambda factor:factor*loc(O)>=4*a,2,1)
    v.plant("glue_sign",lambda sign:(2+sign*(c*c+d*d))%q==0,1,-1)
    v.plant("joint_index",lambda s:loc(D)==s*a,6,4)
    v.plant("row_cap",lambda s:5**min(s,val(1+7**2,5,3))==5,1,2)
    return dict(blocks=count,glued=cases)



@suite
def b5_arithmetic(v):
    """One global real example, all lifts at q_i and the exact phase inequality."""
    S=[(8232,1),(11589,2),(16419,2),(23235,8)]
    b=1727
    p=5
    def mul(z,w):
        a0,a1=z
        c0,c1=w
        return a0*c0-b*a1*c1,a0*c1+a1*c0
    primes=[]
    coord=(-1,0)
    for i,z in enumerate(S,start=1):
        q=z[0]**2+b*z[1]**2
        v.check("window",q.bit_length()==p*p+i+1 and gcd(q,6*b)==1,[i,q])
        primes.append(q)
        for _ in range(2*p):
            coord=mul(coord,z)
    t=gp("print(vector(4,j,isprime("+str(primes)+"[j])))")
    v.check("proven_primes",t.strip()=="[1, 1, 1, 1]",primes)
    X=coord[0]
    U=abs(coord[1])
    W=(X+1)//b
    A=prod(primes)**p
    disc=(1728*U)**2-4*(1728*W-1)
    def square(n):
        return isqrt(n)**2==n
    v.check("real",b*W-1==X and X*X+b*U*U==A*A and U>0 and
            disc>0 and not square(disc) and not square(b*disc),[X,U,W])
    v.check("disc",b*disc==(1728*A)**2-(1728*X+2)**2,disc)
    v.check("trace",gcd(2+1728*X,prod(primes))==1)
    f=lambda z:z*z-1728*U*z+1728*W-1
    a=lambda z:-X+b*U*z
    gaps=[]
    for q in primes:
        r=X*pow(b*U,-1,q)%q
        for j,s0 in enumerate((r,(1728*U-r)%q)):
            s=s0
            v.check("split",f(s)%q==0 and (2*s-1728*U)%q!=0,[j,q])
            for n in range(1,2*p+3):
                mod=q**(n+1)
                s=(s-f(s)*pow(2*s-1728*U,-1,mod))%mod
                v.check("lift",f(s)%mod==0 and (1-1728*a(s)+b*s*s)%mod==0,
                        [q,j,n,s])
            gaps.append(val(a(s),q,2*p+2))
    v.check("supports",gaps==[10,0]*4,gaps)
    v.check("witness",A%7!=0)
    B=lambda x:x*x-x+Q(1,6)
    def average(m,r,L):
        return sum(2*(L-j)*B(Q((r*j)%m,m)) for j in range(1,L))/(L*(L-1))
    tests=0
    for d in range(1,15):
        L=2*d*d
        for m in range(1,d+1):
            for r in range(m):
                if gcd(m,r)>1:
                    continue
                x=average(m,r,L)
                low=(Q(L,m*m)-1)/(6*(L-1))
                v.check("phase",x>=low>=Q(1,12*d*d),[d,m,r,str(x)])
                tests+=1
    v.check("degenerate",average(3,1,8)==0)
    v.plant("wrong_real_sign",lambda x:(x+1)%b==0,X,-X)
    v.plant("shared_poles",lambda x:x==gaps,[10,0]*4,[5,5]*4)
    v.plant("missing_factor_two",lambda x:all((g*x)%(2*p)==0 for g in range(1,2*p)),2*p,p)
    v.plant("wrong_phase_order",lambda x:average(x,1,8)>=Q(1,48),2,3)
    v.plant("diagonal_lost",lambda k:average(2,1,8)==(Q(8,4)-k)/42,1,0)
    for j in range(1,19):
        for i in range(j+1):
            for n in range(15):
                if 2*i+n>=j:
                    v.check("half_degree",(j+1)//2-min(i,(j+1)//2)<=n,[i,j,n])
    return dict(primes=primes,orders=gaps,averages=tests)


@suite
def b5_descent(v):
    """Finite controls on character descent, reciprocity and flag multipliers."""
    from itertools import combinations_with_replacement
    def eigenspaces(p,A):
        a,b,c,d=A
        return [t for t in range(p) if (c+d*t-t*(a+b*t))%p==0]+([p] if not b else [])
    sizes={}
    for p in [3,5,7,11]:
        histogram=Counter()
        for A in product(range(p),repeat=4):
            a,b,c,d=A
            if (a*d-b*c)%p==0:
                continue
            L=eigenspaces(p,A)
            scalar=not b and not c and a==d
            v.check("lines",len(L)==p+1 if scalar else len(L)<=2,[p,A,L])
            histogram[len(L)]+=1
            if scalar:
                continue
            lines=[[x,y] for x,y in [(1,t) for t in L if t<p]+([(0,1)] if p in L else [])
                   if ((a-1)*x+b*y)%p==0 and (c*x+(d-1)*y)%p==0]
            v.check("fixed",len(lines)<=1,[p,A])
        v.check("scalars",sum(histogram.values())==(p*p-1)*(p*p-p)
                and histogram[p+1]==p-1,p)
        sizes[str(p)]={str(j):n for j,n in histogram.items()}
    x=sp.Symbol("x")
    norms=[]
    for f in range(1,9):
        q=2**f
        for t in range(-isqrt(4*q),isqrt(4*q)+1):
            for e in range(1,8//f+1):
                a0,a1=2,t
                for _ in range(1,e):
                    a0,a1=a1,t*a1-q*a0
                norm=q**e+1-a1
                v.check("single_norm",0<norm<=17**2 and
                        norm==sp.resultant(x*x-t*x+q,x**e-1,x),[f,t,e,norm])
                norms.append(norm)
    def mult_norm(a,b):
        z,y=sp.symbols("z y")
        return sp.Poly(sp.resultant(a.as_expr().subs(x,y),sum(b.nth(j)*z**j*y**(b.degree()-j)
                              for j in range(b.degree()+1)),y).subs(z,x),x)
    for T in combinations_with_replacement(range(-2,3),4):
        data=[sp.Poly(x*x-t*x+2,x) for t in T]
        pol=mult_norm(mult_norm(data[0],data[1]),mult_norm(data[2],data[3]))
        r=int(pol.eval(1))
        v.check("multi_norm",pol.degree()==16 and 0<r<=5**16,[T,r])
    v.check("bound",17**256<2**1300)
    ver=gp("e=ellinit([0,0,1,-1,0]);print([ellap(e,2),ellglobalred(e)[1]])")
    v.check("small_curve",ver.strip()=="[-2, 37]",ver.strip())
    for g in range(1,257):
        M=2**24*g**7
        th=2**12*g**5
        v.check("degree",16*(g+6)<=M and
                g*(g+7)*2684354560*g**10<=th*M,[g,M,th])
        v.check("transfer",2*g*g+90000*M*(g+7)<=3*M*M,g)
        v.check("constant",10*th*M*M<2**(80*g),g)
    v.plant("norm_ceiling",lambda x:17**256<2**x,1300,1024)
    v.plant("vector_line",lambda n:len(eigenspaces(5,(2,0,0,2)))==n,6,2)
    v.plant("torsion_power",lambda n:4*(44+8*(1301+1+2))<=n,50000,40000)
    return dict(hist=sizes,single=len(norms),multi=70)



@suite
def window_kummer(v):
    """Irreducible p-actions, Kummer vectors and the two determinant costs."""
    for p in range(5,4097,2):
        A=(p-1)*p*p+p*(p-1)//2
        B=A+p-1
        v.check("strict_gap", (p*p-2*p)*(p+1)<A<B<=(p*p-p)*(p+1),p)
        if p>=17:
            m=p//8
            v.check("underweight",(m-1)*(p*p+p)<m*(p*p-2*p-1),[m,p])
    for p in (65537,131071,1048583,2**61-1):
        v.check("finite_error",1024*p*2**10<=(p*p-1)*709,p)
        # Here log(2) > 709/1024.
        for d in [1,2,16,65536]:
            if p<=65536*d:
                continue
            v.check("large_case",960*3*d*d<=p**4,[p,d])
    total=0
    for p in (3,5,7,11):
        a=next(u for u in range(1,p) if pow(u,(p-1)//2,p)!=1)
        R=lambda x,y:(a*y%p,x%p)
        for x,y in product(range(p),repeat=2):
            if not (x or y):
                continue
            r,t=R(x,y)
            v.check("nonsplit",rank_mod([[x,r],[y,t]],p)==2,[p,a,x,y])
            # In F_p^2 tensor F_p^2 take the graph of multiplication by sqrt(a).
            # The actual lattice is its inverse image mod p in Z_p^4.
            W=[[1,0,0,1],[0,1,a,0]]
            for u,w in product(range(p),repeat=2):
                z=[u*x,u*y,w*x,w*y]
                inside=rank_mod(W+[z],p)==2
                v.check("pure_kummer",inside==(u==w==0),[p,x,y,u,w])
                total+=1
        for m in range(1,9):
            for s in range(m+1):
                G=[Q(1,p)]*s+[Q(1)]*(m-s)
                rows=[1]*s+[p]*(m-s)
                v.check("degree",prod(G)==Q(1,p**s),[m,s,p])
                v.check("restricted_det",prod(r*r/x for x,r in zip(G,rows))==
                        p**(2*m-s),[m,s,p])
                v.check("cost",min(r*r/x for x,r in zip(G,rows))**m <= p**(2*m-s),
                        [m,s,p])
                for e in [1,2,3,4]:
                    n=2*p*e
                    for shift in range(5):
                        uu=[(3*j+shift)*(p if j<s else 1) for j in range(m)]
                        z=[(-1)**j*j for j in range(m)]
                        u=[x+h*n for x,h in zip(uu,z)]
                        v.check("phase_collapse",all(n//gcd(n,x*r)<=2*e
                                for x,r in zip(u,rows)),[m,s,p,e,shift])
    v.plant("kummer_row",lambda row:sum(a*b for a,b in zip(row,[5,1]))%5==0,
            [1,5],[1,1])
    return dict(windows=len(range(5,4097,2)),tensors=total,determinant_m=8)


if __name__ == "__main__":
    main()
