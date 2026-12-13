#!/usr/bin/env python3
"""Pinned, offline, exact finite checks for the H.1 and three exports audit.

From the SI root, pass --src PATH_TO_OPENAI_MATH_CHECKOUT. The archive and
port travel as regular files at the same relative paths. Optional --si PATH
compares all the members and port with SI working bytes and the SI commit.
Every invocation checks the real sources. Optional --checkpoint PATH stores
completed finite suites as append-only JSONL in trusted private scratch.
A new checker hash starts a new series. Mutations always run on a fresh pass.
No finite check decides any infinite theorem or the correctness of references.
"""

import argparse
import hashlib
import itertools as it
import json
import math
import os
from fractions import Fraction as F
from pathlib import Path
import subprocess
import tarfile

PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
SI = "9ddbdb8c5915b0c261694640097921b8232fb274"
TAR = "attacks/wave-15r/statements_only.tar"
PORT = "attacks/lean_direct/DirectArrow_W20_ZP_OrbitPort_cghart.lean"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
MEMBERS_SHA = "e584e2f85b0fcb85d06b12b16f4cc759c20c969e8f41f4b84f610de9f8168a21"
PORT_SHA = "f50780c563666dbb5761d75e76158200e605fb0079eef80af9006836cefe5699"
TEX = {
    "C": ("preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex",
          1725, "cec25fbb8b544ac480f825ecb022b84359295c1e5a9f9f9bbfd8794d1ff8289c"),
    "H": ("preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex",
          16844, "d64a5cd89ef50873c2619a3e85d5bc05fe3cc1f5b1ad7ab1a95e39b751949f9c"),
    "L": ("preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex",
          7696, "dd6de4c3a95a5da486217122971425c2b0197d088c560a6e9a50491f53c12ab4"),
    "M": ("preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex",
          10231, "b0c0509595cf158f7e3b9b899a7c7e4a90856951845668f02911aaa53deb5bfd"),
    "O": ("preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex",
          1706, "8926d8010bab95f3323a47235a1eb4ebc5da514a67d92d0773b35387dfb0a6ca"),
    "P": ("preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex",
          13705, "468e894c7680fa9ad403f9ec79f5a1a415cb226aeb391cfb5befaafb0802c83b"),
    "R": ("preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex",
          11823, "7231eac3da04b6f8792231b635667fc9b011441e90845778a89990e4068f2916"),
    "S": ("preprints/Schanuels-conjecture-December-11-2026/build/main.tex",
          1877, "218a8c9d38e1e45471a53dfa1a6af6c65a326044dfc7270b7ccad92f01df1339"),
    "T": ("preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex",
          8156, "e2535996d9b9d318fd527f56fff8e0480a20027220c37a196bc02f98a44dee23"),
    "V": ("preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex",
          9427, "b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a"),
    "W": ("preprints/The-abc-conjecture-December-11-2026/build/main.tex",
          7129, "107a60261f60a2e39ff4b4d6e007b571ad4a49a0401e7a17bc237d619539a4a7"),
    "Z": ("preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex",
          13307, "d132cbdcd0be7d46453df83af863bb00282213320b7e5099ba5ffe8cd5500b12"),
}


def digest(b):
    return hashlib.sha256(b).hexdigest()


def need(condition, msg):
    if not condition:
        raise ValueError(msg)


def git(root, *args):
    return subprocess.check_output(
        ["git", "-C", str(root), *args], env=dict(os.environ, GIT_NO_LAZY_FETCH="1")
    )


def sources(a):
    need(git(a.src, "rev-parse", "HEAD").decode().strip() == PIN, "external commit")
    for tag, (path, lines, sha) in TEX.items():
        b = (a.src / path).read_bytes()
        need(digest(b) == sha and len(b.splitlines()) == lines, "TeX pin " + tag)
        need(b == git(a.src, "show", PIN + ":" + path), "Git mismatch " + tag)
    need(a.tar.stat().st_size == 346624 and digest(a.tar.read_bytes()) == TAR_SHA, "tar pin")
    files = {}
    with tarfile.open(a.tar, "r:") as tf:
        for e in tf:
            if e.isdir():
                continue
            need(e.isfile() and e.name not in files and e.name.endswith(".lean"), "member type")
            need(Path(e.name).parent == Path("statements_only"), "member path")
            files[e.name] = tf.extractfile(e).read()
    manifest = "".join(f"{k} {digest(b)}\n" for k, b in sorted(files.items()))
    need(len(files) == 41 and digest(manifest.encode()) == MEMBERS_SHA, "41 members")
    need(digest(a.port.read_bytes()) == PORT_SHA, "Lean port pin")
    if a.si:
        for k, b in [("statements_only/" + k, v) for k, v in files.items()] + [(PORT, a.port.read_bytes())]:
            need((a.si / k).read_bytes() == b == git(a.si, "show", SI + ":" + k), "SI " + k)
    print("sources", PIN, "TeX", len(TEX), "archive", len(files), "port OK", "SI checked" if a.si else "")


class Checks:
    def __init__(self):
        self.ok = 0
        self.rejected = []

    def test(self, condition, label):
        need(condition, "reference failed " + label)
        self.ok += 1

    def mutation(self, name, valid, altered, rule):
        self.test(rule(valid), name)
        need(not rule(altered), "mutant accepted " + name)
        self.rejected.append(name)


def transpose(A):
    return [list(v) for v in zip(*A)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mul(A, B):
    return [[dot(row, col) for col in transpose(B)] for row in A]


def act(A, x):
    return [dot(r, x) for r in A]


def add(A, B, sign=1):
    return [[a+sign*b for a, b in zip(u, v, strict=True)] for u, v in zip(A, B, strict=True)]


def scale(s, A):
    return [[s*x for x in r] for r in A]


def comm(A, B):
    return add(mul(A, B), mul(B, A), -1)


def block(A, B, C, D):
    return [a+b for a, b in zip(A+C, B+D, strict=True)]


def determinant(A):
    if not A:
        return 1
    return sum((-1)**j*x*determinant([u[:j]+u[j+1:] for u in A[1:]])
               for j, x in enumerate(A[0]) if x)


def rank(A):
    B = [[F(x) for x in row] for row in A]
    k = 0
    for j in range(len(B[0])):
        i = next((i for i in range(k, len(B)) if B[i][j]), None)
        if i is None:
            continue
        B[i], B[k] = B[k], B[i]
        for i in range(k+1, len(B)):
            q = B[i][j]/B[k][j]
            B[i] = [x-q*y for x, y in zip(B[i], B[k])]
        k += 1
    return k


I = [[1, 0], [0, 1]]
Z = [[0, 0], [0, 0]]
J = [[0, -1], [1, 0]]


def frames(c):
    # H:13583-13682,14640-14718,15017-15039. No commutativity assumed.
    A = [[1, 2], [1, 3]]
    B = [[1, 2], [0, 1]]
    for V in (B, Z, [[3, -2], [-1, 1]], [[2, 4], [1, 2]]):
        up = block(I, A, Z, I)
        low = block(I, Z, scale(-1, V), I)
        U = mul(mul(up, low), mul(up, block(Z, scale(-1, I), I, Z)))
        AV, VA = mul(A, V), mul(V, A)
        form = block(add(scale(2, A), mul(AV, A), -1), add(AV, I, -1), add(I, VA, -1), V)
        c.test(U == form and determinant(U) == 1, "doubled loop")
        if AV == I:
            c.test(U == block(A, Z, Z, V), "inverse limit")
        if V == B:
            wrong = block(add(scale(2, A), mul(AV, A), -1), add(AV, I, -1), add(I, AV, -1), V)
            c.mutation("commute-AB", form, wrong, lambda X: X == U)
            c.mutation("drop-loop-swap-sign", 1, -1, lambda s: U == mul(mul(up, low), mul(up, block(Z, scale(-s, I), I, Z))))
    diag = [[1, 0], [0, 10]]
    c.mutation("projective-index", 10240, 10, lambda n: n == abs(determinant(scale(32, diag))))
    c.mutation("duplicate-column", I, [[1, 1], [0, 0]], lambda X: rank(X) == 2)
    for a, b, w in it.product((1, 2, 4, 32), (3, 10, 80, 320), range(1, 7)):
        N = 2**w
        sizes = [sum(t*i % N == 0 for i in range(N)) for t in (a, b)]
        c.test(math.prod(sizes) == math.gcd(a, N)*math.gcd(b, N) <= a*b, "Smith kernel")
    c.mutation("kernel-equals-determinant", 2, 10, lambda n: n == sum(10*j % 16 == 0 for j in range(16)))
    # A third line meets both coordinate lines in zero. Conjugate queries are independent.
    c.mutation("oblique-distributivity", 0, 1, lambda s: s == sum(2-rank([u, [1, 1]]) for u in I))
    c.mutation("dependent-conjugate-query", -1, 1, lambda sign: determinant([[1, 1], [1, sign]]) != 0)
    # Singular first-order arc, spectator mismatch, moment escape and vanishing thermal width.
    t = F(1, 64)
    c.mutation("double-zero-at-puncture", 1, 0, lambda a: abs(t*a+t*t) >= t/2)
    c.mutation("unmatched-spectator", 5, 6, lambda b: 3**2+5**2-b**2 == 3**2)
    c.mutation("lost-second-moment", 1, 0, lambda b: F(1, 101**2)*101**2 == b)
    c.mutation("temperature-free-distance", F(1, 37**2), 1, lambda q: q == F(1, 37)**2)
    c.mutation("unbounded-frame", 1, 64, lambda m: max(abs(x) for row in [[1, m], [0, 1]] for x in row) <= 2)
    # D1. The identity is the original marked map. Appended sign columns have no such provenance.
    for d in range(2, 9):
        unit = [[int(i == j) for i in range(d)] for j in range(d)]
        signs = [[1, *row] for row in it.product((-1, 1), repeat=d-1)]
        R = transpose(unit+signs)
        m = len(signs)
        lift = [F(int(i == 0), m+1) for i in range(d)]+[F(1, m+1)]*m
        c.test(mul(R, transpose(R)) == scale(m+1, unit), "signed tight frame")
        c.test(act(R, lift) == unit[0] and max(lift)*sum(map(abs, R[0])) == 1, "sharp real lift")
        if d == 2:
            c.mutation("transfer-padding-price", 1, max(lift), lambda cost: cost >= max(act(R, lift)))
            c.mutation("rational-lift-as-integral", unit[0]+[0]*m, lift,
                       lambda v: act(R, v) == unit[0] and all(x.denominator == 1 for x in v))
    # Elliptic periods iY. The self-dual squared norm has eigenvalues 1/Y and Y.
    for y in (1, 4, 16, 256, 4096):
        gram = [[F(1, y), 0], [0, y]]
        c.test(determinant(gram) == 1 and gram[1][1]/gram[0][0] == y*y, "singular cusp")
    c.mutation("det-one-uniformly-conditioned", 4096**2, 1, lambda z: z >= gram[1][1]/gram[0][0])
    # g=(1+2^w) mod 2^(2w) is a unit but takes the lower word into the upper word.
    for w in range(1, 13):
        m = 2**w
        choices = {((1+m)*u//m) % m for u in range(m)}
        c.test(len(choices) == m and math.gcd(1+m, m*m) == 1, "unbounded carry")
    c.mutation("arbitrary-level-readout", 4096, 2, lambda K: K >= len(choices))


def thermal(c):
    # H:10339-10518. Character differences recover multiplicities of the SL2 strings.
    for B in range(1, 17):
        weights = [math.comb(2*B, B+s) for s in range(B+1)]+[0]
        multiplicity = [weights[s]-weights[s+2] if s+2 < len(weights) else weights[s]
                        for s in range(B+1)]
        dim = sum((s+1)*m for s, m in enumerate(multiplicity))
        first = sum((s+1)*s*m for s, m in enumerate(multiplicity))
        c.test(dim == 4**B and first**2 <= 2*B*dim**2, "mean highest weight")
        c.test(4*sum(s*s*w for s, w in enumerate(weights)) == B*dim, "binomial second moment")
    columns = [[1, 0], [0, 1], [1, 0], [1, 1]]
    bases = [(i, j) for i, j in it.combinations(range(4), 2) if determinant([columns[i], columns[j]])]
    c.mutation("parallel-targets-as-basis", bases, bases+[(0, 2)],
               lambda choices: all(determinant([columns[i], columns[j]]) for i, j in choices))
    for x, y, h, delta, price in it.product(range(-3, 4), range(-3, 4), (1, 3), (-2, 2), (0, 1, 5)):
        values = [price, delta*y, price+h*x, delta*y+h*x]
        actual = max(values[i]+values[j]-price for i, j in bases)
        normal = 2*h*max(x, 0)+delta*y
        c.test(actual-normal == max(0, delta*y-h*abs(x)-price), "scored exterior maximum")
    c.mutation("lose-degree-penalty", 3, 0, lambda p: max(0, 5-2-p) == 0)
    for data in it.product(range(4), repeat=4):
        first, second, fourth = [sum(x**e for x in data) for e in (1, 2, 4)]
        c.test(second**3 <= first**2*fourth, "moment interpolation")
    # Rational annulus energy divided by pi, differentiated with respect to log inner radius.
    for width, distance in it.product(range(1, 16), range(1, 8)):
        h = F(1, 17)
        secant = (F(distance**2, 1)/(width-h)-F(distance**2, width))/h
        c.test(F(distance, width)**2 < secant < (distance/(width-h))**2, "annulus derivative")
    c.mutation("wrong-inner-radius-sign", 1, -1, lambda s: s*F(3, 2)**2 > 0)
    # F.15 on dyadic k=2^(2ab), beta=1/b. Log units below are base 2.
    for a, b in it.product(range(1, 10), range(2, 8)):
        logk, logK, logcost = 2*a*b, a*(b-1), 2**(2*a)
        c.test(F(logK, logk) == (1-F(1, b))/2, "dyadic log fraction")
        c.test(F(4+2*logK+logcost, 2**(2*a)) <= 5, "annulus barrier cost")
        c.test(F(logK, logk*8**2*2) == (1-F(1, b))/256, "signal conversion")
    c.mutation("lost-square-in-eta", 256, 32, lambda d: F(3, 7*d) == F(3, 14)/8**2/2)
    c.mutation("beta-endpoint", F(9, 10), 1, lambda beta: (1-beta)/256 > 0)
    c.mutation("lost-crossing-copy", 8, 4, lambda m: m == 2*2*2)
    for K in (2, 4, 8, 16, 32):
        freqs = [-K//2, K//2]+2*list(range(-K//2+1, K//2))
        good = lambda a: all(sum(i % K == j for i in a) == 2 for j in range(K))
        c.test(good(freqs) and sum(freqs) == 0, "doubled ghost")
        if K == 4:
            c.mutation("lost-Nyquist-copy", freqs, freqs[1:], good)
        for j in range(K):
            e = F(1, 3*K)
            y, yr = F(j, K)+e, F(K-1-j, K)+e
            c.test((y-yr)/2 + F(K-1, 2*K) == F(j, K), "reflection")
            for m in freqs:
                c.test(K*abs(m)*2*F(1, 4*K*K) <= F(1, 4), "frequency")
    # H:14560-14638,15810-15865,15948-15964. Exact hinge integrals.
    for h, x in it.product([F(i, 8) for i in range(9)], [F(i, 4) for i in range(-12, 13)]):
        grid = [F(i, 8) for i in range(-24, 25)]
        c.test(max(min(h*v, x-(1-h)*v) for v in grid) == h*x, "harmonic mesh")
        c.test(max(min(v, x-v) for v in grid) == x/2, "midpoint mesh")
        if h:
            b = F(1, 16)
            X = h*x+(1-h)*b*(1 if x >= 0 else -1)
            area = sum(max(s*X-(1-h)*b, 0)**2/(2*h) for s in (-1, 1))
            c.test(2*h*area == (h*x)**2, "two directed triangles")
    c.mutation("single-h-in-variance", 2, 1, lambda e: F(1, 4)**e*16 == (F(1, 4)*4)**2)
    c.mutation("drop-harmonic-shift", F(1, 4), 1, lambda h: h*8 == min(2, 8-6))
    cost = lambda n, e: F(1, n-1) + (n**2+F(n, n-1))/(n**e-1)
    c.mutation("small-rectangle", 3, 2, lambda e: cost(1000, e) < F(1, 100))
    c.mutation("zero-margin-window", F(3, 4), F(5, 8), lambda beta: 1+F(1, 4)-2*beta < 0)
    # A fair two-pattern law. No simultaneous success, unbounded success on both.
    patterns = [[(n+i) % 2 for n in range(64)] for i in range(2)]
    c.mutation("all-levels-required", False, True, lambda a: a == any(all(p) for p in patterns))
    c.test(all(all(sum(p[n:n+2]) for n in range(63)) for p in patterns), "tail successes")
    # Every fixed n eventually wins. At every B the (B+1)-st coordinate loses.
    fixed = [all(n <= B for B in range(n, 129)) for n in range(1, 65)]
    bad_tail = [any(n > B for n in range(1, B+2)) for B in range(1, 65)]
    c.test(all(fixed) and all(bad_tail), "nonuniform replica thresholds")
    c.mutation("exchange-B-and-n", False, True, lambda v: v == any(not x for x in bad_tail))
    # H:16128-16241. Balanced flags, full recovery and Fourier alias separation.
    for p, q in it.product(range(2, 13), range(2, 5)):
        counts = [p//q + (i < p % q) for i in range(q)]
        words = math.factorial(p)//math.prod(math.factorial(i) for i in counts)
        c.test(words <= q**p <= words*(p+1)**q, "multinomial sandwich")
    c.mutation("forget-flag-words", 90, 1, lambda n: n == sum(1 for w in it.product(range(3), repeat=6)
                                                       if all(w.count(i) == 2 for i in range(3))))
    c.mutation("recover-q-leg-too", F(1, 2), 0, lambda residual: F(31, 2)-F(30, 2) == residual)
    c.mutation("linear-alias-grid", 2, 1, lambda e: 41**e > 2*9*41)
    for p in (16, 32, 64):
        order = p*p
        for target in (-3*p, 0, 3*p):
            # The root-of-unity average is reduction modulo x^order - 1.
            # At the second radius take radius ratio 1/2 for an exact geometric bound.
            aliases = [j for j in range(-4*p, target+3*order+1) if (j-target) % order == 0]
            c.test(aliases == [target+i*order for i in range(4)], "no negative aliases")
            c.test(sum(F(1, 2**(j-target)) for j in aliases[1:]) < F(1, 2**order-1), "positive aliases")
    # Estimate the first annulus boundary factor 4/|q| from below.
    c.mutation("wrong-barrier-numerator", 8, 4, lambda a: F(a, 4)**2 > 1+F(1, 16))
    # H:16021-16045. Each of the four lifts has weight 1/(2d_K), not 1/d_K.
    for d in (2, 4, 10, 16):
        c.test((d//2)*4*F(1, 2*d) == 1, "place normalization")
        for j in range(1, d+1):
            c.test(j*F(1, 2*d) == F(j, d)/2, "retained mass")
    c.mutation("double-packet-weight", F(1, 8), F(1, 4), lambda w: 2*4*w == 1)
    # cosh x <= exp(x^2/2) coefficientwise, as used in the bridge.
    for i in range(21):
        c.test(math.factorial(2*i) >= 2**i*math.factorial(i), "cosh coefficients")
    c.mutation("half-gaussian-coefficient", F(1, 2), F(1, 4), lambda b: b >= F(1, math.factorial(2)))



def deriv(f, p, direction=-1):
    """Sparse polynomials on the last two Witt coordinates."""
    out = {}
    for (i, j), b in f.items():
        for e, v in (((i-1, j), b*i), ((i+p-1, j-1), direction*b*j)):
            if v % p:
                out[e] = (out.get(e, 0)+v) % p
    return {k: v for k, v in out.items() if v}


def iterate(f, p, count, sign=-1):
    for _ in range(count):
        f = deriv(f, p, sign)
    return f


def dy(f, p):
    return {(i, j-1): b*j % p for (i, j), b in f.items() if j*b % p}


def wdet(f, d, p):
    """Determinant of the D^i rows in F_p[x], by exterior multiplication."""
    layer = {0: {0: 1}}
    for _ in range(d+1):
        nxt = {}
        for mask, poly in layer.items():
            for (i, j), v in f.items():
                if mask & (1 << j):
                    continue
                sign = (-1)**((mask >> j).bit_count())
                acc = nxt.setdefault(mask | (1 << j), {})
                for e, u in poly.items():
                    acc[e+i] = (acc.get(e+i, 0)+sign*u*v) % p
        layer = nxt
        f = deriv(f, p)
    return {k: v for k, v in layer.get((1 << (d+1))-1, {}).items() if v}


def witt(c):
    for p in (2, 3, 5, 7):
        for i, j in it.product(range(2*p+1), repeat=2):
            f = {(i, j): 1}
            c.test(iterate(f, p, p) == dy(f, p), "restricted power D^p")
        for d in range(p):
            f = {(j+1, j): (j % (p-1))+1 for j in range(d+1)}
            f[0, d] = 1
            h = wdet(f, d, p)
            c.test(bool(h), "nonconstant Wronskian")
            # Specializing a minor may kill it. Column replacement must still be exact.
            for x, y in ((0, 0), (0, 1), (1, 1), (2, 3)):
                rows = []
                for j in range(d+1):
                    row = [0]*(d+1)
                    for (u, v), a in iterate(f, p, j).items():
                        row[v] = (row[v]+a*pow(x, u, p)) % p
                    row[0] = dot(row, [pow(y, i, p) for i in range(d+1)]) % p
                    rows.append(row)
                c.test(determinant(rows) % p == sum(v*pow(x, i, p) for i, v in h.items()) % p, "column")
        c.test(not wdet({(0, p): 1}, p, p), "inseparability threshold")
        # V:6429-6474 and V:7079-7162
        for i, j in it.product(range(1, 6), repeat=2):
            c.test(p**j*i*p**i + p**i*j*p**j == (i+j)*p**(i+j), "weighted energy")
        for m in range(1, 8):
            for nu in range(1, m+1):
                for length in range(nu, m+1):
                    used = 2*nu-1+m-length
                    c.test(nu*(m+1)-length-used == (nu-1)*(m-1) >= 0, "translation ideal")
                    c.test(2*nu-1+length-nu <= 2*length-1, "inverse poles")
            c.test(sum((2*i-1+1)*p**i for i in range(1, m+1)) <= 4*sum(i*p**i for i in range(1, m+1)), "pole budget")
        for i in range(1, 21):
            exponent = sum(i // p**j for j in range(1, i+1))
            c.test(exponent < i, "factorial valuations")
    Y = {(0, 1): 1}
    c.mutation("Witt-wrong-sign", -1, 1, lambda s: iterate(Y, 5, 5, s) == dy(Y, 5))
    c.mutation("ordinary-derivative", -1, 0, lambda s: iterate(Y, 2, 2, s) == dy(Y, 2))
    c.mutation("Witt-one-too-few", 3, 2, lambda n: iterate(Y, 3, n) == dy(Y, 3))
    c.mutation("p-inclusive-degree", 4, 5, lambda d: bool(wdet({(0, d): 1}, d, 5)))
    c.mutation("wrong-index-cost", F(1, 7), 1, lambda cost: 1-3*cost >= F(1, 2))
    c.mutation("skip-nilpotence-slot", 4, 3, lambda m1: m1-1 >= 2*1-1+3-1)
    c.mutation("extract-without-spare", 4, 3, lambda mult: mult*25-3*24 >= 25)
    c.mutation("non-strict-specialization", 13, 12, lambda degree: degree > max(3*4, 2*4))
    # Dirichlet(1,...,1) moments computed by the simplex factorial formula.
    for m, n in it.product(range(1, 8), range(1, 5)):
        N = n*m+1
        w = [F(1, j) for j in range(1, m+1)]
        H = sum(w)
        M = 3*N/H
        mean = M*H/N
        second = sum((1+(i == j))*a*b for i, a in enumerate(w) for j, b in enumerate(w))
        variance = M**2*second/(N*(N+1))-mean**2
        c.test(mean == 3 and variance == M**2*(dot(w, w)-H**2/N)/(N*(N+1)) > 0, "simplex")
    c.mutation("lost-slack-coordinate", 7, 6, lambda N: F(21, N) == 3)


def zp(c):
    # Rank model of the projection kernel at a common lift, including vertical directions.
    V = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1], [0, 1, -1]]
    drop = lambda vs: rank(vs)-rank([v[:2] for v in vs])
    for u in range(1, 1 << len(V)):
        A = [v for i, v in enumerate(V) if u >> i & 1]
        for b in V:
            c.test(0 <= drop(A) <= drop(A+[b]), "common-lift kernel")
    c.mutation("reverse-kernel", 1, -1, lambda sign: sign*(drop(V)-drop(V[:2])) >= 0)
    c.mutation("different-lifts", V[0], V[2], lambda a: drop([a]) <= drop(V[:2]))
    # The lower bound after summing all slot inequalities minus the upper bound.
    for t in range(5):
        for gaps in it.product(range(-1, 3), repeat=t+1):
            for loss in range(t+1):
                c.test(sum(z+1 for z in gaps)-sum(gaps)-loss >= 1, "all slots")
    c.mutation("one-fibre-short", 5, 4, lambda m: m-4 > 0)
    c.mutation("nonstrict-defect", 1, 0, lambda gain: 3*gain-2 > 0)
    c.mutation("reuse-one-very-general-point", [[1, 0], [0, 1]], [[1, 0], [1, 0]], lambda A: rank(A) == 2)
    for n, d in it.product(range(1, 10), range(1, 10)):
        h = math.comb(n+d, n)
        c.test((n+1)*(h-1)+2 < 2*h*h+1, "power comparison")
    # A conic y=x^2 in the chart [1:x:y]. Five independent evaluations cut it in degree two.
    ver = lambda x, y: [1, x, y, x*x, x*y, y*y]
    A = [ver(i, i*i) for i in range(-2, 3)]
    c.test(rank(A) == 5, "conic")
    for x, y in it.product(range(-4, 5), range(-2, 18)):
        c.test((rank(A+[ver(x, y)]) == 5) == (y == x*x), "Veronese separation")
    c.mutation("underfilled-tuple", A, A[:-1], lambda B: rank(B+[ver(4, 16)]) == rank(B))
    c.mutation("overfilled-tuple", A, A+[ver(0, 1)], lambda B: rank(B+[ver(1, 0)]) > rank(B))
    c.mutation("forgot-tag-factor", 14, 13, lambda r: r == 4+(4-1)*3+1)
    c.mutation("union-single-separator", [1, 0, -2], [0, 1, 0], lambda f: f[1] == 0 and 2*f[0]+f[2] == 0)
    # Crowding of two conjugates forces the degree-two and not a linear rational cut.
    for N, M, Q, H in it.product(range(1, 5), repeat=4):
        A = 2**(Q+2*Q*H)
        L = math.comb(N+M, N)**(N+1)
        J0 = Q*Q*(2*A+1)**(Q+1)
        c.test(2**Q*3**(Q*H) <= A and J0 >= Q*(2*A+1)**(Q+1), "Chow enumeration")
        c.test(all(math.comb(N+d, N)**(k+1) <= L for d in range(1, M+1) for k in range(N+1)), "Chow size")
    c.mutation("lost-Chow-block", 3, 2, lambda b: 6**b >= math.comb(2+2, 2)**3)
    c.mutation("degree-height-confusion", 1000, 1, lambda ht_exp: ht_exp >= max(abs(x) for x in (1, 1000)))



def tensor_action(A):
    return [[A[i][k]*(j == l)+(i == k)*A[j][l] for k, l in it.product(range(2), repeat=2)]
            for i, j in it.product(range(2), repeat=2)]


def levi(c):
    # C:664-701. Work with an unnormalized u and divide each pairing by <u,u>.
    Z0 = scale(F(1, 2), J)
    for a, b in it.product(range(-2, 3), repeat=2):
        v0 = [[a, b], [b, -a]]
        for action, vectors, radius in ((lambda A: A, ([1, 0], [2, 3]), F(1, 2)),
                                        (tensor_action, ([1, -2, 3, 4], [3, 1, 1, 2]), 1)):
            v, z = action(v0), action(Z0)
            jv = comm(z, v)
            c.test(comm(z, jv) == scale(-1, v), "complex tangent structure")
            c.test(comm(v, comm(v, z)) == comm(jv, v), "geodesic double bracket")
            for u in vectors:
                norm = dot(u, u)
                zu = act(z, u)
                means, residuals, squares = [], [], []
                for w in (v, jv):
                    wu = act(w, u)
                    E = F(dot(wu, u), norm)
                    R = [x-E*y for x, y in zip(wu, u)]
                    sq = F(dot(wu, wu), norm)
                    g1 = -2*dot(wu, u)
                    g2 = 4*dot(act(w, wu), u)
                    # Differentiate log(g)/2 from the first two nonconstant terms of g.
                    hess = F(g2*norm-g1*g1, 2*norm**2)
                    c.test(hess == 2*F(dot(R, R), norm) == 2*(sq-E*E), "log norm curvature")
                    means.append(E)
                    residuals.append(R)
                    squares.append(sq)
                c.test(means[1] == -2*dot(residuals[0], zu)/norm, "Kahler mean")
                D = 2*sum(F(dot(w, w), norm) for w in residuals)
                c.test((1+4*radius**2)*D >= 2*sum(squares), "two-direction Levi")
    v = [[1, 1], [1, -1]]
    jv, u = comm(Z0, v), [1, 0]
    c.mutation("reverse-J", -2, 2, lambda s: dot(act(jv, u), u) == s*dot(act(v, u), act(Z0, u)))
    c.mutation("lost-factor-two", 2, 1, lambda s: s*dot(act(Z0, u), act(v, u)) == -dot(act(jv, u), u))
    c.mutation("wrong-double-bracket", comm(jv, v), comm(v, jv), lambda B: B == comm(v, comm(v, Z0)))
    c.mutation("one-real-Hessian", 2, 0, lambda D: D >= dot(act([[1, 0], [0, -1]], u), u)**2)
    # Solovay-Kitaev corrections in SL2. Exact elementary commutator with perturbed letters.
    def residual(t, perturb):
        x, y = t+perturb, t-2*perturb
        upper = lambda h: [[1, h], [0, 1]]
        lower = lambda h: [[1, 0], [h, 1]]
        product = mul(mul(upper(x), lower(y)), mul(upper(-x), lower(-y)))
        err = add(product, [[1+t*t, 0], [0, 1-t*t]], -1)
        return max(abs(e) for row in err for e in row)
    for i in range(4, 24):
        t = F(1, 2**i)
        c.test(residual(t, t*t) <= 4*t**3, "commutator cubic error")
    t = F(1, 128)
    c.mutation("coarse-letter-precision", t*t, t, lambda h: residual(t, h) <= 4*t**3)


def collar(c):
    # Rank two, reduced imaginary parts Y and integral positive Fourier indices.
    for a, d in ((1, 1), (2, 8), (4, 25), (4, 1000)):
        for b in range(-a//2, a//2+1):
            if 4*b*b > a*d:
                continue
            detY = a*d-b*b
            for i, j, k in it.product(range(4), range(-3, 4), range(4)):
                detT = i*k-j*j
                if detT < 0:
                    continue
                trace = i*a+2*j*b+k*d
                c.test(2*trace >= i*a+k*d, "PSD trace")
                if not k:
                    c.test(j == 0, "zero mixed block")
                if detT:
                    c.test(2*trace >= d, "positive Fourier decay")
            for r, s in it.product(range(-3, 4), repeat=2):
                if r or s:
                    c.test(2*d*(d*r*r-2*b*r*s+a*s*s) >= detY, "short period")
    c.mutation("singular-cusp-term", [[1, 0], [0, 1]], [[1, 0], [0, 0]],
               lambda T: T[0][0]+100*T[1][1] >= 50)
    c.mutation("ignore-cross-block", [[1, 0], [0, 0]], [[1, 1], [1, 0]], lambda T: determinant(T) >= 0)
    c.mutation("shortest-length-reversal", F(1, 256), 256, lambda value: value == F(1, 16**2))
    for m in (2, 4, 8, 16, 256):
        # Let L=exp(beta n). Convex cutoff pays integral |du|^2 <= C L deg.
        L = m*m
        c.test(F(1, L)**2*L == F(1, L) and F(1, m)**2 == F(1, L), "collar energy and CS")
        c.test(F(m**5, 2**(6*m.bit_length())) < 1, "multiplicity error")
    c.mutation("lost-cutoff-derivative", 2, 1, lambda e: F(1, 64)**e*64 <= F(1, 64))
    c.mutation("injectivity-no-slack", 3, 4, lambda a: 2**(a+2) < 2**6)
    c.mutation("touching-cutoff", 2, 1, lambda T: T+1 < 2*T)
    # C:938-991. Even characteristics closed under half-shift. Truncated log <= argument-1.
    for r in (2, 4, 6, 8):
        for a, b in it.product(range(r), repeat=2):
            c.test(((F(b+a, r)+F(1, 2))*r).denominator == 1, "even characteristic")
        c.test(len({(r*i+a) % (r*r) for i, a in it.product(range(r), repeat=2)}) == r*r, "theta labels")
    c.mutation("odd-theta-level", 4, 3, lambda r: F(r, 2).denominator == 1)
    c.mutation("replace-height-minimum", min, max, lambda op: op(55, 8)+2 <= 8+2)
    for ell in (2, 3, 5, 7):
        for j in range(1, 80):
            v = sum(j//ell**a for a in range(1, j+1))
            c.test(3*j-j-v >= j+1, "Kummer binomial convergence")
        c.test(F(1, ell**3) < F(1, ell**2), "Newton radius")
    c.mutation("dyadic-radius-boundary", 3, 2, lambda e: F(1, 2**e) < F(1, 4))
    c.test(all(2**a-sum(2**a//2**j for j in range(1, a+1)) == 1 for a in range(1, 10)), "dyadic threshold")
    for N, D, t in it.product(range(1, 8), (8, 32, 65), (2, 3, 4)):
        q, P = t**N, t*D//4
        d = math.comb(N+D-1, N)
        c.test(2*math.comb(N+P-1, N) <= q*d, "Taylor rank")
    c.mutation("lost-good-row-fraction", 8, 16, lambda P: 2*math.comb(P+1, 2) <= 4*math.comb(9, 2))
    c.mutation("single-embedding", F(1, 6), F(1, 300), lambda mass: mass >= F(1, 2*3))
    c.mutation("drop-majority", F(3, 4), F(2, 3), lambda avg: (avg-F(1, 2))*2 >= F(1, 2))


def torsion(c):
    # Integral anti-symplectic involutions, including a nonsplit lattice at 2.
    for g in (1, 2):
        for p, a in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2)):
            n = p**a
            for b in (0, 1):
                signs = [0, 0]
                primitive = 0
                for v in it.product(range(n), repeat=2*g):
                    cv = tuple(x+b*y for x, y in zip(v[:g], v[g:])) + tuple(-y for y in v[g:])
                    primitive += int(any(x % p for x in v))
                    for i, s in enumerate((1, -1)):
                        signs[i] += int(all((x-s*y) % n == 0 for x, y in zip(cv, v)))
                    order = lambda vec: n//math.gcd(n, *vec)
                    parts = (order([x+s*y for x, y in zip(v, cv)]) for s in (1, -1))
                    c.test(max(parts)*math.gcd(2, n) >= order(v), "primary sign extraction")
                c.test(primitive == n**(2*g)-(n//p)**(2*g), "primitive vectors")
                c.test(max(signs) <= (math.gcd(p, 2)*n)**g, "integral sign kernel")
    c.mutation("omit-dyadic-loss", 2, 1, lambda factor: sum((2*y) % 8 == 0 for x, y in it.product(range(8), repeat=2)) <= 8*factor)
    c.mutation("omit-field-conjugate", 4, 2, lambda degree: degree >= 2*2)
    # Full determinant, fixes e1 mod p^a, contains the principal kernel, misses SL2 mod p.
    for p, a in ((2, 2), (3, 2), (5, 1), (7, 1)):
        n = p**a
        units = [i for i in range(n) if math.gcd(i, n) == 1]
        subgroup = [[[1, x], [0, y]] for x, y in it.product(range(n), units)]
        c.test({determinant(A) % n for A in subgroup} == set(units), "full determinant")
        c.test(all(act(A, [1, 0]) == [1, 0] for A in subgroup), "primitive fixed")
        c.test(not any(A[1][0] % p == 1 for A in subgroup), "missing lower transvection")
    c.mutation("normalizer-implies-residual", False, True, lambda flag: flag == ([[1, 0], [1, 1]] in subgroup))
    c.mutation("elliptic-j-integral", F(2048, 3), 683, lambda j: j*16*(1-4) == (16*(1-3))**3)


SUITES = (frames, thermal, witt, zp, levi, collar, torsion)


def checkpoint(path, key):
    done = {}
    if path and path.exists():
        for line in path.read_bytes().splitlines():
            try:
                obj = json.loads(line)
                data = obj["data"]
                if data["key"] == key and obj["sha"] == digest(json.dumps(data, sort_keys=True).encode()):
                    done[data["group"]] = data
            except (ValueError, TypeError, KeyError, UnicodeError):
                continue  # Incomplete records cannot mark a suite complete.
    return done


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--src", type=Path, required=True)
    parser.add_argument("--tar", type=Path, default=Path(TAR))
    parser.add_argument("--port", type=Path, default=Path(PORT))
    parser.add_argument("--si", type=Path)
    parser.add_argument("--checkpoint", type=Path)
    args = parser.parse_args()
    sources(args)
    key = digest(Path(__file__).read_bytes())
    done = checkpoint(args.checkpoint, key)
    all_names, total, resumed = [], 0, 0
    for group in SUITES:
        name = group.__name__
        old = name in done
        if old:
            data = done[name]
            resumed += 1
        else:
            c = Checks()
            group(c)
            data = dict(key=key, group=name, tests=c.ok, rejected=c.rejected)
            if args.checkpoint:
                obj = dict(data=data, sha=digest(json.dumps(data, sort_keys=True).encode()))
                with args.checkpoint.open("ab") as stream:
                    stream.write(b"\n"+json.dumps(obj, sort_keys=True).encode()+b"\n")
                    stream.flush()
                    os.fsync(stream.fileno())
        total += data["tests"]
        all_names.extend(data["rejected"])
        print(name, "resumed" if old else "ran", data["tests"], len(data["rejected"]), ",".join(data["rejected"]), flush=True)
    need(len(all_names) == len(set(all_names)) >= 30, "distinct mutation count")
    print("PASS", key, "reference predicates", total, "mutations rejected", len(all_names), "resumed", resumed)


if __name__ == "__main__":
    main()
