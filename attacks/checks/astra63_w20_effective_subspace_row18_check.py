#!/usr/bin/env python3
"""Row 18. Exact finite checks and falsification tests, standard library only.

From the repo run python3 -B attacks/checks/astra63_w20_effective_subspace_row18_check.py
Add --journal PATH (outside the repository) for append-only, input-bound resume.
No theorem prover, solver, cloud API or network. The paper's infinite arguments,
including the use of Vojta, are not certified by these tests.
"""
import argparse
import hashlib
import io
import itertools as it
import json
import math
import os
import tarfile
from fractions import Fraction as Q
from pathlib import Path

RANKS = (2, 3, 4, 5, 6, 8)
TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
SRC = "6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7"
VOJ = "85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd"
EXPECTED = {2: 1, 3: 4, 4: 10, 5: 27, 6: 57, 8: 276}


class Rejected(Exception):
    pass


def need(ok, note):
    if not ok:
        raise Rejected(note)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def inputs(root):
    data = (root / "attacks/wave-15r/statements_only.tar").read_bytes()
    need(sha(data) == TAR, "archive")
    result = []
    with tarfile.open(fileobj=io.BytesIO(data)) as arc:
        need(sum(m.isfile() for m in arc) == 41, "regular count")
        for stem, pin in [("EffectiveSubspace", SRC), ("VojtaConjecture", VOJ)]:
            name = "statements_only/" + stem + ".lean"
            raw = arc.extractfile(name).read()
            need(sha(raw) == pin and raw == (root / "statements_only" / name).read_bytes(), stem)
            result.append(raw.decode())
    return result


def binder(s):
    # Independent literal guards run also on mutants, without the file hash.
    lines = s.splitlines()
    for n, part in [
        (20, "⨆ i : Fin n, w (x i)"), (22, "⨆ i : Fin n, v (x i)"),
        (25, "infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x"),
        (27, "Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)"),
        (29, "affineHeight (Fin.cons 1 l"), (31, "⨆ r : Fin R, formHeight (L r)"),
        (35, "(w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult"),
        (36, "∏ v ∈ T, ∏ i : Fin n, v (L (fF v i) ⬝ᵥ x) / finiteNorm v x"),
        (40, "(∀ w, LinearIndependent K fun i => L (fI w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)"),
        (50, "singleBound (n R d t : ℕ)"),
        (51, "2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))"),
        (61, "∀ (r R n : ℕ) (K : Type) [Field K] [NumberField K]"),
        (62, "(L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)"),
        (63, "(fF : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T fI fF)"),
        (64, "(hx : x ≠ 0)"),
        (65, "leftHandSide L T fI fF x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x)"),
        (66, "singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +"),
        (67, "∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x"),
        (68, "∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)"),
        (73, "ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound"),
        (75, "theorem statement : Statement := sorry"),
    ]:
        need(part in lines[n-1], "binder-" + str(n))


def exponent(r, R, d, n):
    need(r >= 2 and R >= r and d >= 1 and n >= 0, "rank/degree")
    return (16*(r+R+1))**(3*r+70) * (d+1)**7 * (n+1)**6 * ((d+1)*(n+1)).bit_length()**7


def compare_exponent(r, R, d, n, claimed):
    t, j = (d+1)*(n+1), 1
    while t >= 2:
        t //= 2
        j += 1
    check = 1
    for a, e in [(16, 3*r+70), (r+R+1, 3*r+70), (d+1, 7), (n+1, 6), (j, 7)]:
        for _ in range(e):
            check *= a
    need(claimed == check, "literal exponent")
    # 2^E is represented by E. Compare h/E_data = m*2^p with 1 <= m < 2.
    need(2**(7+3*r) > 2*r and claimed > (r+2*R)*(n+1), "one-frame absorption")


def large(e, p, m):
    need(1 <= m < 2, "dyadic mantissa")
    return p > e or (p == e and m > 1)


def product(r, n, d, h, logloss):
    return logloss >= (r + Q(1, n+1))*d*h


def budgets(r):
    total = 0
    for R, d, n in it.product([r, r+1, 2*r+7], [1, 2, 3, 7, 29], [0, 1, 2, 3, 6, 7, 8, 30, 31, 1048576]):
        e = exponent(r, R, d, n)
        compare_exponent(r, R, d, n, e)
        need(large(e, e, Q(3, 2)) and large(e, e+1, 1)
             and not large(e, e, 1) and not large(e, e-1, Q(7, 4)), "strict height")
        h = n+1
        c = (r*h+1)*d
        need(product(r, n, d, h, c) and not product(r, n, d, h, c-Q(1, 10)), "weak product")
        total += 1
    return total


def det(rows):
    """Fraction-free elimination, with pivot sign."""
    a = [list(row) for row in rows]
    n = len(a)
    if n == 0:
        return 1
    d = sig = 1
    for j in range(n-1):
        ix = next((i for i in range(j, n) if a[i][j]), None)
        if ix is None:
            return 0
        if ix != j:
            a[ix], a[j] = a[j], a[ix]
            sig = -sig
        v = a[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                z = v*a[i][k] - a[i][j]*a[j][k]
                need(z % d == 0, "Bareiss")
                a[i][k] = z//d
        d = v
    return sig*a[-1][-1]


def minor(A, rows, cols):
    return det([[A[i][j] for j in cols] for i in rows])


def orient(I, k):
    return (-1)**(sum(I) - k*(k-1)//2)


def exterior(r, k, fault=None):
    # Dense unimodular row frame. Kill every wedge coordinate except the first.
    A = [[min(i, j)+1 for j in range(r)] for i in range(r)]
    need(det(A) == 1, "frame")
    masks = list(it.combinations(range(r), k))
    L = len(masks)
    comp = [tuple(i for i in range(r) if i not in I) for I in masks]
    P = [[minor(A, I, J) for J in masks] for I in masks]
    C = [[orient(I, k)*orient(J, k)*minor(A, Ic, Jc)
          for J, Jc in zip(masks, comp)] for I, Ic in zip(masks, comp)]
    if fault == "unsigned":
        C = [list(map(abs, row)) for row in C]
    if fault == "repeat":
        C[-1] = C[-2]
    if fault == "grow":
        C[0][0] += (r**3)**r
    for i, u in enumerate(C):
        need(sum(a*a for a in u) <= (r**3)**(r-k), "Hadamard equation")
        for j, v in enumerate(P):
            need(sum(a*b for a, b in zip(u, v)) == int(i == j), "dual compound")
    kernel = [(-1)**j * det([row[:j] + row[j+1:] for row in C[1:]]) for j in range(L)]
    if fault == "cofactor":
        kernel[0] += 1
    need(kernel == P[0] or kernel == [-x for x in P[0]], "Plucker line")
    height_sq = sum(x*x for x in kernel)
    need(height_sq <= math.prod(sum(x*x for x in u) for u in C[1:]), "Hadamard kernel")
    # Contract with the first k-1 coordinate covectors and test annihilation.
    y = [0]*(k-1) + [kernel[masks.index(tuple(range(k-1))+(j,))] for j in range(k-1, r)]
    if fault == "zero":
        y = [0]*r
    if fault == "wrong-point":
        y = [0]*(r-1) + [1]
    need(any(y) and max(map(abs, y))**2 <= height_sq, "contract")
    for j in range(r-k):
        point = [(-1)**(j+i) * minor(A, [a for a in range(r) if a != j+k],
                                         [b for b in range(r) if b != i]) for i in range(r)]
        need(any(point) and sum(a*b for a, b in zip(y, point)) == 0, "incidence")
    return L*L, (r-k)*(L-1)


def polygon(lines, r):
    # Blocks consist of e_i, e_j, e_i+e_j, or a final singleton.
    # Enumerate actual spans by exact rational row reduction with cached pivots.
    spaces = {()}
    for v, _ in lines:
        spaces |= {extend(B, v) for B in spaces}
    best = [-1]*(r+1)
    for B in spaces:
        score = sum(w for v, w in lines if extend(B, v) == B)
        best[len(B)] = max(best[len(B)], score)
    hull = []
    for j, y in enumerate(best):
        need(y >= 0, "all dimensions")
        while len(hull) >= 2:
            a, b = hull[-2:]
            if (best[b]-best[a])*(j-b) > (y-best[b])*(b-a):
                break
            hull.pop()
        hull.append(j)
    return [(i, best[i]) for i in hull], len(spaces)


def extend(B, v):
    v = list(map(Q, v))
    pivots = [next(j for j, a in enumerate(u) if a) for u in B]
    for j, u in zip(pivots, B):
        if v[j]:
            v = [a-v[j]*b for a, b in zip(v, u)]
    if not any(v):
        return B
    j = next(j for j, a in enumerate(v) if a)
    v = tuple(a/v[j] for a in v)
    rows = [tuple(a-u[j]*b for a, b in zip(u, v)) if u[j] else u for u in B]
    rows.insert(sum(p < j for p in pivots), v)
    return tuple(rows)


def hn(r, fault=None):
    E = [tuple(int(i == j) for j in range(r)) for i in range(r)]
    lines, predicted = [], [(0, 0)]
    for i in range(0, r, 2):
        w = r-i
        size = min(2, r-i)
        block = E[i:i+size]
        if size == 2:
            block.append(tuple(a+b for a, b in zip(*block)))
        lines.extend((v, w) for v in block)
        predicted.append((i+size, predicted[-1][1] + w*len(block)))
    actual, count = polygon(lines, r)
    if fault == "merge":
        actual.pop(1)
    if fault == "weight":
        actual[1] = (actual[1][0], actual[1][1]-1)
    if fault == "extra":
        actual.insert(1, (1, r))
    need(actual == predicted, "non-coordinate HN")
    # Strictly decreasing slopes give a second family with every possible break.
    split, count2 = polygon([(e, r-j) for j, e in enumerate(E)], r)
    if fault == "tie":
        split[1] = (1, r-1)
    need(split == [(j, j*(2*r-j+1)//2) for j in range(r+1)], "split HN")
    return count+count2

def bracket(c, v, m, a, order, repair=0):
    # On support impose both frame inequalities. Off support the canonical
    # section must independently supply at least (1-a)+ in the pullback.
    need(len(c) == len(v) and min(*c, *v, m, order) >= 0 and a > 0, "domain")
    need(a >= sum(v), "lc")
    z = [x*y for x, y in zip(c, v)]
    need(max(z) <= order <= sum(z), "frame orders")
    extra = sum(max(0, x-m)*y for x, y in zip(c, v))
    b = m*(a-1) + min(order, m) - order + extra
    need(b == m*(a-1) - max(order-m, 0) + extra, "identity")
    if not any(v):
        need(repair >= 0 and a-1+repair >= 0, "unpaid discrepancy")
    need(b + m*repair >= 0, "bracket")
    return b


def length(c, lengths, q, re, m):
    need(all(a >= 1 for a in lengths), "length")
    for J in it.combinations(range(len(c)), min(q+1, len(c))):
        need(sum(lengths[i]*c[i] for i in J) <= re, "filtration")
    left, area = q+1, 0
    expected = 0
    for x, dx in sorted(zip(c, lengths), reverse=True):
        if left < dx:
            area += left*x
            expected = x
            break
        area += dx*x
        left -= dx
    need(m == expected, "cut level")
    need(area == m*(q+1)+sum(d*max(0, x-m) for x, d in zip(c, lengths)) <= re, "length payment")


def r28(r):
    count = 0
    for c, v, m in it.product(it.product(range(1, r+1), repeat=2),
                              it.product(range(3), repeat=2), range(r+1)):
        if not sum(v):
            for a in [Q(1, 3), Q(3, 4), Q(5, 4)]:
                bracket(c, v, m, a, 0, max(0, 1-a))
                count += 1
        else:
            lo, hi = sorted(x*y for x, y in zip(c, v))
            for u in range(hi, lo+hi+1):
                for a in [sum(v), sum(v)+Q(1, 2)]:
                    bracket(c, v, m, a, u)
                    count += 1
    for q in range(1, r):
        c = tuple(range(r, 0, -1))
        lengths = tuple(Q(2+i%3, 2) for i in range(r))
        re = sum(sorted((a*b for a, b in zip(c, lengths)), reverse=True)[:q+1])
        expanded = [a for a, b in zip(c, lengths) for _ in range(int(2*b))]
        m = expanded[2*q+2] if len(expanded) > 2*q+2 else 0
        length(c, lengths, q, re, m)
    return count


def ruling():
    # X=P1 x P1, A=(1,2). Horizontal coordinates of quadrics use
    # t0^2, t0*t1, t1^2. Vertical index 0 or 1 is the s-coordinate.
    rows = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
            (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, -1, 0), (0, 1, -2, 1)]
    V = [([0]*3*i + [a, b, c] + [0]*3*(1-i)) for i, a, b, c in rows]
    need(all(v[4] == 0 for v in V), "span")
    mat = [v[:4]+v[5:] for v in V]
    val = [(int(i == 0), int(i == 1), 0 if c else (1 if b else 2),
            0 if a else (1 if b else 2), 0 if a+b+c else (1 if 2*a+b else 2))
           for i, a, b, c in rows]
    need(all(sum(v[2:]) == 2 for v in val), "support")
    bases = [I for I in it.combinations(range(7), 5) if det([mat[i] for i in I])]
    weights = [max(sum(val[i][j] for i in I) for I in bases) for j in range(5)]
    need(weights == [3, 2, 5, 5, 3], "two rulings")
    for m in range(7):
        g = [a-2*m-sum(max(0, x-m) for x in cs) for a, cs in [(5, weights[:2]), (10, weights[2:])]]
        need(min(g) < 0, "single m")
    return {"bases": len(bases), "weights": weights}


def transfer(r, R, n, c, s, N, D, Dp, eps):
    gamma = Q(1, r*(n+1))
    need(1 <= s <= r and c >= 0 and N >= 8*r*R*c/gamma and Dp >= D > 0, "window")
    need(Q(Dp, D) <= 1+gamma/4 and 0 < eps <= D*gamma/4, "slack")
    gap = s*D*(1+gamma) - s*Dp - eps
    need(gap >= s*D*gamma/2 > 0, "gap")
    return gap


def moving(r):
    # Complete parameter algebra and a quotient by the leading ideal
    # (a0*a1, a2^2), via inclusion-exclusion on exponent vectors.
    R, n, c = r+1, 2, 3
    m = r*R
    N = 8*m*c*r*(n+1)
    def free(j):
        return math.comb(m+j, m)
    def quotient(j):
        return free(j) - 2*free(j-2) + free(j-4)
    for f, s in it.product([free, quotient], range(1, r+1)):
        D, Dp = f(N), f(N+c)
        transfer(r, R, n, c, s, N, D, Dp, Q(D, 4*r*(n+1)))
        need(Dp*free(N) <= D*free(N+c), "Macaulay window")
    # Multiplication by a genuinely parameter-dependent invertible frame
    # (1+a)e_i + a e_{i+1}, with a cyclic shift. Polynomial coefficients
    # in a are expanded in the fixed basis of degrees 0,...,u+1.
    u, basis = 3, ()
    for i, j in it.product(range(r), range(u+1)):
        v = [0]*(r*(u+2))
        for b, k in [(i, j), (i, j+1), ((i+1) % r, j+1)]:
            v[b*(u+2)+k] += 1
        basis = extend(basis, v)
    need(len(basis) == r*(u+1), "moving independence")
    for j in range(r*(u+2)):
        basis = extend(basis, [int(j == i) for i in range(r*(u+2))])
    need(len(basis) == r*(u+2), "completion")
    return 2*r


def cover(e, u, v, normals, m):
    # u=et, v=ordinary coefficient order.
    need(0 <= u <= e and e > 0 and min(v, normals, m) >= 0, "cover")
    need(v+normals >= m, "log jet")
    need(e*v+u*normals >= u*m, "fractional jet")


def different(ef, diff, loss):
    deg = sum(e*f for e, f in ef)
    need(all(b >= e-1 for (e, _), b in zip(ef, diff)), "different")
    need(loss == 1-Q(sum(f for _, f in ef), deg), "contact loss")
    need(loss <= Q(sum(b*f for b, (_, f) in zip(diff, ef)), deg), "field")


def auxiliary():
    count = 0
    for e, v, a in it.product(range(1, 9), range(9), range(9)):
        for u in range(e+1):
            for m in range(v+a+1):
                cover(e, u, v, a, m)
                count += 1
    fields = 0
    for x, y, f, g in it.product(range(1, 7), repeat=4):
        different([(x, f), (y, g)], [x-1, y-1], Q((x-1)*f+(y-1)*g, x*f+y*g))
        fields += 1
    # Simple DVR model: pullback of dlog t wedge db_j has residue e times
    # the tangent Jacobian. A map to a crossing need not have this property.
    for p, e in it.product(range(1, 7), range(1, 9)):
        A = [[int(i == j) + int(i < j)*(i+2) for j in range(p)] for i in range(p)]
        A[0][0] = e
        need(det(A) == e and det(A) != 0, "residue")
    # Exact Q example with changing frames at infinity and 2, no zero.
    X, Y, Z, W = (1,0,0), (0,1,0), (0,0,1), (1,-1,1)
    need(det([X,Y,Z]) != 0 and det([Z,W,X]) != 0, "two frames")
    for j in range(1, 35):
        x = (1, 1, 2**j)
        def evaluate(u):
            return sum(a*b for a, b in zip(x, u))
        def at2(a):
            return Q(1, a & -a)
        lhs = math.prod(Q(abs(evaluate(u)), max(x)) for u in (X,Y,Z))
        lhs *= math.prod(at2(evaluate(u)) for u in (Z,W,X))
        need(lhs == Q(1, 2**(4*j)) and evaluate((1,-1,0)) == 0, "frame product")
    return {"jet": count, "different": fields, "residue": 48, "products": 34}


def stage_rank(r):
    pairs = [exterior(r, k) for k in range(1, r)]
    coeff = max(b for _, b in pairs)
    need(coeff == EXPECTED[r] and r*coeff <= 4**r*(r+1)**2, "constant")
    return {"HN_spans": hn(r), "Plucker_pairs": sum(a for a, _ in pairs),
            "coefficient": coeff, "brackets": r28(r), "lengths": r-1,
            "windows": moving(r), "exponents": budgets(r)}

def mutations(source):
    rejected = []
    def attack(name, reason, f, *args):
        try:
            f(*args)
        except Rejected as exc:
            need(str(exc) == reason, "wrong failure: " + name + " " + str(exc))
            rejected.append(name)
            return
        raise RuntimeError("survived: " + name)
    for number, original, fake, name in [
        (20, "⨆", "⨅", "arch-min"), (22, "⨆", "⨅", "finite-min"),
        (25, "^ w.mult", "^ 1", "complex-height"), (27, " / ", " * ", "relative"),
        (29, "cons 1", "cons 0", "projective-row"), (31, "⨆", "∑", "sum-list"),
        (35, "^ w.mult", "^ 1", "complex-score"), (36, "∈ T", "∈ ∅", "empty-T"),
        (40, "∀ w", "∃ w", "one-infinite"), (40, "∀ v ∈ T", "∃ v ∈ T", "one-finite"),
        (51, "16 *", "15 *", "base"), (51, "+ 70", "+ 69", "rank-offset"),
        (51, "3 *", "2 *", "rank-power"), (51, "(d + 1) ^ 7", "(d + 1) ^ 6", "degree-power"),
        (51, "(t + 1) ^ 6", "(t + 1) ^ 7", "precision-power"),
        (51, "Nat.log 2", "Nat.log 3", "log-base"), (51, "+ 1) ^ 7))", "+ 1) ^ 6))", "log-power"),
        (61, "∀", "∃", "outer"), (62, "Fin R → Fin r", "Fin r → Fin R", "transpose"),
        (63, "2 ≤ r", "3 ≤ r", "rank-two"), (64, "≠", "=", "origin"),
        (65, "≤", "<", "weak-score"), (65, "+ 1 /", "- 1 /", "wrong-sign"),
        (65, "finrank ℚ K", "1", "missing-degree"), (66, "K) n", "K) T.card", "t-is-count"),
        (66, "discr K", "1", "missing-disc"), (67, "∑ v ∈ T", "∑ v ∈ ∅", "prime-cost"),
        (67, "<", "≤", "trigger"), (68, "y ≠ 0", "y = 0", "zero-normal"),
        (68, "⬝ᵥ x = 0", "⬝ᵥ x ≠ 0", "incidence"),
        (68, "4 ^ r", "4 * r", "normal-base"), (68, "^ 2", "^ 3", "normal-power"),
        (68, "≤", "<", "normal-strict"), (68, "1 + listHeight L", "listHeight L", "affine-budget"),
    ]:
        lines = source.splitlines()
        need(original in lines[number-1], "mutant site")
        lines[number-1] = lines[number-1].replace(original, fake, 1)
        attack(name, "binder-"+str(number), binder, "\n".join(lines))
    source_count = len(rejected)
    e = exponent(5, 6, 1, 0)
    for name, value in [("truncate", e-1), ("log-floor", e//128), ("shift-degree", 128*e),
                        ("double-count-rank", e*192**3), ("extra-n", e*64)]:
        attack(name, "literal exponent", compare_exponent, 5, 6, 1, 0, value)
    attack("lost-contact", "contact loss", different, [(3,1)], [2], Q(0))
    attack("different-too-small", "different", different, [(3,1)], [1], Q(2,3))
    attack("lc-triple", "lc", bracket, [1,1,1], [1,1,1], 1, 2, 3)
    attack("drop-off-support", "unpaid discrepancy", bracket, [1,2], [0,0], 2, Q(1,2), 0)
    attack("over-max", "frame orders", bracket, [1,2], [2,1], 2, 3, 5)
    attack("under-max", "frame orders", bracket, [1,2], [2,1], 2, 3, 1)
    attack("not-klt", "domain", bracket, [1,2], [0,0], 2, 0, 0, 1)
    attack("short-length", "length", length, [5,4,3], [1,1,Q(1,2)], 1, 9, 3)
    attack("cut-left", "cut level", length, [5,4,3], [1,1,1], 1, 9, 4)
    attack("filtration-loss", "filtration", length, [5,4,3], [1,1,1], 1, 8, 3)
    attack("negative-t", "cover", cover, 4, -1, 1, 2, 3)
    attack("t-above-one", "cover", cover, 4, 5, 1, 2, 3)
    attack("jet-short", "log jet", cover, 4, 3, 1, 1, 3)
    attack("zero-order", "cover", cover, 0, 0, 0, 0, 0)
    attack("rank-loss", "window", transfer, 5, 6, 0, 1, 0, 1200, 100, 101, 1)
    attack("window-small", "window", transfer, 5, 6, 0, 1, 2, 1199, 100, 101, 1)
    attack("inflate-D", "slack", transfer, 5, 6, 0, 1, 2, 1200, 100, 106, 1)
    attack("zero-slack", "slack", transfer, 5, 6, 0, 1, 2, 1200, 100, 101, 0)
    attack("excess-slack", "slack", transfer, 5, 6, 0, 1, 2, 1200, 100, 101, 6)
    for fault in ("merge", "weight", "extra", "tie"):
        attack("hn-"+fault, "split HN" if fault == "tie" else "non-coordinate HN", hn, 5, fault)
    for fault, reason in [("unsigned", "dual compound"), ("repeat", "dual compound"),
                          ("grow", "Hadamard equation"), ("cofactor", "Plucker line"),
                          ("zero", "contract"), ("wrong-point", "incidence")]:
        attack("wedge-"+fault, reason, exterior, 5, 2, fault)
    need(len(set(rejected)) == len(rejected) >= 30, "mutation count")
    return {"binder": source_count, "math": len(rejected)-source_count,
            "rejected": rejected, "survivors": []}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    ap.add_argument("--journal", type=Path)
    args = ap.parse_args()
    source, vojta = inputs(args.root)
    binder(source)
    need("tower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))" in vojta, "tower")
    need(exponent(5, 6, 1, 0) == 192**85 * 2**14 and exponent(5, 6, 1, 0).bit_length() == 659,
         "comparison")
    identity = sha(Path(__file__).read_bytes() + (TAR+SRC+VOJ).encode())
    stages = {str(r): (lambda r=r: stage_rank(r)) for r in RANKS}
    stages.update(ruling=ruling, auxiliary=auxiliary, mutations=lambda: mutations(source))
    journal = args.journal
    cache = {}
    if journal and journal.exists():
        for line in journal.read_bytes().splitlines(keepends=True):
            if not line.endswith(b"\n"):
                continue
            try:
                entry = json.loads(line)
                digest = entry.pop("sha")
                if digest == sha(canonical(entry)) and entry["id"] == identity:
                    cache[entry["stage"]] = entry["result"]
            except (KeyError, ValueError, TypeError):
                continue
    result = {}
    for label, run in stages.items():
        if label in cache:
            result[label] = cache[label]
            continue
        result[label] = run()
        if journal:
            rec = dict(id=identity, stage=label, result=result[label])
            rec["sha"] = sha(canonical(rec))
            with journal.open("ab") as stream:
                stream.write(b"\n"+canonical(rec)+b"\n")
                stream.flush()
                os.fsync(stream.fileno())
    print(canonical({"id": identity, "result_sha256": sha(canonical(result)),
                     "resumed": len(cache.keys() & stages.keys()), "stages": result,
                     "status": "PASS"}).decode())


if __name__ == "__main__":
    main()
