#!/usr/bin/env python3
"""Lean-independent numeric tests of the controls in Frozen.lean and of own instances.

Mirrors the pinned definitions (GaussianFoundations.Seed, Defs.lean):

  crossing N x = 1 if x0 = x2 and x1 = x3 else 0
  IsSquare ab bc cd da ac bd F :
     exists Boolean A : Fin N -> Fin da -> Fin ab -> Fin ac -> Bool
                    B : Fin N -> Fin ab -> Fin bc -> Fin bd -> Bool
                    C : Fin N -> Fin bc -> Fin cd -> Fin ac -> Bool
                    D : Fin N -> Fin cd -> Fin da -> Fin bd -> Bool
     with F x = sum_{i<ab, j<bc, k<cd, l<da, p<ac, q<bd}
                 [A (x0) l i p and B (x1) i j q and C (x2) j k p and D (x3) k l q]
  IsThin delta k F : exists theta in [0,1], dims with IsSquare dims F and
     ab, cd <= 2^((theta+delta) k);  bc, da <= 2^((1-theta+delta) k);  ac, bd <= 2^(delta k)

Everything is exact (integers / Fractions).  No `assert` is used, so the
behaviour is identical under `python3 -O`.  Exit status 0 iff every check passes.
"""
import sys
from fractions import Fraction
from itertools import product

RESULTS = []


def record(name, ok, detail=""):
    RESULTS.append((name, bool(ok), detail))
    print("[%s] %s%s" % ("PASS" if ok else "FAIL", name, (" -- " + detail) if detail else ""))


# ---------------------------------------------------------------- demands
def crossing(x):
    return 1 if (x[0] == x[2] and x[1] == x[3]) else 0


def bad(x):  # Frozen.bad : adjacent pairing 0-1, 2-3
    return 1 if (x[0] == x[1] and x[2] == x[3]) else 0


def swap(x):  # own instance: the other planar pairing 0-3, 1-2
    return 1 if (x[0] == x[3] and x[1] == x[2]) else 0


def table(f, N):
    return tuple(f(x) for x in product(range(N), repeat=4))


# ---------------------------------------------------------------- IsSquare evaluators
def eval_naive(N, dims, A, B, C, D):
    """Literal six-fold sum of the definition."""
    ab, bc, cd, da, ac, bd = dims
    out = []
    for x in product(range(N), repeat=4):
        s = 0
        for i in range(ab):
            for j in range(bc):
                for k in range(cd):
                    for l in range(da):
                        for p in range(ac):
                            for q in range(bd):
                                if A(x[0], l, i, p) and B(x[1], i, j, q) and C(x[2], j, k, p) and D(x[3], k, l, q):
                                    s += 1
        out.append(s)
    return tuple(out)


def eval_join(N, dims, A, B, C, D):
    """Same sum, contracted in the order (i), (k), then (l, j, p, q)."""
    ab, bc, cd, da, ac, bd = dims
    SA = [[(l, i, p) for l in range(da) for i in range(ab) for p in range(ac) if A(a, l, i, p)] for a in range(N)]
    SB = [[(i, j, q) for i in range(ab) for j in range(bc) for q in range(bd) if B(b, i, j, q)] for b in range(N)]
    SC = [[(j, k, p) for j in range(bc) for k in range(cd) for p in range(ac) if C(c, j, k, p)] for c in range(N)]
    SD = [[(k, l, q) for k in range(cd) for l in range(da) for q in range(bd) if D(d, k, l, q)] for d in range(N)]
    AB = {}
    for a in range(N):
        for b in range(N):
            cnt = {}
            byi = {}
            for (i, j, q) in SB[b]:
                byi.setdefault(i, []).append((j, q))
            for (l, i, p) in SA[a]:
                for (j, q) in byi.get(i, ()):
                    key = (l, j, p, q)
                    cnt[key] = cnt.get(key, 0) + 1
            AB[(a, b)] = cnt
    CD = {}
    for c in range(N):
        for d in range(N):
            cnt = {}
            byk = {}
            for (k, l, q) in SD[d]:
                byk.setdefault(k, []).append((l, q))
            for (j, k, p) in SC[c]:
                for (l, q) in byk.get(k, ()):
                    key = (l, j, p, q)
                    # C and D must agree with A and B on p and q respectively
                    cnt[key] = cnt.get(key, 0) + 1
            CD[(c, d)] = cnt
    out = []
    for x in product(range(N), repeat=4):
        u = AB[(x[0], x[1])]
        v = CD[(x[2], x[3])]
        if len(u) > len(v):
            u, v = v, u
        s = 0
        for key, m in u.items():
            w = v.get(key)
            if w:
                s += m * w
        out.append(s)
    return tuple(out)


# ---------------------------------------------------------------- exact exponent comparisons
def le_two_pow(n, e):
    """n <= 2^e for a natural number n and a rational exponent e (exact)."""
    e = Fraction(e)
    if n == 0:
        return True
    num, den = e.numerator, e.denominator
    if num >= 0:
        return n ** den <= 2 ** num
    return (n ** den) * (2 ** (-num)) <= 1


def thin_bounds(delta, k, theta, dims):
    ab, bc, cd, da, ac, bd = dims
    delta = Fraction(delta)
    theta = Fraction(theta)
    return (0 <= theta <= 1
            and le_two_pow(ab, (theta + delta) * k) and le_two_pow(cd, (theta + delta) * k)
            and le_two_pow(bc, (1 - theta + delta) * k) and le_two_pow(da, (1 - theta + delta) * k)
            and le_two_pow(ac, delta * k) and le_two_pow(bd, delta * k))


# ---------------------------------------------------------------- witnesses
def adjacent_witness(N):  # Frozen.adjacentSquare : IsSquare (2^k) 1 (2^k) 1 1 1 (bad k)
    dims = (N, 1, N, 1, 1, 1)
    A = lambda a, l, i, p: a == i
    B = lambda b, i, j, q: b == i
    C = lambda c, j, k, p: c == k
    D = lambda d, k, l, q: d == k
    return dims, A, B, C, D


def diagonal_witness(N):  # Frozen.diagonalSquare : IsSquare 1 1 1 1 (2^k) (2^k) (good k)
    dims = (1, 1, 1, 1, N, N)
    A = lambda a, l, i, p: a == p
    B = lambda b, i, j, q: b == q
    C = lambda c, j, k, p: c == p
    D = lambda d, k, l, q: d == q
    return dims, A, B, C, D


def swap_witness(N):  # own: IsSquare 1 (2^k) 1 (2^k) 1 1 (swap k), theta = 0
    dims = (1, N, 1, N, 1, 1)
    A = lambda a, l, i, p: a == l
    B = lambda b, i, j, q: b == j
    C = lambda c, j, k, p: c == j
    D = lambda d, k, l, q: d == l
    return dims, A, B, C, D


def ones_witness(N):  # all-ones tensor: IsSquare 1 1 1 1 1 1
    dims = (1, 1, 1, 1, 1, 1)
    T = lambda *args: True
    return dims, T, T, T, T


def routed_witness(mh, mr, ms):
    """Own instance: exact single-tensor realisation of crossing(N), N = mh*mr*ms.

    x = (h, r, s).  h travels on the diagonals (ac for x0=x2, bd for x1=x3);
    r of x0 travels a-b-c, s of x0 travels a-d-c; r of x1 travels b-a-d, s of x1 travels b-c-d.
    dims: ab = mr*mr, bc = mr*ms, cd = ms*ms, da = ms*mr, ac = bd = mh.
    """
    N = mh * mr * ms

    def split(x):
        h, rest = divmod(x, mr * ms)
        r, s = divmod(rest, ms)
        return h, r, s

    dims = (mr * mr, mr * ms, ms * ms, ms * mr, mh, mh)

    def A(a, l, i, p):
        h, r, s = split(a)
        i1, i2 = divmod(i, mr)
        l1, l2 = divmod(l, mr)
        return h == p and r == i1 and s == l1 and i2 == l2

    def B(b, i, j, q):
        h, r, s = split(b)
        i1, i2 = divmod(i, mr)
        j1, j2 = divmod(j, ms)
        return h == q and r == i2 and s == j2 and i1 == j1

    def C(c, j, k, p):
        h, r, s = split(c)
        j1, j2 = divmod(j, ms)
        k1, k2 = divmod(k, ms)
        return h == p and r == j1 and s == k1 and j2 == k2

    def D(d, k, l, q):
        h, r, s = split(d)
        k1, k2 = divmod(k, ms)
        l1, l2 = divmod(l, mr)
        return h == q and r == l2 and s == k2 and k1 == l1

    return N, dims, A, B, C, D


# ---------------------------------------------------------------- linear algebra
def rank_q(rows):
    m = [[Fraction(v) for v in r] for r in rows]
    rk = 0
    ncols = len(m[0]) if m else 0
    for col in range(ncols):
        piv = None
        for r in range(rk, len(m)):
            if m[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        pv = m[rk][col]
        m[rk] = [v / pv for v in m[rk]]
        for r in range(len(m)):
            if r != rk and m[r][col] != 0:
                f = m[r][col]
                m[r] = [a - f * b for a, b in zip(m[r], m[rk])]
        rk += 1
    return rk


def flatten(F, N, left):
    """Matrix of F with rows indexed by positions in `left`, columns by the other two."""
    right = [t for t in range(4) if t not in left]
    idx = {x: n for n, x in enumerate(product(range(N), repeat=4))}
    rows = []
    for lv in product(range(N), repeat=2):
        row = []
        for rv in product(range(N), repeat=2):
            x = [0, 0, 0, 0]
            x[left[0]], x[left[1]] = lv
            x[right[0]], x[right[1]] = rv
            row.append(F[idx[tuple(x)]])
        rows.append(row)
    return rows


# ---------------------------------------------------------------- exhaustive enumeration at N = 2
def all_tables(shape):
    """All Boolean tables Fin d0 -> Fin d1 -> Fin d2 -> Fin d3 -> Bool as dict lookups."""
    keys = list(product(*[range(d) for d in shape]))
    for bits in product((False, True), repeat=len(keys)):
        yield dict(zip(keys, bits))


def representable(N, dims):
    """Set of all F with IsSquare dims F, by brute force over every A, B, C, D."""
    ab, bc, cd, da, ac, bd = dims
    As = list(all_tables((N, da, ab, ac)))
    Bs = list(all_tables((N, ab, bc, bd)))
    Cs = list(all_tables((N, bc, cd, ac)))
    Ds = list(all_tables((N, cd, da, bd)))
    xs = list(product(range(N), repeat=4))
    idxs = list(product(range(ab), range(bc), range(cd), range(da), range(ac), range(bd)))
    found = set()
    count = 0
    for A in As:
        for B in Bs:
            for C in Cs:
                for D in Ds:
                    count += 1
                    vals = []
                    for x in xs:
                        s = 0
                        for (i, j, k, l, p, q) in idxs:
                            if A[(x[0], l, i, p)] and B[(x[1], i, j, q)] and C[(x[2], j, k, p)] and D[(x[3], k, l, q)]:
                                s += 1
                        vals.append(s)
                    found.add(tuple(vals))
    return found, count


def main():
    # ---- 1. NontrivialCase and the separating point, k = 1 (N = 2)
    pts = [((0, 0, 0, 0), "const 0"), ((1, 1, 1, 1), "const 1"), ((0, 0, 1, 0), "![0,0,1,0]"), ((0, 1, 0, 1), "![0,1,0,1]")]
    for name, f, expect in (("good", crossing, (1, 1, 0, 1)), ("bad", bad, (1, 1, 0, 0)), ("swap(own)", swap, (1, 1, 0, 0))):
        got = tuple(f(x) for x, _ in pts)
        record("values of %s at k=1 on %s" % (name, ", ".join(n for _, n in pts)), got == expect, "got %s" % (got,))
    record("NontrivialCase good / bad / swap (first three values 1,1,0)",
           all(tuple(f(x) for x, _ in pts[:3]) == (1, 1, 0) for f in (crossing, bad, swap)))
    record("good and bad differ at ![0,1,0,1] (1 vs 0)", crossing((0, 1, 0, 1)) == 1 and bad((0, 1, 0, 1)) == 0)

    # ---- 2. evaluator cross-validation and the packet's IsSquare witnesses, k = 0..3
    for k in range(0, 4):
        N = 2 ** k
        for label, wit, f in (("adjacentSquare/bad", adjacent_witness, bad),
                              ("diagonalSquare/good", diagonal_witness, crossing),
                              ("own swap witness", swap_witness, swap)):
            dims, A, B, C, D = wit(N)
            Fj = eval_join(N, dims, A, B, C, D)
            ok = Fj == table(f, N)
            if N <= 4:
                Fn = eval_naive(N, dims, A, B, C, D)
                ok = ok and Fn == Fj
            record("IsSquare witness %s reproduces the demand, k=%d (N=%d), dims=%s" % (label, k, N, dims), ok)

    # ---- 3. thinness bounds of the packet's witnesses (exact rational exponents)
    deltas = [Fraction(1, 100), Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(5)]
    ok = True
    for d in deltas:
        for k in range(0, 9):
            N = 2 ** k
            ok = ok and thin_bounds(d, k, 1, (N, 1, N, 1, 1, 1))      # excluded: theta = 1
            ok = ok and thin_bounds(d, k, 0, (1, N, 1, N, 1, 1))      # own swap: theta = 0
            ok = ok and le_two_pow(1, d * k)                          # card {D k} = 1 <= 2^(delta k)
    record("excluded (theta=1) and own swap (theta=0) thin bounds hold for delta in %s, k=0..8" % ([str(d) for d in deltas],), ok)
    ok = all(thin_bounds(1, k, 0, (1, 1, 1, 1, 2 ** k, 2 ** k)) for k in range(0, 9))
    record("diagonalBoundary thin bounds hold at delta=1, theta=0, k=0..8", ok)
    ok = all(not thin_bounds(Fraction(99, 100), k, th, (1, 1, 1, 1, 2 ** k, 2 ** k))
             for k in range(1, 9) for th in (0, Fraction(1, 2), 1))
    record("the packet's diagonal witness is tight: it is NOT thin at delta=99/100 for k=1..8", ok)

    # ---- 4. own instance: sharper boundary, exact single thin tensor below delta = 1
    for (mh, mr, ms, k, delta, theta) in ((2, 2, 1, 2, Fraction(1, 2), Fraction(1, 2)),
                                           (2, 2, 2, 3, Fraction(1, 3), Fraction(1, 2))):
        N, dims, A, B, C, D = routed_witness(mh, mr, ms)
        F = eval_join(N, dims, A, B, C, D)
        ok = (N == 2 ** k) and F == table(crossing, N)
        if N <= 4:
            ok = ok and eval_naive(N, dims, A, B, C, D) == F
        record("own routed witness equals crossing(2^%d), dims=%s" % (k, dims), ok)
        record("own routed witness is thin at delta=%s, theta=%s, k=%d (so Fits good %s C %d for every C)" % (delta, theta, k, delta, k),
               thin_bounds(delta, k, theta, dims) and le_two_pow(1, delta * k))
    # same identity for non-power-of-two sizes (the IsSquare identity itself is size-agnostic)
    for (mh, mr, ms) in ((3, 2, 1), (2, 3, 1), (1, 2, 2), (2, 1, 2)):
        N, dims, A, B, C, D = routed_witness(mh, mr, ms)
        record("own routed witness equals crossing(%d), (mh,mr,ms)=%s, dims=%s" % (N, (mh, mr, ms), dims),
               eval_join(N, dims, A, B, C, D) == table(crossing, N))
    # arithmetic of the delta = 1/4 instance (k = 8): dims only, not enumerated
    N8, dims8, _, _, _, _ = routed_witness(4, 8, 8)
    record("delta=1/4, k=8 dims %s satisfy the thin bounds at theta=1/2 (identity not enumerated at N=256)" % (dims8,),
           N8 == 256 and thin_bounds(Fraction(1, 4), 8, Fraction(1, 2), dims8))

    # ---- 5. own instance: finite obstruction at k = 1 (N = 2), slack delta < 1/2
    N = 2
    cr, bd_, sw = table(crossing, N), table(bad, N), table(swap, N)
    ones, zero = tuple([1] * 16), tuple([0] * 16)
    setH, cntH = representable(N, (2, 1, 2, 1, 1, 1))
    setV, cntV = representable(N, (1, 2, 1, 2, 1, 1))
    record("exhaustive N=2 enumeration sizes: %d and %d tensor choices; %d and %d distinct F" % (cntH, cntV, len(setH), len(setV)),
           cntH == 65536 and cntV == 65536)
    record("bad(2) is IsSquare 2 1 2 1 1 1", bd_ in setH)
    record("swap(2) is IsSquare 1 2 1 2 1 1", sw in setV)
    record("crossing(2) is NOT IsSquare 2 1 2 1 1 1 and NOT IsSquare 1 2 1 2 1 1 (exhaustive)",
           (cr not in setH) and (cr not in setV))
    record("all-ones and zero are representable in both shapes", all(t in s for t in (ones, zero) for s in (setH, setV)))
    record("every F of shape (2,1,2,1,1,1) has rank <= 1 across {0,1}|{2,3}",
           all(rank_q(flatten(F, N, (0, 1))) <= 1 for F in setH))
    record("every F of shape (1,2,1,2,1,1) has rank <= 1 across {0,3}|{1,2}",
           all(rank_q(flatten(F, N, (0, 3))) <= 1 for F in setV))
    for NN in (2, 4):
        c = table(crossing, NN)
        r01, r03, r02 = (rank_q(flatten(c, NN, (0, 1))), rank_q(flatten(c, NN, (0, 3))), rank_q(flatten(c, NN, (0, 2))))
        record("crossing(%d) flattening ranks: {01|23}=%d, {03|12}=%d, {02|13}=%d" % (NN, r01, r03, r02),
               r01 == NN * NN and r03 == NN * NN and r02 == 1)
    # maximal thin shapes at k = 1 for delta < 1/2 (grid sanity check of the analytic argument)
    ok = True
    for d in (Fraction(1, 100), Fraction(1, 4), Fraction(49, 100)):
        for t in range(0, 1001):
            th = Fraction(t, 1000)
            big_h = le_two_pow(2, (th + d) * 1)        # ab, cd may be 2
            big_v = le_two_pow(2, (1 - th + d) * 1)    # bc, da may be 2
            three = le_two_pow(3, (th + d) * 1) or le_two_pow(3, (1 - th + d) * 1)
            diag2 = le_two_pow(2, d * 1)
            if (big_h and big_v) or three or diag2:
                ok = False
    record("k=1, delta<1/2 (grid): never both planar pairs >= 2, never a bond >= 3, diagonals = 1", ok)

    # ---- 6. degenerate tolerance: at eps >= 1/2 every 0/1 demand is near R*ones
    half = Fraction(1, 2)
    ok = all(max(abs(Fraction(v) - half) for v in t) <= half for t in (cr, bd_, sw, ones, zero))
    record("sup|Z - (1/2)*ones| <= 1/2 for crossing(2), bad(2), swap(2): Near (1/2) {ones} holds for any 0/1 demand", ok)
    dims, A, B, C, D = ones_witness(2)
    record("all-ones tensor is IsSquare 1 1 1 1 1 1 and thin at delta=0, k=1",
           eval_naive(2, dims, A, B, C, D) == ones and thin_bounds(0, 1, 0, dims))
    record("tolerance of the packet's concrete instance: 2^(-(C*k)) = 1/2 at C=1, k=1; card bound 2^(1*1) = 2",
           Fraction(1, 2 ** 1) == half and 2 ** 1 == 2)

    bad_checks = [n for (n, ok_, _) in RESULTS if not ok_]
    print("SUMMARY: %d checks, %d failed" % (len(RESULTS), len(bad_checks)))
    return 1 if bad_checks else 0


if __name__ == "__main__":
    sys.exit(main())
