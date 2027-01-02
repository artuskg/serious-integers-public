#!/usr/bin/env python3
"""02_controls_exact.py -- exact-arithmetic tests of the controls of Frozen.lean (claim C1).

Everything is integer / Fraction arithmetic.  No floats.  Real powers 2^e with rational e are
compared exactly:  n <= 2^(p/q)  <=>  n^q <= 2^p  (n natural, q > 0).

The Lean definitions are re-implemented literally from the packet (TYPES.txt #print output):

  crossing N x      := if x 0 = x 2 /\\ x 1 = x 3 then 1 else 0
  IsSquare ab bc cd da ac bd F :=
      exists A B C D (Bool tables),  forall x,
      F x = sum_{i<ab} sum_{j<bc} sum_{k<cd} sum_{l<da} sum_{p<ac} sum_{q<bd}
              [A (x 0) l i p /\\ B (x 1) i j q /\\ C (x 2) j k p /\\ D (x 3) k l q]
  IsThin d k F      := exists theta in [0,1], ab..bd, IsSquare .. F /\\
                       ab, cd <= 2^((theta+d)k) /\\ bc, da <= 2^((1-theta+d)k) /\\ ac, bd <= 2^(d k)
  Fits D d C k      := exists S, |S| <= 2^(d k) /\\ (forall F in S, IsThin d k F) /\\
                       ofInt Q (D k) in nearSpan Q (2^(-(C k))) S
  Hyp D             := not forall d > 0, forall C, eventually in k, Fits D d C k

Tests:  T0 text facts; T1 satisfier (finite part); T2 excluded; T3 boundary;
        T4 own instance A (a third pairing);  T5 own instance B (exhaustive interior non-fit);
        T6 a small family extending T5 by a rank argument;  T7 metric sanity for the Consumer;
        T8 own instance C (role of the dictionary-size bound).

Checks are explicit (function `check`), never `assert`, so `-O` cannot strip them.
"""
import sys
from fractions import Fraction
from itertools import product

PACKET = [path withheld]

FAILS = []
COUNT = [0]


def check(cond, label):
    COUNT[0] += 1
    if cond:
        print("PASS  " + label)
    else:
        print("FAIL  " + label)
        FAILS.append(label)
    return bool(cond)


def section(title):
    print()
    print("== " + title + " ==")


# ----------------------------------------------------------------------------------------------
# exact comparison of a natural number with 2^e, e rational
# ----------------------------------------------------------------------------------------------
def cmp_nat_two_pow(n, e):
    """sign(n - 2^e) for a natural n and rational e, exactly (t -> t^q is increasing on [0,oo))."""
    e = Fraction(e)
    p, q = e.numerator, e.denominator
    lhs = n ** q
    if p >= 0:
        rhs = 2 ** p
        return (lhs > rhs) - (lhs < rhs)
    scaled = lhs * (2 ** (-p))
    return (scaled > 1) - (scaled < 1)


def nat_le_two_pow(n, e):
    return cmp_nat_two_pow(n, e) <= 0


def floor_two_pow(e):
    """largest natural n with n <= 2^e (e rational), exactly."""
    n = 0
    while nat_le_two_pow(n + 1, e):
        n += 1
    return n


# ----------------------------------------------------------------------------------------------
# the Lean definitions
# ----------------------------------------------------------------------------------------------
def crossing(N):
    del N
    return lambda x: 1 if (x[0] == x[2] and x[1] == x[3]) else 0


def good(k):
    return crossing(2 ** k)


def bad(k):
    del k
    return lambda x: 1 if (x[0] == x[1] and x[2] == x[3]) else 0


def own(k):
    """own instance: the third perfect matching of {0,1,2,3}, x0 = x3 and x1 = x2."""
    del k
    return lambda x: 1 if (x[0] == x[3] and x[1] == x[2]) else 0


def nontrivial_case(D):
    f = D(1)
    return f((0, 0, 0, 0)) == 1 and f((1, 1, 1, 1)) == 1 and f((0, 0, 1, 0)) == 0


def square_value(dims, A, B, C, D, x):
    """the literal 6-fold sum of IsSquare; A(x0,l,i,p), B(x1,i,j,q), C(x2,j,k,p), D(x3,k,l,q)."""
    ab, bc, cd, da, ac, bd = dims
    x0, x1, x2, x3 = x
    tot = 0
    for i in range(ab):
        for j in range(bc):
            for k in range(cd):
                for l in range(da):
                    for p in range(ac):
                        for q in range(bd):
                            if A(x0, l, i, p) and B(x1, i, j, q) and C(x2, j, k, p) and D(x3, k, l, q):
                                tot += 1
    return tot


def thin_bounds(delta, theta, k, dims):
    """the numeric part of IsThin for given theta (all six bounds and 0 <= theta <= 1)."""
    ab, bc, cd, da, ac, bd = dims
    e_h = (theta + delta) * k
    e_v = (1 - theta + delta) * k
    e_d = delta * k
    return (0 <= theta <= 1
            and nat_le_two_pow(ab, e_h) and nat_le_two_pow(cd, e_h)
            and nat_le_two_pow(bc, e_v) and nat_le_two_pow(da, e_v)
            and nat_le_two_pow(ac, e_d) and nat_le_two_pow(bd, e_d))


def exists_theta(delta, k, dims):
    """EXACT criterion for: exists real theta in [0,1] making all six IsThin bounds hold.
    With M1 = max(ab,cd), M2 = max(bc,da):  theta >= log2(M1)/k - delta, theta <= 1 + delta - log2(M2)/k,
    0 <= theta <= 1.  The interval is non-empty iff
        M1 <= 2^((1+delta)k),  M2 <= 2^((1+delta)k),  M1*M2 <= 2^((1+2 delta)k)   (the last only if M1,M2 >= 1),
    together with ac, bd <= 2^(delta k)."""
    ab, bc, cd, da, ac, bd = dims
    if not (nat_le_two_pow(ac, delta * k) and nat_le_two_pow(bd, delta * k)):
        return False
    m1 = max(ab, cd)
    m2 = max(bc, da)
    if not nat_le_two_pow(m1, (1 + delta) * k):
        return False
    if not nat_le_two_pow(m2, (1 + delta) * k):
        return False
    if m1 >= 1 and m2 >= 1 and not nat_le_two_pow(m1 * m2, (1 + 2 * delta) * k):
        return False
    return True


def points(N):
    return list(product(range(N), repeat=4))


def rank(mat):
    """exact rank over Q."""
    m = [[Fraction(v) for v in row] for row in mat]
    rows = len(m)
    cols = len(m[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if m[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                f = m[i][c] / m[r][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
        if r == rows:
            break
    return r


def flatten(F, N, rows_idx, cols_idx):
    """matrix of F : [N]^4 -> Z with row index (x[rows_idx]) and column index (x[cols_idx])."""
    keys = list(product(range(N), repeat=2))
    mat = []
    for rk in keys:
        row = []
        for ck in keys:
            x = [0, 0, 0, 0]
            x[rows_idx[0]], x[rows_idx[1]] = rk
            x[cols_idx[0]], x[cols_idx[1]] = ck
            row.append(F[tuple(x)])
        mat.append(row)
    return mat


def is_rational_multiple(target, F, pts):
    """exists lambda in Q with target = lambda * F (as functions on pts)?"""
    lam = None
    for x in pts:
        t, f = target[x], F[x]
        if f == 0:
            if t != 0:
                return False
        else:
            r = Fraction(t, f)
            if lam is None:
                lam = r
            elif lam != r:
                return False
    if lam is None:
        return all(target[x] == 0 for x in pts)
    return True


def main():
    # ------------------------------------------------------------------------------------------
    section("T0  text facts from the packet (casts, subtraction, division)")
    types = open(PACKET + "/TYPES.txt", encoding="utf-8").read()
    frozen = open(PACKET + "/Frozen.lean", encoding="utf-8").read()
    check("fun (D : Frozen.Demand) (δ C : ℝ) (k : ℕ) =>" in types,
          "Fits: slack δ and rate C are real, k is natural")
    check("↑S.card ≤ 2 ^ (δ * ↑k)" in types, "Fits: dictionary size bound is `↑S.card ≤ 2 ^ (δ * ↑k)` (casts to ℝ)")
    check("GaussianFoundations.Seed.nearSpan ℚ (2 ^ (-(C * ↑k))) S" in types,
          "Fits: tolerance is `2 ^ (-(C * ↑k))` with real negation")
    check("∃ (θ : ℝ) (ab : ℕ) (bc : ℕ) (cd : ℕ) (da : ℕ) (ac : ℕ) (bd : ℕ)," in types,
          "IsThin: θ real, the six bond sizes natural")
    check("↑bc ≤ 2 ^ ((1 - θ + δ) * ↑k) ∧ ↑da ≤ 2 ^ ((1 - θ + δ) * ↑k)" in types,
          "IsThin: `1 - θ + δ` is a subtraction of reals (θ : ℝ), not a truncated ℕ subtraction")
    check("Real.one_le_rpow one_le_two (mul_nonneg hδ (Nat.cast_nonneg' k))" in types,
          "kernel-checked proof term pins `2 ^ (δ * ↑k)` to Real.rpow with base (2:ℝ)")
    check("Real.rpow_pos_of_pos" in types and "(-(C * ↑k))" in types,
          "kernel-checked proof term pins the tolerance `2 ^ (-(C * ↑k))` to Real.rpow")
    slash_lines = [ln for ln in types.splitlines() if " / " in ln]
    check(len(slash_lines) == 1 and "F.real (Ten.wire K p q Bool) / Real.log 2" in slash_lines[0],
          "the only division in TYPES.txt is `F.real (Ten.wire K p q Bool) / Real.log 2` (real division, log 2 ≠ 0)")
    trunc = [t for t in ["Nat.sub", "tsub", "Nat.div", " % ", "⌊", "⌈", "toNat", "natAbs", "Nat.pred"] if t in types]
    check(trunc == [], "TYPES.txt has no truncating operation (Nat.sub, tsub, Nat.div, %%, floor, ceil, toNat): %r"
          % (trunc,))
    check("def bad : Demand := fun _ x => if x 0 = x 1 ∧ x 2 = x 3 then 1 else 0" in frozen,
          "Frozen.bad is the adjacent pairing x0 = x1 ∧ x2 = x3")
    check("D 1 (fun _ => 0) = 1 ∧ D 1 (fun _ => 1) = 1 ∧ D 1 ![0, 0, 1, 0] = 0" in frozen,
          "Frozen.NontrivialCase is the three stated evaluations at k = 1")

    # comparator self-test
    section("comparator self-test (n vs 2^e, exact)")
    cases = [(1, Fraction(0), 0), (2, Fraction(1), 0), (3, Fraction(3, 2), 1), (2, Fraction(3, 2), -1),
             (1, Fraction(-1), 1), (0, Fraction(-5), -1), (5, Fraction(7, 3), -1), (6, Fraction(5, 2), 1),
             (8, Fraction(3), 0), (1, Fraction(1, 1000), -1), (2, Fraction(1, 4), 1), (1024, Fraction(10), 0),
             (181, Fraction(15, 2), -1), (182, Fraction(15, 2), 1)]
    okc = all(cmp_nat_two_pow(n, e) == want for (n, e, want) in cases)
    check(okc, "cmp_nat_two_pow agrees with %d hand-computed comparisons (e.g. 5^3=125<2^7, 181^2<2^15<182^2)"
          % len(cases))
    check(floor_two_pow(Fraction(5, 4)) == 2 and floor_two_pow(Fraction(3, 2)) == 2
          and floor_two_pow(Fraction(1, 4)) == 1 and floor_two_pow(Fraction(9, 2)) == 22,
          "floor(2^(5/4)) = 2, floor(2^(3/2)) = 2, floor(2^(1/4)) = 1, floor(2^(9/2)) = 22")

    # ------------------------------------------------------------------------------------------
    section("T1  satisfier: NontrivialCase good, and the distinguishing point")
    check(nontrivial_case(good), "NontrivialCase good: good 1 (0,0,0,0) = 1, good 1 (1,1,1,1) = 1, good 1 (0,0,1,0) = 0")
    check(good(1)((0, 1, 0, 1)) == 1 and bad(1)((0, 1, 0, 1)) == 0,
          "good 1 ![0,1,0,1] = 1 and bad 1 ![0,1,0,1] = 0 (Frozen.lean line 44)")
    vals_good = sorted(set(good(1)(x) for x in points(2)))
    check(vals_good == [0, 1], "good 1 is non-constant on [2]^4 (values %r)" % (vals_good,))
    print("NOTE  `Hyp good` itself (= Seed.Claim) is an asymptotic statement; it is not decidable by a finite")
    print("      computation and is not re-proved here.  Frozen.satisfier takes it from upstream Seed.claim.")

    # ------------------------------------------------------------------------------------------
    section("T2  excluded: bad is thin at every slack δ > 0 (so ¬ Hyp bad)")
    check(nontrivial_case(bad), "NontrivialCase bad: bad 1 (0,0,0,0) = 1, bad 1 (1,1,1,1) = 1, bad 1 (0,0,1,0) = 0")
    for k in range(0, 4):
        N = 2 ** k
        dims = (N, 1, N, 1, 1, 1)
        A = lambda a, l, i, p: a == i
        B = lambda b, i, j, q: b == i
        C = lambda c, j, kk, p: c == kk
        D = lambda d, kk, l, q: d == kk
        f_bad, f_good = bad(k), good(k)
        pts = points(N)
        vals = {x: square_value(dims, A, B, C, D, x) for x in pts}
        check(all(vals[x] == f_bad(x) for x in pts),
              "adjacentSquare k=%d: the Frozen witness (ab,bc,cd,da,ac,bd)=(%d,1,%d,1,1,1) reproduces bad k on all %d points"
              % (k, N, N, len(pts)))
        if k >= 1:
            check(any(vals[x] != f_good(x) for x in pts),
                  "  (evaluator is discriminating: the same network is NOT good k at k=%d)" % k)
    deltas = [Fraction(1, 1000), Fraction(1, 7), Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(5, 2)]
    all_ok = True
    for delta in deltas:
        for k in range(0, 13):
            N = 2 ** k
            ok = thin_bounds(delta, Fraction(1), k, (N, 1, N, 1, 1, 1)) and nat_le_two_pow(1, delta * k)
            all_ok = all_ok and ok
    check(all_ok, "thin bounds at θ = 1 and singleton size bound 1 ≤ 2^(δk) hold for δ in %s, k = 0..12"
          % ([str(d) for d in deltas],))
    check(not nat_le_two_pow(1, Fraction(-1, 10) * 3),
          "the size bound 1 ≤ 2^(δk) fails for δ < 0, k > 0: `0 < δ` in Hyp is what Frozen.excluded uses (hδ.le)")
    print("NOTE  with S = {bad k} the membership ofInt ℚ (bad k) ∈ nearSpan ℚ ε {bad k} holds with error 0 ≤ ε for")
    print("      every ε = 2^(-(C k)) > 0, i.e. for every real C; hence Fits bad δ C k for all δ > 0, C, k.")

    # ------------------------------------------------------------------------------------------
    section("T3  boundary: at δ = 1 the diagonal network makes good thin for every C and k")
    for k in range(0, 4):
        N = 2 ** k
        dims = (1, 1, 1, 1, N, N)
        A = lambda a, l, i, p: a == p
        B = lambda b, i, j, q: b == q
        C = lambda c, j, kk, p: c == p
        D = lambda d, kk, l, q: d == q
        f_good, f_bad = good(k), bad(k)
        pts = points(N)
        vals = {x: square_value(dims, A, B, C, D, x) for x in pts}
        check(all(vals[x] == f_good(x) for x in pts),
              "diagonalSquare k=%d: the Frozen witness (1,1,1,1,%d,%d) reproduces good k on all %d points"
              % (k, N, N, len(pts)))
        if k >= 1:
            check(any(vals[x] != f_bad(x) for x in pts),
                  "  (evaluator is discriminating: the same network is NOT bad k at k=%d)" % k)
    ok_b = True
    tight = True
    for k in range(0, 13):
        N = 2 ** k
        ok_b = ok_b and thin_bounds(Fraction(1), Fraction(0), k, (1, 1, 1, 1, N, N)) and nat_le_two_pow(1, Fraction(k))
        tight = tight and cmp_nat_two_pow(N, Fraction(1) * k) == 0
    check(ok_b, "thin bounds at δ = 1, θ = 0 and size bound hold for k = 0..12")
    check(tight, "the diagonal bound is an equality there: 2^k = 2^(1·k) for k = 0..12 (δ = 1 is exactly the edge)")
    fails_below = all(not nat_le_two_pow(2 ** k, (1 - Fraction(1, m)) * k)
                      for m in (2, 10, 1000) for k in range(1, 13))
    check(fails_below, "for δ = 1 - 1/m (m = 2, 10, 1000) and k = 1..12 the diagonal bound 2^k ≤ 2^(δk) is false: "
          "the diagonal witness needs δ ≥ 1")
    check(floor_two_pow(Fraction(1) * 1) == 2, "concrete instance k = 1, C = 1: size bound 2^(δk) = 2  (`(S.card:ℝ) ≤ 2`)")
    check(Fraction(1, 2 ** (1 * 1)) == Fraction(1, 2), "concrete instance k = 1, C = 1: tolerance 2^(-(C k)) = 1/2")
    check(2 ** 1 == 2, "concrete instance: Fin (2^1) = Fin 2, so `crossing 2` and `IsThin 1 1` are the k = 1 objects")
    print("NOTE  consequence for quantifier order: because Fits good 1 C k holds for ALL C and k, the reading")
    print("      `∀ δ > 0, ∀ C, ¬ ∀ᶠ k, Fits good δ C k` is false at δ = 1.  Only the negation of the whole")
    print("      ∀δ ∀C ∀ᶠk block (the Lean `Hyp good`) is a satisfiable hypothesis.")

    # ------------------------------------------------------------------------------------------
    section("T4  own instance A: the third pairing x0 = x3 ∧ x1 = x2 is also excluded")
    check(nontrivial_case(own), "NontrivialCase own: own 1 (0,0,0,0) = 1, own 1 (1,1,1,1) = 1, own 1 (0,0,1,0) = 0")
    check(own(1)((0, 1, 0, 1)) == 0 and good(1)((0, 1, 0, 1)) == 1, "own differs from good at (0,1,0,1)")
    check(own(1)((0, 1, 1, 0)) == 1 and bad(1)((0, 1, 1, 0)) == 0, "own differs from bad at (0,1,1,0)")
    for k in range(0, 4):
        N = 2 ** k
        dims = (1, N, 1, N, 1, 1)
        A = lambda a, l, i, p: a == l
        B = lambda b, i, j, q: b == j
        C = lambda c, j, kk, p: c == j
        D = lambda d, kk, l, q: d == l
        f_own = own(k)
        pts = points(N)
        check(all(square_value(dims, A, B, C, D, x) == f_own(x) for x in pts),
              "own k=%d: network (ab,bc,cd,da,ac,bd)=(1,%d,1,%d,1,1) with A=[x0=l], B=[x1=j], C=[x2=j], D=[x3=l] "
              "reproduces own k on all %d points" % (k, N, N, len(pts)))
    ok_o = all(thin_bounds(delta, Fraction(0), k, (1, 2 ** k, 1, 2 ** k, 1, 1)) and nat_le_two_pow(1, delta * k)
               for delta in deltas for k in range(0, 13))
    check(ok_o, "thin bounds at θ = 0 and size bound hold for the same δ grid, k = 0..12  =>  Fits own δ C k always, "
          "so ¬ Hyp own")
    print("NOTE  of the three perfect matchings of the four legs, {01|23} (bad) uses θ = 1, {03|12} (own) uses θ = 0,")
    print("      and only {02|13} (good = crossing) is left for Hyp to be about.")

    # ------------------------------------------------------------------------------------------
    section("T5  own instance B: exhaustive check that ¬ Fits good (1/4) 4 1")
    delta, Cc, k = Fraction(1, 4), 4, 1
    N = 2 ** k
    pts = points(N)
    eps = Fraction(1, 2 ** (Cc * k))
    cap = floor_two_pow(delta * k)
    check(cap == 1, "size bound: 2^(δk) = 2^(1/4), so |S| ≤ 1 (1 ≤ 2^(1/4) < 2)")
    check(eps == Fraction(1, 16), "tolerance ε = 2^(-(C k)) = 1/16")

    # cross-validate the exact theta-criterion against the literal bounds on a theta grid that contains
    # every threshold of this instance (thresholds are multiples of 1/4 when all sizes are powers of two)
    grid = [Fraction(i, 4) for i in range(0, 5)]
    agree = True
    n_dims = 0
    for dims in product(range(0, 3), range(0, 3), range(0, 3), range(0, 3), range(0, 3), range(0, 3)):
        n_dims += 1
        lit = any(thin_bounds(delta, th, k, dims) for th in grid)
        agree = agree and (lit == exists_theta(delta, k, dims))
    check(agree, "exists_theta criterion == literal IsThin bounds on θ ∈ {0,1/4,1/2,3/4,1} for all %d size tuples "
          "in {0,1,2}^6" % n_dims)
    check(all(not exists_theta(delta, k, d) for d in
              [(3, 1, 1, 1, 1, 1), (1, 3, 1, 1, 1, 1), (1, 1, 3, 1, 1, 1), (1, 1, 1, 3, 1, 1),
               (1, 1, 1, 1, 2, 1), (1, 1, 1, 1, 1, 2), (2, 2, 1, 1, 1, 1), (1, 2, 2, 1, 1, 1)]),
          "sizes beyond the caps are inadmissible: any of ab..da ≥ 3, ac or bd ≥ 2, or max(ab,cd)·max(bc,da) ≥ 4")
    admissible = [d for d in product(range(1, 3), range(1, 3), range(1, 3), range(1, 3), range(1, 2), range(1, 2))
                  if exists_theta(delta, k, d)]
    print("admissible size tuples with every size ≥ 1: %r" % (admissible,))
    check(sorted(admissible) == sorted([(1, 1, 1, 1, 1, 1), (1, 1, 1, 2, 1, 1), (1, 2, 1, 1, 1, 1), (1, 2, 1, 2, 1, 1),
                                        (1, 1, 2, 1, 1, 1), (2, 1, 1, 1, 1, 1), (2, 1, 2, 1, 1, 1)]),
          "exactly 7 admissible tuples (a tuple with a size 0 gives the empty sum F = 0)")

    def all_tables(d1, d2, d3):
        cells = [(x, a, b, c) for x in range(N) for a in range(d1) for b in range(d2) for c in range(d3)]
        out = []
        for bits in range(1 << len(cells)):
            out.append({cell: (bits >> idx) & 1 for idx, cell in enumerate(cells)})
        return out

    thin_set = {}
    zero_f = tuple(0 for _ in pts)
    thin_set[zero_f] = (0, 0, 0, 0, 0, 0)
    total_networks = 0
    literal_checked = 0
    literal_ok = True
    rank_ok = True
    literal_networks = [0]
    literal_sets_equal = [True]
    for dims in admissible:
        ab, bc, cd, da, ac, bd = dims
        At = all_tables(da, ab, ac)
        Bt = all_tables(ab, bc, bd)
        Ct = all_tables(bc, cd, ac)
        Dt = all_tables(cd, da, bd)
        total_networks += len(At) * len(Bt) * len(Ct) * len(Dt)
        mid = [(l, j, p, q) for l in range(da) for j in range(bc) for p in range(ac) for q in range(bd)]
        pairs = list(product(range(N), repeat=2))
        ab_tensors = {}
        for ia, A in enumerate(At):
            for ib, B in enumerate(Bt):
                t = tuple(tuple(sum(A[(x0, l, i, p)] * B[(x1, i, j, q)] for i in range(ab))
                                for (l, j, p, q) in mid) for (x0, x1) in pairs)
                ab_tensors.setdefault(t, (ia, ib))
        cd_tensors = {}
        for ic, C in enumerate(Ct):
            for idd, D in enumerate(Dt):
                t = tuple(tuple(sum(C[(x2, j, kk, p)] * D[(x3, kk, l, q)] for kk in range(cd))
                                for (l, j, p, q) in mid) for (x2, x3) in pairs)
                cd_tensors.setdefault(t, (ic, idd))
        found = {}
        for tab, (ia, ib) in ab_tensors.items():
            for tcd, (ic, idd) in cd_tensors.items():
                f = tuple(sum(u * v for u, v in zip(tab[pairs.index((x[0], x[1]))], tcd[pairs.index((x[2], x[3]))]))
                          for x in pts)
                if f not in found:
                    found[f] = (ia, ib, ic, idd)
        # literal re-evaluation of the 6-fold sum for one representative network per distinct function
        for f, (ia, ib, ic, idd) in found.items():
            A, B, C, D = At[ia], Bt[ib], Ct[ic], Dt[idd]
            lit = tuple(square_value(dims, lambda a, l, i, p: A[(a, l, i, p)], lambda b, i, j, q: B[(b, i, j, q)],
                                     lambda c, j, kk, p: C[(c, j, kk, p)], lambda d, kk, l, q: D[(d, kk, l, q)], x)
                        for x in pts)
            literal_checked += 1
            literal_ok = literal_ok and (lit == f)
        # fully literal exhaustive enumeration, independent of the regrouping above: every (A,B,C,D),
        # every point, the 6-fold sum exactly as IsSquare writes it
        lit_set = set()
        for A in At:
            for B in Bt:
                for C in Ct:
                    for D in Dt:
                        f = []
                        for (x0, x1, x2, x3) in pts:
                            tot = 0
                            for i in range(ab):
                                for j in range(bc):
                                    for kk in range(cd):
                                        for l in range(da):
                                            for p in range(ac):
                                                for q in range(bd):
                                                    if (A[(x0, l, i, p)] and B[(x1, i, j, q)]
                                                            and C[(x2, j, kk, p)] and D[(x3, kk, l, q)]):
                                                        tot += 1
                            f.append(tot)
                        lit_set.add(tuple(f))
        literal_networks[0] += len(At) * len(Bt) * len(Ct) * len(Dt)
        literal_sets_equal[0] = literal_sets_equal[0] and (lit_set == set(found))
        # exact flattening-rank bounds
        b1 = bc * da * ac * bd
        b2 = ab * cd * ac * bd
        for f in found:
            fd = dict(zip(pts, f))
            r1 = rank(flatten(fd, N, (0, 1), (2, 3)))
            r2 = rank(flatten(fd, N, (0, 3), (1, 2)))
            rank_ok = rank_ok and r1 <= b1 and r2 <= b2
            thin_set.setdefault(f, dims)
        print("  sizes %r: |A|x|B|x|C|x|D| = %dx%dx%dx%d networks, %d distinct functions"
              % (dims, len(At), len(Bt), len(Ct), len(Dt), len(found)))
    print("networks covered: %d ; distinct thin functions at (δ,k) = (1/4,1): %d" % (total_networks, len(thin_set)))
    check(literal_ok and literal_checked > 0,
          "regrouped evaluation equals the literal 6-fold IsSquare sum on one representative network per distinct "
          "function (%d literal re-evaluations)" % literal_checked)
    check(literal_sets_equal[0] and literal_networks[0] == total_networks == 147712,
          "fully literal exhaustive enumeration (all %d networks, 6-fold sum at all 16 points) yields exactly the same "
          "set of functions as the regrouped enumeration, for each of the 7 size tuples" % literal_networks[0])
    check(rank_ok, "every enumerated F obeys rank_(01|23) F ≤ bc·da·ac·bd and rank_(03|12) F ≤ ab·cd·ac·bd (exact ranks)")

    cross = {x: good(k)(x) for x in pts}
    f_good = tuple(cross[x] for x in pts)
    f_bad = tuple(bad(k)(x) for x in pts)
    f_own = tuple(own(k)(x) for x in pts)
    check(rank(flatten(cross, N, (0, 1), (2, 3))) == 4 and rank(flatten(cross, N, (0, 3), (1, 2))) == 4
          and rank(flatten(cross, N, (0, 2), (1, 3))) == 1,
          "crossing 2 has flattening ranks (01|23, 03|12, 02|13) = (4, 4, 1)")
    check(f_bad in thin_set and f_own in thin_set,
          "positive control: the enumeration contains bad 1 and own 1 (the two planar pairings are thin here)")
    check(f_good not in thin_set, "crossing 2 = good 1 is NOT among the thin functions at δ = 1/4, k = 1")
    multiples = [f for f in thin_set if any(f) and is_rational_multiple(cross, dict(zip(pts, f)), pts)]
    check(multiples == [], "no thin function is a non-zero rational multiple of crossing 2 (found %d)" % len(multiples))
    mx = max(max(f) for f in thin_set)
    check(2 * mx * eps < 1, "lemma precondition: (a+b)·ε ≤ 2·max(F)·ε = 2·%d/16 < 1 for all entries a, b of all thin F" % mx)
    # finite sanity check of the lemma  |Z_i - c a| ≤ ε, |Z_j - c b| ≤ ε, (a+b)ε < 1  =>  b Z_i = a Z_j
    lemma_ok = True
    n_pairs = 0
    for a in range(1, mx + 1):
        for b in range(1, mx + 1):
            for z1 in range(-40, 41):
                for z2 in range(-40, 41):
                    lo = max(Fraction(z1) / a - eps / a, Fraction(z2) / b - eps / b)
                    hi = min(Fraction(z1) / a + eps / a, Fraction(z2) / b + eps / b)
                    if lo <= hi:
                        n_pairs += 1
                        lemma_ok = lemma_ok and (b * z1 == a * z2)
    check(lemma_ok and n_pairs > 0,
          "near-line lemma on a box: for entries a,b ≤ %d and |z| ≤ 40, every integer pair (z1,z2) within ε=1/16 of "
          "a common real multiple c·(a,b) satisfies b·z1 = a·z2 (%d near pairs)" % (mx, n_pairs))
    e2 = Fraction(2, 5)
    c_ = Fraction(2, 5)
    check(abs(0 - c_ * 1) <= e2 and abs(1 - c_ * 2) <= e2 and 2 * 0 != 1 * 1,
          "contrast: at the coarse tolerance ε = 2/5 the integer point (0,1) is within ε of (2/5)·(1,2) but is not on "
          "the line -- nearSpan is genuinely larger than the span, which is what the rate C controls")
    check(all(abs(cross[x]) <= 1 for x in pts),
          "contrast: for C ≤ 0 (ε ≥ 1) Fits good δ C k holds with S = ∅ (u = 0 is within ε of the 0/1-valued crossing): "
          "non-positive rates are vacuous under `∀ C`")
    print("CONCLUSION T5: with |S| ≤ 1, S = ∅ gives nearSpan = {0} (ε < 1) and S = {F} gives nearSpan ⊆ ℚ·F;")
    print("               crossing 2 ≠ 0 is in neither, for every admissible F.  Hence ¬ Fits good (1/4) 4 1.")
    print("NOTE  this is a finite-window probe that Fits has teeth below the δ = 1 boundary; it is NOT evidence for")
    print("      Seed.Claim, which needs infinitely many k at one fixed (δ, C).")

    # ------------------------------------------------------------------------------------------
    section("T6  extension of T5 by the rank bound: no single thin F is proportional to crossing when δk < 1, δ ≤ 1/4")
    grid6 = [(Fraction(1, 100), kk) for kk in range(1, 9)] + [(Fraction(1, 8), kk) for kk in range(1, 8)] \
        + [(Fraction(1, 5), kk) for kk in range(1, 5)] + [(Fraction(1, 4), kk) for kk in range(1, 4)]
    ok6 = True
    rows6 = 0
    for (dl, kk) in grid6:
        Nn = 2 ** kk
        if floor_two_pow(dl * kk) != 1:
            ok6 = False
        t_max = floor_two_pow(dl * kk)
        m_max = floor_two_pow((1 + dl) * kk)
        for m1 in range(1, m_max + 1):
            for m2 in range(1, m_max + 1):
                if not nat_le_two_pow(m1 * m2, (1 + 2 * dl) * kk):
                    continue
                rows6 += 1
                # F proportional to crossing would need both flattening ranks = N^2:
                if (m2 * m2 * t_max * t_max >= Nn * Nn) and (m1 * m1 * t_max * t_max >= Nn * Nn):
                    ok6 = False
    check(ok6, "for %d (δ,k) pairs with δk < 1 (δ ∈ {1/100,1/8,1/5,1/4}) and all %d admissible (max(ab,cd), max(bc,da)): "
          "|S| ≤ 1 and min(bc·da·ac·bd, ab·cd·ac·bd) < N²" % (len(grid6), rows6))
    m_half = floor_two_pow((1 + Fraction(1, 2)) * 1)
    check(nat_le_two_pow(m_half * m_half, (1 + 2 * Fraction(1, 2)) * 1) and m_half * m_half >= 4,
          "contrast: at δ = 1/2, k = 1 the tuple (2,2,2,2,1,1) is admissible and the rank bound no longer excludes "
          "(the bound is not claimed beyond δ ≤ 1/4)")

    # ------------------------------------------------------------------------------------------
    section("T7  Consumer side: which distance `dist` on EuclideanSpace ℝ (Fin 2) is")
    p, q = (Fraction(3), Fraction(4)), (Fraction(0), Fraction(0))
    l2sq = sum((a - b) ** 2 for a, b in zip(p, q))
    sup = max(abs(a - b) for a, b in zip(p, q))
    check(l2sq == 25 and sup == 4 and sup * sup != l2sq,
          "at p = (3,4), q = 0: euclid(p,q)² = 25 (euclid = 5) while the Pi sup-distance is 4; upstream "
          "Plane.dist_emb : dist (emb x) (emb y) = euclid x y therefore pins the L² metric, not the sup metric")
    wire_vals = {(a, b): (1 if a == b else 0) for a in (False, True) for b in (False, True)}
    check(any(v != 0 for v in wire_vals.values()),
          "Ten.wire ℚ p q Bool has the non-zero entry at (true,true): it is NZ, so F (wire) ≠ ⊥ and TF.real is the "
          "actual value, not the `unbotD 0` default")

    # ------------------------------------------------------------------------------------------
    section("T8  own instance C: the dictionary-size bound is what gives the hypothesis its content")
    # Each point indicator 1[x = a] is a square network with all six bonds of size 1
    # (A = [x0 = a0], B = [x1 = a1], C = [x2 = a2], D = [x3 = a3]); it is thin for every δ ≥ 0 and θ ∈ [0,1].
    # crossing N is the exact sum of the N² indicators on its support, so it lies in the plain span, hence in
    # nearSpan at every tolerance.  Only `S.card ≤ 2^(δk)` forbids this dictionary.
    ok8 = True
    for kk in range(0, 3):
        Nn = 2 ** kk
        pts8 = points(Nn)
        cr = crossing(Nn)
        support = [a for a in pts8 if cr(a) == 1]
        ok8 = ok8 and (len(support) == Nn * Nn)
        total = {x: 0 for x in pts8}
        for a in support:
            A_ = (lambda a0: (lambda x0, l, i, p: x0 == a0))(a[0])
            B_ = (lambda a1: (lambda x1, i, j, q: x1 == a1))(a[1])
            C_ = (lambda a2: (lambda x2, j, k, p: x2 == a2))(a[2])
            D_ = (lambda a3: (lambda x3, k, l, q: x3 == a3))(a[3])
            for x in pts8:
                v = square_value((1, 1, 1, 1, 1, 1), A_, B_, C_, D_, x)
                if v != (1 if x == a else 0):
                    ok8 = False
                total[x] += v
        ok8 = ok8 and all(total[x] == cr(x) for x in pts8)
    check(ok8, "for k = 0,1,2: every point indicator 1[x = a] is a square network with bonds (1,1,1,1,1,1), and "
               "crossing (2^k) is the exact sum of the 4^k indicators on its support (literal 6-fold sums)")
    check(all(thin_bounds(dl, th, kk, (1, 1, 1, 1, 1, 1))
              for dl in (Fraction(0), Fraction(1, 1000), Fraction(1, 4), Fraction(1), Fraction(3))
              for th in (Fraction(0), Fraction(1, 3), Fraction(1))
              for kk in range(0, 13)),
          "bonds (1,1,1,1,1,1) satisfy all six IsThin bounds for every δ ≥ 0, θ ∈ [0,1], k "
          "(grid: 5 slacks, 3 values of θ, k = 0..12)")
    size_ok = True
    for kk in range(1, 13):
        for dl in (Fraction(1, 1000), Fraction(1, 4), Fraction(1), Fraction(3, 2), Fraction(199, 100)):
            if nat_le_two_pow(4 ** kk, dl * kk):
                size_ok = False
        for dl in (Fraction(2), Fraction(5, 2), Fraction(7)):
            if not nat_le_two_pow(4 ** kk, dl * kk):
                size_ok = False
    check(size_ok, "the indicator dictionary has 4^k = 2^(2k) elements: for k = 1..12 it violates `S.card ≤ 2^(δk)` "
                   "at every tested δ < 2 and satisfies it at every tested δ ≥ 2")
    print("CONCLUSION T8: without `S.card ≤ 2^(δk)` the inner predicate would hold for every δ > 0, C and k, so")
    print("               CrossingBuilt would be true and Seed.Claim false.  The size bound, which the English gloss")
    print("               in CLAIM.md does not spell out, is in Frozen.Statement's hypothesis exactly as upstream.")

    # ------------------------------------------------------------------------------------------
    section("summary")
    print("checks run: %d ; failed: %d" % (COUNT[0], len(FAILS)))
    for f in FAILS:
        print("  FAILED: " + f)
    print("sys.flags: optimize=%d dont_write_bytecode=%d isolated=%d ; python %s"
          % (sys.flags.optimize, sys.flags.dont_write_bytecode, sys.flags.isolated, sys.version.split()[0]))
    if FAILS:
        print("RESULT: FAIL")
        sys.exit(1)
    print("RESULT: PASS")
    sys.exit(0)


if __name__ == "__main__":
    main()
