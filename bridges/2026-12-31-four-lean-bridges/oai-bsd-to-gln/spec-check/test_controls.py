#!/usr/bin/env python3
"""Independent re-computation of the three controls named in CLAIM.md for claim C1:

  (a) Frozen.satisfier  -- unit axes and diagonal sqrt 2 on the Euclidean plane
  (b) Frozen.excluded   -- first-axis projection keeps the horizontal unit, collapses the vertical
  (c) Frozen.boundary   -- one-bit crossing, singleton thin dictionary, slack 1, any real rate C

Nothing here runs Lean.  The definitions are transcribed from TYPES.txt and evaluated with exact
arithmetic (int / Fraction).  No `assert` statements, so behaviour is identical under -O.
Exit status 0 iff every check passes.
"""
from fractions import Fraction
from itertools import product
import sys

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok), detail))
    line = ("PASS" if ok else "FAIL") + " | " + name
    if detail:
        line += " | " + detail
    print(line)


def info(text):
    print("INFO | " + text)


# ------------------------------------------------------------------------------------------
# exact helpers
# ------------------------------------------------------------------------------------------
def le_two_rpow(n, r):
    """Exact truth value of  (n : R) <= 2 ^ r  for a natural n and a rational exponent r.

    2 ^ r is Real.rpow with base 2 > 0.  For n >= 1 and r = u / v (v > 0):
    n <= 2^(u/v)  <=>  n^v <= 2^u  (x -> x^v is increasing on positives); for u < 0 the right side is < 1.
    """
    r = Fraction(r)
    if n == 0:
        return True
    u, v = r.numerator, r.denominator
    if u < 0:
        return False
    return n ** v <= 2 ** u


def thin_caps_at_theta(delta, k, theta, dims):
    """The conjunction of IsThin's bounds for explicit rational theta (TYPES.txt lines 189-197)."""
    ab, bc, cd, da, ac, bd = dims
    d, t = Fraction(delta), Fraction(theta)
    return (0 <= t and t <= 1
            and le_two_rpow(ab, (t + d) * k) and le_two_rpow(cd, (t + d) * k)
            and le_two_rpow(bc, (1 - t + d) * k) and le_two_rpow(da, (1 - t + d) * k)
            and le_two_rpow(ac, d * k) and le_two_rpow(bd, d * k))


def thin_dims_feasible(delta, k, dims):
    """Exists a REAL theta in [0,1] meeting the six caps (k >= 1).  Exact.

    For n >= 1:  n <= 2^((theta+delta)k)   <=> theta >= log2(n)/k - delta
                 n <= 2^((1-theta+delta)k) <=> theta <= 1 + delta - log2(n)/k
    A closed interval [max lows, min ups] is non-empty iff every low is <= every up.
    """
    ab, bc, cd, da, ac, bd = dims
    d = Fraction(delta)
    if not (le_two_rpow(ac, d * k) and le_two_rpow(bd, d * k)):
        return False
    lows = [n for n in (ab, cd) if n >= 1]
    ups = [n for n in (bc, da) if n >= 1]
    for n in lows + ups:                      # against the trivial bounds theta <= 1 resp. theta >= 0
        if not le_two_rpow(n, (1 + d) * k):
            return False
    for n in lows:
        for m in ups:
            if not le_two_rpow(n * m, (1 + 2 * d) * k):
                return False
    return True


def crossing(x):
    """GaussianFoundations.Seed.crossing N x = if x 0 = x 2 /\\ x 1 = x 3 then 1 else 0."""
    return 1 if (x[0] == x[2] and x[1] == x[3]) else 0


def square_value(dims, A, B, C, D, x):
    """Right-hand side of IsSquare, literally (TYPES.txt lines 198-211).

    A : Fin N -> Fin da -> Fin ab -> Fin ac -> Bool     used as A (x 0) l i p
    B : Fin N -> Fin ab -> Fin bc -> Fin bd -> Bool     used as B (x 1) i j q
    C : Fin N -> Fin bc -> Fin cd -> Fin ac -> Bool     used as C (x 2) j k p
    D : Fin N -> Fin cd -> Fin da -> Fin bd -> Bool     used as D (x 3) k l q
    """
    ab, bc, cd, da, ac, bd = dims
    total = 0
    for i in range(ab):
        for j in range(bc):
            for k in range(cd):
                for l in range(da):
                    for p in range(ac):
                        for q in range(bd):
                            if A(x[0], l, i, p) and B(x[1], i, j, q) and C(x[2], j, k, p) and D(x[3], k, l, q):
                                total += 1
    return total


# ------------------------------------------------------------------------------------------
# (a) satisfier
# ------------------------------------------------------------------------------------------
def sqdist(p, q):
    return sum((Fraction(a) - Fraction(b)) ** 2 for a, b in zip(p, q))


def l1dist(p, q):
    return sum(abs(Fraction(a) - Fraction(b)) for a, b in zip(p, q))


def supdist(p, q):
    return max(abs(Fraction(a) - Fraction(b)) for a, b in zip(p, q))


ORIGIN, EAST, NORTH = (0, 0), (1, 0), (0, 1)   # Frozen.origin / east / north = !2[0,0], !2[1,0], !2[0,1]


def run_satisfier():
    info("(a) satisfier: NontrivialCase F := F.dist origin east = 1 /\\ F.dist origin north = 1 /\\ F.dist east north = sqrt 2")
    info("    under Hyp F the conjunct F.dist = dist turns these into Euclidean (PiLp 2) distances")
    check("a1 dist origin east = 1 (squared distance 1)", sqdist(ORIGIN, EAST) == 1)
    check("a2 dist origin north = 1 (squared distance 1)", sqdist(ORIGIN, NORTH) == 1)
    check("a3 dist east north = sqrt 2 (squared distance 2, and 2 is not a rational square)",
          sqdist(EAST, NORTH) == 2 and all(Fraction(n, m) ** 2 != 2 for n in range(0, 60) for m in range(1, 60)))
    # The third conjunct discriminates the instance of Dist on the plane.
    check("a4 the sup metric would give dist east north = 1, not sqrt 2", supdist(EAST, NORTH) == 1 and 1 ** 2 != 2)
    check("a5 the l1 metric would give dist east north = 2, not sqrt 2", l1dist(EAST, NORTH) == 2 and 2 ** 2 != 2)
    # l^p with p = n/4: dist east north = (1 + 1)^(1/p) = 2^(4/n).  Raise both sides to the power 2n:
    # (2^(4/n))^(2n) = 2^8  versus  (sqrt 2)^(2n) = 2^n.  Equal iff n = 8, i.e. p = 2.
    agree = [Fraction(n, 4) for n in range(4, 41) if 2 ** 8 == 2 ** n]
    check("a6 among l^p metrics (p = 1, 1.25, ..., 10) only p = 2 gives diagonal sqrt 2", agree == [Fraction(2)])
    check("a7 the two unit conjuncts hold in every l^p metric, so only the diagonal conjunct pins p = 2",
          supdist(ORIGIN, EAST) == l1dist(ORIGIN, EAST) == 1 and supdist(ORIGIN, NORTH) == l1dist(ORIGIN, NORTH) == 1)
    # NontrivialCase is a consequence of Hyp alone (the Lean proof rewrites with hg.2 and computes),
    # so every witness of HasFlat Plane Q satisfies it; it is a metric sanity check, not an extra hypothesis.
    info("    NontrivialCase follows from Hyp alone; `good` is Classical.choose (Dim.final_hasFlat 2)")


# ------------------------------------------------------------------------------------------
# (b) excluded
# ------------------------------------------------------------------------------------------
def project(x):
    """Frozen.project x = !2[x 0, 0]."""
    return (x[0], 0)


def run_excluded():
    info("(b) excluded: bad := good.pull project, (F.pull f).dist x y = F.dist (f x) (f y)  [TF.pull_dist]")
    check("b1 project origin = origin (defeq used by `exact satisfier.1.1` and `dist_self origin`)", project(ORIGIN) == ORIGIN)
    check("b2 project east = east", project(EAST) == EAST)
    check("b3 project north = origin", project(NORTH) == ORIGIN)
    check("b4 bad.dist origin east = good.dist origin east = 1 (horizontal unit preserved)",
          sqdist(project(ORIGIN), project(EAST)) == 1)
    check("b5 bad.dist origin north = dist origin origin = 0 (vertical unit collapsed)",
          sqdist(project(ORIGIN), project(NORTH)) == 0)
    check("b6 so bad.dist != dist: they differ at (origin, north): 0 vs 1",
          sqdist(project(ORIGIN), project(NORTH)) != sqdist(ORIGIN, NORTH))
    pts = [(Fraction(a, 2), Fraction(b, 2)) for a in range(-4, 5) for b in range(-4, 5)]
    check("b7 project is idempotent on a 9x9 half-integer grid", all(project(project(p)) == project(p) for p in pts))
    check("b8 pulled-back distance never exceeds the Euclidean one (it is a genuine pseudo-metric, just not `dist`)",
          all(sqdist(project(p), project(q)) <= sqdist(p, q) for p in pts for q in pts))
    disagree = sum(1 for p in pts for q in pts if sqdist(project(p), project(q)) != sqdist(p, q))
    info("    pulled-back distance differs from dist on %d of %d grid pairs" % (disagree, len(pts) ** 2))
    check("b9 the exclusion is carried by the conjunct F.dist = dist alone (bad.Modular holds by Modular.pull)", disagree > 0)


# ------------------------------------------------------------------------------------------
# (c) boundary
# ------------------------------------------------------------------------------------------
def run_boundary():
    info("(c) boundary C: exists S, card S <= 2^(1*1) /\\ (forall F in S, IsThin 1 1 F) /\\ crossing(2^1) in nearSpan Q (2^(-(C*1))) S")
    N = 2
    dims = (1, 1, 1, 1, 2, 2)              # ab bc cd da ac bd, as in `refine <0, 1, 1, 1, 1, 2, 2, ...>`
    A = lambda a, l, i, p: a == p          # fun a _ _ p => decide (a = p)
    B = lambda b, i, j, q: b == q          # fun b _ _ q => decide (b = q)
    C = lambda c, j, k, p: c == p          # fun c _ _ p => decide (c = p)
    D = lambda d, k, l, q: d == q          # fun d _ _ q => decide (d = q)
    xs = list(product(range(N), repeat=4))
    bad = [x for x in xs if square_value(dims, A, B, C, D, x) != crossing(x)]
    check("c1 oneBitSquare: IsSquare 1 1 1 1 2 2 (crossing 2) with the four `decide` tensors, all 16 inputs", not bad, str(bad))
    check("c2 crossing 2 is not constant (4 ones, 12 zeros): the witness is not degenerate",
          sum(crossing(x) for x in xs) == 4 and len(xs) == 16)
    check("c3 IsThin 1 1 at theta = 0: 1<=2, 1<=2, 1<=4, 1<=4, 2<=2, 2<=2", thin_caps_at_theta(1, 1, 0, dims))
    grid = [Fraction(n, 1000) for n in range(0, 1001)]
    check("c4 the same dims pass for every theta in {0, 1/1000, ..., 1}", all(thin_caps_at_theta(1, 1, t, dims) for t in grid))
    check("c5 diagonal alphabets attain their cap: ac = bd = 2 = 2^(1*1), and 3 would not fit",
          le_two_rpow(2, Fraction(1)) and not le_two_rpow(3, Fraction(1)))
    check("c6 dictionary size: 1 <= 2^(1*1) = 2 (cap not attained by the singleton; 2 fits, 3 does not)",
          le_two_rpow(1, Fraction(1)) and le_two_rpow(2, Fraction(1)) and not le_two_rpow(3, Fraction(1)))
    # nearSpan membership: crossing is itself in S, so u := v gives sup-error 0 <= eps = 2^(-C) for every real C,
    # because Real.rpow of a positive base is positive.  Membership needs only 0 <= eps (mem_nearSpan).
    check("c7 Near eps S (crossing) with u = crossing has sup-error 0 (<= eps for every real C since 2^(-C) > 0)",
          max(abs(crossing(x) - crossing(x)) for x in xs) == 0)
    check("c8 displayed instance C = 1: eps = 2^(-1) = 1/2 and cap 2^(1*1) = 2", Fraction(1, 2 ** 1) == Fraction(1, 2))
    # delta = 1 is exactly where this witness starts to exist (one-bit case).
    deltas = [Fraction(n, 100) for n in range(1, 301)]
    ok = all(thin_dims_feasible(d, 1, dims) == (d >= 1) for d in deltas)
    check("c9 the witness dims (1,1,1,1,2,2) are thin at k = 1 iff delta >= 1 (delta = 0.01 .. 3.00)", ok)
    check("c10 theta-existence helper agrees with the theta grid for the witness (delta = 1/2, 1, 3/2)",
          all(thin_dims_feasible(d, 1, dims) == any(thin_caps_at_theta(d, 1, t, dims) for t in grid)
              for d in (Fraction(1, 2), Fraction(1), Fraction(3, 2))))
    # the same construction at more bits: crossing(2^k) = IsSquare 1 1 1 1 2^k 2^k, thin at delta = 1
    for k in (2, 3):
        n = 2 ** k
        dk = (1, 1, 1, 1, n, n)
        mism = sum(1 for x in product(range(n), repeat=4) if square_value(dk, A, B, C, D, x) != crossing(x))
        check("c11 k = %d: crossing(%d) = IsSquare 1 1 1 1 %d %d and thin at delta = 1, not at delta = 99/100" % (k, n, n, n),
              mism == 0 and thin_dims_feasible(1, k, dk) and not thin_dims_feasible(Fraction(99, 100), k, dk))


# ------------------------------------------------------------------------------------------
# logical shape of Statement / adapter
# ------------------------------------------------------------------------------------------
def run_logic():
    info("(d) shape: Statement := H -> Cl with H := HasFlat Plane Q, Cl := Seed.Claim; adapter h := of_claim (h final_hasFlat)")
    rows = []
    for H in (False, True):
        for Cl in (False, True):
            rows.append((H, Cl, (not H) or Cl))
    for H, Cl, St in rows:
        info("    H=%-5s Cl=%-5s Statement=%s" % (H, Cl, St))
    check("d1 with H true (Dim.final_hasFlat 2) the Statement has the truth value of Seed.Claim",
          all(St == Cl for H, Cl, St in rows if H))
    check("d2 Statement can be weaker than Seed.Claim only where H is false", [(H, Cl) for H, Cl, St in rows if St != Cl] == [(False, False)])
    check("d3 adapter is sound: Statement and H together force Cl", all(Cl for H, Cl, St in rows if St and H))


def main():
    info("python %s optimize=%d" % (sys.version.split()[0], sys.flags.optimize))
    run_satisfier()
    run_excluded()
    run_boundary()
    run_logic()
    failed = [r for r in RESULTS if not r[1]]
    print("SUMMARY | %d checks, %d failed" % (len(RESULTS), len(failed)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
