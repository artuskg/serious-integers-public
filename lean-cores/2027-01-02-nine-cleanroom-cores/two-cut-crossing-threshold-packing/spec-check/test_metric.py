#!/usr/bin/env python3
"""T5 blind specification check -- packet [packet id withheld] -- metric clause.

Standalone (stdlib only).  Reads no packet file.  No bare `assert`: every
check goes through check(); exit status is nonzero on any failure, so the
script behaves identically under `python3 -B` and `python3 -B -O`.

Part A (exact rationals) re-evaluates the last three conjuncts of
Frozen.Statement:
    2*(1^2+1^2) < (29/20)^2 + (29/20)^2
    supPoints.StrictGap     400 (7989/20)     on  R x R       (sup metric)
    taxicabPoints.StrictGap 800 (7989/10)     on  WithLp 1 (R x R)  (l1 metric)
with Points.lhs / first / second transcribed literally, and the negated
last premise of `dual` (Frozen.CAT.Rigidity.DualInput) for both planes.

Part B (illustration only, NOT part of the Statement) evaluates the same
eight points in the Euclidean metric, and one Euclidean configuration for
an asymmetric rate tuple, using 60-digit decimal square roots with margins
many orders of magnitude above the rounding error.
"""
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

FAILS = []
COUNT = [0]


def check(cond, label):
    COUNT[0] += 1
    ok = bool(cond)
    print(("PASS  " if ok else "FAIL  ") + label)
    if not ok:
        FAILS.append(label)
    return ok


def d_sup(a, b):
    """Prod.dist_eq on R x R: max of coordinate distances."""
    return max(abs(a[0] - b[0]), abs(a[1] - b[1]))


def d_l1(a, b):
    """WithLp.prod_dist_eq_add at p = 1: sum of coordinate distances."""
    return abs(a[0] - b[0]) + abs(a[1] - b[1])


def lhs(z, dist, t, u):
    return t * dist(z["x"], z["x'"]) + u * dist(z["y"], z["y'"])


def first(z, dist, t, u, p):
    return (t * (dist(z["x"], z["a"]) + dist(z["x'"], z["b"]))
            + u * (dist(z["y"], z["a"]) + dist(z["y'"], z["b"]))
            + p * dist(z["a"], z["b"]))


def second(z, dist, t, u, q):
    return (t * (dist(z["x"], z["c"]) + dist(z["x'"], z["d"]))
            + u * (dist(z["y'"], z["c"]) + dist(z["y"], z["d"]))
            + q * dist(z["c"], z["d"]))


H = Fr(1, 2)
KEYS = ["x", "x'", "y", "y'", "a", "b", "c", "d"]
supPoints = dict(zip(KEYS, [
    (Fr(100), Fr(0)), (Fr(-100), Fr(0)), (Fr(0), Fr(100)), (Fr(0), Fr(-100)),
    (H, H), (-H, -H), (H, -H), (-H, H)]))
taxicabPoints = dict(zip(KEYS, [
    (Fr(100), Fr(100)), (Fr(-100), Fr(-100)), (Fr(100), Fr(-100)), (Fr(-100), Fr(100)),
    (Fr(1), Fr(0)), (Fr(-1), Fr(0)), (Fr(0), Fr(1)), (Fr(0), Fr(-1))]))

ONE = Fr(1)
PQ = Fr(29, 20)

print("== A1. premise of CrossingIneq at t = u = 1, p = q = 29/20 ==")
check(2 * (ONE ** 2 + ONE ** 2) < PQ ** 2 + PQ ** 2, "2*(1^2+1^2) = 4 < 841/200 = (29/20)^2+(29/20)^2")
check(PQ ** 2 + PQ ** 2 == Fr(841, 200), "(29/20)^2+(29/20)^2 = 841/200 = 4.205")
check(0 < ONE and 0 < PQ, "positivity 0 < 1, 0 < 29/20")

print("== A2. supPoints.StrictGap 400 (7989/20), sup metric ==")
L = lhs(supPoints, d_sup, ONE, ONE)
R1 = first(supPoints, d_sup, ONE, ONE, PQ)
R2 = second(supPoints, d_sup, ONE, ONE, PQ)
print("      lhs = %s, first = %s, second = %s" % (L, R1, R2))
check(L == 400, "sup: lhs 1 1 = 400")
check(R1 == Fr(7989, 20), "sup: first 1 1 (29/20) = 7989/20")
check(R2 == Fr(7989, 20), "sup: second 1 1 (29/20) = 7989/20")
check(Fr(7989, 20) < 400, "sup: R < L  (399.45 < 400)")
check(not (L <= max(R1, R2)), "sup: the CrossingIneq conclusion fails at these points => not CrossingIneq SupPlane")

print("== A3. taxicabPoints.StrictGap 800 (7989/10), l1 metric ==")
L = lhs(taxicabPoints, d_l1, ONE, ONE)
R1 = first(taxicabPoints, d_l1, ONE, ONE, PQ)
R2 = second(taxicabPoints, d_l1, ONE, ONE, PQ)
print("      lhs = %s, first = %s, second = %s" % (L, R1, R2))
check(L == 800, "taxicab: lhs 1 1 = 800")
check(R1 == Fr(7989, 10), "taxicab: first 1 1 (29/20) = 7989/10")
check(R2 == Fr(7989, 10), "taxicab: second 1 1 (29/20) = 7989/10")
check(Fr(7989, 10) < 800, "taxicab: R < L  (798.9 < 800)")
check(not (L <= max(R1, R2)), "taxicab: the CrossingIneq conclusion fails => not CrossingIneq TaxicabPlane")

print("== A4. docstring: taxicabPoints = image of supPoints under (s,t) -> (s+t, s-t), doubling distances ==")
img_ok = all((supPoints[k][0] + supPoints[k][1], supPoints[k][0] - supPoints[k][1]) == taxicabPoints[k]
             for k in KEYS)
check(img_ok, "all eight taxicab points are the images of the sup points")
dbl_ok = all(d_l1(taxicabPoints[k1], taxicabPoints[k2]) == 2 * d_sup(supPoints[k1], supPoints[k2])
             for k1 in KEYS for k2 in KEYS)
check(dbl_ok, "all 64 pairwise l1 distances are twice the sup distances")

print("== A5. Consumer: negated last premise of `dual` at flux's i, j (DualInput z 1 1) ==")
for name, z, dist in (("sup", supPoints, d_sup), ("taxicab", taxicabPoints, d_l1)):
    t = u = ONE
    K = t * dist(z["x"], z["x'"]) + u * dist(z["y"], z["y'"])
    i = K - (t * (dist(z["x"], z["a"]) + dist(z["x'"], z["b"])) + u * (dist(z["y"], z["a"]) + dist(z["y'"], z["b"])))
    j = K - (t * (dist(z["x"], z["c"]) + dist(z["x'"], z["d"])) + u * (dist(z["y'"], z["c"]) + dist(z["y"], z["d"])))
    dab = dist(z["a"], z["b"])
    dcd = dist(z["c"], z["d"])
    print("      %s: K = %s, i = %s, j = %s, dist a b = %s, dist c d = %s" % (name, K, i, j, dab, dcd))
    premise = 2 * (t ** 2 + u ** 2) < PQ ** 2 + PQ ** 2
    disj = (i <= PQ * dab) or (j <= PQ * dcd)
    check(premise and not disj, "%s: at p = q = 29/20 the premise holds and both disjuncts fail => not DualInput" % name)
    # the same points refute every p = q in (sqrt 2, 2): i = 2 * dist a b, j = 2 * dist c d
    check(i == 2 * dab and j == 2 * dcd and PQ < 2 and PQ ** 2 > 2,
          "%s: i = 2*dist a b, j = 2*dist c d, and sqrt 2 < 29/20 < 2" % name)

print("== B. illustration only (not asserted by the Statement): Euclidean metric ==")
getcontext().prec = 60
MARGIN = Decimal("0.001")


def dec(fr):
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def d_euc(a, b):
    dx = dec(a[0]) - dec(b[0]) if isinstance(a[0], Fr) else a[0] - b[0]
    dy = dec(a[1]) - dec(b[1]) if isinstance(a[1], Fr) else a[1] - b[1]
    return (dx * dx + dy * dy).sqrt()


def euc_gap(z, t, u, p, q):
    L_ = lhs(z, d_euc, t, u)
    return L_, first(z, d_euc, t, u, p), second(z, d_euc, t, u, q)


L_, F_, S_ = euc_gap(supPoints, Decimal(1), Decimal(1), Decimal("1.45"), Decimal("1.45"))
print("      same eight points, Euclidean, p=q=1.45: lhs = %s, first = %.9f, second = %.9f" % (L_, F_, S_))
check(min(F_, S_) - L_ > MARGIN,
      "Euclidean, p=q=29/20 (p^2+q^2 = 4.205 > 4): inequality HOLDS at the eight sup points")
L_, F_, S_ = euc_gap(supPoints, Decimal(1), Decimal(1), Decimal("1.4"), Decimal("1.4"))
print("      same eight points, Euclidean, p=q=1.40: lhs = %s, first = %.9f, second = %.9f" % (L_, F_, S_))
check(L_ - max(F_, S_) > MARGIN,
      "Euclidean, p=q=7/5 (p^2+q^2 = 3.92 < 4 = (t+u)^2): inequality FAILS at the same points")

# Asymmetric tuple inside the gap but with max(p,q) < t+u:
#   (t,u,p,q) = (1, 2, 29/10, 6/5):  (t+u)^2 = 9 < 9.85 < 10 = 2(t^2+u^2),  max = 2.9 < 3.
t_, u_, p_, q_ = Decimal(1), Decimal(2), Decimal("2.9"), Decimal("1.2")
check(Fr(9) < Fr(29, 10) ** 2 + Fr(6, 5) ** 2 < Fr(10) and max(Fr(29, 10), Fr(6, 5)) < 3,
      "(1,2,29/10,6/5): 9 < 9.85 < 10 and max(p,q) = 2.9 < 3 = t+u")
cs = Decimal("0.87")
sn = (1 - cs * cs).sqrt()
Rr = Decimal(10) ** 6
ex = (Decimal(1), Decimal(0))
ey = (cs, sn)
v1 = (t_ * ex[0] + u_ * ey[0], t_ * ex[1] + u_ * ey[1])
v2 = (t_ * ex[0] - u_ * ey[0], t_ * ex[1] - u_ * ey[1])
n1 = (v1[0] * v1[0] + v1[1] * v1[1]).sqrt()
n2 = (v2[0] * v2[0] + v2[1] * v2[1]).sqrt()
zE = {
    "x": (Rr * ex[0], Rr * ex[1]), "x'": (-Rr * ex[0], -Rr * ex[1]),
    "y": (Rr * ey[0], Rr * ey[1]), "y'": (-Rr * ey[0], -Rr * ey[1]),
    "a": (v1[0] / n1, v1[1] / n1), "b": (-v1[0] / n1, -v1[1] / n1),
    "c": (v2[0] / n2, v2[1] / n2), "d": (-v2[0] / n2, -v2[1] / n2),
}
L_, F_, S_ = euc_gap(zE, t_, u_, p_, q_)
print("      (1,2,2.9,1.2), wires at cos = 0.87, radius 1e6: lhs-first = %.6f, lhs-second = %.6f"
      % (L_ - F_, L_ - S_))
check(L_ - F_ > Decimal("0.01") and L_ - S_ > Decimal("0.01"),
      "Euclidean inequality FAILS at (1,2,29/10,6/5): (t+u)^2 <= p^2+q^2 is necessary, not sufficient")

print("-- %d checks, %d failed --" % (COUNT[0], len(FAILS)))
if FAILS:
    print("FAILED: " + "; ".join(FAILS))
    sys.exit(1)
print("ALL CHECKS PASSED")
sys.exit(0)
