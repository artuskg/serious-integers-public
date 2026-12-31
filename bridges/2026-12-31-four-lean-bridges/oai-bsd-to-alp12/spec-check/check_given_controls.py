#!/usr/bin/env python3
"""Recompute the given table controls of Frozen.lean: edgeValue, tight, satisfier, excluded, boundary.

Run:  nice -n 19 python3 -B check_given_controls.py
      nice -n 19 python3 -B -O check_given_controls.py
"""
import sys
from fractions import Fraction as Fr

from cyclelib import check, finish, ind, points, contract, residuals, has_approx_witness

N = 1
X = points(N)


def edge(k, xk, u, w):
    """Frozen.edgeTable.table = fun a _ _ _ => if a = 0 then -1 else 1   (p = 0, h = 4)."""
    return -1 if k == 0 else 1


EDGE = (0, 4, edge)


def good(x):
    """Frozen.good = oppositePairIndicator 1."""
    return ind(x)


def bad(x):
    """Frozen.bad = fun _ => 0."""
    return 0


def hyp_residual(Z, x):
    """| (1/2) * ind x - edgeTable.contract x - Z x |   (the body of Frozen.Hyp)."""
    return abs(Fr(1, 2) * ind(x) - contract(N, 0, 4, edge, x) - Z(x))


def Hyp(Z):
    return all(hyp_residual(Z, x) <= Fr(1, 4) for x in X)


# ---- edgeValue -------------------------------------------------------------------------
vals = sorted(set(contract(N, 0, 4, edge, x) for x in X))
check("edgeValue: edgeTable.contract x = -1/4 at all 16 points", vals == [Fr(-1, 4)], "values=%s" % vals)
# Counterfactual: the same numerator under truncating integer division would not be -1/4.
check("edgeValue is a real quotient (floor(-4/16) = -1 and trunc(-4/16) = 0 both differ from -1/4)",
      (-4) // 16 == -1 and int(-4 / 16) == 0 and Fr(-4, 16) == Fr(-1, 4))

# ---- tight -----------------------------------------------------------------------------
tight_vals = sorted(set(hyp_residual(good, x) for x in X))
check("tight: residual with Z = good equals 1/4 at all 16 points", tight_vals == [Fr(1, 4)], "values=%s" % tight_vals)

# ---- satisfier : NontrivialCase good /\ Hyp good ---------------------------------------
zero = (0, 0, 0, 0)
check("satisfier/NontrivialCase: good (fun _ => 0) = 1", good(zero) == 1)
check("satisfier/NontrivialCase: good ![0,0,1,0] = 0", good((0, 0, 1, 0)) == 0)
check("satisfier/NontrivialCase: edgeTable.contract (fun _ => 0) < 0", contract(N, 0, 4, edge, zero) < 0)
check("satisfier/Hyp good holds", Hyp(good))

# ---- excluded : not Hyp bad ------------------------------------------------------------
check("excluded: Hyp bad fails", not Hyp(bad))
check("excluded: the residual at the witness point (fun _ => 0) is 3/4 > 1/4", hyp_residual(bad, zero) == Fr(3, 4))
viol = [x for x in X if hyp_residual(bad, x) > Fr(1, 4)]
check("excluded: bad violates exactly at the 4 points with ind = 1",
      sorted(viol) == sorted(x for x in X if ind(x) == 1), "violations=%s" % viol)
# For this fixed table the carry is forced pointwise: the only admissible integer is good x.
forced = all([z for z in range(-3, 4)
              if abs(Fr(1, 2) * ind(x) - contract(N, 0, 4, edge, x) - z) <= Fr(1, 4)] == [good(x)] for x in X)
check("excluded (stronger): with edgeTable, Z = good is the unique function satisfying Hyp", forced)

# ---- boundary : HasDyadicCycleApproximation 1 1 (1/2) (1/4) -----------------------------
C = 1
theta = Fr(1, 2 ** (C * N))
acc = Fr(1, 2 ** (2 * C * N))
check("boundary parameters are the binder's at N = C = 1: theta = 1/2, acc = 1/4", (theta, acc) == (Fr(1, 2), Fr(1, 4)))
check("boundary: witness (t = fun _ => edgeTable, Z = good) satisfies the predicate body",
      has_approx_witness(N, theta, acc, [EDGE], good))
res = residuals(N, theta, [EDGE], good)
check("boundary: the bound is attained with equality (max residual = acc exactly)", max(res.values()) == acc)
check("boundary: J = 1 is admitted by the binder guard for every delta > 0 (1 <= 2^(delta*1))",
      all(1 <= 2.0 ** (d * 1) for d in (1e-12, 1e-6, 0.1, 0.5, 0.8284, 1.0, 3.0)))

sys.exit(finish("check_given_controls.py"))
