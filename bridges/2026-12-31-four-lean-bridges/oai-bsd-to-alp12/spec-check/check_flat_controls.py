#!/usr/bin/env python3
"""Arithmetic behind the flat-side negative control of Frozen.lean (twoLog, peak, reversedPrice, flatExcluded).

Only what the packet prints can be modelled: Ten/Box/Ker are NOT printed in TYPES.txt, so tensors are modelled
as finite families of rationals, products as outer products (the rewrite Ten.mul_val used in peak_mul), and a
kernel action as u |-> (sum_i u_i k_ij)_j (the shape used in the act_le proof).  This tests the arithmetic of
the control, not the upstream structures.

  twoLog x = bottom if x = 0 else -(padicValRat 2 x)          (WithBot R; bottom modelled as None)
  peak t   = sup over entries of twoLog

Run:  nice -n 19 python3 -B check_flat_controls.py
      nice -n 19 python3 -B -O check_flat_controls.py
"""
import random
import sys
from fractions import Fraction as Fr

from cyclelib import check, finish

BOT = None


def v2_int(n):
    n, k = abs(n), 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def padic2(x):
    """padicValRat 2 x for x != 0."""
    return v2_int(x.numerator) - v2_int(x.denominator)


def two_log(x):
    return BOT if x == 0 else -padic2(x)


def le(a, b):
    """Order on WithBot: bottom is least."""
    return a is BOT or (b is not BOT and a <= b)


def lt(a, b):
    return le(a, b) and not le(b, a)


def add(a, b):
    """Addition on WithBot: bottom is absorbing."""
    return BOT if (a is BOT or b is BOT) else a + b


def sup(vals):
    out = BOT
    for v in vals:
        if le(out, v):
            out = v
    return out


def peak(t):
    return sup(two_log(v) for v in t)


rng = random.Random(9_2026_1231)


def rnd(allow_zero=True):
    if allow_zero and rng.random() < 0.15:
        return Fr(0)
    n = rng.randint(1, 4096) * rng.choice((-1, 1))
    return Fr(n, rng.randint(1, 4096))


# ---- LogVal fields of twoLog ---------------------------------------------------------------
check("twoLog: map_zero = bottom", two_log(Fr(0)) is BOT)
check("twoLog: map_one = 0", two_log(Fr(1)) == 0)
pairs = [(rnd(), rnd()) for _ in range(20000)]
check("twoLog: map_mul  twoLog(x*y) = twoLog x + twoLog y  (20000 random rational pairs, zeros included)",
      all(two_log(x * y) == add(two_log(x), two_log(y)) for x, y in pairs))
check("twoLog: map_add_le_max  twoLog(x+y) <= max(twoLog x, twoLog y)  (20000 random pairs, cancellation included)",
      all(le(two_log(x + y), sup((two_log(x), two_log(y)))) for x, y in pairs)
      and all(le(two_log(x + (-x)), sup((two_log(x), two_log(-x)))) for x, _ in pairs))

# ---- reversedPrice / flatExcluded ----------------------------------------------------------
check("reversedPrice: padicValRat 2 2 = 1, so twoLog 2 = -1 < 0 = twoLog 1", padic2(Fr(2)) == 1 and lt(two_log(Fr(2)), two_log(Fr(1))))
check("scalarSupply arithmetic: (1/2) * 2 = 1, i.e. the scalar 2 restricts to the scalar 1 on one site", Fr(1, 2) * 2 == 1)
# mono would give  badFlat 1 <= badFlat (scalar 2), i.e. 0 <= -1.
check("flatExcluded: monotonicity along `scalar 2 supplies 1` would need twoLog 1 <= twoLog 2, which is false",
      not le(two_log(Fr(1)), two_log(Fr(2))))
check("badFlat is not Triv either: twoLog differs from the trivial log-valuation (0 on nonzero) at x = 2", two_log(Fr(2)) != 0)

# ---- TF fields of badFlat, in the finite model ---------------------------------------------
fams = [([rnd() for _ in range(rng.randint(1, 5))], [rnd() for _ in range(rng.randint(1, 5))]) for _ in range(4000)]
check("badFlat.ne_bot_iff: peak t is not bottom iff some entry is nonzero (4000 random families)",
      all((peak(t) is not BOT) == any(v != 0 for v in t) for t, _ in fams))
check("badFlat.scalar: peak of a one-entry tensor equals twoLog of the entry",
      all(peak([x]) == two_log(x) for x, _ in pairs[:2000]))
check("badFlat.mul (peak_mul): peak(t (x) u) = peak t + peak u on outer products (4000 random pairs)",
      all(peak([a * b for a in t for b in u]) == add(peak(t), peak(u)) for t, u in fams))
same = [([rnd() for _ in range(n)], [rnd() for _ in range(n)]) for n in (1, 2, 3, 4, 5) for _ in range(800)]
check("badFlat.add_bound with C = 0: peak(u + v) <= max(peak u, peak v) (4000 random same-shape pairs)",
      all(le(peak([a + b for a, b in zip(u, v)]), sup((peak(u), peak(v)))) for u, v in same))


def int_kernel(m, n):
    """Kernel with twoLog(entry) <= 0, i.e. 2-adically integral entries (odd denominators)."""
    return [[Fr(rng.randint(-9, 9), rng.choice((1, 3, 5, 7, 9))) for _ in range(n)] for _ in range(m)]


act_ok = True
for _ in range(4000):
    m, n = rng.randint(1, 4), rng.randint(1, 4)
    k, u = int_kernel(m, n), [rnd() for _ in range(m)]
    if not all(le(two_log(k[i][j]), 0) for i in range(m) for j in range(n)):
        act_ok = False
    image = [sum((u[i] * k[i][j] for i in range(m)), Fr(0)) for j in range(n)]
    if not le(peak(image), peak(u)):
        act_ok = False
check("badFlat.act_le: kernels with twoLog(entries) <= 0 do not raise the peak (4000 random actions)", act_ok)

sys.exit(finish("check_flat_controls.py"))
