"""Shared helpers for the independent checks of oai-bsd-to-alp12 specification check.

Everything here is transcribed by hand from the #print output in TYPES.txt.
Nothing is imported from the packet, and the packet files are not read.

  oppositePairIndicator N x = if x 0 = x 2 /\\ x 1 = x 3 then 1 else 0          (an integer)

  DyadicFourCycleTable N = { p <= N, h : Nat,
                             table : Fin 4 -> Fin (2^N) -> Fin (2^p) -> Fin (2^(N-p)) -> SignType }

  contract t x = ( sum_{hAbel : Fin 2^p} sum_{i23 : Fin 2^p}
                   sum_{s10 : Fin 2^(N-p)} sum_{s9 : Fin 2^(N-p)}
                     T0(x0; hAbel, s10) * T1(x1; hAbel, s9) * T2(x2; i23, s9) * T3(x3; i23, s10) ) / 2^h
                 (a real number; the sum and the division are real)

  HasDyadicCycleApproximation N J theta acc =
      exists (t : Fin J -> Table N) (Z : (Fin 4 -> Fin 2^N) -> Int),
        forall x, | theta * ind N x - sum_j contract (t j) x - Z x | <= acc

  DyadicCycleLowerBound =
      exists delta C, 0 < delta /\\ (frequently in N) forall J : Nat,
        (J : real) <= 2^(delta * N) ->
          not HasDyadicCycleApproximation N J (1 / 2^(C*N)) (1 / 2^(2*C*N))

Exact rational arithmetic only (fractions.Fraction / int).  Every check goes through check(),
never through a statement that -O strips, so `python3 -B` and `python3 -B -O` behave identically.
"""
from fractions import Fraction as Fr
from itertools import product

_RESULTS = []


def check(name, ok, detail=""):
    """Record and print one named check."""
    ok = bool(ok)
    _RESULTS.append((name, ok))
    line = ("PASS " if ok else "FAIL ") + name
    if detail:
        line += " :: " + str(detail)
    print(line)
    return ok


def finish(script):
    bad = [n for n, ok in _RESULTS if not ok]
    print("-" * 72)
    print("%s: %d checks, %d passed, %d failed" % (script, len(_RESULTS), len(_RESULTS) - len(bad), len(bad)))
    for n in bad:
        print("  FAILED: " + n)
    return 1 if bad else 0


def ind(x):
    """oppositePairIndicator (does not depend on N beyond the type of x)."""
    return 1 if (x[0] == x[2] and x[1] == x[3]) else 0


def points(N):
    """All x : Fin 4 -> Fin (2^N), as 4-tuples."""
    return list(product(range(2 ** N), repeat=4))


def contract(N, p, h, table, x):
    """DyadicFourCycleTable.contract, literally as printed in TYPES.txt.

    table(k, xk, u, w) must return -1, 0 or 1, with u in range(2^p), w in range(2^(N-p)).
    """
    if not (0 <= p <= N):
        raise ValueError("p must satisfy p <= N (structure field hp)")
    P, Q = 2 ** p, 2 ** (N - p)
    total = 0
    for a in range(P):              # hAbel        : third argument of tables 0 and 1
        for b in range(P):          # i23          : third argument of tables 2 and 3
            for c in range(Q):      # signType_10  : fourth argument of tables 0 and 3
                for d in range(Q):  # signType_9   : fourth argument of tables 1 and 2
                    total += (table(0, x[0], a, c) * table(1, x[1], a, d)
                              * table(2, x[2], b, d) * table(3, x[3], b, c))
    return Fr(total, 2 ** h)


def dist_to_int(q):
    """Distance from the rational q to the nearest integer (the best choice of Z x)."""
    f = q - (q.numerator // q.denominator)
    return min(f, 1 - f)


def nearest_int(q):
    """An integer z minimising |q - z| (ties resolved downward)."""
    fl = q.numerator // q.denominator
    return fl if (q - fl) <= Fr(1, 2) else fl + 1


def residuals(N, theta, tables, Z=None):
    """For every x: | theta*ind x - sum_j contract(t_j) x - Z x |.

    tables is a list of (p, h, table).  If Z is None the pointwise-optimal integer is used,
    which is legitimate because Z is an arbitrary function of x in the Lean predicate.
    """
    out = {}
    for x in points(N):
        v = theta * ind(x) - sum((contract(N, p, h, tb, x) for (p, h, tb) in tables), Fr(0))
        z = nearest_int(v) if Z is None else Z(x)
        out[x] = abs(v - z)
    return out


def has_approx_witness(N, theta, acc, tables, Z=None):
    """True iff the supplied witness (tables, Z) satisfies the HasDyadicCycleApproximation body."""
    return all(r <= acc for r in residuals(N, theta, tables, Z).values())
