#!/usr/bin/env python3
"""T5 blind specification check -- packet [packet id withheld] -- own instances.

Standalone (stdlib only).  Reads no packet file.  No bare `assert`: every
check goes through check(); exit status is nonzero on any failure, so the
script behaves identically under `python3 -B` and `python3 -B -O`.

Rounded sizes  T = ceil(exp(n t)), U = ceil(exp(n u)), P = floor(exp(n p)),
Q = floor(exp(n q))  are certified by a rigorous integer enclosure of exp
(Taylor series with explicit remainder, argument halving, directed rounding)
and cross-checked against `decimal`'s correctly rounded exp.

Instances (rational rates, NOT in units of log 2):
  own       (t,u,p,q) = (1, 2, 61/20, 1/10)   asymmetric, p carries, in the gap 9 < 9.3125 < 10
  mirror    (t,u,p,q) = (1, 2, 1/10, 61/20)   same with the budgets exchanged
  symmetric (t,u,p,q) = (1, 1, 2001/1000, 1/100)   conjunct 2 at t = 1, eps = 1/100
  consumer  (t,u,p,q) = (2, 1/10, 211/100, 1/100)  the tuple used in Frozen.Consumer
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


def exp_enclosure(x, digits):
    """Return integers (lo, hi, S) with lo/S <= exp(x) <= hi/S, for rational x >= 0."""
    if x < 0:
        raise ValueError("x must be >= 0")
    S = 10 ** digits
    if x == 0:
        return S, S, S
    m = 0
    y = Fr(x)
    while y > Fr(1, 2):
        y = y / 2
        m += 1
    term = Fr(1)
    s = Fr(1)
    k = 0
    bound = Fr(1, S * 1000)
    while term > bound:
        k += 1
        term = term * y / k
        s += term
    # 0 < y <= 1/2 and k >= 1: the tail sum_{j>k} y^j/j! is <= term, so
    # s <= exp(y) <= s + term.
    hi_fr = s + term
    lo = (s.numerator * S) // s.denominator
    hi = -((-(hi_fr.numerator * S)) // hi_fr.denominator)
    for _ in range(m):
        lo = (lo * lo) // S
        hi = -((-(hi * hi)) // S)
    return lo, hi, S


def digits_for(x):
    return 60 + (x.numerator * 4343) // (x.denominator * 10000) + 1


def floor_ceil_exp(x):
    """Certified (floor(exp x), ceil(exp x)) for rational x >= 0."""
    if x == 0:
        return 1, 1
    lo, hi, S = exp_enclosure(x, digits_for(x))
    fl = lo // S
    if hi // S != fl or lo <= fl * S:
        raise RuntimeError("floor/ceil of exp(%s) not certified" % x)
    return fl, fl + 1


def decimal_floor_exp(x):
    """Independent cross-check with decimal (correctly rounded exp)."""
    if x == 0:
        return 1
    getcontext().prec = digits_for(x) + 20
    v = (Decimal(x.numerator) / Decimal(x.denominator)).exp()
    return int(v.to_integral_value(rounding="ROUND_FLOOR"))


def sizes(rates, n):
    t, u, p, q = rates
    T = floor_ceil_exp(n * t)[1]
    U = floor_ceil_exp(n * u)[1]
    P = floor_ceil_exp(n * p)[0]
    Q = floor_ceil_exp(n * q)[0]
    return T, U, P, Q


def packed_arith(T, U, P, Q):
    """The arithmetic content of Frozen.Packed's two disjuncts.  (Given T*U <= rank the
    single-cut Crosses clause holds by the packing witness, and conversely a single-cut
    decomposition needs rank >= T*U, so this is exactly when a disjunct can hold.)"""
    return (T * U <= P and 1 <= Q) or (T * U <= Q and 1 <= P)


def upper_exp_neg(x):
    """Rational upper bound for exp(-x), x >= 0."""
    lo, hi, S = exp_enclosure(x, 80)
    return Fr(S, lo)


def tail_certificate(t, u, pmax, n0):
    """Sufficient condition for T*U <= floor(exp(n*pmax)) for ALL n >= n0:
         exp((pmax-t-u) n) >= (1+exp(-t n)) (1+exp(-u n)) + exp(-(t+u) n).
    Its left side increases and its right side decreases in n, so n = n0 suffices.
    (T < exp(nt)+1, U < exp(nu)+1, floor(exp(n pmax)) > exp(n pmax) - 1.)"""
    lo, hi, S = exp_enclosure((pmax - t - u) * n0, 80)
    left_lower = Fr(lo, S)
    right_upper = ((1 + upper_exp_neg(t * n0)) * (1 + upper_exp_neg(u * n0))
                   + upper_exp_neg((t + u) * n0))
    return left_lower >= right_upper


def crosses_identity(T, U, P, Q, a, b, c, d):
    """Literal Frozen.Crosses with iota = Fin T, kappa = Fin U."""
    for i in range(T):
        for i2 in range(T):
            for j in range(U):
                for j2 in range(U):
                    lhs = 1 if (i == i2 and j == j2) else 0
                    s1 = 0
                    for k in range(P):
                        s1 += a(i, j, k) * b(i2, j2, k)
                    s2 = 0
                    for k in range(Q):
                        s2 += c(i, j2, k) * d(i2, j, k)
                    if lhs != s1 + s2:
                        return False
    return True


print("== 0. exp enclosure: cross-check against decimal ==")
agree = True
for x in [Fr(1), Fr(2), Fr(61, 20), Fr(1, 10), Fr(211, 100), Fr(2001, 1000), Fr(122), Fr(40), Fr(3, 7)]:
    agree = agree and (floor_ceil_exp(x)[0] == decimal_floor_exp(x))
check(agree, "certified floor(exp x) equals decimal's floor(exp x) on 9 sample arguments")
check(floor_ceil_exp(Fr(1)) == (2, 3) and floor_ceil_exp(Fr(2)) == (7, 8)
      and floor_ceil_exp(Fr(61, 20)) == (21, 22) and floor_ceil_exp(Fr(1, 10)) == (1, 2),
      "exp(1), exp(2), exp(3.05), exp(0.1) lie in (2,3), (7,8), (21,22), (1,2)")

own = (Fr(1), Fr(2), Fr(61, 20), Fr(1, 10))
mirror = (Fr(1), Fr(2), Fr(1, 10), Fr(61, 20))

print("== 1. own instance (t,u,p,q) = (1, 2, 61/20, 1/10) ==")
t, u, p, q = own
check(0 < t and 0 < u and t != u and t + u < max(p, q) and 0 < min(p, q),
      "hypotheses of conjunct 4: 0<t, 0<u, t != u, t+u < max p q (3 < 3.05), 0 < min p q")
check((t + u) ** 2 == 9 and p * p + q * q == Fr(149, 16) and 2 * (t * t + u * u) == 10,
      "(t+u)^2 = 9, p^2+q^2 = 149/16 = 9.3125, 2(t^2+u^2) = 10")
check(Fr(9) < Fr(149, 16) < Fr(10), "strict gap of conjunct 5: 9 < 9.3125 < 10")

NMAX = 40
table = {}
dec_ok = True
for n in range(NMAX + 1):
    T, U, P, Q = sizes(own, n)
    table[n] = (T, U, P, Q, packed_arith(T, U, P, Q))
    dec_ok = dec_ok and P == decimal_floor_exp(n * p) and T == (1 if n == 0 else decimal_floor_exp(n * t) + 1)
for n in range(0, 6):
    T, U, P, Q, ok = table[n]
    print("      n=%d: T=%d U=%d P=%d Q=%d  T*U=%d  capacity %s" % (n, T, U, P, Q, T * U, "ok" if ok else "FAILS"))
check(dec_ok, "all P and T for n = 0..%d agree with the decimal cross-check" % NMAX)
fails = [n for n in range(NMAX + 1) if not table[n][4]]
print("      n in 0..%d where neither Packed disjunct can hold: %s" % (NMAX, fails))
check(fails == [1], "Packed fails at exactly n = 1 in 0..%d (so `eventually`, not `for all n`)" % NMAX)
check(table[1][:4] == (3, 8, 21, 1), "at n = 1: (T,U,P,Q) = (3,8,21,1), T*U = 24 > 21")
check(tail_certificate(t, u, p, 10), "tail certificate at n0 = 10: T*U <= P for every n >= 10")

print("== 2. n = 1: AtScale holds by a genuine two-cut decomposition although Packed fails ==")


def two_cut_witness(T, U):
    """Needs T <= U.  Second cut: the rank-1 swap [i = j'][i' = j] on the T x T block.
    First cut: unit columns for (i, j) with j >= T, and e_(i,j) - e_(j,i) for i < j < T."""
    cols = []
    for i in range(T):
        for j in range(T, U):
            cols.append({(i, j): 1})
    for i in range(T):
        for j in range(i + 1, T):
            cols.append({(i, j): 1, (j, i): -1})

    def a(i, j, k):
        return cols[k].get((i, j), 0) if k < len(cols) else 0

    def c(i, j2, k):
        return 1 if (k == 0 and i == j2) else 0

    def d(i2, j, k):
        return 1 if (k == 0 and i2 == j) else 0

    return a, c, d, len(cols)


a, c, d, used = two_cut_witness(3, 8)
check(used == 18 and used <= 21, "witness uses 18 <= 21 first-cut columns and 1 second-cut column")
check(crosses_identity(3, 8, 21, 1, a, a, c, d),
      "Crosses (Fin 3) (Fin 8) 21 1 verified over all 576 index quadruples  => AtScale own 1")
check(not packed_arith(3, 8, 21, 1), "Packed own 1 is false: 24 > 21 and 24 > 1 (single cut needs rank >= T*U)")
# budgets exchanged: Crosses is symmetric in its two ranks (swap j and j')
check(crosses_identity(3, 8, 1, 21,
                       lambda i, j, k: c(i, j, k), lambda i, j, k: d(i, j, k),
                       lambda i, j, k: a(i, j, k), lambda i, j, k: a(i, j, k)),
      "Crosses (Fin 3) (Fin 8) 1 21 verified as well  => AtScale mirror 1")
mfails = [n for n in range(NMAX + 1) if not packed_arith(*sizes(mirror, n))]
check(mfails == [1], "mirror instance (1,2,1/10,61/20): same pattern, Packed fails at exactly n = 1")

print("== 3. symmetric instance (t,u,p,q) = (1, 1, 2001/1000, 1/100), eps = 1/100 ==")
sym = (Fr(1), Fr(1), Fr(2001, 1000), Fr(1, 100))
t, u, p, q = sym
val = p * p + q * q
check(0 < p and 0 < q and 4 * t * t < val < 4 * t * t + Fr(1, 100),
      "0<p, 0<q and 4 < p^2+q^2 = %s < 4.01" % val)
sfails = [n for n in range(61) if not packed_arith(*sizes(sym, n))]
print("      n in 0..60 with T*T > P: %s" % sfails)
check(sfails == [1, 2, 3, 4, 5], "single-cut capacity T*T <= P fails for n = 1..5 and holds for n = 0 and 6..60")
check(tail_certificate(t, u, p, 6), "tail certificate at n0 = 6: T*T <= P for every n >= 6")

print("== 4. the tuple used in Frozen.Consumer: (2, 1/10, 211/100, 1/100) ==")
con = (Fr(2), Fr(1, 10), Fr(211, 100), Fr(1, 100))
t, u, p, q = con
check(t != u and t + u < max(p, q) and 0 < min(p, q), "hypotheses of conjunct 4 hold (2.1 < 2.11)")
check((t + u) ** 2 < p * p + q * q < 2 * (t * t + u * u), "inside the gap: 4.41 < 4.4522 < 8.02")
cfails = [n for n in range(81) if not packed_arith(*sizes(con, n))]
print("      n in 0..80 where neither Packed disjunct can hold: %s" % cfails)
check(len(cfails) > 0 and max(cfails) < 20 and 10 not in cfails,
      "capacity is not monotone in n (holds at 10, fails later) but holds for all 20 <= n <= 80")
check(tail_certificate(t, u, p, 20), "tail certificate at n0 = 20: T*U <= P for every n >= 20")

print("-- %d checks, %d failed --" % (COUNT[0], len(FAILS)))
if FAILS:
    print("FAILED: " + "; ".join(FAILS))
    sys.exit(1)
print("ALL CHECKS PASSED")
sys.exit(0)
