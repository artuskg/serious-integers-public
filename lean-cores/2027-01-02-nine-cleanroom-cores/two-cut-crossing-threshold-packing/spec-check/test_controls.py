#!/usr/bin/env python3
"""T5 blind specification check -- packet [packet id withheld] -- given controls.

Standalone (stdlib only).  Reads no packet file.  No bare `assert`: every
check goes through check(), and the exit status is nonzero on any failure,
so the script behaves identically under `python3 -B` and `python3 -B -O`.

What is tested (exact integer / rational arithmetic only):
  * the three Rates controls of Frozen.lean, in units of log 2:
        good = (5,1,7,1)   satisfier
        bad  = (5,1,7,0)   excluded (q = 0)
        edge = (5,1,6,1)   boundary (exact product capacity)
    Frozen.exp_bits gives exp(n * j * log 2) = 2^(j n) exactly, so the rounded
    sizes are T = 32^n, U = 2^n, P = 2^(jp n), Q = 2^(jq n);
  * the literal Crosses identity, by brute force, for the witness used in
    Frozen.dyadic_control, at n = 0 and n = 1;
  * the 6-8-10 endpoint arithmetic of Frozen.Endpoint;
  * tiny exhaustive mod-2 searches that pin down the two-cut reading of
    Crosses (index pattern a i j / b i' j'  versus  c i j' / d i' j).
"""
import sys

FAILS = []
COUNT = [0]


def check(cond, label):
    COUNT[0] += 1
    ok = bool(cond)
    print(("PASS  " if ok else "FAIL  ") + label)
    if not ok:
        FAILS.append(label)
    return ok


def crosses_identity(T, U, P, Q, a, b, c, d):
    """Literal transcription of Frozen.Crosses with iota = Fin T, kappa = Fin U:
         forall i i' j j',
           (if i = i' and j = j' then 1 else 0)
             = (sum_{k<P} a i j k * b i' j' k) + (sum_{k<Q} c i j' k * d i' j k)
    a, b, c, d are callables returning Python ints (integers, as in Lean)."""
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


def zero(i, j, k):
    return 0


def delta_witness(U):
    """Frozen.dyadic_control: e = finProdFinEquiv then Fin.castLE, i.e.
    e(i, j) = j + U * i (needs T*U <= rank);  delta i j k = [k = e(i, j)]."""
    def delta(i, j, k):
        return 1 if k == j + U * i else 0
    return delta


def sizes(rates, n):
    """Rounded sizes for rates given in units of log 2 (natural-number units)."""
    t, u, p, q = rates
    return (2 ** t) ** n, (2 ** u) ** n, (2 ** p) ** n, (2 ** q) ** n


good = (5, 1, 7, 1)
bad = (5, 1, 7, 0)
edge = (5, 1, 6, 1)

print("== 1. arithmetic of the controls (units of log 2; log 2 > 0, so strict")
print("      inequalities and their squares scale faithfully) ==")
t, u, p, q = good
check(t != u, "good: t != u  (5 != 1)")
check(t + u < max(p, q), "good: t+u < max p q  (6 < 7)")
check((t + u) ** 2 == 36 and p * p + q * q == 50 and 2 * (t * t + u * u) == 52,
      "good: (t+u)^2, p^2+q^2, 2(t^2+u^2) = 36, 50, 52")
check(36 < 50 < 52, "good: strict gap 36 < 50 < 52")
check(min(good) > 0, "good: Hyp positivity 0<t, 0<u, 0<p, 0<q")
check(0 < min(p, q), "good: 0 < min p q  (conjunct-4 hypothesis)")

t, u, p, q = bad
check(q == 0 and not (0 < q), "bad: q = 0, so `0 < q` fails  => not Hyp bad")
check(not (0 < min(p, q)), "bad: `0 < min p q` fails  => outside conjunct 4 as well")
check((t + u) ** 2 <= p * p + q * q, "bad: conclusion (t+u)^2 <= p^2+q^2 would still hold (36 <= 49)")

t, u, p, q = edge
check(min(edge) > 0, "edge: Hyp positivity")
check(t + u == max(p, q), "edge: t+u = max p q  (6 = 6): strict hypothesis of conjunct 4 fails")
check((t + u) ** 2 <= p * p + q * q, "edge: (t+u)^2 <= p^2+q^2  (36 <= 37)")

print("== 2. rounded sizes and product capacity, n = 0..12 ==")
ok_good = ok_bad = ok_edge = True
for n in range(13):
    T, U, P, Q = sizes(good, n)
    ok_good = ok_good and (T * U <= P) and (1 <= Q) and T == 32 ** n and U == 2 ** n
    T, U, P, Q = sizes(bad, n)
    ok_bad = ok_bad and (T * U <= P) and (Q == 1)
    T, U, P, Q = sizes(edge, n)
    ok_edge = ok_edge and (T * U == P) and (1 <= Q)
check(ok_good, "good: T*U <= P and 1 <= Q for n = 0..12  (64^n <= 128^n)")
check(ok_bad, "bad: T*U <= P and Q = floor(exp 0) = 1 (not 0) for n = 0..12")
check(ok_edge, "edge: T*U = P exactly for n = 0..12  (64^n = 64^n)")

print("== 3. literal Crosses identity, brute force, n = 0 and n = 1 ==")
for name, rates in (("good", good), ("bad", bad), ("edge", edge)):
    for n in (0, 1):
        T, U, P, Q = sizes(rates, n)
        dl = delta_witness(U)
        check(crosses_identity(T, U, P, Q, dl, dl, zero, zero),
              "%s n=%d: AtScale witness (delta, delta, 0, 0) at (T,U,P,Q)=(%d,%d,%d,%d)"
              % (name, n, T, U, P, Q))
        check(crosses_identity(T, U, P, 0, dl, dl, zero, zero),
              "%s n=%d: single cut  Crosses (Fin %d) (Fin %d) %d 0" % (name, n, T, U, P))
        check(crosses_identity(T, U, 0, P, zero, zero, dl, dl),
              "%s n=%d: other orientation  Crosses (Fin %d) (Fin %d) 0 %d" % (name, n, T, U, P))

# negative control: one unit of rank too few, the natural witness must fail
T, U, P, Q = sizes(edge, 1)
Pm = P - 1


def bad_delta(i, j, k):
    return 1 if k == (j + U * i) % Pm else 0


check(not crosses_identity(T, U, Pm, 0, bad_delta, bad_delta, zero, zero),
      "negative control: rank T*U-1 = %d with a wrapped index does NOT satisfy the identity" % Pm)

print("== 4. Endpoint arithmetic (5,5,6,8) ==")
check((5 + 5) ** 2 == 6 ** 2 + 8 ** 2, "(5+5)^2 = 6^2 + 8^2  (100 = 100)")
check(not (6 ** 2 + 8 ** 2 < 4 * 5 ** 2), "not (6^2+8^2 < 4*5^2): lower-bound exclusion does not fire")
check(not (2 * (5 ** 2 + 5 ** 2) < 6 ** 2 + 8 ** 2), "not (2(5^2+5^2) < 6^2+8^2): supplier premise does not fire")
check(max(6, 8) < 5 + 5, "max(6,8) = 8 < 10 = t+u: single-cut packing does not apply either")

print("== 5. tiny exhaustive mod-2 searches (no solution mod 2 => none over Z) ==")


def count_mod2(T, U, P, Q):
    na = T * U * P
    nc = T * U * Q
    idx = [(i, i2, j, j2) for i in range(T) for i2 in range(T)
           for j in range(U) for j2 in range(U)]
    cnt = 0
    for A in range(1 << na):
        for B in range(1 << na):
            for C in range(1 << nc):
                for D in range(1 << nc):
                    ok = True
                    for (i, i2, j, j2) in idx:
                        s = 0
                        for k in range(P):
                            s ^= ((A >> ((i * U + j) * P + k)) & 1) & ((B >> ((i2 * U + j2) * P + k)) & 1)
                        for k in range(Q):
                            s ^= ((C >> ((i * U + j2) * Q + k)) & 1) & ((D >> ((i2 * U + j) * Q + k)) & 1)
                        if s != (1 if (i == i2 and j == j2) else 0):
                            ok = False
                            break
                    if ok:
                        cnt += 1
    return cnt


check(count_mod2(2, 1, 1, 0) == 0, "Crosses (Fin 2) (Fin 1) 1 0 impossible (2 > 1)")
check(count_mod2(2, 1, 2, 0) > 0, "Crosses (Fin 2) (Fin 1) 2 0 possible")
check(count_mod2(2, 2, 1, 0) == 0, "Crosses (Fin 2) (Fin 2) 1 0 impossible")
check(count_mod2(2, 2, 0, 1) == 0, "Crosses (Fin 2) (Fin 2) 0 1 impossible")
check(count_mod2(2, 2, 2, 0) == 0, "Crosses (Fin 2) (Fin 2) 2 0 impossible (single cut needs T*U = 4)")
check(count_mod2(2, 2, 0, 2) == 0, "Crosses (Fin 2) (Fin 2) 0 2 impossible (other orientation)")
n11 = count_mod2(2, 2, 1, 1)
check(n11 > 0, "Crosses (Fin 2) (Fin 2) 1 1 solvable mod 2 (%d solutions): two cuts beat one" % n11)


# explicit integer two-cut witness for T = U = 2, P = Q = 1:
#   Id = (e01 - e10)(e01 - e10)^T  +  swap,   swap = [i = j'][i' = j]
def a11(i, j, k):
    return {(0, 1): 1, (1, 0): -1}.get((i, j), 0)


def c11(i, j2, k):
    return 1 if i == j2 else 0


def d11(i2, j, k):
    return 1 if i2 == j else 0


check(crosses_identity(2, 2, 1, 1, a11, a11, c11, d11),
      "integer witness for Crosses (Fin 2) (Fin 2) 1 1 (antisymmetric part + swap)")
dl2 = delta_witness(2)
check(crosses_identity(2, 2, 4, 0, dl2, dl2, zero, zero), "Crosses (Fin 2) (Fin 2) 4 0 by packing")

print("-- %d checks, %d failed --" % (COUNT[0], len(FAILS)))
if FAILS:
    print("FAILED: " + "; ".join(FAILS))
    sys.exit(1)
print("ALL CHECKS PASSED")
sys.exit(0)
