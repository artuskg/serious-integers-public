#!/usr/bin/env python3
"""s10_one_cusp_degeneration.py -- the one-cusp window loses its lower frame constant at composite level.

(1) Cusp separation inequality (LAB_NOTEBOOK D-6), checked by brute force on random points:
        (Q1 ht_Q1(tau)) (Q2 ht_Q2(tau)) <= (lcm(Q1, Q2)/N)^2      for Q1 != Q2 dividing squarefree N,
    in particular  ht_inf(tau) ht_Q(tau) <= Q/N^2.  Geometry only; no modular form is involved.
(2) Arithmetic of the resulting bound: for composite squarefree N with least prime factor p and
    h = P_1 | W_p (P_1 the first Poincare series), Y0 = sqrt(3)/(2N):
        sum_n |a_n(h)|^2 exp(-4 pi n Y0)/(4 pi n)  <=  3 (1 - a_1(P_1) exp(-8 pi p/(sqrt(3) N))) ||h||^2,
        a_1(P_1) >= 1 - 4 pi^2 zeta(3/2)^2 d(N) N^(-3/2)      (Petersson formula and Weil's bound, recalled).
    Evaluated at the Frey benchmark levels and on a table N = 2q.  No matrix is formed at any level.
Usage:  uv run --offline --with sympy python3 -B s10_one_cusp_degeneration.py
"""
import sys
import math
import random
import ms_engine as E
import s08_all_cusps_frame as S8

PI = math.pi
ZETA32 = 2.6123753486854883          # zeta(3/2)


def separation_check(rng, trials=400):
    worst = 0.0
    for _ in range(trials):
        N = rng.choice([6, 10, 14, 15, 30, 42, 66, 105])
        z = complex(rng.uniform(-0.5, 0.5), math.exp(rng.uniform(math.log(0.02), math.log(2.0))))
        hts = {}
        for Q in S8.divisors(N):
            a, b, c, d = S8.wq_matrix(N, Q)
            hts[Q] = S8.ht_inf((a * z + b) / (c * z + d), N)
        for Q1 in hts:
            for Q2 in hts:
                if Q1 < Q2:
                    lcm = Q1 * Q2 // math.gcd(Q1, Q2)
                    ratio = (Q1 * hts[Q1]) * (Q2 * hts[Q2]) / (lcm / N) ** 2
                    worst = max(worst, ratio)
    assert worst <= 1 + 1e-9, worst
    return worst


def bound(N):
    pf = E.prime_factors(N)
    assert all(N % (p * p) for p in pf) and len(pf) >= 2
    p = pf[0]
    dN = 2 ** len(pf)
    a1_low = 1 - 4 * PI * PI * ZETA32 ** 2 * dN / N ** 1.5
    return p, a1_low, 3 * (1 - a1_low * math.exp(-8 * PI * p / (math.sqrt(3) * N)))


def main():
    rng = random.Random(10)
    worst = separation_check(rng)
    print(f"cusp separation: max of (Q1 ht_Q1)(Q2 ht_Q2) / (lcm/N)^2 over 400 points, 8 levels, all pairs = {worst:.6f} (<= 1)")
    rows = [round(worst, 6)]
    ck = 1 - 3 * math.exp(-2 * PI * (math.sqrt(3) - 1) / 3)
    for N in (53130, 2534):
        p, a1, b = bound(N)
        assert 0 < b < ck
        rows.append((N, p, round(a1, 6), round(b, 6)))
        print(f"N={N}: least prime factor {p}, a_1(P_1) >= {a1:.6f}, one-cusp lower frame constant <= {b:.5f} "
              f"(all-cusps window at kappa = 1/3: >= {ck:.3f})")
    for q in (1009, 10007, 100003):
        N = 2 * q
        p, a1, b = bound(N)
        rows.append((N, round(b, 6)))
        print(f"N=2*{q}: one-cusp lower frame constant <= {b:.6f}  (leading term 8 sqrt(3) pi p/N = {8 * math.sqrt(3) * PI * 2 / N:.6f})")
    print("DIGEST s10", E.digest(rows))
    return 0


if __name__ == "__main__":
    sys.exit(main())
