#!/usr/bin/env python3
"""s07_collective_angle.py -- pairwise versus collective separation, and benchmark arithmetic.

(1) For each of the 73 rational newforms f at squarefree level N < 120 (frontier window M):
      rho_w(f) = dist_w(a_f, V_C) / ||a_f||_w,   ||x||_w^2 = sum_{n<=M} x_n^2 exp(-2 sqrt(3) pi n/N)/(4 pi n),
    the sine of the angle between f and the span of all other forms in the weighted window norm.
    Prime level: LAB_NOTEBOOK T6 proves rho_w >= sqrt(c0/3); asserted here.
(2) The frontier's formal chain decoy (synthetic): the same quantity for its target row.
(3) Arithmetic for the Frey benchmark levels N = 53130 and N = 2534 (parameters and norms only;
    no modular-form matrix is formed at any level >= 120).
Usage:  uv run --offline --with sympy python3 -B s07_collective_angle.py
"""
import sys
import math
import ms_engine as E
import s06_decoy_semigroup as S6

PI = math.pi


def wdist_ratio(a, others, weights):
    """dist_w(a, span(others)) / ||a||_w with diagonal weights (floats, normal equations)."""
    from fractions import Fraction as Fr
    weights = [Fr(w) for w in weights]          # exact binary rationals: the solve below is exact
    k = len(others)
    aa = sum(w * x * x for w, x in zip(weights, a))
    if k == 0:
        return 1.0
    G = [[sum(w * x * y for w, x, y in zip(weights, r, s)) for s in others] for r in others]
    b = [sum(w * x * y for w, x, y in zip(weights, r, a)) for r in others]
    R, piv = E.rref([G[i] + [b[i]] for i in range(k)], k)
    assert piv == list(range(k))
    d2 = aa - sum(R[i][k] * b[i] for i in range(k))
    assert 0 <= d2 <= aa
    return math.sqrt(d2 / aa)


def weights_for(N, M):
    return [math.exp(-2 * math.sqrt(3) * PI * n / N) / (4 * PI * n) for n in range(1, M + 1)]


def main():
    rows = []
    prime_min, comp_min = (9.0, None), (9.0, None)
    for N in E.squarefree_levels():
        lv = E.Level(N)
        nfs = lv.rational_newforms()
        if not nfs:
            continue
        I, D, B, M, K = E.frontier_params(N)
        C, tb, L = lv.integral_data(M)
        g = lv.g
        tm = lv.basis_matrices(tb, L)
        w = weights_for(N, M)
        isprime = len(E.prime_factors(N)) == 1
        c0 = 1 - math.exp(-4 * PI * (math.sqrt(3) / 2 - 1 / N)) - 3 * math.exp(-2 * PI * (math.sqrt(3) - 1) * M / N)
        for v, l, eig in nfs:
            i0 = next(i for i in range(g) if v[i] != 0)
            lam = []
            for A in tm:
                wv = [sum(A[i][t] * v[t] for t in range(g)) for i in range(g)]
                lam.append(int(wv[i0] / v[i0]))
            a = [sum(lam[j] * C[j][n] for j in range(g)) for n in range(M)]
            r = lv.idempotent_denominator(v, l, tb, L)
            s = sum(x * y for x, y in zip(l, v))
            Ef = [v[i] * l[j] / s * L * r for i in range(g) for j in range(g)]
            eps = []
            for c, p in tb:
                q = Ef[c] / p[c]
                eps.append(int(q))
                Ef = [x - q * y for x, y in zip(Ef, p)]
            Y = E.kernel_Z([eps]) if g > 1 else []
            CC = [[sum(y[j] * C[j][n] for j in range(g)) for n in range(M)] for y in Y]
            rho = wdist_ratio(a, CC, w)
            rho2 = wdist_ratio(a, CC, [1.0] * M)
            if isprime:
                assert rho >= math.sqrt(c0 / 3) - 1e-9, (N, rho, c0)
                if rho < prime_min[0]:
                    prime_min = (rho, N)
            elif rho < comp_min[0]:
                comp_min = (rho, N)
            rows.append((N, r, round(rho, 4), round(rho2, 4)))
    assert len(rows) == 73
    print(f"73 rational newforms: weighted collective sine rho_w ranges over "
          f"[{min(x[2] for x in rows):.4f}, {max(x[2] for x in rows):.4f}]; "
          f"unweighted l2 sine over [{min(x[3] for x in rows):.4f}, {max(x[3] for x in rows):.4f}]")
    print(f"prime levels: min rho_w = {prime_min[0]:.4f} at N = {prime_min[1]} (proved lower bound sqrt(c0/3) >= 0.31)")
    print(f"composite levels: min rho_w = {comp_min[0]:.4f} at N = {comp_min[1]}")
    worst = sorted(rows, key=lambda t: t[2])[:5]
    print("five smallest (N, congruence number, rho_w, rho_2):", worst)
    # (2) decoy
    for d, M in ((4, 116), (7, 200), (12, 400)):
        ps = [p for p in S6.primes_upto(M // 2) if p > M // 4 and p > 3][: d + 1]
        chain = [[1, -1] + [0] * (d - 1)]
        for i in range(2, d + 1):
            row = [0] * (d + 1)
            row[0], row[i - 1], row[i] = 1, 2, -1
            chain.append(row)
        comp = [S6.series({}, M)] + [S6.series({p: r[k] for k, p in enumerate(ps)}, M) for r in chain]
        target = S6.series({ps[0]: 1}, M)
        rho = wdist_ratio(target, comp, weights_for(3 * M, M))
        rows.append(("decoy", d, M, float(f"{rho:.3e}")))
        assert rho < 0.31 / 5
        print(f"decoy d={d} M={M}: rho_w(target) = {rho:.3e}  (chain cost 2^d - 1 = {2 ** d - 1})")
    # (3) benchmark arithmetic
    for N in (53130, 2534):
        pf = E.prime_factors(N)
        assert all(N % (p * p) for p in pf)
        I = E.psi(N)
        g = E.genus(N)
        Bd = I // 6
        M = max(2 * Bd, 4 * g)
        K = math.isqrt(M) // 2
        while 4 * K * K < M:
            K += 1
        rows.append((N, I, g, Bd, M, K))
        print(f"benchmark N={N}: index {I}, genus {g}, B={Bd}, M={M}, cap K={K}, M/N={M / N:.4f}")
        if N == 53130:
            m_f, l1 = 1579253760, 2991530            # modular degree and ||a||_1 from the frozen frontier
            lowK = -(-m_f // l1)
            assert lowK == 528 and lowK > K
            hadamard = 0.5 * g * math.log(3 * M * math.exp(2 * PI * M / N) / PI)
            jk = g / 3 * math.log(N)                 # recalled main term of h_F(J_0(N)); error term unknown
            print(f"  targeted lower bound ceil(m_f/||a||_1) = {lowK} > K = {K};")
            print(f"  T7: log det Lambda_full(M) <= {hadamard:.0f} - h_Pet(N); with the recalled main term "
                  f"h_F ~ (g/3) log N = {jk:.0f} the Siegel deficit at the cap is <= "
                  f"{(hadamard - jk) / math.log(K + 1) / g:.2f} g (frontier a-priori: 2 g).")
            rows.append(("T7-53130", round(hadamard), round(jk)))
    print("DIGEST s07", E.digest(rows))
    return 0


if __name__ == "__main__":
    sys.exit(main())
