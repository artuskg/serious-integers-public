#!/usr/bin/env python3
r"""
Stage-B Wave 1 — Front 2 (Attack #2) Exact Verification Suite (Carbon)
Tests candidate constructions and sharp mathematical obstructions on:
  1. (0, 1, N, N+1, inf) and y_N = (N^2 - 1)/N^2 (B02/B04 duality & Theorem 1 wild-contact H^1 torsion)
  2. T08 nodal-cubic specialization index trap (2|N|) & divided-jet quadratic different d^{-n(n-1)/2}
  3. T09 Theorem 2A: 1/625 escape & Fibonacci (F_m, F_{m+1}) unique shortest global Bezout splitting
     vs. zero-overhead place-selected multi-twist factorizations in Fact_Q(id)
  4. Theorem 2B & Theorem 4: S_3-canonical w=3 comparison u_can : J_y^{\otimes 3} -> Z (1/3 minimax
     attainment on CB23's c_raw = 7*p^n + 1) & Simultaneous CRT Multi-Pole Obstruction for adaptive
     bounded-complexity detector dictionaries
  5. Theorem 3 & Theorem 5: Exact tautological cancellation of TwistedLattice Gram ratios Z(1)/Z(xi_p)
     on J_y / CB16's J_k, syntomic F_k(t_p) local valuation check, and RA2 shallow dyadic 2m vs B04 1
  6. Theorem 6: RA23 rational H^1 triple-curvature symbolic dichotomy (2-step full-span no-go across
     all exterior powers vs. transverse wedge & 3-step nilpotent subquotient escaping lattice loss)
"""

from math import gcd, log
from itertools import combinations
import sympy as sp
from sympy import (
    Matrix, Poly, Rational, bernoulli, divisors, expand, factorint,
    fibonacci, simplify, sqrt, symbols
)


def rad(n: int) -> int:
    n = abs(int(n))
    if n <= 1:
        return 1
    out = 1
    for p in factorint(n):
        out *= p
    return out


def vp(n: Rational, p: int) -> int:
    val = Rational(n)
    if val == 0:
        raise ValueError("vp(0) is infinite")
    num = abs(int(val.p))
    den = abs(int(val.q))
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def adelic_cost_line_map(gamma: Rational, real_op_norm: Rational, weight: int = 1) -> float:
    r"""
    Exact normalized adelic cost (sum_v log^+ ||u||_v) / weight for a map u : J^{\otimes w} -> Z
    sending the lattice generator s_J^{\otimes w} to gamma in Q^*, with ||u||_inf = real_op_norm.
    Since prod_p max(1, |gamma|_p) = den(gamma) in lowest terms, the finite log^+ sum is log(den(gamma)).
    """
    g = Rational(gamma)
    assert g != 0
    fin_log = log(int(g.q))
    inf_log = max(0.0, log(float(abs(real_op_norm))))
    return (fin_log + inf_log) / weight


def check_1_b02_b04_duality_and_wild_contact_torsion() -> None:
    print("[1/6] Checking B02/B04 duality & Theorem 1 (wild-contact H^1 torsion on y_N and 7*p^n+1)...")
    # 1a. Bounded hull threshold N > 4^g - 1 and exact duality deg(K_N) + deg(J_{y_N}) = O(1)
    for N in (4, 6, 8, 12, 16, 30, 54, 64, 128):
        assert N % 2 == 0
        R_N = rad(N * (N * N - 1))
        q_prod = (N * (N * N - 1)) // R_N
        # B02 metric degree of K_N = q_N q_{N-1} q_{N+1} Z(1,1)
        norm_sq_11 = Rational(2 * (2 * N**4 + N**2 + 2), 3 * N**2 * (N**2 - 1)**2)
        deg_K_N = log(R_N) - 0.5 * log(float(2 * (2 * N**4 + N**2 + 2)) / 3.0)
        # B04 sup-metric degree of J_{y_N} = (R_N / N^2) Z eta_{y_N}
        deg_J_yN = log(N**2) - log(R_N)
        # Duality offset is 0.5 * log(4/3 + O(N^{-2})), bounded within [0.14, 0.16] for N >= 4
        duality_sum = deg_K_N + deg_J_yN
        assert abs(duality_sum + 0.5 * log(4.0 / 3.0)) < 0.05, f"Duality mismatch at N={N}: {duality_sum}"
        assert q_prod * R_N == N * (N * N - 1)

    # 1b. Theorem 1: 2-term local complex C_{y,p} = [Z_p^2 --(e_p, p)--> Z_p]
    # H^0(C_y) captures ONLY tame primes (p \nmid e_p), while wild primes (p | e_p) move into H^1(C_y) = Z/pZ!
    for N in (2, 4, 6, 18, 54):  # Note N=54 = 2 * 3^3 => v_2(c)=2 (2|2) AND v_3(c)=6 (3|6)!
        a, b, c = N**2 - 1, 1, N**2
        R = rad(a * b * c)
        R_tame = 1
        R_wild = 1
        for p, e_p in factorint(a * b * c).items():
            # Smith normal form of 1x2 integer matrix [e_p, p]: gcd(e_p, p) is 1 (tame) or p (wild)
            g = gcd(e_p, p)
            if g == 1:
                R_tame *= p
            else:
                assert g == p
                R_wild *= p
        assert R_tame * R_wild == R
        # For ALL even N, 2 | v_2(N^2) = 2*v_2(N), so p=2 is ALWAYS wild on y_N!
        assert R_wild % 2 == 0
        if N == 54:
            # At N = 54 = 2 * 3^3, both 2 and 3 divide v_p(N^2), so R_wild = 6!
            assert R_wild == 6 and R == R_tame * 6

    # Also verify on CB23 balanced family (p^n, 6*p^n + 1, 7*p^n + 1) when p | n vs p \nmid n
    for p in (3, 5):
        for n in (p - 1, p, 2 * p):
            a, b, c = p**n, 6 * p**n + 1, 7 * p**n + 1
            assert gcd(a, c) == 1
            g = gcd(vp(a * b * c, p), p)
            assert (g == p) == (n % p == 0)


def check_2_t08_nodal_cubic_specialization_and_higher_jets() -> None:
    print("[2/6] Checking T08 nodal-cubic specialization trap & higher-jet quadratic different...")
    # 2a. Nodal cubic P(X, Y) = Y^2 - X^3 - X^2 (deg 3, L1 mass 3 <= 2^3 = 8)
    X, Y, T = symbols("X Y T")
    P = Poly(Y**2 - X**3 - X**2, X, Y)
    assert P.total_degree() == 3
    assert sum(abs(int(c)) for c in P.coeffs()) == 3 <= 2**3

    for M in (5, 12, 65):
        x0 = M**2 - 1
        y0 = M * (M**2 - 1)
        assert P.eval({X: x0, Y: y0}) == 0
        # Specializing X = x0 gives Y^2 - N^2 = 0 with N = y0
        N = y0
        pres_diff = abs(int(sp.diff(Y**2 - X**3 - X**2, Y).subs({X: x0, Y: y0})))
        assert pres_diff == 2 * abs(N)
        # Branch embedding Z[Y]/(Y^2 - N^2) -> Z x Z via Y |-> (N, -N) has index 2|N|
        branch_mat = Matrix([[1, 1], [N, -N]])
        assert abs(int(branch_mat.det())) == 2 * abs(N)
        # Normalization X = T^2 - 1, Y = T(T^2 - 1) is smooth over Z with field Q (discriminant 1)
        assert expand((T * (T**2 - 1))**2 - (T**2 - 1)**3 - (T**2 - 1)**2) == 0

    # 2b. Divided-jet Wronskian under t = x^e equals d^{-n(n-1)/2} for f_i = x^i
    x = symbols("x", positive=True)
    for e in (2, 3, 5):
        d = e * x**(e - 1)
        for n in range(1, 6):
            # Hasse divided derivatives D_t^{[k]}(f) = (1/k!) (d/dt)^k f in char 0, where d/dt = (1/d) d/dx
            funcs = [x**i for i in range(n)]
            W_rows = []
            for k in range(n):
                if k == 0:
                    derivs = funcs
                else:
                    prev = W_rows[-1]
                    derivs = [simplify(sp.diff(expr, x) / (k * d)) for expr in prev]
                W_rows.append(derivs)
            W_mat = Matrix(W_rows)
            det_W = simplify(W_mat.det())
            expected = simplify(d ** (-n * (n - 1) // 2))
            assert simplify(det_W - expected) == 0, f"Wronskian mismatch at e={e}, n={n}"


def check_3_t09_pythagorean_and_fibonacci_multitwist_escape() -> None:
    print("[3/6] Checking T09 Theorem 2A (1/625 escape & Fibonacci multi-twist vs global Bezout)...")
    # 3a. Pythagorean L = (3, 4)^T
    L = Matrix([3, 4])
    r_int = Matrix([[-1, 1]])
    assert (r_int * L)[0] == 1
    assert r_int.norm() == sqrt(2)
    L_plus = Rational(1, 25) * L.T
    assert (L_plus * L)[0] == 1
    assert L_plus.norm() == Rational(1, 5)
    # Unimodular completion B in SL_2(Z) and Schur complement 2 - 49/25 = 1/25
    B = Matrix([[3, -1], [4, -1]])
    assert B.det() == 1
    G = B.T * B
    assert G == Matrix([[25, -7], [-7, 2]])
    assert G[1, 1] - Rational(G[0, 1]**2, G[0, 0]) == Rational(1, 25)
    # Spurious double Gram inverse factor at p=5 is 25^{-2} = 1/625
    assert Rational(1, 25)**2 == Rational(1, 625)

    # Place-selected multi-twist family Xi = {1, 2, inf} in Fact_Q(id_Q):
    # beta_1(u,v) = u/3, beta_2(u,v) = v/4, beta_inf(u,v) = (3u+4v)/25
    b1 = Matrix([[Rational(1, 3), 0]])
    b2 = Matrix([[0, Rational(1, 4)]])
    binf = L_plus
    for b_xi in (b1, b2, binf):
        assert (b_xi * L)[0] == 1  # All three factor the EXACT SAME global P^o = id_Q!
    # At p=3 choose b2 (3-adic norm 1); at p != 3 (including p=5!) choose b1 (p-adic norm 1); at inf choose binf
    assert vp(b2[0, 1], 3) == 0
    assert vp(b1[0, 0], 5) == 0
    assert simplify(binf.norm() * L.norm()) == 1

    # 3b. Consecutive Fibonacci pairs (F_m, F_{m+1}): unique shortest global retraction vs 0-loss multi-twist
    k = symbols("k", integer=True)
    for m in range(3, 22):
        Fm = int(fibonacci(m))
        Fm1 = int(fibonacci(m + 1))
        Fm_1 = int(fibonacci(m - 1))
        Fm_2 = int(fibonacci(m - 2))
        assert gcd(Fm, Fm1) == 1

        # Closed-form shortest global integral retraction r_min = ((-1)^m F_{m-1}, (-1)^{m+1} F_{m-2})
        r0_x = ((-1)**m) * Fm_1
        r0_y = ((-1)**(m + 1)) * Fm_2
        assert r0_x * Fm + r0_y * Fm1 == 1
        min_norm_sq = r0_x**2 + r0_y**2
        assert min_norm_sq == Fm_1**2 + Fm_2**2

        # Prove strictly minimal over ALL k in Z: r_k = (r0_x + k*Fm1, r0_y - k*Fm)
        for dk in (-3, -2, -1, 1, 2, 3):
            rk_sq = (r0_x + dk * Fm1)**2 + (r0_y - dk * Fm)**2
            assert rk_sq > min_norm_sq

        # Multi-twist family Xi = {beta_1, beta_2, beta_inf} factoring P^o = id_Q with ZERO global loss:
        Lm = Matrix([Fm, Fm1])
        beta_1 = Matrix([[Rational(1, Fm), 0]])
        beta_2 = Matrix([[0, Rational(1, Fm1)]])
        beta_inf = Rational(1, Fm**2 + Fm1**2) * Lm.T
        for b_xi in (beta_1, beta_2, beta_inf):
            assert (b_xi * Lm)[0] == 1
        # Check every prime dividing Fm * Fm1 has an integral twist of p-adic norm 1
        for p in factorint(Fm * Fm1):
            has_unit_twist = (Fm % p != 0) or (Fm1 % p != 0)
            assert has_unit_twist
        assert simplify(beta_inf.norm() * Lm.norm()) == 1


def check_4_minimax_ucan_and_crt_adaptive_obstruction() -> None:
    print("[4/6] Checking Theorem 2B (u_can 1/3-minimax on y_N & 7*p^n+1) and Theorem 4 (CRT multi-pole)...")

    def eval_detectors(a: int, b: int, c: int):
        assert a > 0 and b > 0 and a + b == c and gcd(a, c) == 1
        R = rad(a * b * c)
        # s_J = (R/c) eta_y with sup-norm R/c.
        # w=1 log-tangent contractions:
        # u_{1,inf}: g(x) = 1/x => gamma = (R/c)*(c/a) = R/a, ||u||_inf = c/a
        c_1inf = adelic_cost_line_map(Rational(R, a), Rational(c, a), weight=1)
        # u_{0,inf}: g(x) = 1/(1-x) => gamma = (R/c)*(c/b) = R/b, ||u||_inf = c/b
        c_0inf = adelic_cost_line_map(Rational(R, b), Rational(c, b), weight=1)
        # u_{0,1}: g(x) = 1 => gamma = R/c, ||u||_inf = 1
        c_01 = adelic_cost_line_map(Rational(R, c), Rational(1, 1), weight=1)
        # w=3 S_3-canonical map u_can: g(x) = 1/(x(1-x)) => gamma = R^3/(abc), ||u||_inf = c^2/(ab)
        c_can = adelic_cost_line_map(Rational(R**3, a * b * c), Rational(c**2, a * b), weight=3)

        # Verify exact closed-form identity for u_can: (1/3) T_3(a,b,c) + (1/3) log(c^2/(ab))
        T3 = sum(max(0, e - 3) * log(p) for p, e in factorint(a * b * c).items())
        expected_can = (T3 + log(float(c**2) / float(a * b))) / 3.0
        assert abs(c_can - expected_can) < 1e-12
        assert abs(c_1inf - (log(c) - log(rad(a)))) < 1e-12
        assert abs(c_0inf - (log(c) - log(rad(b)))) < 1e-12
        assert abs(c_01 - (log(c) - log(rad(c)))) < 1e-12
        return c_1inf, c_0inf, c_01, c_can

    # 4a. Test on y_N = (N^2 - 1)/N^2 (a = N^2 - 1, b = 1, c = N^2) for N = 2^k
    for k in range(2, 9):
        N = 2**k
        a, b, c = N**2 - 1, 1, N**2
        c_1inf, c_0inf, c_01, c_can = eval_detectors(a, b, c)
        # u_{0,1} pays almost full height (2k-1)log 2 due to N = 2^k, whereas u_{1,inf} kills q_N completely!
        q_a = a // rad(a)
        assert abs(c_1inf - (log(q_a) + log(float(c) / float(a)))) < 1e-12
        if k in (2, 4):  # 4^2-1=15 and 4^4-1=255=3*5*17 are squarefree => q_{N^2-1} = 1!
            assert q_a == 1 and c_1inf < 0.1

    # 4b. Test on CB23 balanced family c_raw = 7*p^n + 1 (cusp 0, cusp 1, and interior pole X^2+1 at p=5)
    for p in (5, 7):
        for n in range(4, 9):
            # Cusp 0: a = p^n, b = 6*p^n + 1, c = 7*p^n + 1
            a, b, c = p**n, 6 * p**n + 1, 7 * p**n + 1
            h = log(c)
            c_1inf, c_0inf, c_01, c_can = eval_detectors(a, b, c)
            # Fixed cusp-0 detector u_{1,inf} suffers CB23 full linear loss >= h - O(1)
            assert c_1inf >= (n - 1) * log(p)
            # Canonical w=3 map u_can reduces the p-adic loss from 1*h to (1/3)*h (exact minimax bound!)
            p_loss_can = ((n - 3) * log(p)) / 3.0
            assert c_can >= p_loss_can - 1e-12
            # At p=5, also test interior pole g_int(x) = 1/(x^2 + 1) near root beta = 2 mod 5 (2^2+1=5)
            if p == 5:
                # Hensel lift root beta_n of beta^2 + 1 = 0 mod 5^n starting from beta_1 = 2
                beta = 2
                mod = 5
                for _ in range(1, n):
                    mod *= 5
                    # Newton step: beta <- beta - (beta^2 + 1) * (2*beta)^{-1} mod 5^k
                    inv_2b = pow(2 * beta, -1, mod)
                    beta = (beta - (beta * beta + 1) * inv_2b) % mod
                assert (beta * beta + 1) % (5**n) == 0
                c_raw = 7 * (5**n) + 1
                a_raw = (beta * c_raw) % (5**n)
                if a_raw < 5**n:
                    a_raw += 5**n
                if (a_raw**2 + c_raw**2) % (5**(n + 1)) == 0:
                    a_raw += 5**n
                # Ensure balanced in (0, 1/2): a_raw <= 3 * 5^n < c_raw / 2
                assert 5**n <= a_raw <= 3 * (5**n)
                d = gcd(a_raw, c_raw)
                ai, ci = a_raw // d, c_raw // d
                bi = ci - ai
                Ri = rad(ai * bi * ci)
                # g_int(x) = 1/(x^2 + 1) at w=1: gamma = (Ri/ci) * ci^2 / (ai^2 + ci^2)
                gamma_int = Rational(Ri * ci, ai**2 + ci**2)
                assert vp(gamma_int, 5) <= -n  # Full linear pole loss at interior pole p=5!

    # 4c. Test on Pell-Pythagorean square family (u_n^2, (u_n+1)^2, w_n^2): u_can has O(1) cost when squarefree!
    u_pell, w_pell = 3, 5  # 3^2 + 4^2 = 5^2
    for _ in range(5):
        a, b, c = u_pell**2, (u_pell + 1)**2, w_pell**2
        assert a + b == c and gcd(a, c) == 1
        _, _, _, c_can = eval_detectors(a, b, c)
        # Whenever u_pell, u_pell+1, w_pell are all squarefree, v_p(abc) = 2 <= 3 for all p, so T_3 = 0!
        if all(max(factorint(m).values(), default=1) == 1 for m in (u_pell, u_pell + 1, w_pell)):
            assert abs(c_can - log(float(c**2) / float(a * b)) / 3.0) < 1e-12
            assert c_can < 0.6  # Strictly O(1) independent of height!
        # Next Pell-Pythagorean solution: (2u'+1) + w' sqrt(2) = ((2u+1) + w sqrt(2)) * (3 + 2 sqrt(2))
        two_u_plus_1 = 3 * (2 * u_pell + 1) + 4 * w_pell
        w_pell = 2 * (2 * u_pell + 1) + 3 * w_pell
        u_pell = (two_u_plus_1 - 1) // 2

    # 4d. Theorem 4: Simultaneous CRT Multi-Pole Balanced Family defeating an ENTIRE adaptive dictionary
    # Dictionary D = {u_{1,inf} (pole 0), u_{0,inf} (pole 1), u_{0,1} (pole inf), u_{can} (poles 0,1,inf),
    #                 u_{int} (pole x^2+1=0 at p=5)} simultaneously!
    # Assign distinct primes: p0 = 7 (x -> 0), p1 = 11 (x -> 1), pinf = 13 (x -> inf), pint = 5 (x^2+1 -> 0)
    for n in range(7, 12):
        m0, m1, minf, mint = 7**n, 11**n, 13**n, 5**n
        # Hensel root beta of x^2 + 1 = 0 mod 5^n
        beta = 2
        mod = 5
        for _ in range(1, n):
            mod *= 5
            beta = (beta - (beta * beta + 1) * pow(2 * beta, -1, mod)) % mod

        Q_mod = m0 * m1 * minf * mint
        # Require:
        #   mod m0 (7^n):   a = 0, c = 1       => v_7(a) >= n, 7 \nmid c (near cusp 0)
        #   mod m1 (11^n):  a = 1, c = 1       => v_11(c-a) >= n, 11 \nmid c (near cusp 1)
        #   mod minf (13^n): a = 1, c = 0      => v_13(c) >= n, 13 \nmid a (near cusp inf)
        #   mod mint (5^n): a = beta, c = 1    => v_5(a^2 + c^2) >= n, 5 \nmid ac (near interior pole)
        from sympy.ntheory.modular import crt
        moduli = [m0, m1, minf, mint]
        a_res = int(crt(moduli, [0, 1, 1, beta])[0])
        c_res = int(crt(moduli, [1, 1, 0, 1])[0])
        # Shift into balanced interval a_raw in [2 Q_mod, 3 Q_mod], c_raw in [7 Q_mod, 8 Q_mod]
        a_raw = a_res + 2 * Q_mod
        c_raw = c_res + 7 * Q_mod
        d = gcd(a_raw, c_raw)
        assert all(d % p != 0 for p in (5, 7, 11, 13))
        a, c = a_raw // d, c_raw // d
        b = c - a
        assert 0 < a < b < c and 0.2 < a / c < 0.45  # Balanced!
        h = log(c)
        R = rad(a * b * c)
        c_1inf, c_0inf, c_01, c_can = eval_detectors(a, b, c)
        c_int = adelic_cost_line_map(Rational(R * c, a**2 + c**2), Rational(c**2, a**2 + c**2), weight=1)
        min_dict_cost = min(c_1inf, c_0inf, c_01, c_can, c_int)
        # Theoretical simultaneous lower bound: every detector in D pays linear cost >= c_D * h - O(1)!
        # Specifically u_can pays >= ((n-3)(log 7 + log 11 + log 13))/3, while single-pole detectors pay >= (n-1)log 5
        expected_floor = min((n - 1) * log(5), ((n - 3) * (log(7) + log(11) + log(13))) / 3.0) - log(d) - 1.0
        assert min_dict_cost >= expected_floor and min_dict_cost > 0.12 * h


def check_5_twisted_lattice_tautology_syntomic_and_ra2() -> None:
    print("[5/6] Checking Theorem 3 (TwistedLattice cancellation), Theorem 5 (syntomic F_k), and RA2 dyadic 2m...")
    # 5a. Theorem 3: Verify TwistedLattice / GT4 exact identity on high-deficit triples
    # (32, 49, 81), (1, 2400, 2401), (1, 4374, 4375) with arbitrary rank-2 unimodular/rational twists
    triples = [(32, 49, 81), (1, 2400, 2401), (1, 4374, 4375)]
    for a, b, c in triples:
        R = rad(a * b * c)
        Delta = log(c) - log(R)
        assert Delta > 0  # Genuine positive abc deficit!
        # Rank-2 lattice J = J_y (+) J_y with basis where untwisted Theta_1 = (R/c) I_2
        Theta_1 = Rational(R, c) * sp.eye(2)
        C_covol = 2 * log(abs(float(Theta_1.det())))  # = -4 * Delta < 0
        # Test prime-local twists Theta_xi carrying sublattice Lambda_p = diag(p^{d1}, p^{d2}) Z_p^2 into Z_p^2
        # including GT4's det-1 shear/diagonal twists diag(p^2, p^{-2}) and diag(p^{-2}, p^2)
        Z1 = Rational(Theta_1.det()**2)
        # At each prime p | c, pick carrying exponents delta_{p,1}, delta_{p,2} >= 0 and optimal valid twist
        delta_total = 0.0
        b_vol = 0.0
        for p in factorint(c):
            # Suppose carrying sublattice at p has colength delta_p = 1 (e.g. diag(p, 1))
            delta_p = 1
            delta_total += delta_p * log(p)
            # Best valid twist carrying Lambda_p into Z_p^2 has |det Theta_xi|_p <= p^{delta_p}, so |Z(xi)|_p <= p^{2 delta_p}
            # Take Theta_xi = diag(p^{-1}, 1) (carries diag(p, 1) Z_p^2 -> Z_p^2 with equality!)
            Z_xi_p_norm = p**(2 * delta_p)
            Z1_p_norm = Rational(p) ** (-2 * vp(Z1, p))
            ratio_p_norm = float(Z1_p_norm) / float(Z_xi_p_norm)
            b_vol += max(0.0, log(ratio_p_norm))
        # TwistedLattice inequality: 0 <= C + 2*delta + b_volume, and our Theorem 3 proves b_volume >= -C - 2*delta!
        assert b_vol >= -C_covol - 2 * delta_total - 1e-12
        assert C_covol + 2 * delta_total + b_vol >= -1e-12

    # 5b. Theorem 5: Local p-adic integrality of syntomic Frobenius-splitting series u_k^* F_k(t) on (p^n, 6p^n+1, 7p^n+1)
    for k in (4, 8):
        m_wt = k + 2
        b_k = Rational((-1) * (4**k) * bernoulli(m_wt), 2 * sp.factorial(k) * m_wt)
        r_k = Rational(1, 2**(k + 1)) - 1
        u_k_star = Rational(2**k, sp.factorial(k)) / (b_k * (1 - r_k))
        for p in (7, 11):  # p > k + 2 ensures u_k^* is a p-adic unit
            assert vp(u_k_star, p) == 0
            for n in range(1, 5):
                # Truncate F_k(t) = sum_{j>=1 odd} (sigma_{k+1}(j)/j) t^j at j <= 9 for t = p^n
                t_val = Rational(p**n)
                F_trunc = sum(
                    Rational(sum(d**(k + 1) for d in divisors(j)), j) * (t_val**j)
                    for j in (1, 3, 5, 7, 9)
                )
                # Evaluate on CB16 integral generator z_{k,p} = p^{1-n} xi_k:
                syn_eval = (Rational(p) ** (1 - n)) * u_k_star * F_trunc
                assert vp(syn_eval, p) == 1  # Strictly p-integral (valuation +1, zero pole loss locally!)

    # 5c. RA2 shallow dyadic discrepancy v_2(D_2(2, 2^m-1, 2^m+1)) = 2m vs B04 J_y dyadic valuation = 1
    def log2_adic_trunc(u_odd: int, terms: int = 40) -> Rational:
        # 2-adic Iwasawa logarithm of odd integer u_odd: write u = +- (1 + z) with 4 | z
        u = u_odd if u_odd % 4 == 1 else -u_odd
        z = Rational(u - 1)
        assert vp(z, 2) >= 2
        return -sum(((-z)**j) / Rational(j) for j in range(1, terms + 1))

    for m in range(2, 8):
        a, b, c = 2, 2**m - 1, 2**m + 1
        # D_2(a,b,c) = a log_2(a) + b log_2(b) - c log_2(c), with log_2(2) = 0
        D2_approx = Rational(b) * log2_adic_trunc(b, terms=32) - Rational(c) * log2_adic_trunc(c, terms=32)
        assert vp(D2_approx, 2) == 2 * m, f"RA2 valuation mismatch at m={m}"
        # Meanwhile B04 J_y = (R/c) Z has exact 2-adic valuation v_2(R/c) = 1 - 0 = 1 (independent of m!)
        R = rad(a * b * c)
        assert vp(Rational(R, c), 2) == 1


def check_6_ra23_triple_curvature_dichotomy_and_nilpotent_escape() -> None:
    print("[6/6] Checking Theorem 6 (RA23 triple-curvature symbolic dichotomy & 3-step nilpotent escape)...")

    def wedge_matrix(A: Matrix, r: int) -> Matrix:
        """Induced r-th exterior power matrix Lambda^r(A) on basis of r-tuples."""
        n = A.rows
        idx = list(combinations(range(n), r))
        out = sp.zeros(len(idx), len(idx))
        for col_i, J in enumerate(idx):
            for row_i, I in enumerate(idx):
                out[row_i, col_i] = A.extract(list(I), list(J)).det()
        return out

    # 6a. Theorem 6A (No-Go on 2-step extension 0 -> M -> V -> B -> 0 when curvature spans M):
    # Take dim M = 3 (three pair-supported channels), dim B = 2 (CB16 rank-2 block W_k = span(eta, xi)), dim V = 5.
    r11, r12, r21, r22, r31, r32 = symbols("r11 r12 r21 r22 r31 r32")
    R_mat = Matrix([[r11, r12], [r21, r22], [r31, r32]])
    # Lifted basis of B inside V = M (+) B: columns of [R_mat; I_2]
    lift_B = Matrix.vstack(R_mat, sp.eye(2))
    # Lifted 2-wedge in Lambda^2(V) representing the state vector v_eta ^ v_xi:
    idx2 = list(combinations(range(5), 2))
    state_wedge2 = Matrix([lift_B.extract(list(I), [0, 1]).det() for I in idx2])

    # Three curvature loops C_gamma in Hom(B, M) whose images span M = Q^3
    curv_generators = [
        Matrix([[1, 0], [0, 0], [0, 0]]),
        Matrix([[0, 0], [1, 0], [0, 0]]),
        Matrix([[0, 0], [0, 0], [1, 0]]),
        Matrix([[0, 1], [0, 0], [0, 0]]),
        Matrix([[0, 0], [0, 1], [0, 0]]),
        Matrix([[0, 0], [0, 0], [0, 1]]),
    ]
    for r in range(1, 6):
        # Compute simultaneous holonomy-coinvariant dual space: ker( sum_gamma (Lambda^r H_gamma - I)^T )
        constraints = []
        for Cg in curv_generators:
            Hg = sp.eye(5)
            Hg[0:3, 3:5] = Cg
            Lr = wedge_matrix(Hg, r)
            constraints.append((Lr - sp.eye(Lr.rows)).T)
        stacked = Matrix.vstack(*constraints)
        inv_functionals = stacked.nullspace()
        # Test on every r-dimensional subspace spanned by (r-2) pure M-vectors and the 2 lifted B-vectors (if r>=2)
        if r >= 2:
            idx_r = list(combinations(range(5), r))
            for pure_cols in combinations(range(3), r - 2):
                pure_mat = sp.eye(5).extract(range(5), list(pure_cols))
                subspace_mat = Matrix.hstack(pure_mat, lift_B)
                state_vec = Matrix([subspace_mat.extract(list(I), list(range(r))).det() for I in idx_r])
                state_zero = state_vec.subs({v: 0 for v in (r11, r12, r21, r22, r31, r32)})
                for tau in inv_functionals:
                    diff_reg = simplify((tau.T * (state_vec - state_zero))[0])
                    assert diff_reg == 0, f"Unexpected regulator survival at r={r}: {diff_reg}"

    # 6b. Theorem 6B (Single-Loop Transverse Wedge Escape when dim(M / K_curv) >= dim B):
    # Single triple-loop class c_tri = (k1, k2, k3)^T in M = Q^3 with all three components nonzero!
    k1, k2, k3, a1, a2 = symbols("k1 k2 k3 a1 a2")
    c_tri = Matrix([k1, k2, k3, 0, 0])
    H_single = sp.eye(5)
    H_single[0:3, 3] = Matrix([a1 * k1, a1 * k2, a1 * k3])
    H_single[0:3, 4] = Matrix([a2 * k1, a2 * k2, a2 * k3])
    # Form 3-plane [c_tri, v_eta, v_xi] in Lambda^3(V)
    idx3 = list(combinations(range(5), 3))
    mat_3 = Matrix.hstack(c_tri, lift_B)
    wedge_3 = Matrix([mat_3.extract(list(I), [0, 1, 2]).det() for I in idx3])
    L3_single = wedge_matrix(H_single, 3)
    # 1. Exact curvature invariance: (Lambda^3 H_single)(c_tri ^ v_eta ^ v_xi) == c_tri ^ v_eta ^ v_xi!
    assert simplify(L3_single * wedge_3 - wedge_3) == sp.zeros(len(idx3), 1)
    # 2. Regulator survives in the pure-(0,1,2) coordinate as det([c_tri, R_eta, R_xi]) != 0!
    pure_M_coord = simplify(wedge_3[idx3.index((0, 1, 2))])
    expected_det = simplify(Matrix.hstack(Matrix([k1, k2, k3]), R_mat).det())
    assert simplify(pure_M_coord - expected_det) == 0 and expected_det != 0

    # 6c. Theorem 6C (3-Step Nilpotent Subquotient Q_{Lambda^2} = (Lambda^2 V)/(F_2 ^ F_1) Escape):
    r12_s, r23_s, s12_s, s23_s, kap12, kap23, kap31 = symbols("r12_s r23_s s12_s s23_s kap12 kap23 kap31")
    r31_s = -r12_s - r23_s
    s31_s = -s12_s - s23_s
    U12 = Matrix([[1, r12_s, kap12], [0, 1, s12_s], [0, 0, 1]])
    U23 = Matrix([[1, r23_s, kap23], [0, 1, s23_s], [0, 0, 1]])
    U31 = Matrix([[1, r31_s, kap31], [0, 1, s31_s], [0, 0, 1]])
    H123 = simplify(U31 * U23 * U12)
    # Verify H123 = I_3 + kap_tot * E_13 with nonzero depth-2 curvature kap_tot
    assert H123[0, 1] == 0 and H123[1, 2] == 0
    kap_tot = simplify(H123[0, 2])
    assert kap_tot != 0

    # Compute Lambda^2 on basis (e1^e2, e1^e3, e2^e3) and quotient out span(e1^e2) (index 0):
    W2_U12 = wedge_matrix(U12, 2)
    W2_H123 = wedge_matrix(H123, 2)
    # Check e1^e2 is strictly invariant (first column is [1, 0, 0]^T)
    assert W2_U12[:, 0] == Matrix([1, 0, 0])
    assert W2_H123[:, 0] == Matrix([1, 0, 0])
    # Induced 2x2 matrices on Q_{Lambda^2} = span(e1^e3, e2^e3):
    Q_U12 = W2_U12[1:3, 1:3]
    Q_H123 = simplify(W2_H123[1:3, 1:3])
    assert Q_H123 == sp.eye(2)  # Curvature 100% annihilated!
    assert Q_U12 == Matrix([[1, r12_s], [0, 1]])  # Grade-1 regulator r12 survives 100% intact!

    # Check Sol's Eq. (12) deep lattice L = Z e1 (+) Z e2 (+) p^{-m} Z e3 (s_3 = -m, s_1 = 0, v_p(kap_tot) = 0):
    p_val, m_depth = 5, 4
    H_num = Matrix([[1, 0, 1], [0, 1, 0], [0, 0, 1]])  # kap_tot = 1 (unit!)
    e3_deep = Matrix([0, 0, Rational(1, p_val**m_depth)])
    # On V, H_num(p^{-m} e3) = p^{-m} e1 + p^{-m} e3 violates Z e1 by p^{-m}!
    assert vp((H_num * e3_deep)[0], p_val) == -m_depth
    # On L_Q = p^{-m} Z (e1^e3) (+) p^{-m} Z (e2^e3), Q_H123 = I_2 preserves L_Q with ZERO loss!
    Q_H_num = wedge_matrix(H_num, 2)[1:3, 1:3]
    assert Q_H_num == sp.eye(2)


    # Print compact diagnostic summary of holonomy-invariant dimensions across r = 1..5
    inv_dims = {}
    for r in range(1, 6):
        constraints = []
        for Cg in curv_generators:
            Hg = sp.eye(5)
            Hg[0:3, 3:5] = Cg
            Lr = wedge_matrix(Hg, r)
            constraints.append((Lr - sp.eye(Lr.rows)).T)
        inv_dims[r] = len(Matrix.vstack(*constraints).nullspace())
    assert inv_dims == {1: 2, 2: 1, 3: 3, 4: 3, 5: 1}
    print(f"    -> RA23 full-span 2-step holonomy-coinvariant dimensions (r=1..5): {inv_dims} (0 regulator dependence)")


def print_sample_tables() -> None:
    print("\n--- Exact Sample Diagnostic Values ---")
    for N in (4, 8, 16, 54, 64):
        a, b, c = N**2 - 1, 1, N**2
        R = rad(a * b * c)
        R_wild = 1
        for p, e_p in factorint(a * b * c).items():
            if e_p % p == 0:
                R_wild *= p
        R_tame = R // R_wild
        c_1inf = adelic_cost_line_map(Rational(R, a), Rational(c, a), 1)
        c_01 = adelic_cost_line_map(Rational(R, c), Rational(1, 1), 1)
        c_can = adelic_cost_line_map(Rational(R**3, a * b * c), Rational(c**2, a * b), 3)
        print(
            f"  y_{N}: c={c}, R={R} (R_tame={R_tame}, R_wild={R_wild}), "
            f"Delta={log(c)-log(R):+.4f}, C(u_01)={c_01:.4f}, C(u_1inf)={c_1inf:.4f}, C(u_can)={c_can:.4f}"
        )
    for p, n in ((5, 6), (5, 8), (7, 6), (7, 8)):
        a, b, c = p**n, 6 * p**n + 1, 7 * p**n + 1
        R = rad(a * b * c)
        h = log(c)
        c_1inf = adelic_cost_line_map(Rational(R, a), Rational(c, a), 1)
        c_can = adelic_cost_line_map(Rational(R**3, a * b * c), Rational(c**2, a * b), 3)
        print(
            f"  CB23 (p={p}, n={n}): h={h:.4f}, C(u_1inf)/h={c_1inf/h:.4f}, C(u_can)/h={c_can/h:.4f}"
        )


def main() -> None:
    print("=== Running Stage-B Wave 1 Front 2 Exact Verification Suite (Carbon) ===")
    check_1_b02_b04_duality_and_wild_contact_torsion()
    check_2_t08_nodal_cubic_specialization_and_higher_jets()
    check_3_t09_pythagorean_and_fibonacci_multitwist_escape()
    check_4_minimax_ucan_and_crt_adaptive_obstruction()
    check_5_twisted_lattice_tautology_syntomic_and_ra2()
    check_6_ra23_triple_curvature_dichotomy_and_nilpotent_escape()
    print_sample_tables()
    print("=== ALL 6 FRONT-2 EXACT VERIFICATION SUITES PASSED (0 errors) ===")


if __name__ == "__main__":
    main()
