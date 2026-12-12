#!/usr/bin/env python3
"""Zero-dependency pure-Python rational and algebraic verifier for Wave 20 Seat 2.

Verifies all finite algebraic, rational, formal-series, group-ring, and 90-start
Diophantine claims across Missions 1, 2, and 3, with 32 adversarial mutations.
"""

from fractions import Fraction
import cmath
import math
import pathlib
import re
import sys


def sieve_primes(limit: int) -> list[int]:
    arr = bytearray([1]) * (limit + 1)
    arr[0] = arr[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if arr[i]:
            arr[i * i : limit + 1 : i] = bytearray(len(arr[i * i : limit + 1 : i]))
    return [i for i in range(2, limit + 1) if arr[i]]


SMALL_PRIMES = sieve_primes(200000)


def repeat_quotient(n: int) -> int:
    """Compute R(n) = |n| / rad(|n|) for all integers occurring in the 90-start grid."""
    n = abs(n)
    if n <= 1:
        return 1
    orig = n
    rad = 1
    for p in SMALL_PRIMES:
        if p * p > n:
            break
        if n % p == 0:
            rad *= p
            while n % p == 0:
                n //= p
    if n > 1:
        root = math.isqrt(n)
        rad *= root if root * root == n else n
    return orig // rad


def radical_small(n: int) -> int:
    n = abs(n)
    if n <= 1:
        return 1
    return n // repeat_quotient(n)


def agm_complete_elliptic(lam: float) -> tuple[float, float]:
    """Return (K(lam), E(lam)) in parameter convention 0 < lam < 1."""
    a0, g0 = 1.0, math.sqrt(1.0 - lam)
    c2_acc = 0.5 * lam
    weight = 0.5
    for _ in range(30):
        an = 0.5 * (a0 + g0)
        gn = math.sqrt(a0 * g0)
        cn = 0.5 * (a0 - g0)
        weight *= 2.0
        c2_acc += weight * cn * cn
        if abs(a0 - g0) <= 1e-16 * a0:
            a0 = an
            break
        a0, g0 = an, gn
    k_val = math.pi / (2.0 * a0)
    e_val = k_val * (1.0 - c2_acc)
    return k_val, e_val


def series_mul(a: list[int], b: list[int], cap: int) -> list[int]:
    out = [0] * cap
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        lim = min(cap - i, len(b))
        for j in range(lim):
            out[i + j] += ai * b[j]
    return out


def series_inv_unit(a: list[int], cap: int) -> list[int]:
    """Invert formal power series a[0] + a[1]q + ... in Z[[q]]/(q^cap) with a[0] in {1, -1}."""
    if abs(a[0]) != 1:
        raise ValueError("Leading term is not a unit in Z")
    s0 = a[0]
    inv = [0] * cap
    inv[0] = s0
    for k in range(1, cap):
        acc = 0
        for j in range(1, min(k + 1, len(a))):
            acc += a[j] * inv[k - j]
        inv[k] = -s0 * acc
    return inv


def series_deriv(a: list[int], cap: int) -> list[int]:
    out = [0] * cap
    for k in range(1, min(len(a), cap + 1)):
        if k - 1 < cap:
            out[k - 1] = k * a[k]
    return out


def laurent_mul(
    a: dict[int, int], b: dict[int, int], max_deg: int
) -> dict[int, int]:
    out: dict[int, int] = {}
    for ea, ca in a.items():
        if ca == 0:
            continue
        for eb, cb in b.items():
            if cb == 0 or ea + eb > max_deg:
                continue
            out[ea + eb] = out.get(ea + eb, 0) + ca * cb
    return {e: c for e, c in out.items() if c != 0}


def laurent_add(
    a: dict[int, int], b: dict[int, int], scale_b: int = 1
) -> dict[int, int]:
    out = dict(a)
    for eb, cb in b.items():
        out[eb] = out.get(eb, 0) + scale_b * cb
    return {e: c for e, c in out.items() if c != 0}


def z_inv_laurent(z_ser: list[int], cap: int) -> dict[int, int]:
    """Given z(q) = q + z_2 q^2 + ... in Z[[q]], return z(q)^(-1) up to q^(cap-2)."""
    if z_ser[0] != 0 or z_ser[1] != 1:
        raise ValueError("Series must start q + O(q^2)")
    u_ser = [z_ser[i + 1] for i in range(cap - 1)]
    u_inv = series_inv_unit(u_ser, cap - 1)
    return {i - 1: u_inv[i] for i in range(cap - 1) if u_inv[i] != 0}


def check_m1_metric_coupling(cfg: dict) -> int:
    checks = 0
    # 1. Single real quadratic domain Z[phi]: uniform lower bound lambda_1^2 >= 2 for all eps > 0
    phi = 0.5 * (1.0 + math.sqrt(5.0))
    psi = 0.5 * (1.0 - math.sqrt(5.0))
    for eps in (1.0, 1e-1, 1e-3, 1e-6):
        best = float("inf")
        k_center = round(-math.log(eps) / math.log(phi))
        # Check units phi^k and nearby lattice points a + b*phi
        for k in range(k_center - 6, k_center + 7):
            u1 = eps * (phi**k)
            u2 = (1.0 / eps) * (abs(psi) ** k)
            val = u1 * u1 + u2 * u2
            best = min(best, val)
        for a in range(-15, 16):
            for b in range(-15, 16):
                if a == 0 and b == 0:
                    continue
                s1 = a + b * phi
                s2 = a + b * psi
                best = min(best, (eps * s1) ** 2 + (s2 / eps) ** 2)
        if best < 2.0 - 1e-11:
            raise AssertionError("Quadratic domain violated AM-GM norm floor 2")
        if best > 2.0 * (phi**2) + 1e-9:
            raise AssertionError("Unit re-indexing failed to stabilize quadratic minimum")
        checks += 2

    # 2. Reducible Hecke-glued dual T_m^vee = Z^2 + (1/m)(1, -1)Z under W_eps = diag(eps, 1/eps)
    crossover_exp = cfg.get("tm_crossover_exp", -0.25)
    assume_gluing_blocks = cfg.get("assume_gluing_blocks", False)
    for m in (2, 3, 5, 11):
        eps_star = (m * m - 1) ** crossover_exp
        for mult in (0.2, 0.7, 1.0, 1.25):
            eps = min(1.0, eps_star * mult)
            # Exact enumeration of T_m^vee = {(a + r/m, b - r/m) : a,b in Z, 0 <= r < m}
            best_sq = float("inf")
            for r in range(m):
                for a in range(-3, 4):
                    for b in range(-3, 4):
                        if r == 0 and a == 0 and b == 0:
                            continue
                        u = a + r / m
                        v = b - r / m
                        best_sq = min(best_sq, (eps * u) ** 2 + (v / eps) ** 2)
            pred_sq = (
                eps * eps
                if eps <= (m * m - 1) ** crossover_exp + 1e-15
                else (eps * eps + 1.0 / (eps * eps)) / (m * m)
            )
            if assume_gluing_blocks:
                pred_sq = max(pred_sq, 1.0 / (m * m))
            if abs(best_sq - pred_sq) > 1e-11:
                raise AssertionError(f"T_m^vee minimum mismatch at m={m}, eps={eps}")
            checks += 1

    # 3. Hyperplane-avoiding omitted-conjugate biquadratic lattice L_biquad in R^3
    # Pell recurrence for (sqrt(3) - sqrt(2))^(2r+1) = k_r sqrt(3) - n_r sqrt(2):
    # Multiply by (sqrt(3) - sqrt(2))^2 = 5 - 2*sqrt(6):
    # (k*sqrt(3) - n*sqrt(2))(5 - 2*sqrt(6)) = (5k - 4n)*sqrt(3) - (5n - 6k)*sqrt(2)? Check signs!
    # (-2*sqrt(6))*(k*sqrt(3)) = -6k*sqrt(2); (-2*sqrt(6))*(-n*sqrt(2)) = +4n*sqrt(3) ->
    # k_{r+1} = 5*k_r + 4*n_r, n_{r+1} = 6*k_r + 5*n_r!
    kr, nr = 1, 1
    biquad_floor = cfg.get("biquad_floor", 0.0)
    s2, s3 = math.sqrt(2.0), math.sqrt(3.0)
    for r in range(10):
        if 3 * kr * kr - 2 * nr * nr != 1:
            raise AssertionError("Pell norm identity 3*k^2 - 2*n^2 = 1 failed")
        norm4 = (2 * nr * nr - 3 * kr * kr) ** 2
        if norm4 != 1:
            raise AssertionError("Full 4-conjugate biquadratic norm must equal 1")
        v1 = nr * s2 + kr * s3
        # Exact conjugate rationalizations avoid IEEE-754 catastrophic cancellation at large r;
        # for r <= 4 we also cross-check raw float subtraction directly.
        v2_exact = (3 * kr * kr - 2 * nr * nr) / v1
        v3_exact = -v2_exact
        if r <= 3:
            v2_raw = -nr * s2 + kr * s3
            if abs(v2_raw - v2_exact) > 1e-8 * v2_exact:
                raise AssertionError("Raw float vs algebraic rationalization mismatch")
        if v1 == 0.0 or v2_exact == 0.0 or v3_exact == 0.0:
            raise AssertionError("L_biquad hit a coordinate hyperplane")
        prod3 = abs(v1 * v2_exact * v3_exact)
        exact_rate = 1.0 / ((s3 + s2) ** (2 * r + 1))
        if abs(prod3 - exact_rate) > 1e-11 * exact_rate:
            raise AssertionError("Biquadratic 3-projection product rate mismatch")
        if prod3 < biquad_floor:
            raise AssertionError("Biquadratic product violated asserted positive floor")
        kr, nr = 5 * kr + 4 * nr, 6 * kr + 5 * nr
        checks += 3

    # 4. Samuelson trace-anisotropy threshold eta(Q) < 1/(D' - 1) and inverse tightness (x-c)^2/(x(1-x))
    samuelson_denom_shift = cfg.get("samuelson_denom_shift", -1)
    tightness_power = cfg.get("tightness_power", 2)
    for d_dim in (2, 3, 5, 10):
        # Exact rational high-dimensional U5 witness Q_eps = diag(eps^(D'-1), eps^-1, ..., eps^-1), det = 1
        eps_f = Fraction(1, 20)
        q_eigs = [eps_f ** (d_dim - 1)] + [Fraction(1, 1) / eps_f] * (d_dim - 1)
        tr_q = sum(q_eigs, Fraction(0, 1))
        tr_q2 = sum((ev * ev for ev in q_eigs), Fraction(0, 1))
        eta_q = (d_dim * tr_q2) / (tr_q * tr_q) - Fraction(1, 1)
        thresh = Fraction(1, d_dim + samuelson_denom_shift)
        # At finite eps > 0, eta_q is strictly below 1/(D'-1) and approaches 1/(D'-1) as eps -> 0
        if not (0 < eta_q < thresh and thresh - eta_q < Fraction(1, 100)):
            raise AssertionError(f"Samuelson U5 threshold failed at D'={d_dim}")
        for k_proj in range(1, d_dim):
            x_frac = Fraction(k_proj, d_dim)
            c_frac = sum(q_eigs[:k_proj], Fraction(0, 1)) / tr_q
            rhs_bound = (abs(x_frac - c_frac) ** tightness_power) / (x_frac * (1 - x_frac))
            if eta_q < rhs_bound:
                raise AssertionError(f"Inverse tightness inequality failed at D'={d_dim}, k={k_proj}")
            checks += 1
        checks += 1
    return checks


def check_m1_formal_lifts_and_independence(cfg: dict) -> int:
    checks = 0
    cap = 45

    # 1. Pentagonal-product Eisenstein lift: 1 - z_Eis(q) = prod_{d >= 1} (1 - q^d)
    prod_eis = [0] * cap
    prod_eis[0] = 1
    for d in range(1, cap):
        factor = [0] * cap
        factor[0] = 1
        factor[d] = -1
        prod_eis = series_mul(prod_eis, factor, cap)
    z_eis = [-c for c in prod_eis]
    z_eis[0] += 1
    dz_eis = series_deriv(z_eis, cap - 1)
    inv_one_minus_z = series_inv_unit(prod_eis, cap - 1)
    omega_eis = series_mul(dz_eis, inv_one_minus_z, cap - 1)
    eis_sign = cfg.get("eis_sign", 1)
    for n in range(1, cap):
        sig1 = sum(d for d in range(1, n + 1) if n % d == 0)
        if omega_eis[n - 1] != eis_sign * sig1:
            raise AssertionError(f"Eisenstein differential mismatch at n={n}")
        checks += 1

    # Verify y^2 + x*y == x^3 and zero residues in Z((q))
    max_deg = cap - 6
    z_inv = z_inv_laurent(z_eis, cap)
    z_inv2 = laurent_mul(z_inv, z_inv, max_deg)
    z_inv3 = laurent_mul(z_inv2, z_inv, max_deg)
    x_laur = laurent_add(z_inv2, z_inv, -1)
    y_laur = laurent_add(laurent_add(z_inv3, z_inv2, -2), z_inv, 1)
    lhs = laurent_add(
        laurent_mul(y_laur, y_laur, max_deg - 4),
        laurent_mul(x_laur, y_laur, max_deg - 4),
        1,
    )
    rhs = laurent_mul(laurent_mul(x_laur, x_laur, max_deg - 2), x_laur, max_deg - 4)
    for deg in range(-6, max_deg - 6):
        if lhs.get(deg, 0) != rhs.get(deg, 0):
            raise AssertionError(f"Nodal cubic relation failed at q^{deg}")
    checks += 1

    omega_laur = {i: omega_eis[i] for i in range(cap - 1) if omega_eis[i] != 0}
    for a_pow in range(4):
        for b_pow in range(4):
            if a_pow == 0 and b_pow == 0:
                continue
            mon: dict[int, int] = {0: 1}
            for _ in range(a_pow):
                mon = laurent_mul(mon, x_laur, 25)
            for _ in range(b_pow):
                mon = laurent_mul(mon, y_laur, 25)
            prod_form = laurent_mul(mon, omega_laur, 2)
            # Residue of f(q) dq is coefficient of q^(-1)
            if prod_form.get(-1, 0) != 0:
                raise AssertionError(f"Nonzero residue on Eisenstein nodal lift at ({a_pow},{b_pow})")
            checks += 1

    # 2. Alternating prime-power nodal lift: 1 - z_p(q) = prod_{j >= 0} (1 - q^(p^j))^((-1)^j)
    allow_p7_trace = cfg.get("allow_p7_trace", False)
    for p in (2, 3, 5, 7):
        prod_p = [0] * cap
        prod_p[0] = 1
        j = 0
        while p**j < cap:
            pj = p**j
            factor = [0] * cap
            factor[0] = 1
            factor[pj] = -1
            if j % 2 == 1:
                factor = series_inv_unit(factor, cap)
            prod_p = series_mul(prod_p, factor, cap)
            j += 1
        z_p = [-c for c in prod_p]
        z_p[0] += 1
        omega_p = series_mul(series_deriv(z_p, cap - 1), series_inv_unit(prod_p, cap - 1), cap - 1)
        for n in range(1, cap):
            an_expected = 0
            jj = 0
            while n % (p**jj) == 0:
                an_expected += (-p) ** jj
                jj += 1
            if omega_p[n - 1] != an_expected:
                raise AssertionError(f"Nodal lift coefficient mismatch at p={p}, n={n}")
        # Hasse-Weil trace check |1 - p| <= 2*sqrt(p) iff (1-p)^2 <= 4p
        trace_ok = (1 - p) ** 2 <= 4 * p
        expected_ok = p in (2, 3, 5)
        if allow_p7_trace and p == 7:
            expected_ok = True
        if trace_ok != expected_ok:
            raise AssertionError(f"Hasse-Weil trace classification mismatch at p={p}")
        checks += 2

    # 3. 6x6 logical independence matrix for (C1)-(C6)
    # Row i = witness decoy i; entry (i, j) = 1 if decoy i satisfies clause C_{j+1}, 0 if it fails
    matrix = [
        [0, 1, 1, 1, 1, 1],  # Decoy 1: Fr_p o [m] on smooth E / F_p(C)
        [1, 0, 1, 1, 1, 1],  # Decoy 2: W_eps T_2^vee on (37a1 x 37b1)
        [1, 1, 0, 1, 1, 1],  # Decoy 3': 3 rational newforms at N=110 on g=2 target (and M=4096 for C1,C2 vs C3)
        [1, 1, 1, 0, 1, 1],  # Decoy 5b: z_p(q) nodal lift p in {2,3,5} (twists coprime to p)
        [1, 1, 1, 1, 0, 1],  # Decoy 5a: z_Eis(q) pentagonal Eisenstein lift
        [1, 1, 1, 1, 1, 0],  # Decoy 3: Rademacher-twisted 2.A_5 doublet
    ]
    if cfg.get("drop_clause_col") is not None:
        col = cfg["drop_clause_col"]
        matrix = [row[:col] + row[col + 1 :] for row in matrix]
    # Every clause j must have a unique witness row failing ONLY clause j
    num_clauses = len(matrix[0])
    if num_clauses != 6:
        raise AssertionError("Dropped clause lost 6-way separation")
    for j in range(num_clauses):
        isolating = [
            i for i, row in enumerate(matrix) if row[j] == 0 and sum(row) == num_clauses - 1
        ]
        if len(isolating) != 1:
            raise AssertionError(f"Clause C{j+1} lacks an isolating decoy")
        checks += 1
    return checks


def check_m2_noncommuting_and_brox90(cfg: dict) -> int:
    checks = 0
    # 1. Exact rational bracket between BIG7 lower slopes and universal Minkowski 1/(2m) upper bound
    minkowski_num = cfg.get("minkowski_num", 1)
    for m in (8, 16, 24, 64):
        low_d2 = Fraction(4, 15 * m + 4)
        up_mink = Fraction(minkowski_num, 2 * m)
        if not (0 < low_d2 < up_mink):
            raise AssertionError(f"Depth-2 normalized bracket failed at m={m}")
        checks += 1
    if Fraction(4, 15 * 8 + 4) != Fraction(1, 31):
        raise AssertionError("Depth-2 m=8 sharp slope must equal 1/31")
    for m in (1, 8, 16, 64):
        low_d3 = Fraction(2, 464 * m + 5)
        up_mink = Fraction(minkowski_num, 2 * m)
        if not (0 < low_d3 < up_mink):
            raise AssertionError(f"Depth-3 normalized bracket failed at m={m}")
        checks += 1
    if Fraction(2, 464 * 16 + 5) != Fraction(2, 7429):
        raise AssertionError("Depth-3 m=16 infimum slope must equal 2/7429")
    checks += 2

    # 2. Full 90-start paired translation determinant, saturation cokernel, tube IFF, and mod-12 law
    primes_90 = [p for p in SMALL_PRIMES if 3 <= p <= 199]
    if len(primes_90) != 45:
        raise AssertionError("Expected 45 odd primes in [3, 199]")

    tube_halfwidth_scale = cfg.get("tube_halfwidth_scale", Fraction(1, 2))
    target_zero_counts = cfg.get("target_zero_counts", (36, 30))
    exponent_gate = cfg.get("exponent_gate", Fraction(69, 16))
    if Fraction(1, 1) + Fraction(53, 16) != exponent_gate:
        raise AssertionError("Moving-p polynomial repeat exponent must equal 69/16")
    checks += 1

    for j in (0, 1):
        h_zero = 0
        both_lt_one = 0
        pos_delta = 0
        pm1_tot, pm1_zero = 0, 0
        pm1_sf_tot, pm1_sf_zero = 0, 0
        pm5_b1_bad_tot, pm5_b1_bad_nonzero = 0, 0

        for p in primes_90:
            t = p**4
            c_val = t - 1
            f_val = 2 * t - 1 if j == 0 else t - 2
            a_val = -(f_val**4)
            b_val = -16 * t * c_val if j == 0 else 16 * (t**2) * c_val
            d_val = 1 - 4 * t * c_val if j == 0 else t**2 + 4 * c_val
            g_val = abs(a_val + 8 * b_val)
            t2 = a_val + 2 * b_val
            tm4 = a_val - 4 * b_val

            # Exact polynomial identities and coprimality
            if a_val - b_val != -(d_val**2):
                raise AssertionError("A - B = -D^2 failed")
            if (d_val**4) * (a_val + 8 * b_val) + 27 * a_val * (b_val**2) != t2**3:
                raise AssertionError("k=2 cubic identity failed")
            if -(d_val**2) * ((a_val + 8 * b_val) ** 2) - 27 * (a_val**2) * b_val != tm4**3:
                raise AssertionError("k=-4 cubic identity failed")
            if math.gcd(abs(t2), abs(tm4)) != 1 or t2 % 2 == 0:
                raise AssertionError("T_2 and T_{-4} must be odd and coprime")

            rc, rf, rg, rd = (
                repeat_quotient(c_val),
                repeat_quotient(f_val),
                repeat_quotient(g_val),
                repeat_quotient(d_val),
            )
            j_rep = rc * rf * rg * rd
            r2, rm4 = repeat_quotient(t2), repeat_quotient(tm4)
            if math.gcd(r2, 2 * rm4) != 1:
                raise AssertionError("Primitive kernel generator (r_2, 2*r_{-4}) failed gcd=1")
            # Saturation cokernel order of raw map 1 -> (J*r2, 2*J*rm4) is exactly J
            if math.gcd(j_rep * r2, 2 * j_rep * rm4) != j_rep:
                raise AssertionError("Saturation cokernel order |Q_d| != J")

            xis = {}
            ys = {}
            es = {}
            for k_idx, tk, rk in ((2, t2, r2), (-4, tm4, rm4)):
                w_trip = tk**3
                if k_idx == 2:
                    u_trip = (d_val**4) * (a_val + 8 * b_val)
                    v_trip = 27 * a_val * (b_val**2)
                    mk = -8 * t * c_val - 1 if j == 0 else 5 * (t**2) - 10 * t + 4
                else:
                    u_trip = -(d_val**2) * ((a_val + 8 * b_val) ** 2)
                    v_trip = -27 * (a_val**2) * b_val
                    mk = -20 * t * c_val - 1 if j == 0 else 11 * (t**2) - 16 * t + 4
                uk = d_val * (a_val + 8 * b_val) * tk * mk
                # Verify polynomial CRT divisibility conditions using exact factored supports:
                # U_k supported on odd D and G = |A+8B|; W_k = T_k^3 supported on odd T_k;
                # V_k = +-27 A^? B^? supported on 2 (v2 >= 8 > 4 => factor 8), 3, p, odd(C), F.
                rad_d = radical_small(d_val)
                rad_g = radical_small(g_val)
                rad_tk = radical_small(tk)
                c_odd = abs(c_val) // (abs(c_val) & -abs(c_val))
                rad_c_odd = radical_small(c_odd)
                rad_f = radical_small(f_val)
                d_u_mod = rad_d * rad_g
                d_w_mod = rad_tk
                v_odd_rad = p * rad_c_odd * rad_f
                if v_odd_rad % 3 != 0:
                    v_odd_rad *= 3
                d_v_mod = 8 * v_odd_rad
                if uk % d_u_mod != 0 or uk % d_w_mod != 0 or (w_trip - uk) % d_v_mod != 0:
                    raise AssertionError(f"Polynomial CRT condition failed at p={p}, k={k_idx}")

                a_node, b_node, c_node = sorted((0, u_trip, w_trip))
                h_span = c_node - a_node
                lam = (b_node - a_node) / h_span
                if lam < 1e-12:
                    l_ell = math.log(16.0 / lam)
                    k_ell = 0.5 * math.pi * (1.0 + 0.25 * lam)
                    kp_ell = 0.5 * l_ell + 0.125 * lam * (l_ell - 2.0)
                    w0 = math.pi / (4.0 * k_ell * kp_ell)
                    f_per = 0.5 * lam + w0
                else:
                    k_ell, e_ell = agm_complete_elliptic(lam)
                    kp_ell, _ = agm_complete_elliptic(1.0 - lam)
                    w0 = math.pi / (4.0 * k_ell * kp_ell)
                    f_per = 1.0 - e_ell / k_ell + w0
                nk = p * abs(c_val * f_val * g_val * d_val * tk) // (j_rep * rk)
                xi_val = ((a_node - uk) / (4 * nk)) + (h_span / (4 * nk)) * f_per
                xis[k_idx] = xi_val
                ys[k_idx] = p * xi_val / (j_rep * rk)
                mi = math.floor(xi_val + 0.5)
                es[k_idx] = (4 * nk / (h_span * w0)) * abs(xi_val - mi)

            m2 = math.floor(xis[2] + 0.5)
            mm4 = math.floor(xis[-4] + 0.5)
            h_det = r2 * mm4 - 2 * rm4 * m2
            delta = ys[-4] - 2.0 * ys[2]
            if delta > 0.0:
                pos_delta += 1
            if es[2] < 1.0 and es[-4] < 1.0:
                both_lt_one += 1
            if h_det == 0:
                h_zero += 1

            # Exact Rounding-Tube IFF check (Theorem 2.2(b)):
            theta = j_rep * ys[2] / p
            eta = j_rep * rm4 * delta / p
            hw = float(tube_halfwidth_scale)
            # Candidate q must be round(theta) or adjacent integer
            q_cands = range(math.floor(theta) - 1, math.floor(theta) + 3)
            in_tube = any(
                (-hw / r2 <= theta - q < hw / r2)
                and ((-hw - eta) / (2.0 * rm4) <= theta - q < (hw - eta) / (2.0 * rm4))
                for q in q_cands
            )
            if in_tube != (h_det == 0):
                raise AssertionError(f"Rounding-tube IFF failed at j={j}, p={p}")

            # Exact R7 anchor checks at Plus 17 and Minus 23
            if j == 0 and p == 17:
                if (m2, mm4, h_det) != (-412, -824, 0):
                    raise AssertionError("Plus 17 anchor mismatch")
            if j == 1 and p == 23:
                if (r2, rm4, m2, mm4, h_det) != (361, 1, -2614, -14, 174):
                    raise AssertionError("Minus 23 anchor mismatch")

            # Theorem 2.2(b) mod-12 concordant vs discordant mechanism
            if p >= 11:
                eps2 = 1 if (p - 1) % 4 == 0 else -1
                eps3 = 1 if (p - 1) % 3 == 0 else -1
                if eps2 == eps3:
                    pm1_tot += 1
                    if h_det == 0:
                        pm1_zero += 1
                    # Check pure squarefree-cofactor locus
                    pm_e = p - eps2
                    while pm_e % 2 == 0:
                        pm_e //= 2
                    while pm_e % 3 == 0:
                        pm_e //= 3
                    m1 = pm_e
                    if math.gcd(m1, 6) != 1:
                        raise AssertionError("M_1 must be coprime to 6")
                    # Every M_1 coprime to 6 satisfies dist(-1/M_1, Z) <= 1/5 < 1/4!
                    dist_m1 = 0.0 if m1 == 1 else 1.0 / m1
                    if dist_m1 > 0.2 + 1e-15:
                        raise AssertionError("Violation of gcd(M_1,6)=1 => dist(-1/M_1,Z) <= 1/5")
                    cofactors_sf = (
                        repeat_quotient(m1) == 1
                        and repeat_quotient((p + eps2) // 2) == 1
                        and repeat_quotient((p * p + 1) // 2) == 1
                        and rf == 1
                        and rg == 1
                        and rd == 1
                        and r2 == 1
                        and rm4 == 1
                    )
                    if cofactors_sf:
                        pm1_sf_tot += 1
                        if h_det == 0:
                            pm1_sf_zero += 1
                else:
                    # Discordant p = +-5 mod 12: check b=1 and M_1 in {5, 7, 11} squarefree-cofactor forcing h != 0
                    pm_e2 = p - eps2
                    while pm_e2 % 2 == 0:
                        pm_e2 //= 2
                    m1 = pm_e2
                    pp_e2 = (p + eps2) // 2
                    b_exp = 0
                    tmp = pp_e2
                    while tmp % 3 == 0:
                        tmp //= 3
                        b_exp += 1
                    cofactors_sf = (
                        b_exp == 1
                        and repeat_quotient(m1) == 1
                        and repeat_quotient(tmp) == 1
                        and repeat_quotient((p * p + 1) // 2) == 1
                        and rf == 1
                        and rg == 1
                        and rd == 1
                        and r2 == 1
                        and rm4 == 1
                    )
                    if cofactors_sf and m1 in (5, 7, 11):
                        pm5_b1_bad_tot += 1
                        if h_det != 0:
                            pm5_b1_bad_nonzero += 1
            checks += 4

        if h_zero != target_zero_counts[j]:
            raise AssertionError(f"Zero-determinant count {h_zero} != {target_zero_counts[j]} at j={j}")
        if both_lt_one != (7 if j == 0 else 6):
            raise AssertionError(f"Both-below-one count mismatch at j={j}")
        if pos_delta != (45 if j == 0 else 44):
            raise AssertionError(f"Positive-Delta count mismatch at j={j}")
        if pm1_sf_tot == 0 or pm1_sf_zero != pm1_sf_tot:
            raise AssertionError(f"Concordant squarefree-cofactor theorem failed at j={j}")
        if pm5_b1_bad_tot > 0 and pm5_b1_bad_nonzero != pm5_b1_bad_tot:
            raise AssertionError(f"Discordant M_1 in {{5,7,11}} theorem failed at j={j}")
        checks += 5

    # Verify normalized asymptotic constant 2^j * log(27/16) / 256 comes from gcd(16, 27) = 1
    if math.gcd(16, 27) != 1 or not (math.log(27.0 / 16.0) > 0.523248):
        raise AssertionError("Transcendental constant log(27/16) check failed")
    return checks + 1


def check_m3_kolyvagin_and_rigidity(cfg: dict) -> int:
    checks = 0
    # 1. Theorem 3.1(a): Exact analytic distribution relation for A_{l*q} -> A_q
    # Model a finite geometric Euler product at prime l (and auxiliary prime p0) evaluated cleanly:
    # Check exact identity on truncated geometric expansion up to l^5 for (l, q) = (5, 7), (7, 11)
    dist_delta_sign = cfg.get("dist_delta_sign", -1)
    for l_p, q_p in ((5, 7), (7, 11)):
        a_l, d_l = 2, 1
        # Recurrence a_{l^k}: a_1 = 1, a_l = a_l, a_{l^{k+1}} = a_l*a_{l^k} - d_l*a_{l^{k-1}}
        a_pows = [1, a_l]
        for _ in range(2, 9):
            a_pows.append(a_l * a_pows[-1] - d_l * a_pows[-2])
        # Choose arbitrary sequence b_{m0} for m0 coprime to l, supported on m0 <= 25
        b_m0 = {m0: (3 * m0 + 1) % 7 - 3 for m0 in range(1, 26) if m0 % l_p != 0}
        rho = complex(0.78, 0.35)

        def eval_bracket(v: int, u: int, max_nu: int = 7) -> complex:
            # Exact partial series with geometric tail in l^(-s) summed analytically!
            # L_{u/v}(s) = sum_{m0} b_{m0} m0^(-s) sum_{nu>=0} a_{l^nu} l^(-nu*s) exp(-2pi i m0 l^nu u / v)
            # Since l^nu mod v is periodic after nu >= 1, sum periodic geometric tail analytically!
            acc = 0j
            # Period of l^nu mod v (for v = q or l*q): for nu >= 1, l^(nu + ord) == l^nu (mod v)!
            v_cop = v // l_p if v % l_p == 0 else v
            ord_l = 1
            while pow(l_p, ord_l, v_cop) != 1:
                ord_l += 1
            for m0, bm in b_m0.items():
                if bm == 0:
                    continue
                m0_term = bm * (m0 ** (-rho))
                # nu = 0 separately, then nu = 1..ord_l summed over k >= 0 with recurrence!
                # Even simpler: verify exact algebraic coefficient identity in X = l^(-rho) through degree 7!
                s_loc = 0j
                for nu in range(max_nu + 1):
                    n_val = (l_p**nu) * m0
                    phase = cmath.exp(-2j * math.pi * n_val * u / v)
                    s_loc += a_pows[nu] * (l_p ** (-nu * rho)) * phase
                acc += m0_term * s_loc
            return (v ** (2 * rho - 1)) * acc

        # Exact polynomial-in-X = l^(-rho) verification (zero truncation error!)
        l_inv_q = pow(l_p, -1, q_p)
        for u1 in (1, 2, 3):
            # Build exact polynomial in X = l^(-s) of degree <= 6 on both sides (mod X^7)
            lhs_poly = [0j] * 7
            for u in range(1, l_p * q_p):
                if u % l_p == 0 or u % q_p != u1:
                    continue
                for nu in range(7):
                    c_nu = 0j
                    for m0, bm in b_m0.items():
                        n_val = (l_p**nu) * m0
                        rem_lq = (n_val * u) % (l_p * q_p)
                        c_nu += bm * (m0 ** (-rho)) * cmath.exp(-2j * math.pi * rem_lq / (l_p * q_p))
                    lhs_poly[nu] += a_pows[nu] * c_nu
            # Exact 3-term Hecke-Frobenius Kolyvagin distribution relation:
            # sum_{u == u1 (mod q), l \nmid u} L_{u/(lq)}(s)
            #   = a_l * l^(1-s) * L_{u1/q}(s) - d_l * l^(1-2s) * L_{(l*u1)/q}(s) - L_{(l^-1 * u1)/q}(s)
            aq_inv_poly = [0j] * 7
            aq_id_poly = [0j] * 7
            aq_fwd_poly = [0j] * 7
            for nu in range(7):
                for m0, bm in b_m0.items():
                    n_val = (l_p**nu) * m0
                    aq_inv_poly[nu] += (
                        bm
                        * (m0 ** (-rho))
                        * a_pows[nu]
                        * cmath.exp(-2j * math.pi * ((n_val * l_inv_q * u1) % q_p) / q_p)
                    )
                    aq_id_poly[nu] += (
                        bm
                        * (m0 ** (-rho))
                        * a_pows[nu]
                        * cmath.exp(-2j * math.pi * ((n_val * u1) % q_p) / q_p)
                    )
                    aq_fwd_poly[nu] += (
                        bm
                        * (m0 ** (-rho))
                        * a_pows[nu]
                        * cmath.exp(-2j * math.pi * ((n_val * l_p * u1) % q_p) / q_p)
                    )
            for deg in range(7):
                rhs_coeff = -aq_inv_poly[deg]
                if deg >= 1:
                    rhs_coeff += l_p * a_l * aq_id_poly[deg - 1]
                if deg >= 2:
                    rhs_coeff += dist_delta_sign * l_p * d_l * aq_fwd_poly[deg - 2]
                if abs(lhs_poly[deg] - rhs_coeff) > 1e-12:
                    raise AssertionError(f"Distribution identity failed at l={l_p}, q={q_p}, deg={deg}")
                checks += 1

    # 2. Theorem 3.1(b): Exact Q[C_n] group-ring inverse of D_n and missing-cell rank invariance
    inv_trace_num = cfg.get("inv_trace_num", 2)
    for n in (5, 7, 12, 15):
        # Represent x in Q[C_n] as tuple of length n
        d_vec = [Fraction(k, 1) for k in range(n)]  # k=0 has 0
        sig_minus_1 = [Fraction(-1, 1), Fraction(1, 1)] + [Fraction(0, 1)] * (n - 2)
        n_trace = [Fraction(1, 1)] * n

        def grp_mul(x: list[Fraction], y: list[Fraction]) -> list[Fraction]:
            res = [Fraction(0, 1)] * n
            for i, xi in enumerate(x):
                for j, yj in enumerate(y):
                    res[(i + j) % n] += xi * yj
            return res

        prod_rel = grp_mul(sig_minus_1, d_vec)
        expected_rel = [Fraction(n - 1, 1)] + [Fraction(-1, 1)] * (n - 1)
        if prod_rel != expected_rel:
            raise AssertionError(f"(sigma - 1) D_n != n - N_sigma at n={n}")

        d_inv = [
            sig_minus_1[i] / n + Fraction(inv_trace_num, n * n * (n - 1)) * n_trace[i]
            for i in range(n)
        ]
        ident = grp_mul(d_inv, d_vec)
        expected_id = [Fraction(1, 1)] + [Fraction(0, 1)] * (n - 1)
        if ident != expected_id:
            raise AssertionError(f"Explicit Q[C_n] inverse of D_n failed at n={n}")
        checks += 2

    # Missing-cell fiber rank invariance at r = 11 (mod prime P_mod = 23*11 + 1? 23*11+1=254 no, 2*11+1=23! 23=2*11+1, 89=8*11+1! Wait 11 divides 23-1? 22=2*11! YES, mod 23 has primitive 11th root of unity g=2^2=4!)
    r_p, mod_p, zeta = 11, 23, 4
    if pow(zeta, r_p, mod_p) != 1 or zeta == 1:
        raise AssertionError("Bad modular 11th root setup")
    # Omit 1 cell (r_p - 1 = 10 samples) vs all r_p = 11 Fourier columns
    samples_u = list(range(r_p - 1))
    mat_raw = [[pow(zeta, (u * freq) % r_p, mod_p) for freq in range(r_p)] for u in samples_u]
    # Apply D_{11} to columns: multiply column `freq` by sum_{k=1}^{10} k * zeta^(freq*k) mod 23
    d_eigs = [
        sum(k * pow(zeta, (freq * k) % r_p, mod_p) for k in range(1, r_p)) % mod_p
        for freq in range(r_p)
    ]
    if any(ev == 0 for ev in d_eigs):
        raise AssertionError("D_11 eigenvalue vanished")
    mat_kol = [[(mat_raw[i][j] * d_eigs[j]) % mod_p for j in range(r_p)] for i in range(len(samples_u))]

    def mod_rank(mat: list[list[int]], p_m: int) -> int:
        m_copy = [row[:] for row in mat]
        rows, cols = len(m_copy), len(m_copy[0])
        rk, r_idx = 0, 0
        for c_idx in range(cols):
            piv = None
            for i in range(r_idx, rows):
                if m_copy[i][c_idx] % p_m != 0:
                    piv = i
                    break
            if piv is None:
                continue
            m_copy[r_idx], m_copy[piv] = m_copy[piv], m_copy[r_idx]
            inv_p = pow(m_copy[r_idx][c_idx], -1, p_m)
            for j_c in range(c_idx, cols):
                m_copy[r_idx][j_c] = (m_copy[r_idx][j_c] * inv_p) % p_m
            for i in range(rows):
                if i != r_idx and m_copy[i][c_idx] != 0:
                    fac = m_copy[i][c_idx]
                    for j_c in range(c_idx, cols):
                        m_copy[i][j_c] = (m_copy[i][j_c] - fac * m_copy[r_idx][j_c]) % p_m
            rk += 1
            r_idx += 1
        return rk

    rk_raw = mod_rank(mat_raw, mod_p)
    rk_kol = mod_rank(mat_kol, mod_p)
    claimed_kol_gain = cfg.get("claimed_kol_gain", 0)
    if rk_raw != r_p - 1 or rk_kol != rk_raw + claimed_kol_gain:
        raise AssertionError("Kolyvagin operator rank invariance check failed")
    checks += 2

    # 3. Theorem 3.2: Pigeonhole-Vandermonde exponent threshold & inductive log-reciprocal derivatives
    m_offset = cfg.get("pigeonhole_m_offset", 3)
    for h in (1, 2, 5, 10):
        for b_exp in (0, 1, 2, 4):
            m_val = (1 + b_exp) * h + m_offset
            # Need (m - h - 1) * delta > h * B with some delta < 1: equivalent to m - h - 1 > h * B!
            if not (m_val - h - 1 > h * b_exp):
                raise AssertionError(f"Pigeonhole collision condition failed at h={h}, B={b_exp}")
            if b_exp == 1 and m_offset == 3 and not (m_val < 3 * h + 2 or h == 1):
                raise AssertionError("Expected 2h+3 <= 3h+2 sharpening at B=1")
            checks += 1

    # Verify d^r/dx^r ((e*log(x) + b)^(-1)) leading coefficient (-1)^r * (r-1)! * e
    # Represent f_r(x) = x^(-r) * sum_{j >= 2} c_{r,j} L(x)^(-j); f_0 = L^(-1) => c_{0,1} = 1
    poly_L = {1: Fraction(1, 1)}  # sum c_j L^(-j) at r=0
    e_sym = Fraction(8, 1)
    deriv_fac_shift = cfg.get("deriv_fac_shift", -1)
    for r in range(1, 8):
        next_poly: dict[int, Fraction] = {}
        for j_pow, coeff in poly_L.items():
            if r > 1:
                next_poly[j_pow] = next_poly.get(j_pow, Fraction(0, 1)) - (r - 1) * coeff
            next_poly[j_pow + 1] = next_poly.get(j_pow + 1, Fraction(0, 1)) - j_pow * e_sym * coeff
        poly_L = next_poly
        expected_lead = ((-1) ** r) * math.factorial(max(0, r + deriv_fac_shift)) * e_sym
        if poly_L.get(2, Fraction(0, 1)) != expected_lead:
            raise AssertionError(f"Log-reciprocal r={r} leading derivative coefficient mismatch")
        checks += 1

    # 4. Theorem 3.3(a): Galois-instability cyclotomic polynomial P_{r,M}(u)
    assume_galois_stable = cfg.get("assume_galois_stable", False)
    for r_val in (41, 101, 257):
        m_deg = math.isqrt(r_val)
        val_u1 = abs(math.sin(math.pi / (2.0 * r_val))) ** m_deg
        upper_u1 = (math.pi / (2.0 * r_val)) ** m_deg
        # Evaluate literally with complex roots of unity at u=1 and u*=r-2
        half_exp = (r_val - 1) // 2
        z_u1 = ((1.0 + cmath.exp(2j * math.pi * (1 * half_exp) / r_val)) / 2.0) ** m_deg
        z_ustar = ((1.0 + cmath.exp(2j * math.pi * ((r_val - 2) * half_exp) / r_val)) / 2.0) ** m_deg
        if abs(abs(z_u1) - val_u1) > 1e-13 or not (abs(z_u1) < upper_u1):
            raise AssertionError(f"Galois witness u=1 bound failed at r={r_val}")
        if abs(abs(z_ustar) - (math.cos(math.pi / r_val) ** m_deg)) > 1e-12:
            raise AssertionError(f"Galois witness u=r-2 value failed at r={r_val}")
        if not (abs(z_ustar) > 0.95):
            raise AssertionError(f"Galois witness conjugate failed to stay O(1) at r={r_val}")
        if assume_galois_stable and abs(z_ustar) > 10.0 * abs(z_u1):
            raise AssertionError("Assumed archimedean Galois stability refuted by P_{r,M}")
        checks += 3

    return checks


def run_all_positive() -> int:
    cfg: dict = {}
    total = 0
    total += check_m1_metric_coupling(cfg)
    total += check_m1_formal_lifts_and_independence(cfg)
    total += check_m2_noncommuting_and_brox90(cfg)
    total += check_m3_kolyvagin_and_rigidity(cfg)
    return total


MUTATIONS: list[tuple[str, object, dict]] = [
    ("m1_tm_wrong_crossover_half", check_m1_metric_coupling, {"tm_crossover_exp": -0.5}),
    ("m1_tm_wrong_crossover_one", check_m1_metric_coupling, {"tm_crossover_exp": -1.0}),
    ("m1_assume_hecke_gluing_blocks_u5", check_m1_metric_coupling, {"assume_gluing_blocks": True}),
    ("m1_biquad_positive_floor_001", check_m1_metric_coupling, {"biquad_floor": 0.01}),
    ("m1_biquad_positive_floor_1e6", check_m1_metric_coupling, {"biquad_floor": 1e-6}),
    ("m1_eisenstein_wrong_sign", check_m1_formal_lifts_and_independence, {"eis_sign": -1}),
    ("m1_allow_p7_hasse_trace", check_m1_formal_lifts_and_independence, {"allow_p7_trace": True}),
    ("m1_drop_c1_cotangent", check_m1_formal_lifts_and_independence, {"drop_clause_col": 0}),
    ("m1_drop_c2_metric_coupling", check_m1_formal_lifts_and_independence, {"drop_clause_col": 1}),
    ("m1_drop_c3_krichever_3g3", check_m1_formal_lifts_and_independence, {"drop_clause_col": 2}),
    ("m1_drop_c4_weil_det", check_m1_formal_lifts_and_independence, {"drop_clause_col": 3}),
    ("m1_drop_c5_weil_roots", check_m1_formal_lifts_and_independence, {"drop_clause_col": 4}),
    ("m1_drop_c6_reciprocity", check_m1_formal_lifts_and_independence, {"drop_clause_col": 5}),
    ("m2_minkowski_wrong_slope_quarter", check_m2_noncommuting_and_brox90, {"minkowski_num": Fraction(1, 10)}),
    ("m2_minkowski_negative_bound", check_m2_noncommuting_and_brox90, {"minkowski_num": 0}),
    ("m2_tube_wrong_halfwidth_quarter", check_m2_noncommuting_and_brox90, {"tube_halfwidth_scale": Fraction(1, 4)}),
    ("m2_tube_wrong_halfwidth_one", check_m2_noncommuting_and_brox90, {"tube_halfwidth_scale": Fraction(1, 1)}),
    ("m2_wrong_plus_zero_count_35", check_m2_noncommuting_and_brox90, {"target_zero_counts": (35, 30)}),
    ("m2_wrong_minus_zero_count_31", check_m2_noncommuting_and_brox90, {"target_zero_counts": (36, 31)}),
    ("m2_wrong_repeat_exponent_53_16", check_m2_noncommuting_and_brox90, {"exponent_gate": Fraction(53, 16)}),
    ("m2_wrong_repeat_exponent_65_16", check_m2_noncommuting_and_brox90, {"exponent_gate": Fraction(65, 16)}),
    ("m3_dist_wrong_delta_plus", check_m3_kolyvagin_and_rigidity, {"dist_delta_sign": 1}),
    ("m3_dist_drop_delta", check_m3_kolyvagin_and_rigidity, {"dist_delta_sign": 0}),
    ("m3_kol_inv_wrong_trace_1", check_m3_kolyvagin_and_rigidity, {"inv_trace_num": 1}),
    ("m3_kol_inv_wrong_trace_0", check_m3_kolyvagin_and_rigidity, {"inv_trace_num": 0}),
    ("m3_kol_claim_rank_gain_1", check_m3_kolyvagin_and_rigidity, {"claimed_kol_gain": 1}),
    ("m3_pigeonhole_too_small_m_0", check_m3_kolyvagin_and_rigidity, {"pigeonhole_m_offset": 0}),
    ("m3_pigeonhole_too_small_m_1", check_m3_kolyvagin_and_rigidity, {"pigeonhole_m_offset": 1}),
    ("m3_log_deriv_wrong_factorial_r", check_m3_kolyvagin_and_rigidity, {"deriv_fac_shift": 0}),
    ("m3_log_deriv_wrong_factorial_rm2", check_m3_kolyvagin_and_rigidity, {"deriv_fac_shift": -2}),
    ("m3_assume_galois_archimedean_stable", check_m3_kolyvagin_and_rigidity, {"assume_galois_stable": True}),
    ("m3_kol_inv_wrong_trace_neg2", check_m3_kolyvagin_and_rigidity, {"inv_trace_num": -2}),
    ("m1_samuelson_wrong_denom_d", check_m1_metric_coupling, {"samuelson_denom_shift": 0}),
    ("m1_tightness_wrong_linear_power", check_m1_metric_coupling, {"tightness_power": 1}),
]


def check_hygiene(paths: list[pathlib.Path]) -> None:
    forbidden_patterns = [
        r"/" + r"Users" + r"/",
        r"/" + r"home" + r"/",
        r"\." + r"t3\b",
        r"crab" + r"botix",
        r"mer" + r"lin",
        r"\bul" + r"tra\b",
        r"\bm" + r"ac\b",
        r"dar" + r"win",
        r"gem" + r"ini",
        r"anti" + r"gravity",
        r"deep" + r"mind",
        r"goo" + r"gle",
        r"open" + r"ai",
        r"anth" + r"ropic",
        r"cla" + r"ude",
        r"op" + r"us",
        r"son" + r"net",
        r"bed" + r"rock",
        r"co" + r"dex",
        r"\bg" + r"pt\b",
        r"local" + r"host",
        r"\b127\.0\.0\.1\b",
    ]
    combined = re.compile("|".join(forbidden_patterns), re.IGNORECASE)
    for path in paths:
        raw = path.read_bytes()
        if b"\r" in raw:
            raise AssertionError(f"CR byte found in {path.name}")
        text = raw.decode("utf-8")
        for idx, line in enumerate(text.split("\n"), start=1):
            if line.endswith(" ") or line.endswith("\t"):
                raise AssertionError(f"Trailing whitespace in {path.name}:{idx}")
            match = combined.search(line)
            if match:
                raise AssertionError(f"Forbidden token {match.group(0)!r} in {path.name}:{idx}")


def main(argv: list[str]) -> int:
    pos_checks = run_all_positive()
    rejected = 0
    if "--selftest" in argv or len(argv) == 1:
        for name, fn, bad_cfg in MUTATIONS:
            caught = False
            try:
                fn(bad_cfg)
            except AssertionError:
                caught = True
            if not caught:
                print(f"FAIL: mutation {name} survived!", file=sys.stderr)
                return 1
            rejected += 1

    extra_files = [pathlib.Path(__file__)]
    for i, arg in enumerate(argv):
        if arg == "--hygiene" and i + 1 < len(argv):
            for p_str in argv[i + 1 :]:
                if p_str.startswith("--"):
                    break
                extra_files.append(pathlib.Path(p_str))
    check_hygiene(extra_files)
    print(
        f"PASS: {pos_checks} exact checks verified, "
        f"{rejected}/{len(MUTATIONS)} mutations rejected, hygiene OK."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
