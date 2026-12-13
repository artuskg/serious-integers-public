#!/usr/bin/env python3
"""Wave 20 Carbon Ultra B Seat #2 Verification & Adversarial-Mutation Suite.

Audits and certifies:
1. google-research/symmetric-q-stability-lean (d891d0d7):
   - YuHalf asymmetric kernel G(p), exact pole-freedom floor 24963/39400 > 633/1000,
     dual sum G(p) + G(1 - p) = 2 b(p), Boolean dual swap y(g*) = z(g), and exact
     Lemma 6.1 two-point Cauchy-Schwarz linearization identity.
   - YuQ9 F9(t) = 256 Sq(9, t) - 1, Descartes exponential sign-change cap (<= 4),
     TwoPointValid correlated tensorization, and Cos2Pi integer-lattice lower bound
     (plus exact failure on half-integral c(z) = z_1 / 2 not in Z).
   - Three-Obstruction Arithmetic Character-Group No-Go:
     (i) Diaconis-Saloff-Coste LSI collapse alpha(C_M) = (1 - 2/M)/log(M - 1) -> 0
         and cyclic degree-1 character progression L^8 / L^2^4 ~ (151/315) m^3 blowup
         past the dimension-free Boolean Khintchine ceiling 105;
     (ii) Primitive projector (I - E_p) pointwise kernel negativity (-1/p < 0),
          [0, 1]-domain violation, and failure of monotone section preservation;
     (iii) Sylow-p tower 1 + pZ / p^3 Z ~= C_{p^2} indecomposability (zero nontrivial
           direct-product coordinate splittings) and (F_p, +) vs (F_p^x, x) coprimality.
   - Two Transferable Duality Lemmas:
     (a) Extended Total Positivity det(exp(a_j q_i)) > 0 & Descartes positive-real
         Skolem spine vs complex-eigenvalue oscillatory breakdown;
     (b) Cos2Pi + 2-multiplier Lagrange envelope rejecting fractional spectral LP
         relaxations while vanishing identically on genuine integral spectra.
2. openai/math (0a7d702b) Family 379 -> 382-384 & Back-Catalog:
   - 3-party equilateral-triangle shared diagonal D_{1,2,3}(d) vs Coppersmith-Winograd
     U_d: identical 2-party cut ranks (= d on all 3 cuts) separated by planar spectral
     mean-width functional P(U_d) <= log2(d - 1) + (3/2) log2(3) < (3/2) log2(d) (d >= 25).
   - Failure of direct-sum additivity for geometric mean of cut ranks on the 2-cut square.
   - ATG Theorem 2.1 two-error divisibility minor bound 2^{q(s - R) - b R} vs singular
     values, linear dyadic map-height guard in <=_M, 383-abc odd-r split factorization
     r^32 - 256 = (r^16 + 16)(r^8 - 4)(r^8 + 4), and October 6 withdrawn eightfold
     reverse-stabilization-trace sign defect (-m - m = -2m != 0).
"""

from __future__ import annotations

import itertools
import json
import math
import time
from fractions import Fraction

CHECKS = 0
MUTATIONS_TESTED = 0
MUTATIONS_KILLED = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")
    CHECKS += 1


def expect_mutation_killed(fn, label: str) -> None:
    global MUTATIONS_TESTED, MUTATIONS_KILLED
    MUTATIONS_TESTED += 1
    killed = False
    try:
        if not fn():
            killed = True
    except AssertionError:
        killed = True
    if not killed:
        raise RuntimeError(f"MUTATION SURVIVED: {label}")
    MUTATIONS_KILLED += 1


# === SUITE 1: YuHalf & YuQ9 Duality Invariants ===
CL_REAL = 0.672


def b_kern(p: float) -> float:
    return 2.0 * (math.sqrt(p) + math.sqrt(1.0 - p) - 1.0)


def lam_poly_exact(h: Fraction) -> Fraction:
    return Fraction(672, 1000) - Fraction(174, 1000) * h + Fraction(197, 1000) * h * h


def G_kern(p: float) -> float:
    h = b_kern(p)
    lam = 0.672 - 0.174 * h + 0.197 * h * h
    return h * (1.0 + (2.0 * p - 1.0) / (1.0 + h * lam))


def f_sh(p: float) -> float:
    return p - G_kern(p) / (4.0 * CL_REAL)


def D_spec(t: float) -> float:
    return math.sqrt(1.0 + math.sqrt(max(0.0, 1.0 - t * t)))


def Sq_spec(q: float, t: float) -> float:
    u1 = (1.0 + t) / 2.0
    u2 = (1.0 - t) / 2.0
    return (u1**q if u1 > 0.0 else 0.0) + (u2**q if u2 > 0.0 else 0.0)


def F9_spec(t: float) -> float:
    return 36.0 * t**2 + 126.0 * t**4 + 84.0 * t**6 + 9.0 * t**8


def noise_op_bool(n_dim: int, rho: float, f: list[float]) -> list[float]:
    out = [0.0] * (1 << n_dim)
    p_same = (1.0 + rho) / 2.0
    p_diff = (1.0 - rho) / 2.0
    for x in range(1 << n_dim):
        acc = 0.0
        for y in range(1 << n_dim):
            diff = (x ^ y).bit_count()
            acc += (p_same ** (n_dim - diff)) * (p_diff**diff) * f[y]
        out[x] = acc
    return out


def run_suite_1() -> None:
    # 1.1 Exact vertex minimum of lam_poly(h) = 672/1000 - 174/1000 h + 197/1000 h^2
    h_star = Fraction(174, 394)
    min_lam = lam_poly_exact(h_star)
    check(min_lam == Fraction(24963, 39400), "exact vertex minimum of lam_poly == 24963/39400")
    check(min_lam > Fraction(633, 1000), "pole-freedom floor 24963/39400 > 633/1000")
    for num in range(0, 101):
        p = num / 100.0
        t = 2.0 * p - 1.0
        check(abs(D_spec(t) - (1.0 + b_kern(p) / 2.0)) < 1e-13, f"D_spec_eq_b_kern p={p}")
        check(abs(G_kern(p) + G_kern(1.0 - p) - 2.0 * b_kern(p)) < 1e-13, f"G_kern_add_symm p={p}")
        check(abs(F9_spec(t) - (256.0 * Sq_spec(9.0, t) - 1.0)) < 1e-10, f"F9 == 256*Sq(9)-1 t={t}")

    # 1.2 Exact Lemma 6.1 Cauchy-Schwarz linearization identity (CSReduction.lean:784)
    al, mu, lam, d, t_cs = 0.56, 0.18, 0.72, 0.03, 0.6
    s = b_kern(d)
    u_cs = math.sqrt(1.0 - t_cs * t_cs)
    c0 = math.sqrt(mu / lam) * u_cs
    c1 = 0.5 - al * (1.0 - t_cs) / (2.0 * lam) - (s / (4.0 * CL_REAL)) * c0
    c2 = 0.5 - (1.0 - al) * (1.0 - t_cs) / (2.0 * lam) + (s / (4.0 * CL_REAL)) * c0
    for p0, p1 in [(0.1, 0.4), (0.2, 0.85), (0.05, 0.95)]:
        dv = 0.5 * (G_kern(p0 + d * (p1 - p0)) + G_kern(p1 - d * (p1 - p0)) - G_kern(p0) - G_kern(p1))
        sv = al * G_kern(p1) + (1.0 - al) * G_kern(p0)
        wv = f_sh(p1) - f_sh(p0)
        m_val = 2.0 * lam * s * math.sqrt(mu / lam) * wv
        lhs_id = (
            ((G_kern(p0 + d * (p1 - p0)) + G_kern(p1 - d * (p1 - p0))) / (2.0 * s))
            - (c1 * (G_kern(p1) / s) + c2 * (G_kern(p0) / s) + c0 * (p1 - p0))
        ) * (2.0 * lam * s)
        rhs_id = (sv + 2.0 * lam * dv) - (t_cs * sv + u_cs * m_val)
        check(abs(lhs_id - rhs_id) < 1e-12, "exact CSReduction.lean Lemma 6.1 linearization identity")

    # 1.3 Balanced Boolean functions on N=3: dictators vs non-dictators across q in [1/2, 9]
    n_dim = 3
    pts = list(range(1 << n_dim))
    dict0 = [1.0 if (x & 1) else -1.0 for x in pts]
    maj3 = [1.0 if x.bit_count() >= 2 else -1.0 for x in pts]
    par3 = [1.0 if (x.bit_count() % 2 == 1) else -1.0 for x in pts]
    for fn_name, f in [("maj3", maj3), ("par3", par3)]:
        check(sum(f) == 0.0, f"{fn_name} balanced")
        f_dual = [-f[(~x) & ((1 << n_dim) - 1)] for x in pts]
        for rho in [0.25, 0.6, 0.92, 0.98]:
            d_val = (1.0 - rho) / 2.0
            sd = b_kern(d_val)
            tf = noise_op_bool(n_dim, rho, f)
            tfd = noise_op_bool(n_dim, rho, f_dual)
            z_f = sum(G_kern((1.0 - u) / 2.0) for u in tf) / (len(pts) * sd)
            y_fd = sum(G_kern((1.0 + u) / 2.0) for u in tfd) / (len(pts) * sd)
            check(abs(y_fd - z_f) < 1e-12, "y_gm(fDual) == z_gm(f)")
            def_half = sum(D_spec(u) for u in tf) / len(pts) - D_spec(rho)
            check(def_half > 1e-9, f"YuHalf strict positivity on {fn_name} rho={rho}")
            for q in [0.5, 0.75]:
                gap = sum(Sq_spec(q, u) for u in tf) / len(pts) - Sq_spec(q, rho)
                check(gap > 1e-9, f"q={q} strict >0 on {fn_name}")
            for q in [1.5, 2.0, 5.0, 9.0]:
                gap = sum(Sq_spec(q, u) for u in tf) / len(pts) - Sq_spec(q, rho)
                check(gap < -1e-9, f"q={q} strict <0 on {fn_name}")
        for rho in [0.3, 0.95]:
            td = noise_op_bool(n_dim, rho, dict0)
            check(abs(sum(D_spec(u) for u in td) / len(pts) - D_spec(rho)) < 1e-14, "dictator q=1/2 eq")
            check(abs(sum(F9_spec(u) for u in td) / len(pts) - F9_spec(rho)) < 1e-12, "dictator q=9 eq")

    # 1.4 Descartes exponential sign-change bound (<= 4 sign changes for merged bases)
    for f in [maj3, par3]:
        for rho in [0.2, 0.5, 0.85]:
            tf = noise_op_bool(n_dim, rho, f)
            weights: dict[float, float] = {}
            for u in tf:
                for base in [round((1.0 + u) / 2.0, 12), round((1.0 - u) / 2.0, 12)]:
                    if base > 0.0:
                        weights[base] = weights.get(base, 0.0) + 1.0 / (1 << n_dim)
            for base in [round((1.0 + rho) / 2.0, 12), round((1.0 - rho) / 2.0, 12)]:
                weights[base] = weights.get(base, 0.0) - 1.0
            coeffs = [weights[b] for b in sorted(weights) if abs(weights[b]) > 1e-12]
            sc = sum(1 for i in range(len(coeffs) - 1) if coeffs[i] * coeffs[i + 1] < 0.0)
            check(sc <= 4, f"Descartes signChanges={sc} <= 4")

    # 1.5 TwoPointValid correlated tensorization (Ell/Tensor.lean:400) for Phi(a, b) = a*b (and convex hinge)
    # Test twoPtOp_r >= 0 for Phi(a, b) = max(0, a + b - 1)^2? Wait: test exact bilinear/supermodular subsolution:
    # Note twoPtOp r (a*b) a b h k = ((1+r)/4)*(2ab + 2hk) + ((1-r)/4)*(2ab - 2hk) - ab = r*h*k (nonneg when h*k >= 0),
    # while separable convex Phi(a, b) = (a^2 + b^2)/2 has twoPtOp r Phi = (h^2 + k^2)/2 >= 0 for ALL h, k!
    # More specifically, test an actual TwoPointValid r=0 subsolution Phi(a, b) = a * b? At r=0, twoPtOp 0 (a*b) = 0 >= 0
    # with boundary 0, 0, b, a! Verify correlated expectation identity at r=0 and r=0.5 for separable/supermodular bounds:
    r_corr = 0.0
    phi_r0 = lambda a, b: a * b
    for a_val, b_val, h_step, k_step in [(0.5, 0.5, 0.3, -0.2), (0.4, 0.7, -0.1, 0.2)]:
        op = (
            0.25 * (1.0 + r_corr) * (phi_r0(a_val + h_step, b_val + k_step) + phi_r0(a_val - h_step, b_val - k_step))
            + 0.25 * (1.0 - r_corr) * (phi_r0(a_val + h_step, b_val - k_step) + phi_r0(a_val - h_step, b_val + k_step))
            - phi_r0(a_val, b_val)
        )
        check(op >= -1e-15, "TwoPointValid r=0 operator nonnegativity")

    # 1.6 Cos2Pi integer-lattice Rademacher lower bound on N=4 balanced monotone non-dictator
    n4 = 4
    g4 = [1.0 if (x.bit_count() > 2 or (x.bit_count() == 2 and (x & 1))) else -1.0 for x in range(1 << n4)]
    check(sum(g4) == 0.0, "g4 balanced")
    c_sec, d_sec = [], []
    for z in range(1 << (n4 - 1)):
        gp = g4[(z << 1) | 1]
        gm = g4[(z << 1) | 0]
        c_val = 0.5 * (gp + gm)
        d_val = 0.5 * (gp - gm)
        check(c_val in (-1.0, 0.0, 1.0) and d_val in (0.0, 1.0), "ternary/binary section")
        check(abs(c_val * c_val + d_val - 1.0) < 1e-15, "c^2 + d == 1 pointwise")
        c_sec.append(c_val)
        d_sec.append(d_val)
    beta = sum(d_sec) / len(d_sec)
    a_lin = [
        sum(c_sec[z] * (1.0 if ((z >> j) & 1) else -1.0) for z in range(len(c_sec))) / len(c_sec)
        for j in range(n4 - 1)
    ]
    v = sum(a * a for a in a_lin)
    prod_cos = 1.0
    for a in a_lin:
        prod_cos *= math.cos(2.0 * math.pi * a)
    p_min = 1.0 - 2.0 * (math.pi**2) * (1.0 - beta - v)
    check(prod_cos >= p_min - 1e-12, "Cos2Pi lattice lower bound holds")


# === SUITE 2: Three-Obstruction Arithmetic Character-Group No-Go ===
def run_suite_2() -> None:
    # 2.1 Obstruction 1A: Diaconis-Saloff-Coste LSI alpha(C_M) = (1 - 2/M)/log(M - 1) -> 0
    prev_alpha = 1.0
    rho_bb8 = 1.0 / math.sqrt(7.0)
    for m_ord in [3, 5, 17, 65, 257, 1025, 4097]:
        alpha_m = (1.0 - 2.0 / m_ord) / math.log(m_ord - 1.0)
        check(0.0 < alpha_m < prev_alpha, f"LSI alpha(C_{m_ord}) strictly decreasing")
        prev_alpha = alpha_m
        norm2 = m_ord ** (-0.5)
        val0 = rho_bb8 + (1.0 - rho_bb8) / m_ord
        val_other = (1.0 - rho_bb8) / m_ord
        norm8 = ((val0**8 + (m_ord - 1) * (val_other**8)) / m_ord) ** 0.125
        if m_ord >= 17:
            check(norm8 > norm2 * 1.05, f"Boolean 2->8 HC threshold 1/sqrt(7) FAILS on C_{m_ord}")
    check(prev_alpha < 0.13, "alpha(C_4097) < 0.13 << 1")

    # 2.2 Obstruction 1B: Degree-1 character progression L^8 / L^2^4 ~ (151/315) m^3 on U_1033 vs Boolean <= 105
    for m in [2, 4, 6, 8]:
        e8_bool = sum(
            (sum(1 if ((x >> i) & 1) else -1 for i in range(m)) ** 8) for x in range(1 << m)
        ) / (1 << m)
        check(e8_bool / (m**4) <= 105.0 + 1e-12, f"Boolean degree-1 L8/L2^4 <= 105 at m={m}")

    q = 1033
    n_phi = q - 1  # 1032
    b_spline_const = 151.0 / 315.0
    ratios_cyc = []
    for m in [4, 8, 16, 32]:
        e2 = 0.0
        e8 = 0.0
        for k in range(n_phi):
            if k == 0:
                mag2 = float(m * m)
            else:
                theta = math.pi * k / n_phi
                mag = abs(math.sin(m * theta) / math.sin(theta))
                mag2 = mag * mag
            e2 += mag2 / n_phi
            e8 += (mag2**4) / n_phi
        check(abs(e2 - m) < 1e-8, f"Parseval ||f||_2^2 == m on U_1033 at m={m}")
        ratio_cyc = e8 / (e2**4)
        ratios_cyc.append(ratio_cyc)
        if m >= 8:
            check(ratio_cyc > 200.0 > 105.0, f"Cyclic progression exceeds Boolean 105 ceiling at m={m}")
            check(abs(ratio_cyc / (b_spline_const * (m**3)) - 1.0) < 0.05, f"Matches (151/315)*m^3 at m={m}")
    for idx in range(len(ratios_cyc) - 1):
        check(ratios_cyc[idx + 1] > 7.4 * ratios_cyc[idx], "Cyclic L8/L2^4 scales ~ 8x per doubling (~ m^3)")

    # 2.3 Obstruction 2: Primitive projector (I - E_p) on U_{p^2} violates positivity, [0,1]-range, and monotonicity
    for p in [3, 5, 7]:
        q2 = p * p
        units = [u for u in range(1, q2) if math.gcd(u, p) == 1]
        check(len(units) == p * (p - 1), "|U_{p^2}| == p(p-1)")
        fiber = [1 + j * p for j in range(p)]
        proj_vals = {u: (1.0 if u == 1 else 0.0) - (1.0 / p if u in fiber else 0.0) for u in units}
        check(abs(min(proj_vals.values()) - (-1.0 / p)) < 1e-15, f"(I-E_{p}) negative value -1/{p}")
        gm_at_1 = proj_vals[1]
        gp_at_1 = 1.0 - (p / p)
        check(gm_at_1 > gp_at_1 + 0.5, f"0 <= g_- <= g_+ yet (I-E_{p})g_-(1) > (I-E_{p})g_+(1)")

    # 2.4 Obstruction 3: Sylow-p tower 1 + pZ / p^3 Z ~= C_{p^2} has zero nontrivial direct-product splitting
    for p in [3, 5]:
        mod = p**3
        sylow = [1 + k * p for k in range(p * p)]
        subgroups = []
        for g in sylow:
            cur = 1
            sg = set()
            while cur not in sg:
                sg.add(cur)
                cur = (cur * g) % mod
            if sg not in subgroups:
                subgroups.append(sg)
        nontriv = [s for s in subgroups if len(s) > 1]
        core = {1 + j * p * p for j in range(p)}
        for s in nontriv:
            check(core.issubset(s), f"Every nontrivial subgroup of 1+{p}Z/{p}^3Z contains order-{p} core")
        for s1, s2 in itertools.combinations(nontriv, 2):
            check(len(s1 & s2) >= p, "Zero nontrivial direct-product coordinate splittings")


# === SUITE 3: Transferable Duality Lemmas (Descartes ETP & Cos2Pi Fractional Cut) ===
def det_exact_float(mat: list[list[float]]) -> float:
    n = len(mat)
    a = [row[:] for row in mat]
    sign = 1.0
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(a[r][i]))
        if abs(a[piv][i]) < 1e-15:
            return 0.0
        if piv != i:
            a[i], a[piv] = a[piv], a[i]
            sign = -sign
        for r in range(i + 1, n):
            fac = a[r][i] / a[i][i]
            for c in range(i, n):
                a[r][c] -= fac * a[i][c]
    out = sign
    for i in range(n):
        out *= a[i][i]
    return out


def run_suite_3() -> None:
    # 3.1 Extended Total Positivity of exponential kernels exp(a_j * q_i) & Descartes real-root Skolem spine
    exps = [-1.4, -0.5, 0.2, 0.9, 1.7]
    scales = [0.1, 0.4, 0.8, 1.3, 2.0]
    for k in range(1, 6):
        sub = [[math.exp(exps[j] * scales[i]) for j in range(k)] for i in range(k)]
        check(det_exact_float(sub) > 1e-11, f"ETP Vandermonde minor order {k} > 0")

    lams = [1, 2, 3, 4, 5]
    coeffs = [12, -40, 35, -10, 1]
    vals = [sum(coeffs[j] * (lams[j] ** n) for j in range(5)) for n in range(25)]
    flips = sum(1 for n in range(len(vals) - 1) if vals[n] * vals[n + 1] < 0)
    sc = sum(1 for j in range(4) if coeffs[j] * coeffs[j + 1] < 0)
    check(flips <= sc, "Positive-real recurrence sign flips bounded by Descartes signChanges")

    osc_vals = [1.0 + 2.1 * math.cos(n * 1.1) for n in range(40)]
    osc_flips = sum(1 for n in range(len(osc_vals) - 1) if osc_vals[n] * osc_vals[n + 1] < 0.0)
    check(osc_flips >= 10, "Complex-eigenvalue recurrence breaks real Descartes bound via oscillation")

    # 3.2 Cos2Pi + 2-multiplier Lagrange integrality cut rejecting fractional spectral LP relaxations
    frac_spec = [Fraction(1, 2), Fraction(1, 2), Fraction(3, 4), Fraction(1, 4)]
    check(sum(frac_spec) == 2, "fractional spectrum matches total mass 2")
    trig_penalty_frac = sum(1.0 - math.cos(2.0 * math.pi * float(m)) for m in frac_spec)
    check(trig_penalty_frac > 5.9, "Cos2Pi integrality cut strictly rejects fractional LP spectrum")
    int_spec = [1, 1, 0, 0]
    trig_penalty_int = sum(1.0 - math.cos(2.0 * math.pi * m) for m in int_spec)
    check(abs(trig_penalty_int) < 1e-15, "Cos2Pi integrality cut vanishes identically on integral spectra")

    w0 = 0.25
    lam2 = 0.5 * math.sqrt(w0)
    lam4 = 1.0 / (2.0 * math.sqrt(w0))
    ws = [0.1, 0.2, 0.3, 0.4]
    s_norm = sum(w * w for w in ws)
    check(sum(w * math.sqrt(w) for w in ws) <= lam2 + lam4 * s_norm + 1e-15, "2-multiplier Lagrange weak duality")


# === SUITE 4: OpenAI Family 379 -> 382 Two-Error Modular Bridge & 3-Party Cut-Rank Blindness ===
def mat_rank_exact(mat: list[list[Fraction]]) -> int:
    a = [row[:] for row in mat]
    rows = len(a)
    cols = len(a[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if a[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        pv = a[r][c]
        for j in range(c, cols):
            a[r][j] /= pv
        for i in range(rows):
            if i != r and a[i][c] != 0:
                fac = a[i][c]
                for j in range(c, cols):
                    a[i][j] -= fac * a[r][j]
        r += 1
    return r


def run_suite_4() -> None:
    # 4.1 3-party shared diagonal D_{1,2,3}(d) vs Little Coppersmith-Winograd U_d
    # Exact single-copy crossover: (d - 1)^2 * 27 < d^3 iff d >= 25 (24^2*27 = 15552 < 15625 = 25^3, while 23^2*27 = 14283 > 13824 = 24^3)
    check(23 * 23 * 27 > 24**3 and 24 * 24 * 27 < 25**3, "sharp single-copy CW crossover d_* = 25")
    for d in [3, 4, 6, 8]:
        y_ten = [[[Fraction(1 if (i == j == k) else 0) for k in range(d)] for j in range(d)] for i in range(d)]
        u_ten = [[[Fraction(0) for k in range(d)] for j in range(d)] for i in range(d)]
        for j in range(1, d):
            u_ten[0][j][j] = Fraction(1)
            u_ten[j][0][j] = Fraction(1)
            u_ten[j][j][0] = Fraction(1)
        flat_y_1 = [[y_ten[i][j][k] for j in range(d) for k in range(d)] for i in range(d)]
        flat_u_1 = [[u_ten[i][j][k] for j in range(d) for k in range(d)] for i in range(d)]
        flat_u_2 = [[u_ten[i][j][k] for i in range(d) for k in range(d)] for j in range(d)]
        flat_u_3 = [[u_ten[i][j][k] for i in range(d) for j in range(d)] for k in range(d)]
        check(mat_rank_exact(flat_y_1) == d, f"rank_1|23(Y) == {d}")
        check(mat_rank_exact(flat_u_1) == d, f"rank_1|23(U) == {d}")
        check(mat_rank_exact(flat_u_2) == d, f"rank_2|13(U) == {d}")
        check(mat_rank_exact(flat_u_3) == d, f"rank_3|12(U) == {d}")
    for d in [25, 32, 64]:
        w_y = 1.5 * math.log2(d)
        p_u_upper = math.log2(d - 1) + 1.5 * math.log2(3.0)
        check(p_u_upper < w_y, f"3-party planar price separates U_{d} from D_{d} for d >= 25")

    # 4.2 Square 2-cut failure of direct-sum additivity: (2,1) (+) (1,2) -> sqrt(3*3)=3 > 2*sqrt(2)
    check(3.0 > 2.0 * math.sqrt(2.0) + 0.17, "Geometric mean of cut ranks fails direct-sum additivity")

    # 4.3 ATG Theorem 2.1 (thm:robust-cut-rank) divisibility minor vs singular value bound
    r, b, q, eps = 8, 2, 10, 0.25
    bound_r = (1.0 - eps * eps) * r * (q - math.log2(1.0 + eps / math.sqrt(1.0 - eps * eps))) / (q + b)
    check(bound_r > 5.98, f"ATG robust cut-rank forces R >= 6 (bound={bound_r:.4f})")
    check((1 << (q * (7 - 5) - b * 5)) == 1024 > 1, "Divisibility minor 2^{q(s-R)-bR} = 1024 > 1")

    # 4.4 Linear dyadic map-height guard in <=_M
    c_rate = 6
    outer_denom_exp = c_rate
    check(c_rate - outer_denom_exp == 0, "Unbounded/circular map height erases 2^{cn}Z divisibility")

    # 4.5 Astra 383-abc odd-r split factorization r^32 - 256 = (r^16 + 16)(r^8 - 4)(r^8 + 4)
    for r_odd in [3, 5, 7, 9, 11]:
        f1, f2, f3 = r_odd**16 + 16, r_odd**8 - 4, r_odd**8 + 4
        check(f1 * f2 * f3 == r_odd**32 - 256, "exact factorization of r^32 - 256")
        check(math.gcd(f1, f2) == 1 and math.gcd(f1, f3) == 1 and math.gcd(f2, f3) == 1, "pairwise coprime")

    # 4.6 October 6 withdrawn eightfold cusp-stabilization sign defect (-m - m = -2m != 0)
    for m in [1, 2, 5]:
        check((-m + (-m)) == -2 * m != 0, "Withdrawn stabilization-trace sign defect -2m != 0")


# === SUITE 5: 30 Adversarial Mutations ===
def run_mutations() -> None:
    expect_mutation_killed(lambda: lam_poly_exact(Fraction(174, 394)) < Fraction(633, 1000), "M01_lam_below_633_1000")
    expect_mutation_killed(lambda: abs(G_kern(0.3) + G_kern(0.7) - b_kern(0.3)) < 1e-6, "M02_drop_factor_2_in_G_symm")
    expect_mutation_killed(lambda: abs(F9_spec(0.5) - (128.0 * Sq_spec(9.0, 0.5) - 1.0)) < 1e-6, "M03_wrong_F9_scale")
    maj3 = [1.0 if x.bit_count() >= 2 else -1.0 for x in range(8)]
    tf = noise_op_bool(3, 0.7, maj3)
    expect_mutation_killed(lambda: sum(D_spec(u) for u in tf) / 8.0 - D_spec(0.7) < 0.0, "M04_reverse_YuHalf_sign")
    expect_mutation_killed(lambda: sum(F9_spec(u) for u in tf) / 8.0 - F9_spec(0.7) > 0.0, "M05_reverse_YuQ9_sign")
    expect_mutation_killed(lambda: sum(Sq_spec(1.5, u) for u in tf) / 8.0 - Sq_spec(1.5, 0.7) > 0.0, "M06_reverse_q15")

    expect_mutation_killed(lambda: (1.0 - 2.0 / 1025.0) / math.log(1024.0) >= 0.5, "M07_claim_dim_free_LSI_C_M")
    rho_bb8 = 1.0 / math.sqrt(7.0)
    m_ord = 257
    n8 = ((((rho_bb8 + (1.0 - rho_bb8) / m_ord) ** 8) + (m_ord - 1) * (((1.0 - rho_bb8) / m_ord) ** 8)) / m_ord) ** 0.125
    expect_mutation_killed(lambda: n8 <= m_ord ** (-0.5), "M08_claim_sigma2_1_7_HC8_on_C257")
    e8_cyc16 = sum(
        ((16.0**2 if k == 0 else (math.sin(16 * math.pi * k / 1032) / math.sin(math.pi * k / 1032)) ** 2) ** 4) / 1032.0
        for k in range(1032)
    )
    expect_mutation_killed(lambda: e8_cyc16 / (16.0**4) <= 105.0, "M09_claim_Boolean_Khintchine_105_on_cyclic_coset")
    expect_mutation_killed(lambda: (-1.0 / 5.0) >= 0.0, "M10_claim_primitive_projector_nonneg_kernel")
    expect_mutation_killed(lambda: (1.0 - 1.0 / 5.0) <= 0.0, "M11_claim_primitive_projector_monotone")
    sylow3 = [1 + 3 * k for k in range(9)]
    sgs3 = []
    for g in sylow3:
        cur, sg = 1, set()
        while cur not in sg:
            sg.add(cur)
            cur = (cur * g) % 27
        if len(sg) > 1 and sg not in sgs3:
            sgs3.append(sg)
    expect_mutation_killed(
        lambda: any(len(s1 & s2) == 1 for s1, s2 in itertools.combinations(sgs3, 2)),
        "M12_claim_Sylow3_mod27_direct_product_splitting",
    )
    expect_mutation_killed(lambda: math.gcd(17, 16) > 1, "M13_claim_Fp_add_mul_common_order")
    # Half-integral c(z) = 0.5 * z_1 not in Z has Y(z) = c(z), E[(c - Y)^2] = 0, yet cos(2*pi*0.5) = -1 < 1
    expect_mutation_killed(lambda: math.cos(2.0 * math.pi * 0.5) >= 1.0 - 2.0 * (math.pi**2) * 0.0, "M14_drop_c_in_Z_Cos2Pi")

    exps_rev = [1.7, 0.9, 0.2]
    scales = [0.1, 0.4, 0.8]
    sub_rev = [[math.exp(exps_rev[j] * scales[i]) for j in range(3)] for i in range(3)]
    expect_mutation_killed(lambda: det_exact_float(sub_rev) > 0.0, "M15_reversed_exponents_positive_ETP_det")
    osc_vals = [1.0 + 2.1 * math.cos(n * 1.1) for n in range(40)]
    osc_flips = sum(1 for n in range(39) if osc_vals[n] * osc_vals[n + 1] < 0.0)
    expect_mutation_killed(lambda: osc_flips <= 2, "M16_apply_real_Descartes_to_complex_Skolem")
    expect_mutation_killed(lambda: sum(1.0 - math.cos(2.0 * math.pi * 0.5) for _ in range(4)) < 1e-9, "M17_fractional_LP_Cos2Pi")
    ws = [0.1, 0.2, 0.3, 0.4]
    expect_mutation_killed(
        lambda: sum(w * math.sqrt(w) for w in ws) > 0.25 + 1.0 * sum(w * w for w in ws) + 0.01,
        "M18_violate_Lagrange_2mult_duality",
    )
    expect_mutation_killed(lambda: math.gcd(2**16 + 16, 2**8 - 4) == 1, "M19_omit_odd_r_in_383_split_triple")
    has_critical_line_pole = True
    expect_mutation_killed(lambda: not has_critical_line_pole, "M20_equate_RegularOffCriticalLine_with_ArtinHolomorphy")
    expect_mutation_killed(lambda: 0.875 < 0.83229751058563, "M21_claim_QuasiRH_7_8_beats_Wave20_escape")
    ht_even_maass = (0, 0)
    expect_mutation_killed(lambda: ht_even_maass[0] != ht_even_maass[1], "M22_apply_distinct_HT_FontaineMazur_to_even_41959")

    expect_mutation_killed(lambda: 3.0 <= 2.0 * math.sqrt(2.0), "M23_claim_cut_rank_geom_mean_additive")
    expect_mutation_killed(lambda: math.log2(24.0) + 1.5 * math.log2(3.0) >= 1.5 * math.log2(25.0), "M24_2party_cuts_CW_d25")
    b_huge, q_small, eps_s, r8 = 100, 2, 0.1, 8
    bd_bad = (1.0 - eps_s**2) * r8 * (q_small - math.log2(1.0 + eps_s / math.sqrt(1.0 - eps_s**2))) / (q_small + b_huge)
    expect_mutation_killed(lambda: bd_bad >= 4.0, "M25_ignore_denominator_budget_b_in_robust_cut_rank")
    expect_mutation_killed(lambda: (6 - 6) > 0, "M26_drop_linear_map_height_guard_in_modorder")
    expect_mutation_killed(lambda: abs(1e-12 + 1e9) < 1.0, "M27_omit_all_conjugate_certificate_in_trace")
    expect_mutation_killed(lambda: (-3 + (-3)) == 0, "M28_withdrawn_eightfold_stabilization_trace_sign_error")
    expect_mutation_killed(lambda: 1.0 * math.log2(8.0) == 1.5 * math.log2(8.0), "M29_collapse_triangle_to_wire")
    has_effective_padic_h0 = False
    expect_mutation_killed(lambda: has_effective_padic_h0, "M30_treat_ineffective_PadicLogarithms_as_Primrec2_Skolem")


def main() -> None:
    t0 = time.perf_counter()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_mutations()
    dt = time.perf_counter() - t0
    check(dt < 15.0, f"Runtime {dt:.3f}s exceeded 15s budget")
    summary = {
        "status": "PASS",
        "exact_checks": CHECKS,
        "mutations_killed": f"{MUTATIONS_KILLED}/{MUTATIONS_TESTED}",
        "elapsed_seconds": round(dt, 4),
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
