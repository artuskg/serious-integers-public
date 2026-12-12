#!/usr/bin/env python3
"""s08_all_cusps_frame.py -- the all-cusps tiling identity and frame inequality at squarefree level.

Claims tested (LAB_NOTEBOOK T9), N squarefree, Q | N, W_Q the Atkin-Lehner involution:
  (D)  ht_Q(tau) := ht_inf(W_Q tau) = (1/Q) max{ y/|c tau + d|^2 : gcd(c,d) = 1, gcd(c,N) = N/Q };
  (T)  sum_{Q|N} sum_n |a_n(h|W_Q)|^2 exp(-4 pi n theta/Q)/(4 pi n) = int_{X_0(N)} m_theta |h|^2,
       m_theta = number of SL_2(Z)-translates (mod translations) of imaginary part >= theta, so
       1 <= m_theta <= 3 for 1/2 < theta <= sqrt(3)/2 and m_theta <= 1 for theta >= 1;
  (F)  c(kappa) ||h||^2 <= sum_{Q|N} sum_{n <= kappa Q} |a_n(h|W_Q)|^2 exp(-2 sqrt(3) pi n/Q)/(4 pi n) <= 3 ||h||^2,
       c(kappa) = 1 - 3 exp(-2 pi (sqrt(3)-1) kappa); on newforms a_n(f|W_Q) = mu(Q) a_Q(f) a_n(f).
Petersson norms of newforms at composite level are computed by quadrature over the SL_2(Z)-coset
decomposition: ||f||^2 = sum_{Q|N} int over { y >= arcs of radius 1/Q centred at j/Q } of |f|^2,
valid because f|W_Q = +-f; the sign relation is itself checked pointwise.
Also recorded (no assertion beyond the proved upper bound 3): the short one-cusp window ratio.
Levels used: 11 (anchor), 14, 15, 21, 26, 30, 33, 38, 42, 66 (all < 120).  Floating point.
Usage:  uv run --offline --with sympy python3 -B s08_all_cusps_frame.py
"""
import sys
import math
import cmath
import random
import mpmath
import ms_engine as E
import s04_archimedean_sturm as S4

PI = math.pi
R3 = math.sqrt(3)
GX, GW = S4.gauss_legendre(12)


def divisors(N):
    ds = [1]
    for p in E.prime_factors(N):
        ds += [d * p for d in ds]
    return sorted(ds)


def wq_matrix(N, Q):
    """An Atkin-Lehner matrix (Q x, y; N, Q) of determinant Q."""
    delta = N // Q
    x = pow(Q, -1, delta) if delta > 1 else 1
    y = (Q * x - 1) // delta
    assert Q * Q * x - N * y == Q
    return Q * x, y, N, Q


def ht_inf(z, N):
    """max Im(gamma z) over gamma in Gamma_0(N), by brute force."""
    x, y = z.real, z.imag
    best = y
    for k in range(1, int(1 / (N * y)) + 2):
        C = N * k
        t = math.floor(-C * x)
        for D in (t, t + 1):
            if math.gcd(C, D) == 1:
                best = max(best, y / ((C * x + D) ** 2 + (C * y) ** 2))
    return best


def h_class(z, N, delta, target):
    """max y/|c z + d|^2 over primitive (c, d) with gcd(c, N) = delta."""
    x, y = z.real, z.imag
    best = y if delta == N else 0.0
    for c in range(1, int(1 / math.sqrt(y * target)) + 3):
        if math.gcd(c, N) != delta:
            continue
        t = math.floor(-c * x)
        for d in range(t - 2, t + 4):
            if math.gcd(c, d) == 1:
                best = max(best, y / ((c * x + d) ** 2 + (c * y) ** 2))
    return best


def lemma_d(rng, trials=600):
    worst_rel, worst_cover = 0.0, 9.0
    for _ in range(trials):
        N = rng.choice([6, 10, 14, 15, 30, 42, 66, 105])
        z = complex(rng.uniform(-0.5, 0.5), math.exp(rng.uniform(math.log(0.02), math.log(2.0))))
        cover = 0.0
        for Q in divisors(N):
            a, b, c, d = wq_matrix(N, Q)
            lhs = ht_inf((a * z + b) / (c * z + d), N)
            rhs = h_class(z, N, N // Q, 0.999 * Q * lhs) / Q
            worst_rel = max(worst_rel, abs(lhs - rhs) / lhs)
            cover = max(cover, Q * lhs)
        worst_cover = min(worst_cover, cover)
    assert worst_rel < 1e-9, worst_rel
    assert worst_cover >= R3 / 2 - 1e-9, worst_cover
    return worst_rel, worst_cover


def f_val(a, z, nmax):
    q = cmath.exp(2j * PI * z)
    s, qp = 0j, 1 + 0j
    for n in range(1, nmax + 1):
        qp *= q
        s += a[n] * qp
        if abs(qp) < 1e-18:
            break
    return s


def strip_mass(a, Y, top):
    return sum(a[n] * a[n] * math.exp(-4 * PI * n * Y) / (4 * PI * n) for n in range(1, top + 1))


def cell_integral(a, xc, R, nmax):
    tot = 0.0
    for gx, wx in zip(GX, GW):
        x = xc + 0.5 * R * gx
        lo = math.sqrt(R * R - (x - xc) ** 2)
        half, mid = 0.5 * (R - lo), 0.5 * (R + lo)
        inner = 0.0
        for gy, wy in zip(GX, GW):
            v = f_val(a, complex(x, mid + half * gy), nmax)
            inner += wy * (v.real * v.real + v.imag * v.imag)
        tot += wx * 0.5 * R * half * inner
    return tot


def petersson(a, N, nmax):
    tot = 0.0
    for Q in divisors(N):
        tot += strip_mass(a, 1.0 / Q, nmax) + sum(cell_integral(a, j / Q, 1.0 / Q, nmax) for j in range(Q))
    return tot


def al_sign(a, N, Q):
    eps = 1
    for p in E.prime_factors(Q):
        eps *= -a[p]
    return eps


def main():
    rng = random.Random(8)
    rel, cover = lemma_d(rng)
    print(f"Lemma D: ht_inf(W_Q tau) = h_(N/Q)(tau)/Q to relative error {rel:.1e} on 600 points, 8 levels; "
          f"min over points of max_Q Q*ht_Q = {cover:.6f} (>= sqrt(3)/2 = {R3 / 2:.6f})")
    rows = []
    for N in (11, 14, 15, 21, 26, 30, 33, 38, 42, 66):
        I, D, B, M, K = E.frontier_params(N)
        nmax = 8 * N
        forms = S4.eigen_coeffs(N, nmax)
        divs = divisors(N)
        om = len(E.prime_factors(N))
        kappa = 1.0 / 3
        ck = 1 - 3 * math.exp(-2 * PI * (R3 - 1) * kappa)
        norms, signs = [], []
        for a in forms:
            # pointwise check of f|W_Q = eps_Q f, eps_Q = mu(Q) a_Q(f)
            eps = {}
            for Q in divs:
                A, Bq, Cq, Dq = wq_matrix(N, Q)
                delta = N // Q
                z = complex(-1.0 / delta + 0.013, 1.0 / math.sqrt(N * delta))
                lhs = Q * f_val(a, (A * z + Bq) / (Cq * z + Dq), nmax) / (Cq * z + Dq) ** 2
                eps[Q] = al_sign(a, N, Q)
                assert abs(lhs - eps[Q] * f_val(a, z, nmax)) < 1e-8 * max(1.0, abs(lhs)), (N, Q)
            nrm = petersson(a, N, nmax)
            norms.append(nrm)
            signs.append(eps)
        if N == 11:
            assert abs(4 * PI * PI * norms[0] - 1.851543623) < 1e-6
        k = len(forms)

        def gram(weight_of):
            return [[sum(weight_of(n, i, j) * forms[i][n] * forms[j][n] for n in range(1, nmax + 1))
                     / math.sqrt(norms[i] * norms[j]) for j in range(k)] for i in range(k)]

        def all_cusps(trunc):
            def wt(n, i, j):
                return sum(signs[i][Q] * signs[j][Q] * math.exp(-2 * R3 * PI * n / Q) / (4 * PI * n)
                           for Q in divs if not trunc or n <= kappa * Q)
            return wt

        def short(n, i, j):
            return math.exp(-2 * R3 * PI * n / N) / (4 * PI * n) if n <= M else 0.0

        res = []
        for name, G in (("all", gram(all_cusps(False))), ("trunc", gram(all_cusps(True))), ("short", gram(short))):
            ev = [float(x) for x in mpmath.eigsy(mpmath.matrix(G), eigvals_only=True)]
            res.append((min(ev), max(ev)))
        (lo_a, hi_a), (lo_t, hi_t), (lo_s, hi_s) = res
        assert 1 - 1e-6 <= lo_a and hi_a <= 3 + 1e-6, (N, lo_a, hi_a)
        assert ck - 1e-6 <= lo_t and hi_t <= 3 + 1e-6, (N, lo_t, hi_t)
        # theta = 1: the left side is the mass in the pulled-back horoball {level-one height >= 1}
        cusp_frac = [sum(strip_mass(a, 1.0 / Q, nmax) for Q in divs) / nrm for a, nrm in zip(forms, norms)]
        assert all(0 < x <= 1 + 1e-9 for x in cusp_frac)
        assert hi_s <= 3 + 1e-6, (N, hi_s)
        rows.append((N, k, [round(4 * PI * PI * x, 5) for x in norms], round(lo_a, 3), round(hi_a, 3),
                     round(lo_t, 3), round(hi_t, 3), round(lo_s, 3), round(hi_s, 3),
                     [round(x, 3) for x in cusp_frac]))
        print(f"N={N:2d} omega={om} forms={k} 4pi^2||f||^2={[round(4 * PI * PI * x, 6) for x in norms]} "
              f"all-cusps [{lo_a:.3f}, {hi_a:.3f}] in [1, 3]; truncated (kappa=1/3) "
              f"[{lo_t:.3f}, {hi_t:.3f}] in [{ck:.3f}, 3]; short window at infinity [{lo_s:.3f}, {hi_s:.3f}]; "
              f"mass at level-one height >= 1: {[round(x, 3) for x in cusp_frac]}",
              flush=True)
    print(f"equidistribution values: all-cusps ratio 6/(sqrt(3) pi) = {6 / (R3 * PI):.4f}, "
          f"mass at height >= 1: 3/pi = {3 / PI:.4f}")
    print("DIGEST s08", E.digest(rows))
    return 0


if __name__ == "__main__":
    sys.exit(main())
