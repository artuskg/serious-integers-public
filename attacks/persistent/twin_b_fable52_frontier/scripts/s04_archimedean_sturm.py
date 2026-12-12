#!/usr/bin/env python3
"""s04_archimedean_sturm.py -- numerical validation of the archimedean Sturm inequality (prime level).

Claim tested (LAB_NOTEBOOK T6): for N prime, h in S_2(Gamma_0(N)), Y0 = sqrt(3)/(2N),
    w_n = exp(-4 pi n Y0)/(4 pi n),  S_M(h) = sum_{n<=M} w_n |a_n(h)|^2,
    c0(N,M) ||h||^2  <=  S_M(h)  <=  S_inf(h)  <=  3 ||h||^2,
    S_inf(h) >= (1 - exp(-4 pi (sqrt(3)/2 - 1/N))) ||h||^2,
    c0 = 1 - exp(-4 pi (sqrt(3)/2 - 1/N)) - 3 exp(-2 pi (sqrt(3)-1) M/N).
Petersson norms ||f||^2 = int_{Gamma_0(N)\\H} |f|^2 dx dy are computed independently by quadrature over
the fundamental domain F_1 u (cusp-0 part, in Fricke coordinates), using only q-expansions.
Also brute-force checks of the two geometric lemmas (coverage and multiplicity <= 3).
Levels used: 11, 17, 19, 37, 43 (all < 120).  Floating point, tolerances stated in the asserts.
Usage:  uv run --offline --with sympy python3 -B s04_archimedean_sturm.py
"""
import sys
import math
import cmath
import random
import ms_engine as E

PI = math.pi


def gauss_legendre(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(PI * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        xs.append(x)
        ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws


GX, GW = gauss_legendre(20)


def eigen_coeffs(N, nmax):
    """q-expansions a_1..a_nmax of the rational newforms of prime level N."""
    lv = E.Level(N)
    out = []
    for v, l, eig in lv.rational_newforms():
        g = lv.g
        i0 = next(i for i in range(g) if v[i] != 0)
        ap = {}
        for p in E.primes_upto(nmax):
            A = lv.T(p)
            w = [sum(A[i][t] * v[t] for t in range(g)) for i in range(g)]
            ap[p] = w[i0] / v[i0]
            assert ap[p].denominator == 1 and all(w[i] == ap[p] * v[i] for i in range(g))
            ap[p] = int(ap[p])
            assert abs(ap[p]) <= 2 * math.sqrt(p) or p == N
        a = [0, 1] + [0] * (nmax - 1)
        for n in range(2, nmax + 1):
            p = E.prime_factors(n)[0]
            m, e = n, 0
            while m % p == 0:
                m //= p
                e += 1
            if m > 1:
                a[n] = a[p ** e] * a[m]
            elif e == 1:
                a[n] = ap[p]
            else:
                a[n] = ap[p] * a[p ** (e - 1)] - (p * a[p ** (e - 2)] if N % p else 0)
        out.append(a)
    return out


def f_abs2(a, x, y, nmax):
    q = cmath.exp(2j * PI * complex(x, y))
    s, qp = 0j, 1 + 0j
    for n in range(1, nmax + 1):
        qp *= q
        s += a[n] * qp
        if abs(qp) < 1e-18:
            break
    return (s * s.conjugate()).real


def strip_mass(a, Y, top):
    return sum(a[n] * a[n] * math.exp(-4 * PI * n * Y) / (4 * PI * n) for n in range(1, top + 1))


def cell_integral(a, xc, R, nmax):
    """Integral of |f|^2 over { |x - xc| <= R/2, sqrt(R^2 - (x-xc)^2) <= y <= R }."""
    tot = 0.0
    for gx, wx in zip(GX, GW):
        x = xc + 0.5 * R * gx
        lo = math.sqrt(R * R - (x - xc) ** 2)
        half = 0.5 * (R - lo)
        mid = 0.5 * (R + lo)
        inner = sum(wy * f_abs2(a, x, mid + half * gy, nmax) for gy, wy in zip(GX, GW))
        tot += wx * 0.5 * R * half * inner
    return tot


def petersson(a, N, nmax):
    part_inf = strip_mass(a, 1.0, 40) + cell_integral(a, 0.0, 1.0, nmax)
    part_zero = strip_mass(a, 1.0 / N, nmax) + sum(cell_integral(a, j / N, 1.0 / N, nmax) for j in range(N))
    return part_inf + part_zero


def geometry_checks(rng, trials=4000):
    worst_mult, worst_cov = 0, 10.0
    for _ in range(trials):
        N = rng.choice([11, 17, 19, 37, 43, 61, 101, 113])
        x0 = rng.uniform(-0.5, 0.5)
        vmin = math.sqrt(1 - x0 * x0)
        v0 = vmin * math.exp(rng.uniform(0, math.log(1.2 * N)))
        j = rng.randrange(N)
        kappa = 0.5 + 1e-9
        best, count = 0.0, 0
        dmax = int(math.sqrt(N / (kappa * v0)) + 2)
        for d in range(0, dmax + 1):
            c = -d * x0
            rad = math.sqrt(N * v0 / kappa) + 1
            for e in range(int(math.floor(c - rad)), int(math.ceil(c + rad)) + 1):
                if d == 0 and e != 1:
                    continue
                if math.gcd(d, e) != 1 or (e - d * j) % N:
                    continue
                h = v0 / ((d * x0 + e) ** 2 + (d * v0) ** 2)
                best = max(best, h)
                if h >= kappa / N:
                    count += 1
        worst_mult = max(worst_mult, count)
        if v0 <= math.sqrt(3) / 2 * N:
            worst_cov = min(worst_cov, best * N)
    assert worst_mult <= 3, worst_mult
    assert worst_cov >= math.sqrt(3) / 2 - 1e-9, worst_cov
    return worst_mult, worst_cov


def main():
    rng = random.Random(7)
    wm, wc = geometry_checks(rng)
    print(f"geometry: max multiplicity at kappa=1/2+ is {wm} (lemma: <= 3); "
          f"min N*height on the covered region is {wc:.6f} (lemma: >= {math.sqrt(3) / 2:.6f})")
    rows = []
    norms = {}
    for N in (11, 17, 19, 37, 43):
        I, D, B, M, K = E.frontier_params(N)
        nmax = 7 * N
        forms = eigen_coeffs(N, nmax)
        Y0 = math.sqrt(3) / (2 * N)
        lowinf = 1 - math.exp(-4 * PI * (math.sqrt(3) / 2 - 1 / N))
        c0 = lowinf - 3 * math.exp(-2 * PI * (math.sqrt(3) - 1) * M / N)
        assert c0 > 0
        for idx, a in enumerate(forms):
            nrm = petersson(a, N, nmax)
            norms[(N, idx)] = (nrm, a)
            sM = sum(a[n] * a[n] * math.exp(-4 * PI * n * Y0) / (4 * PI * n) for n in range(1, M + 1))
            sInf = strip_mass(a, Y0, nmax)
            r1, r2 = sM / nrm, sInf / nrm
            assert c0 - 1e-6 <= r1 <= r2 <= 3 + 1e-6 and r2 >= lowinf - 1e-6, (N, idx, r1, r2)
            assert strip_mass(a, 1.0 / N, nmax) <= nrm * (1 + 1e-9)
            rows.append((N, idx, round(4 * PI * PI * nrm, 6), round(r1, 4), round(r2, 4), round(c0, 4)))
            print(f"N={N} form#{idx} a2..a5={a[2:6]} 4pi^2||f||^2={4 * PI * PI * nrm:.8f} "
                  f"S_M/||f||^2={r1:.4f} S_inf/||f||^2={r2:.4f} bounds [{c0:.4f}, 3]")
    # independent anchor: X_0(11) has modular degree 1 and period lattice [1.269209304, 0.634604652+1.458816617i]
    area11 = 1.269209304279553 * 1.458816616938495
    got = 4 * PI * PI * norms[(11, 0)][0]
    assert abs(got - area11) < 1e-6, (got, area11)
    print(f"anchor N=11: 4pi^2||f||^2 = {got:.9f} vs period-lattice area {area11:.9f}")
    # non-eigen test at N = 37: the full 2 x 2 normalized window Gram form
    (na, a), (nb, b) = norms[(37, 0)], norms[(37, 1)]
    I, D, B, M, K = E.frontier_params(37)
    Y0 = math.sqrt(3) / 74
    for top, name in ((M, "window"), (7 * 37, "infinite")):
        w = [0.0] + [math.exp(-4 * PI * n * Y0) / (4 * PI * n) for n in range(1, top + 1)]
        gaa = sum(w[n] * a[n] * a[n] for n in range(1, top + 1)) / na
        gbb = sum(w[n] * b[n] * b[n] for n in range(1, top + 1)) / nb
        gab = sum(w[n] * a[n] * b[n] for n in range(1, top + 1)) / math.sqrt(na * nb)
        tr, det = gaa + gbb, gaa * gbb - gab * gab
        lo = tr / 2 - math.sqrt(tr * tr / 4 - det)
        hi = tr / 2 + math.sqrt(tr * tr / 4 - det)
        c0 = 1 - math.exp(-4 * PI * (math.sqrt(3) / 2 - 1 / 37)) - (3 * math.exp(-2 * PI * (math.sqrt(3) - 1) * M / 37) if top == M else 0)
        assert c0 - 1e-6 <= lo and hi <= 3 + 1e-6, (name, lo, hi)
        rows.append(("37-mixed", name, round(lo, 4), round(hi, 4)))
        print(f"N=37 all real forms, {name}: eigenvalues of the normalized Gram form = [{lo:.4f}, {hi:.4f}], "
              f"allowed [{c0:.4f}, 3]; cross term {gab:.4f}")
    # T7: covolume of the relation lattice against the Petersson covolume of S_2(Z)
    for N, idxs, index in ((11, (0,), 1), (17, (0,), 1), (19, (0,), 1), (37, (0, 1), 2)):
        I, D, B, M, K = E.frontier_params(N)
        C, tb, L = E.Level(N).integral_data(M)
        g = len(C)
        detCC = E.det_bareiss([[sum(x * y for x, y in zip(r, s)) for s in C] for r in C])
        det_pet = 1.0
        for i in idxs:
            det_pet *= norms[(N, i)][0]
        det_pet /= index * index            # S_2(Z) contains the eigenform lattice with this index
        h_pet = -0.5 * math.log((4 * PI * PI) ** g * det_pet)
        c0 = 1 - math.exp(-4 * PI * (math.sqrt(3) / 2 - 1 / N)) - 3 * math.exp(-2 * PI * (math.sqrt(3) - 1) * M / N)
        lo = 0.5 * g * math.log(c0 / PI) - h_pet
        hi = 0.5 * g * math.log(3 * M * math.exp(2 * PI * M / N) / PI) - h_pet
        val = 0.5 * math.log(detCC)
        assert lo <= val <= hi, (N, lo, val, hi)
        rows.append(("T7", N, detCC, round(h_pet, 5)))
        print(f"T7 N={N}: log det Lambda_full(M) = {val:.4f} in [{lo:.4f}, {hi:.4f}], h_Pet = {h_pet:.5f}")
    print("DIGEST s04", E.digest(rows))
    return 0


if __name__ == "__main__":
    sys.exit(main())
