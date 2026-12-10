#!/usr/bin/env python3
"""Self-contained checks for the Wave 5 audit of the remaining archive files.

Run:  uv run --offline --with sympy python3 attacks/checks/fable_remaining_archive_check.py

Every check is an assertion; the script exits 0 only if all of them pass.  The checks cover
the algebraic identities and constant comparisons quoted in
attacks/wave-05/fable_remaining_archive_deep_audit.md.  They verify arithmetic only: they do
not prove any archive statement.

Optional heuristic modes (need numpy, print counts, make no assertion about the surface):

    uv run --offline --with sympy --with numpy python3 \
        attacks/checks/fable_remaining_archive_check.py --quartic-search N RUNS [SEED]
    uv run --offline --with sympy --with numpy python3 \
        attacks/checks/fable_remaining_archive_check.py --cubic-search N RUNS [SEED]

The first searches from RUNS random starts for (2,2) complete-intersection quartic curves on the
Fermat surface of degree N, the second for plane cubics on it.  A failed search proves nothing.
"""

import itertools
import math
import sys

import sympy as sp


def quartic_search(N, runs, seed):
    """Levenberg-Marquardt search for quadrics Q1, Q2 and forms G1, G2 of degree N - 2 with
    G1 Q1 + G2 Q2 = sum x_i^N.  A zero residual with four distinct roots of det(lam Q1 + Q2)
    is a smooth elliptic quartic on the Fermat surface; repeated roots mean a degenerate base
    locus (unions of lines)."""
    import numpy as np

    def monomials(deg):
        return [e for e in itertools.product(range(deg + 1), repeat=4) if sum(e) == deg]

    m2, mg, mN = monomials(2), monomials(N - 2), monomials(N)
    idx = {e: i for i, e in enumerate(mN)}
    ng, n2, nN = len(mg), len(m2), len(mN)
    T = np.zeros((ng, n2), dtype=np.int64)
    for i, eg in enumerate(mg):
        for j, e2 in enumerate(m2):
            T[i, j] = idx[tuple(a + b for a, b in zip(eg, e2))]
    F = np.zeros(nN, dtype=complex)
    for v in range(4):
        e = [0, 0, 0, 0]
        e[v] = N
        F[idx[tuple(e)]] = 1.0
    jj = np.broadcast_to(np.arange(n2), (ng, n2))
    ii = np.broadcast_to(np.arange(ng)[:, None], (ng, n2))

    def res_jac(Q1, Q2, G1, G2):
        E = -F.copy()
        np.add.at(E, T, np.outer(G1, Q1) + np.outer(G2, Q2))
        J = np.zeros((nN, 2 * n2 + 2 * ng), dtype=complex)
        np.add.at(J, (T, jj), np.broadcast_to(G1[:, None], (ng, n2)))
        np.add.at(J, (T, n2 + jj), np.broadcast_to(G2[:, None], (ng, n2)))
        np.add.at(J, (T, 2 * n2 + ii), np.broadcast_to(Q1[None, :], (ng, n2)))
        np.add.at(J, (T, 2 * n2 + ng + ii), np.broadcast_to(Q2[None, :], (ng, n2)))
        return E, J

    def quad_matrix(Q):
        M = np.zeros((4, 4), dtype=complex)
        for coef, e in zip(Q, m2):
            nz = [i for i in range(4) if e[i] > 0]
            if len(nz) == 1:
                M[nz[0], nz[0]] = coef
            else:
                M[nz[0], nz[1]] = M[nz[1], nz[0]] = coef / 2
        return M

    def separation(Q1, Q2):
        A, B = quad_matrix(Q1), quad_matrix(Q2)
        pts = np.exp(2j * np.pi * np.arange(5) / 5)
        vals = np.array([np.linalg.det(l * A + B) for l in pts])
        roots = np.roots(np.linalg.solve(np.vander(pts, 5), vals))
        if len(roots) < 4:
            return 0.0
        scale = max(1.0, np.max(np.abs(roots)))
        return min(abs(roots[i] - roots[j]) for i in range(4) for j in range(i)) / scale

    rng = np.random.default_rng(seed)
    zero = smooth = 0
    for _ in range(runs):
        Q1 = rng.normal(size=n2) + 1j * rng.normal(size=n2)
        Q2 = rng.normal(size=n2) + 1j * rng.normal(size=n2)
        M = np.zeros((nN, 2 * ng), dtype=complex)
        np.add.at(M, (T, ii), np.broadcast_to(Q1[None, :], (ng, n2)))
        np.add.at(M, (T, ng + ii), np.broadcast_to(Q2[None, :], (ng, n2)))
        g = np.linalg.lstsq(M, F, rcond=None)[0]
        G1, G2 = g[:ng], g[ng:]
        lam = 1e-2
        E, J = res_jac(Q1, Q2, G1, G2)
        cost = np.vdot(E, E).real
        for _it in range(400):
            H = J.conj().T @ J
            try:
                step = np.linalg.solve(H + lam * np.eye(H.shape[0]), -(J.conj().T @ E))
            except np.linalg.LinAlgError:
                lam *= 10
                continue
            z = np.concatenate([Q1, Q2, G1, G2]) + step
            cand = (z[:n2], z[n2 : 2 * n2], z[2 * n2 : 2 * n2 + ng], z[2 * n2 + ng :])
            nE, nJ = res_jac(*cand)
            ncost = np.vdot(nE, nE).real
            if ncost < cost:
                rel = (cost - ncost) / max(cost, 1e-300)
                (Q1, Q2, G1, G2), E, J, cost = cand, nE, nJ, ncost
                lam = max(lam / 3, 1e-12)
                if cost < 1e-24 or rel < 1e-13:
                    break
            else:
                lam *= 4
                if lam > 1e12:
                    break
        if cost < 1e-18:
            zero += 1
            if separation(Q1, Q2) > 1e-4:
                smooth += 1
    print(f"quartic-search N={N}: starts={runs} zero-residual={zero} smooth={smooth} seed={seed}")


def cubic_search(N, runs, seed):
    """Levenberg-Marquardt search for a plane x3 = a x0 + b x1 + c x2, a ternary cubic C and a
    ternary form Q of degree N - 3 with x0^N + x1^N + x2^N + (a x0 + b x1 + c x2)^N = C Q.
    Every plane has this shape after permuting coordinates.  A zero residual is classified by
    the discriminant of C, computed as the 6x6 determinant of the three partial derivatives of
    C and of its Hessian determinant (degree 12 in C) and normalised by |C|^12."""
    import numpy as np

    def monomials(deg):
        return [e for e in itertools.product(range(deg + 1), repeat=3) if sum(e) == deg]

    m2, m3, mq, mN = monomials(2), monomials(3), monomials(N - 3), monomials(N)
    i2, i3, idx = ({e: i for i, e in enumerate(m)} for m in (m2, m3, mN))

    def mul(p, q):
        out = {}
        for e1, c1 in p.items():
            for e2, c2 in q.items():
                e = tuple(a + b for a, b in zip(e1, e2))
                out[e] = out.get(e, 0) + c1 * c2
        return out

    def add(p, q, s=1.0):
        out = dict(p)
        for e, c in q.items():
            out[e] = out.get(e, 0) + s * c
        return out

    def diff(p, v):
        out = {}
        for e, c in p.items():
            if e[v] > 0:
                f = e[:v] + (e[v] - 1,) + e[v + 1 :]
                out[f] = out.get(f, 0) + c * e[v]
        return out

    def measure(C):
        p = dict(zip(m3, C))
        d = [diff(p, v) for v in range(3)]
        h = [[diff(d[i], j) for j in range(3)] for i in range(3)]
        hess = {}
        for perm in itertools.permutations(range(3)):
            sign = (-1.0) ** sum(perm[i] > perm[j] for i in range(3) for j in range(i + 1, 3))
            hess = add(hess, mul(mul(h[0][perm[0]], h[1][perm[1]]), h[2][perm[2]]), sign)
        mat = np.zeros((6, 6), dtype=complex)
        for r, q in enumerate(d + [diff(hess, v) for v in range(3)]):
            for e, c in q.items():
                mat[r, i2[e]] = c
        return abs(np.linalg.det(mat)) / max(np.linalg.norm(C), 1e-300) ** 12

    def vec(p):
        v = np.zeros(len(m3), dtype=complex)
        for e, c in p.items():
            v[i3[e]] = c
        return v

    x, y, z = ({(1, 0, 0): 1.0}, {(0, 1, 0): 1.0}, {(0, 0, 1): 1.0})
    cube = lambda p: mul(mul(p, p), p)
    controls = [
        (add(add(cube(x), cube(y)), cube(z)), False),  # smooth Fermat cubic
        (add(add(mul(mul(y, y), z), cube(x), -1.0), mul(mul(x, x), z), -1.0), True),  # nodal
        (add(mul(mul(y, y), z), cube(x), -1.0), True),  # cuspidal
        (mul(mul(x, y), z), True),  # triangle
    ]
    for p, singular in controls:
        assert (measure(vec(p)) < 1e-9) == singular, "cubic discriminant self-test"

    n3, nq, nN = len(m3), len(mq), len(mN)
    T = np.zeros((n3, nq), dtype=np.int64)
    for i, e3 in enumerate(m3):
        for j, eq in enumerate(mq):
            T[i, j] = idx[tuple(a + b for a, b in zip(e3, eq))]
    multi = np.array(
        [math.factorial(N) // (math.factorial(e[0]) * math.factorial(e[1]) * math.factorial(e[2])) for e in mN],
        dtype=float,
    )
    expo = np.array(mN, dtype=np.int64)
    pure = np.zeros(nN, dtype=complex)
    for v in range(3):
        pure[idx[tuple(N if w == v else 0 for w in range(3))]] = 1.0
    ii = np.broadcast_to(np.arange(n3)[:, None], (n3, nq))
    jj = np.broadcast_to(np.arange(nq), (n3, nq))

    def plane_form(abc):
        pw = np.ones((3, N + 1), dtype=complex)
        for v in range(3):
            for k in range(1, N + 1):
                pw[v, k] = pw[v, k - 1] * abc[v]
        val = multi * pw[0, expo[:, 0]] * pw[1, expo[:, 1]] * pw[2, expo[:, 2]]
        der = np.zeros((nN, 3), dtype=complex)
        for v in range(3):
            fac = np.ones(nN, dtype=complex)
            for w in range(3):
                if w == v:
                    fac = fac * expo[:, v] * np.where(expo[:, v] > 0, pw[v, np.maximum(expo[:, v] - 1, 0)], 0.0)
                else:
                    fac = fac * pw[w, expo[:, w]]
            der[:, v] = multi * fac
        return pure + val, der

    def res_jac(abc, C, Q):
        F, dF = plane_form(abc)
        E = F.copy()
        np.subtract.at(E, T, np.outer(C, Q))
        J = np.zeros((nN, 3 + n3 + nq), dtype=complex)
        J[:, :3] = dF
        np.subtract.at(J, (T, 3 + ii), np.broadcast_to(Q[None, :], (n3, nq)))
        np.subtract.at(J, (T, 3 + n3 + jj), np.broadcast_to(C[:, None], (n3, nq)))
        return E, J

    rng = np.random.default_rng(seed)
    zero = smooth = 0
    for _ in range(runs):
        abc = rng.normal(size=3) + 1j * rng.normal(size=3)
        C = rng.normal(size=n3) + 1j * rng.normal(size=n3)
        M = np.zeros((nN, nq), dtype=complex)
        np.add.at(M, (T, jj), np.broadcast_to(C[:, None], (n3, nq)))
        Q = np.linalg.lstsq(M, plane_form(abc)[0], rcond=None)[0]
        lam = 1e-2
        E, J = res_jac(abc, C, Q)
        cost = np.vdot(E, E).real
        for _it in range(500):
            H = J.conj().T @ J
            try:
                step = np.linalg.solve(H + lam * np.eye(H.shape[0]), -(J.conj().T @ E))
            except np.linalg.LinAlgError:
                lam *= 10
                continue
            zv = np.concatenate([abc, C, Q]) + step
            cand = (zv[:3], zv[3 : 3 + n3], zv[3 + n3 :])
            nE, nJ = res_jac(*cand)
            ncost = np.vdot(nE, nE).real
            if ncost < cost:
                rel = (cost - ncost) / max(cost, 1e-300)
                (abc, C, Q), E, J, cost = cand, nE, nJ, ncost
                lam = max(lam / 3, 1e-12)
                if cost < 1e-24 or rel < 1e-13:
                    break
            else:
                lam *= 4
                if lam > 1e12:
                    break
        if cost < 1e-18:
            zero += 1
            if measure(C) > 1e-6:
                smooth += 1
    print(f"cubic-search N={N}: starts={runs} zero-residual={zero} smooth={smooth} seed={seed}")


for _flag, _search in (("--quartic-search", quartic_search), ("--cubic-search", cubic_search)):
    if _flag in sys.argv:
        k0 = sys.argv.index(_flag)
        _search(int(sys.argv[k0 + 1]), int(sys.argv[k0 + 2]), int(sys.argv[k0 + 3]) if len(sys.argv) > k0 + 3 else 0)
        sys.exit(0)

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok), detail))
    assert ok, f"FAILED: {name} {detail}"


# ---------------------------------------------------------------------------
# 1. BogomolovMiyaokaYau: `rho` is the optimum of the boundary-weighted orbifold
#    inequality, and the first two inequalities of `BoundsWith` follow from the last two.
# ---------------------------------------------------------------------------
g, s, al, eps, tau, m, q, w2 = sp.symbols("g s alpha epsilon tau m q omega2", real=True)

f = al * (2 * g - 2) + 3 * (1 - al) ** 2 * s
al_star = sp.solve(sp.diff(f, al), al)[0]
check("rho: critical point", sp.simplify(al_star - (1 - (g - 1) / (3 * s))) == 0)
check(
    "rho: critical value",
    sp.simplify(f.subs(al, al_star) - (2 * g - 2 - (g - 1) ** 2 / (3 * s))) == 0,
)
check("rho: value at alpha = 0", sp.simplify(f.subs(al, 0) - 3 * s) == 0)
check("rho: slope at alpha = 0", sp.simplify(sp.diff(f, al).subs(al, 0) - ((2 * g - 2) - 6 * s)) == 0)
rho_hi = 2 * g - 2 - (g - 1) ** 2 / (3 * s)
check("rho <= 3s (square identity)", sp.simplify(3 * s - rho_hi - (3 * s - (g - 1)) ** 2 / (3 * s)) == 0)
check("rho continuous at 3s = g-1", sp.simplify(rho_hi.subs(s, (g - 1) / 3) - (g - 1)) == 0)
check("rho increasing in s", sp.simplify(sp.diff(rho_hi, s) - (g - 1) ** 2 / (3 * s**2)) == 0)

# log-orbifold inequality (K + alpha F)^2 <= 3 e_orb, rewritten for omega^2
lhs = w2 + 8 * (g - 1) * (q - 1) + 2 * al * (2 * g - 2)
rhs = 3 * (4 * (g - 1) * (q - 1) + al * (2 * g - 2) + (1 - al) ** 2 * s)
target = (2 * g - 2) * (2 * q - 2) + al * (2 * g - 2) + 3 * (1 - al) ** 2 * s
check("orbifold BMY rearrangement", sp.expand((rhs - lhs) - (target - w2)) == 0)

# inequality 3 => inequality 1 termwise:  (1+eps) m - (tau+eps) = (m - tau) + eps (m - 1)
check(
    "BoundsWith: third implies first (termwise identity)",
    sp.expand((1 + eps) * m - (tau + eps) - ((m - tau) + eps * (m - 1))) == 0,
)
# inequality 4 => inequality 2 termwise: (2g+1)/(g-1) * (2g-2) = 4g+2
check(
    "BoundsWith: fourth implies second (coefficient identity)",
    sp.simplify((2 * g + 1) / (g - 1) * (2 * g - 2) - (4 * g + 2)) == 0,
)


def rho(gv, sv):
    return 3 * sv if 3 * sv <= gv - 1 else 2 * gv - 2 - (gv - 1) ** 2 / (3 * sv)


for gv in range(2, 12):
    for k in range(0, 400):
        sv = sp.Rational(k, 20)
        r = rho(gv, sv)
        check("rho numeric bounds", 0 <= r <= min(3 * sv, 2 * gv - 2), f"g={gv} s={sv}")

# abc-extremal bookkeeping used in the consistency test of `BoundsWith`
check(
    "thick-node bookkeeping",
    sp.simplify(3 * s - 6 * m / (m - 1) + 6 / (m * (m - 1)) - (3 * s - 6 * (m + 1) / m)) == 0,
)

# ---------------------------------------------------------------------------
# 2. HeightConjecture: slope g/2 against the radical is approached by the elementary
#    family 1 + (2^n - 1) = 2^n (Frey curves), using h(j)/12 as the height proxy.
# ---------------------------------------------------------------------------
prev = 0.0
for n in range(6, 200, 7):
    a, b = 1, 2**n - 1
    c = a + b
    num = 2**8 * (a * a + a * b + b * b) ** 3
    den = (a * b * c) ** 2
    d0 = math.gcd(num, den)
    hj = max(math.log(num // d0), math.log(den // d0))
    rad_upper = 2 * (2**n - 1)  # rad(abc) <= 2 (2^n - 1)
    ratio = (hj / 12) / math.log(rad_upper)
    check("Frey slope below 1/2", ratio < 0.5 + 1e-12, f"n={n}")
    check("Frey slope increasing", ratio > prev, f"n={n}")
    prev = ratio
check("Frey slope tends to 1/2", prev > 0.49, f"last ratio {prev:.5f}")

# ---------------------------------------------------------------------------
# 3. LangSilverman: the constant (B r)^r of the third `OverGround` clause is what
#    Minkowski's second theorem gives from the second clause and the height gap.
# ---------------------------------------------------------------------------
B, r, det = sp.symbols("B r det", positive=True)
lam1 = 1 / B  # height gap: lambda_1 >= 1/B
lam_r_bound = r**r * det / lam1 ** (r - 1)  # lambda_r <= gamma_r^r det / lambda_1^(r-1), gamma_r <= r
check("OverGround third-clause constant", sp.simplify(B * lam_r_bound - (B * r) ** r * det) == 0)
# Hermite constant: gamma_1 = 1 and Blichfeldt's bound gives gamma_r <= r for r >= 2
for rv in range(2, 400):
    blichfeldt = (2 / math.pi) * math.exp((2 / rv) * math.lgamma(2 + rv / 2))
    check("Hermite constant bound", blichfeldt <= rv, f"r={rv}")
# lattice-point count: (1 + 2 sqrt(T/lam)) <= floor(sqrt(B T)) + 1 whenever B >= 16/lam and 4T >= lam
for lam_inv in (1, 3, 10, 97):
    for mult in (16, 17, 40):
        Bv = mult * lam_inv
        for Tn in range(1, 300):
            T = sp.Rational(Tn, 4 * lam_inv)  # T >= lam/4
            lhs_c = 1 + 2 * sp.sqrt(T * lam_inv)
            rhs_c = sp.floor(sp.sqrt(Bv * T)) + 1
            check("height-gap lattice count", lhs_c <= rhs_c, f"lam^-1={lam_inv} B={Bv} T={T}")

# ---------------------------------------------------------------------------
# 4. Constant comparisons between the Mordell-type files.
# ---------------------------------------------------------------------------
def log_plane_mult(delta, d):  # EffectiveMordell.Plane multiplicative constant
    return 2 * 10**9 * d * math.log(15 * delta * d)


def log_alldeg_mult(delta):  # EffectiveMordellSharp ... AllDegrees.Mordell
    return 2**420 * math.log(delta)


# For small degree the fixed-degree bound is the sharper one ...
for delta in (4, 5, 10, 10**6):
    for d in (1, 2, 10, 10**6, 10**100):
        check("Plane constant below AllDegrees constant", log_plane_mult(delta, d) < log_alldeg_mult(delta))
# ... and the order reverses once d is astronomically large, so neither implies the other.
d_big = 10**120
check("order reverses for huge degree", log_plane_mult(4, d_big) > log_alldeg_mult(4))
lo, hi = 1, d_big
while hi - lo > 1:
    mid = (lo + hi) // 2
    if log_plane_mult(4, mid) > log_alldeg_mult(4):
        hi = mid
    else:
        lo = mid
check("crossover degree for delta = 4 is above 10^114", hi > 10**114, f"crossover ~ 10^{math.log10(hi):.1f}")

# SmoothPlane (sum of coefficient heights, exponents 2e8 d and 4e15 d) implies the Plane
# shape (max coefficient height, exponents 2e9 d and 4e16 d) on smooth plane curves.
for N in list(range(4, 60)) + [10**3, 10**9]:
    monomials = (N + 1) * (N + 2) // 2
    check("monomial count below (15N)^2", monomials <= (15 * N) ** 2)
    for d in (1, 2, 7, 10**4):
        base = math.log(15 * N * d)
        check(
            "SmoothPlane multiplicative constant fits inside Plane",
            2 * 10**8 * d * base + math.log(monomials) <= 2 * 10**9 * d * base,
        )
        check("SmoothPlane additive constant fits inside Plane", 4 * 10**15 * d * base <= 4 * 10**16 * d * base)

# ShafarevichVarieties: Fermat twists have a representative of height linear in `cond`
dd, dK, lD, lNa = sp.symbols("d d_K logD logNa", positive=True)
logT = (lD / 2 + lNa / dd) / dK  # T^{d_K} = sqrt|D| * N(a)^{1/d}
check("diagonal twist height", sp.simplify(dK * dd * logT - (dd * lD / 2 + lNa)) == 0)

# ---------------------------------------------------------------------------
# 5. SharpMordellConjecture: small-value sanity for ack m (s+5) <= ack m' (s+5), m <= m'
#    (the Lean module proves the general comparison with nestedBound).
# ---------------------------------------------------------------------------
sys.setrecursionlimit(100000)


def ack(mm, nn):
    if mm == 0:
        return nn + 1
    if mm == 1:
        return nn + 2
    if mm == 2:
        return 2 * nn + 3
    if mm == 3:
        return 2 ** (nn + 3) - 3
    raise ValueError("only rows 0..3 are evaluated")


for nn in range(0, 40):
    for mm in range(0, 3):
        check("ack row monotone (rows 0..3)", ack(mm, nn) <= ack(mm + 1, nn))
        check("ack column strictly increasing", ack(mm, nn) < ack(mm, nn + 1))

# ---------------------------------------------------------------------------
# 6. FourTermEquation at N = 7: the symmetric (2,2) quartic shape of the octic curve.
#    Ansatz x0 x2 = p(s,t), x1 x3 = q(s,t), s = x0 + x2, t = x1 + x3 (p, q binary quadratic
#    forms) on x0^7 + x2^7 + k (x1^7 + x3^7) = 0.  With D_7(x + y, x y) = x^7 + y^7 the
#    condition is D_7(s, p) + k D_7(t, q) = 0.  The report reduces it to matching two
#    five-point configurations; every solution found is a union of lines of the surface.
# ---------------------------------------------------------------------------
sg, tu, tt = sp.symbols("sigma tau t")


def dickson(n, sig, prod):
    d0, d1 = sp.Integer(2), sig
    for _ in range(n - 1):
        d0, d1 = d1, sp.expand(sig * d1 - prod * d0)
    return d1


xx, yy = sp.symbols("x y")
for n in (7, 8):
    check(f"Dickson identity n={n}", sp.expand(dickson(n, xx + yy, xx * yy) - xx**n - yy**n) == 0)
pp = sp.symbols("p")
check(
    "D_7 factorisation",
    sp.expand(dickson(7, sg, pp) - sg * (sg**6 - 7 * sg**4 * pp + 14 * sg**2 * pp**2 - 7 * pp**3)) == 0,
)

MIN7 = sp.Poly(tt**3 - tt**2 - 2 * tt + 1, tt, domain="QQ")


def red7(expr):
    return sp.Poly(sp.expand(expr), tt, domain="QQ").rem(MIN7).as_expr()


def inv7(expr):
    return sp.invert(sp.Poly(red7(expr), tt, domain="QQ"), MIN7).as_expr()


conj7 = [tt, 2 - tt**2, tt**2 - tt - 1]  # the three roots of MIN7 in Q(t)
theta7 = [red7(2 + cj) for cj in conj7]  # roots of X^3 - 7 X^2 + 14 X - 7
for cj, th in zip(conj7, theta7):
    check("cyclic cubic conjugates", red7(cj**3 - cj**2 - 2 * cj + 1) == 0)
    check("theta_j = 2 + t_j", red7(th**3 - 7 * th**2 + 14 * th - 7) == 0)
w7 = [inv7(th) for th in theta7]

# (a) enumeration of all labelled configurations at 60 significant digits
DPS = 60
r_, rp_ = sp.symbols("r rp")
w_num = [1 / sp.N(rt, DPS) for rt in sp.Poly(tt**3 - 7 * tt**2 + 14 * tt - 7, tt).nroots(n=DPS)]
ratio_set = []
for i in range(3):
    k_, l_ = [j for j in range(3) if j != i]
    ratio_set += [(w_num[i] - w_num[k_]) / (w_num[i] - w_num[l_]), (w_num[i] - w_num[l_]) / (w_num[i] - w_num[k_])]


def dist_to_ratio_set(val):
    return min(abs(sp.N(val - x_, DPS)) for x_ in ratio_set)


elems = {"1": sp.Integer(1), "r": r_, "1-r": 1 - r_, "rp": rp_, "1-rp": 1 - rp_}
names = list(elems)
survivors, misses, examined, excluded = [], [], 0, 0
for e_name in names:
    rest = [nm for nm in names if nm != e_name]
    for partner in rest[1:]:
        pair1 = (rest[0], partner)
        pair2 = tuple(nm for nm in rest if nm not in pair1)
        eqs = [sp.expand(elems[e_name] * (elems[a_] + elems[b_]) - elems[a_] * elems[b_]) for a_, b_ in (pair1, pair2)]
        sols = sp.solve(eqs, [r_, rp_], dict=True)
        # independent count of the common zeros through the resultant in r
        res_r = sp.Poly(sp.resultant(eqs[0], eqs[1], r_), rp_)
        check("pairing system is zero-dimensional", not res_r.is_zero)
        common = set()
        tiny = sp.Float("1e-40")

        def r_roots(coeffs):
            """Roots of c0 + c1 r + c2 r^2 for numerical coefficients (None if identically zero)."""
            c0, c1, c2 = coeffs
            if abs(c2) > tiny:
                root = sp.sqrt(sp.N(c1**2 - 4 * c2 * c0, DPS))
                return [(-c1 + root) / (2 * c2), (-c1 - root) / (2 * c2)]
            if abs(c1) > tiny:
                return [-c0 / c1]
            return None if abs(c0) <= tiny else []

        polys_r = [sp.Poly(eq, r_) for eq in eqs]
        check("pairing equations are at most quadratic in r", all(f.degree() <= 2 for f in polys_r))
        for rho in sp.Poly(res_r.sqf_part(), rp_).nroots(n=DPS, maxsteps=500):
            cs = [[sp.N(f.coeff_monomial(r_**d).subs(rp_, rho), DPS) for d in range(3)] for f in polys_r]
            cand = r_roots(cs[0])
            other = cs[1]
            if cand is None:
                cand, other = r_roots(cs[1]), cs[0]
            check("no vertical component", cand is not None)
            for rr in cand:
                if abs(sp.N(other[0] + other[1] * rr + other[2] * rr**2, DPS)) < sp.Float("1e-25"):
                    zr, zp = complex(rr), complex(rho)
                    common.add((round(zr.real, 9) + 0.0, round(zr.imag, 9) + 0.0, round(zp.real, 9) + 0.0, round(zp.imag, 9) + 0.0))
        listed = set()
        for sol in sols:
            zr, zp = complex(sp.N(sol[r_], 30)), complex(sp.N(sol[rp_], 30))
            listed.add((round(zr.real, 9) + 0.0, round(zr.imag, 9) + 0.0, round(zp.real, 9) + 0.0, round(zp.imag, 9) + 0.0))
        check("solver lists every common zero of the pairing system", listed == common, f"{len(listed)} vs {len(common)}")
        for sol in sols:
            check("pairing systems are zero-dimensional", r_ in sol and rp_ in sol)
            examined += 1
            vals = {nm: sp.N(v.subs({r_: sol[r_], rp_: sol[rp_]}), DPS) for nm, v in elems.items()}
            pk, pl = vals["r"] * vals["1-r"], vals["rp"] * vals["1-rp"]
            if min(abs(v) for v in vals.values()) < sp.Float("1e-40") or abs(pk - pl) < sp.Float("1e-40"):
                excluded += 1  # the five points lie in C^* and the two level sets are distinct
                continue
            rho1 = pk / pl
            rho2 = (vals[pair2[0]] * vals[pair2[1]]) / (vals[pair1[0]] * vals[pair1[1]])
            dist = max(dist_to_ratio_set(rho1), dist_to_ratio_set(rho2))
            if dist < sp.Float("1e-40"):
                check("survivor is a real configuration", all(abs(sp.im(v)) < sp.Float("1e-40") for v in vals.values()))
                survivors.append(tuple(sorted(round(float(sp.re(v)), 12) for v in vals.values())))
                # rebuild (p, q, k) for this labelled survivor and test it directly
                e_val = vals[e_name]
                x1y1 = vals[pair1[0]] * vals[pair1[1]]
                ikl = [(i, k_, l_) for i in range(3) for k_, l_ in itertools.permutations([m_ for m_ in range(3) if m_ != i])
                       if abs(sp.N(rho1 - (w_num[i] - w_num[k_]) / (w_num[i] - w_num[l_]), DPS)) < sp.Float("1e-40")]
                jkl = [(j, k_, l_) for j in range(3) for k_, l_ in itertools.permutations([m_ for m_ in range(3) if m_ != j])
                       if abs(sp.N(rho2 - (w_num[j] - w_num[k_]) / (w_num[j] - w_num[l_]), DPS)) < sp.Float("1e-40")]
                check("survivor determines its level indices uniquely", len(ikl) == 1 and len(jkl) == 1)
                (i, k_, l_), (j, k2, l2) = ikl[0], jkl[0]
                a_n, c_n = w_num[i], (w_num[i] - w_num[k_]) / pk
                b_n = -c_n
                c2_n, a2_n = w_num[j], (w_num[j] - w_num[k2]) * x1y1
                b2_n = -a2_n / e_val
                p_n = a_n * sg**2 + b_n * sg * tu + c_n * tu**2
                q_n = a2_n * sg**2 + b2_n * sg * tu + c2_n * tu**2
                A_n = sp.Poly(sp.expand(dickson(7, sg, p_n)), sg, tu)
                B_n = sp.Poly(sp.expand(dickson(7, tu, q_n)), sg, tu)
                k_n = -A_n.coeff_monomial(sg**6 * tu) / B_n.coeff_monomial(sg**6 * tu)
                defect = max(abs(sp.N(A_n.coeff_monomial(sg**e_ * tu ** (7 - e_)) + k_n * B_n.coeff_monomial(sg**e_ * tu ** (7 - e_)), DPS)) for e_ in range(8))
                check("survivor satisfies the septic identity", defect < sp.Float("1e-35") and abs(k_n) > sp.Float("1e-10"), f"defect {defect}")
                disc_p = b_n**2 + c_n * (1 - 4 * a_n)
                disc_q = b2_n**2 + a2_n * (1 - 4 * c2_n)
                check("survivor is a union of lines: s^2 - 4p is a square", abs(sp.N(disc_p, DPS)) < sp.Float("1e-35"), f"{disc_p}")
                check("survivor is a union of lines: t^2 - 4q is a square", abs(sp.N(disc_q, DPS)) < sp.Float("1e-35"), f"{disc_q}")
            else:
                misses.append(float(dist))
check("septic root matching: 48 isolated candidates", examined == 48, f"examined={examined}")
check("septic root matching: non-solutions miss by a clear margin", min(misses) > 1e-3, f"min miss {min(misses):.3e}")
distinct = sorted(set(survivors))
print(f"septic root matching: examined={examined} excluded={excluded} survivors={len(survivors)} "
      f"distinct configurations={len(distinct)} min miss={min(misses):.4f}")
check("septic root matching: 24 labelled survivors", len(survivors) == 24, f"got {len(survivors)}")
check("septic root matching: three distinct point configurations", len(distinct) == 3, f"got {len(distinct)}")

# (b) exact construction of the three configurations over Q(t); all are unions of lines
exact_configs = []
for rp in conj7:
    r = red7(rp * inv7(1 + rp))
    check("pairing e = r: first pair", red7(r * (1 + rp) - rp) == 0)
    check("pairing e = r: second pair", red7(r * (2 - r - rp) - (1 - r) * (1 - rp)) == 0)
    pk, pl = red7(r * (1 - r)), red7(rp * (1 - rp))
    x1y1, x2y2 = rp, red7((1 - r) * (1 - rp))
    hits = []
    for i in range(3):
        for k_, l_ in itertools.permutations([j for j in range(3) if j != i]):
            if red7(pk * (w7[i] - w7[l_]) - pl * (w7[i] - w7[k_])) != 0:
                continue
            for j in range(3):
                for k2, l2 in itertools.permutations([m_ for m_ in range(3) if m_ != j]):
                    if red7(x2y2 * (w7[j] - w7[l2]) - x1y1 * (w7[j] - w7[k2])) == 0:
                        hits.append((i, k_, l_, j, k2, l2))
    check("unique index assignment", len(hits) == 1, str(hits))
    i, k_, l_, j, k2, l2 = hits[0]
    a7, c7 = w7[i], red7((w7[i] - w7[k_]) * inv7(r * (1 - r)))
    b7 = red7(-c7)
    c27, a27 = w7[j], red7((w7[j] - w7[k2]) * rp)
    b27 = red7(-inv7(r) * a27)
    p7 = a7 * sg**2 + b7 * sg * tu + c7 * tu**2
    q7 = a27 * sg**2 + b27 * sg * tu + c27 * tu**2
    A7 = sp.Poly(sp.expand(dickson(7, sg, p7)), sg, tu)
    B7 = sp.Poly(sp.expand(dickson(7, tu, q7)), sg, tu)
    k7 = red7(-A7.coeff_monomial(sg**6 * tu) * inv7(B7.coeff_monomial(sg**6 * tu)))
    check("septic identity nondegenerate", red7(A7.coeff_monomial(sg**6 * tu)) != 0 and k7 != 0)
    check(
        "septic identity D_7(s,p) + k D_7(t,q) = 0 holds exactly",
        all(red7(A7.coeff_monomial(sg**e_ * tu ** (7 - e_)) + k7 * B7.coeff_monomial(sg**e_ * tu ** (7 - e_))) == 0 for e_ in range(8)),
    )
    for form, name in ((sg**2 - 4 * p7, "s^2 - 4p"), (tu**2 - 4 * q7, "t^2 - 4q")):
        P2 = sp.Poly(sp.expand(form), sg, tu)
        disc = red7(P2.coeff_monomial(sg * tu) ** 2 - 4 * P2.coeff_monomial(sg**2) * P2.coeff_monomial(tu**2))
        check(f"septic solution is degenerate: {name} is a perfect square", disc == 0)
    pts = [sp.Integer(1), r, red7(1 - r), rp, red7(1 - rp)]
    exact_configs.append(pts)

# the three exact configurations are the three numerical ones (so every survivor is a line solution)
troots = [complex(z) for z in sp.Poly(tt**3 - tt**2 - 2 * tt + 1, tt).nroots(n=30)]
seen = set()
for pts in exact_configs:
    for tv in troots:
        seen.add(tuple(sorted(round(complex(sp.N(v.subs(tt, tv), 30)).real, 12) for v in pts)))
check("every numerical survivor is one of the exact line solutions", set(distinct) <= seen)

# ---------------------------------------------------------------------------
# 7. Positive control for the same ansatz at N = 8: the known octic curve
#    x0^2 + x2^2 = -lam x1 x3, x1^2 + x3^2 = -lam x0 x2 (lam^4 = 2) is detected and is smooth.
# ---------------------------------------------------------------------------
lam = sp.symbols("lam")
p8 = (2 * sg**2 + lam * tu**2) / (4 - lam**2)
q8 = (2 * tu**2 + lam * sg**2) / (4 - lam**2)
num8 = sp.numer(sp.together(dickson(8, sg, p8) - dickson(8, tu, q8)))
check(
    "octic control: D_8(s,p) = D_8(t,q) modulo lam^4 = 2",
    all(sp.rem(sp.Poly(co, lam), sp.Poly(lam**4 - 2, lam)).is_zero for co in sp.Poly(sp.expand(num8), sg, tu).coeffs()),
)
d1_8 = sp.Poly(sp.expand(sp.numer(sp.together(sg**2 - 4 * p8))), sg, tu)
d2_8 = sp.Poly(sp.expand(sp.numer(sp.together(tu**2 - 4 * q8))), sg, tu)
res8 = sp.resultant(d1_8.as_expr().subs(tu, 1), d2_8.as_expr().subs(tu, 1), sg)
for lam_v in sp.Poly(lam**4 - 2, lam).nroots(n=30):
    check("octic control: four distinct branch points (genus one)", abs(complex(res8.subs(lam, lam_v))) > 1e-6)
    for dform in (d1_8, d2_8):
        dsc = dform.coeff_monomial(sg * tu) ** 2 - 4 * dform.coeff_monomial(sg**2) * dform.coeff_monomial(tu**2)
        check("octic control: discriminant forms are not squares", abs(complex(sp.N(dsc.subs(lam, lam_v)))) > 1e-6)

# ---------------------------------------------------------------------------
# 8. FourTermEquation at N = 7: plane sections of the Fermat septic.
#    A plane sum a_i x_i = 0 with all a_i != 0 is tangent to the surface exactly at the points
#    [alpha_i mu_i] (alpha_i^6 = a_i, mu_i^6 = 1) with sum beta_i mu_i = 0, beta_i = alpha_i^7,
#    and each of them is an ordinary node of the section.  The census below counts, in exact
#    arithmetic in Z[w] (w^2 + w + 1 = 0), the points of mu_6^4 / mu_6 on every plane of P^3
#    spanned by three of them.  A splitting of a section into a cubic and a quartic needs 12
#    nodes, so it occurs only in the planes with all a_i^7 equal.
# ---------------------------------------------------------------------------
def plane_section_census():
    x0, x1, x2, x3 = sp.symbols("x0 x1 x2 x3")
    # (a) the Hessian of the section at a singular point has rank two: a node
    hess = sp.Matrix(3, 3, lambda i_, j_: (1 / [x0, x1, x2][i_] if i_ == j_ else 0) + 1 / x3)
    check("section Hessian is singular along the point itself",
          sp.simplify(hess.det() - (x0 + x1 + x2 + x3) / (x0 * x1 * x2 * x3)) == 0)
    minor = hess[0, 0] * hess[1, 1] - hess[0, 1] * hess[1, 0]
    check("section Hessian has rank two on the plane (ordinary node)",
          sp.simplify(minor.subs(x3, -x0 - x1 - x2) - (-x2) / (x0 * x1 * (-x0 - x1 - x2))) == 0)

    # (b) exact census
    roots = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]  # a + b w

    def mul(u, v):
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])

    def add(u, v):
        return (u[0] + v[0], u[1] + v[1])

    def sub(u, v):
        return (u[0] - v[0], u[1] - v[1])

    zero = (0, 0)
    unit = (1, 0)
    for k_ in range(6):
        z_ = unit
        for _ in range(k_):
            z_ = mul(z_, roots[1])
        check("sixth roots of unity in Z[w]", z_ == roots[k_])
    points = [(unit,) + tuple(roots[i_] for i_ in idx) for idx in itertools.product(range(6), repeat=3)]

    def det3(m_):
        (a_, b_, c_), (d_, e_, f_), (g_, h_, i_) = m_
        return add(sub(mul(a_, sub(mul(e_, i_), mul(f_, h_))), mul(b_, sub(mul(d_, i_), mul(f_, g_)))),
                   mul(c_, sub(mul(d_, h_), mul(e_, g_))))

    def plane_through(p_, q_, r_):
        beta = []
        for col in range(4):
            d_ = det3([[row[j_] for j_ in range(4) if j_ != col] for row in (p_, q_, r_)])
            beta.append(d_ if col % 2 == 0 else (-d_[0], -d_[1]))
        return tuple(beta)

    def dot(beta, p_):
        s_ = zero
        for b_, x_ in zip(beta, p_):
            s_ = add(s_, mul(b_, x_))
        return s_

    planes, max_collinear = {}, 0
    for i_ in range(1, 216):
        collinear = 2
        for j_ in range(1, 216):
            if j_ == i_:
                continue
            beta = plane_through(points[0], points[i_], points[j_])
            if all(b_ == zero for b_ in beta):
                collinear += 1
                continue
            if j_ < i_:
                continue
            on = frozenset(k_ for k_, p_ in enumerate(points) if dot(beta, p_) == zero)
            planes.setdefault(on, beta)
        max_collinear = max(max_collinear, collinear)
    check("at most six of the 216 points are collinear", max_collinear == 6, f"got {max_collinear}")
    counts = {}
    for on, beta in planes.items():
        key = (len(on), all(b_ != zero for b_ in beta))
        counts[key] = counts.get(key, 0) + 1
    expected = {(3, True): 5136, (4, True): 1536, (5, True): 120, (6, True): 120, (8, True): 96,
                (10, True): 60, (15, True): 15, (12, False): 80, (36, False): 6}
    check("census of planes through (1,1,1,1)", counts == expected, str(counts))

    def is_unit_multiple(u, v):
        return any(mul(v, rt) == u for rt in roots)

    lines_in = {}
    for on, beta in planes.items():
        if not all(b_ != zero for b_ in beta):
            continue
        n_ = len(on)
        if n_ == 15:
            check("fifteen nodes only when all beta_i differ by sixth roots of unity",
                  all(is_unit_multiple(beta[i_], beta[0]) for i_ in range(1, 4)))
        pairings = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
        n_lines = sum(is_unit_multiple(beta[a_], beta[b_]) and is_unit_multiple(beta[c_], beta[d_])
                      for (a_, b_), (c_, d_) in pairings)
        lines_in.setdefault(n_, set()).add(n_lines)
    # number of lines of the surface in the plane, by number of nodes
    check("planes with fifteen nodes contain three lines", lines_in[15] == {3})
    check("planes with eight or ten nodes contain exactly one line", lines_in[10] == {1} and lines_in[8] == {1})
    check("census planes with at most six nodes contain no line", all(lines_in[n_] == {0} for n_ in (3, 4, 5, 6)))

    # (c) the planes with fifteen nodes: sum x_i = 0 up to the diagonal automorphisms
    e1 = x0 + x1 + x2 + x3
    e2 = sum(a_ * b_ for a_, b_ in itertools.combinations([x0, x1, x2, x3], 2))
    e3 = sum(a_ * b_ * c_ for a_, b_, c_ in itertools.combinations([x0, x1, x2, x3], 3))
    e4 = x0 * x1 * x2 * x3
    on_plane = {x3: -x0 - x1 - x2}
    p7 = sum(v_**7 for v_ in (x0, x1, x2, x3))
    check("p_7 = 7 e_3 (e_2^2 - e_4) on e_1 = 0",
          sp.expand((p7 - 7 * e3 * (e2**2 - e4)).subs(on_plane)) == 0)
    check("e_3 = (x0 + x1)(x0 + x2)(x0 + x3) on e_1 = 0",
          sp.expand((e3 - (x0 + x1) * (x0 + x2) * (x0 + x3)).subs(on_plane)) == 0)
    quartic = sp.expand((e2**2 - e4).subs(on_plane))
    grads = [sp.diff(quartic, v_) for v_ in (x0, x1, x2)]
    for chart in ({x2: 1}, {x2: 0, x1: 1}, {x2: 0, x1: 0, x0: 1}):
        gens = [sp.expand(gr.subs(chart)) for gr in grads]
        free = [v_ for v_ in (x0, x1) if v_ not in chart]
        if free:
            gb = sp.groebner(gens, *free, order="lex")
            check("residual quartic of the symmetric plane section is smooth", list(gb.exprs) == [1], str(gb.exprs))
        else:
            check("residual quartic of the symmetric plane section is smooth", any(g_ != 0 for g_ in gens))
    print(f"plane-section census: planes={len(planes)} max nodes in general position="
          f"{max(n_ for (n_, gen) in counts if gen)} planes with 15 nodes={counts[(15, True)]} "
          f"with 10 nodes={counts[(10, True)]}")


plane_section_census()

# ---------------------------------------------------------------------------
# 9. Exact identities behind three paper arrows of the report: the dimension-one height
#    inequality from field abc, its comparison with SzpiroConjecture.OverRationals, and
#    ShafarevichVarieties: Szpiro => Count.
# ---------------------------------------------------------------------------
lam_ = sp.symbols("lam_")
j_num = 2**8 * (lam_**2 - lam_ + 1) ** 3
j_den = lam_**2 * (lam_ - 1) ** 2
check("j has degree six in lambda", sp.degree(j_num, lam_) == 6 and sp.degree(j_den, lam_) == 4)
# away from 2, j is non-integral wherever lambda or lambda - 1 is not a unit: the resultants are 1
check("numerator of j is prime to lambda", sp.resultant(lam_**2 - lam_ + 1, lam_, lam_) == 1)
check("numerator of j is prime to lambda - 1", sp.resultant(lam_**2 - lam_ + 1, lam_ - 1, lam_) == 1)
# OverRationals: B = 6 (K (36 N)^(1+eps))^(1/(2(1-5 eps))) with eps = 1/(n+6) has slope 1/2 + 3/(n+1)
n_s, n_p = sp.symbols("n_s n_p", positive=True)
eps_s = 1 / (n_s + 6)
slope_s = (1 + eps_s) / (2 * (1 - 5 * eps_s))
check("Szpiro slope over Q", sp.simplify(slope_s - (sp.Rational(1, 2) + 3 / (n_s + 1))) == 0)
check("Szpiro slope at index 3n'+2", sp.simplify(slope_s.subs(n_s, 3 * n_p + 2) - (sp.Rational(1, 2) + 1 / (n_p + 1))) == 0)
# Szpiro => Count.  Elements of relative log height <= H in a field of degree dK: at most
# dK (2^(dK+2) e^H)^(dK+1) <= exp((dK+1)(H + dK + 3)); then 2^b such coefficients at most.
for dK in range(1, 201):
    check("root count exponent", (dK + 1) * (dK + 2) * math.log(2) + math.log(dK) <= (dK + 1) * (dK + 3), f"dK={dK}")
for dK in range(1, 9):
    for Gv in range(0, 7):
        for bv in range(3, 11):
            # exponent with cond = 1 (the worst case): 2^b (dK+1) ((2dK)^G + dK + 3) <= (2dK)^(G+b+6)
            check("Szpiro implies Count exponent", 2**bv * (dK + 1) * ((2 * dK) ** Gv + dK + 3) <= (2 * dK) ** (Gv + bv + 6),
                  f"dK={dK} G={Gv} b={bv}")

passed = sum(1 for _, ok, _ in RESULTS if ok)
print(f"fable_remaining_archive_check: {passed}/{len(RESULTS)} assertions passed")
sys.exit(0 if passed == len(RESULTS) else 1)
