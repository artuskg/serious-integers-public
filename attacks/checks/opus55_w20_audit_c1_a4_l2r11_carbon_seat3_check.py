#!/usr/bin/env python3
"""Independent hostile replay for three Wave 20 targets.

Targets: Coach 3 C1 and A4 (1f62ece), Astra Lane 2 R11 (c113d59) and
Carbon Discovery Seat 3 (d88e7a0).

Pure Python 3 standard library. No project imports, no file reads, no file
writes. Run: python3 -B attacks/checks/opus55_w20_audit_c1_a4_l2r11_carbon_seat3_check.py
Exit 0 iff every positive check passes and every planted mutation is rejected.
All modular-symbol code below is written from scratch (own P^1 tables, own
integral kernel and own cusp test). It shares no code with the audited verifiers.
"""
import cmath
import math
import random
import sys
from fractions import Fraction as Fr

CHECKS = [0]


def ok(cond, msg):
    if not cond:
        raise AssertionError(msg)
    CHECKS[0] += 1


# ---------------------------------------------------------------- linear algebra
def echelon(A, ncols):
    """Integer row echelon in place on the first ncols columns. Returns rank."""
    n = len(A)
    r = 0
    for c in range(ncols):
        while True:
            piv = None
            for i in range(r, n):
                if A[i][c] and (piv is None or abs(A[i][c]) < abs(A[piv][c])):
                    piv = i
            if piv is None:
                break
            A[r], A[piv] = A[piv], A[r]
            pr = A[r]
            pv = pr[c]
            clean = True
            for i in range(r + 1, n):
                x = A[i][c]
                if x:
                    q = x // pv
                    if q:
                        A[i] = [a - q * b for a, b in zip(A[i], pr)]
                    if A[i][c]:
                        clean = False
            if clean:
                r += 1
                break
        if r == n:
            break
    return r


def int_left_kernel(M, ncols):
    """Saturated Z-basis of {x : x M = 0} for an integer matrix M."""
    n = len(M)
    A = [list(M[i]) + [1 if j == i else 0 for j in range(n)] for i in range(n)]
    r = echelon(A, ncols)
    return [row[ncols:] for row in A[r:]]


def lattice_basis(vecs, ncols):
    A = [list(v) for v in vecs]
    r = echelon(A, ncols)
    return A[:r]


def frac_inverse(M):
    n = len(M)
    A = [[Fr(x) for x in row] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        piv = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        lv = A[c][c]
        A[c] = [x / lv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return [row[n:] for row in A]


def mat_mul(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in Bt] for row in A]


def vec_mat(v, A):
    return [sum(v[i] * A[i][j] for i in range(len(v))) for j in range(len(A[0]))]


def det_frac(M):
    n = len(M)
    A = [[Fr(x) for x in row] for row in M]
    d = Fr(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                f = A[i][c] / A[c][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return d


def rank_mod(M, p):
    A = [[x % p for x in row] for row in M]
    r = 0
    for c in range(len(A[0]) if A else 0):
        piv = next((i for i in range(r, len(A)) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [x * inv % p for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[r])]
        r += 1
    return r


def solve_mod(rows, rhs, p):
    """Solve rows . w = rhs (mod p). Returns w or None if inconsistent."""
    dim = len(rows[0])
    A = [[x % p for x in r] + [b % p] for r, b in zip(rows, rhs)]
    piv_cols = []
    r = 0
    for c in range(dim):
        piv = next((i for i in range(r, len(A)) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [x * inv % p for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[r])]
        piv_cols.append(c)
        r += 1
    if any(row[dim] for row in A[r:]):
        return None
    w = [0] * dim
    for i, c in enumerate(piv_cols):
        w[c] = A[i][dim]
    return w


class Coords:
    """Coordinates with respect to a full-row-rank integer basis."""

    def __init__(self, basis):
        self.B = basis
        r = len(basis)
        A = [[Fr(x) for x in row] for row in basis]
        cols = []
        R = [row[:] for row in A]
        rr = 0
        for c in range(len(A[0])):
            piv = next((i for i in range(rr, r) if R[i][c] != 0), None)
            if piv is None:
                continue
            R[rr], R[piv] = R[piv], R[rr]
            lv = R[rr][c]
            R[rr] = [x / lv for x in R[rr]]
            for i in range(r):
                if i != rr and R[i][c] != 0:
                    f = R[i][c]
                    R[i] = [x - f * y for x, y in zip(R[i], R[rr])]
            cols.append(c)
            rr += 1
            if rr == r:
                break
        ok(rr == r, "basis not of full row rank")
        self.cols = cols
        self.inv = frac_inverse([[row[c] for c in cols] for row in basis])

    def of(self, v, integral=True):
        sub = [v[c] for c in self.cols]
        co = vec_mat(sub, self.inv)
        back = [sum(co[i] * self.B[i][j] for i in range(len(co))) for j in range(len(v))]
        ok(all(Fr(a) == b for a, b in zip(v, back)), "vector outside lattice span")
        if integral:
            ok(all(x.denominator == 1 for x in co), "non-integral lattice coordinates")
            return [int(x) for x in co]
        return co


# ---------------------------------------------------------------- modular symbols
def egcd(a, b):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


class MS:
    """Integral relative homology H_1(X_0(N), cusps; Z) from Manin symbols."""

    def __init__(self, N):
        self.N = N
        units = [u for u in range(1, N) if math.gcd(u, N) == 1]
        idx, reps = {}, []
        for c in range(N):
            for d in range(N):
                if math.gcd(math.gcd(c, d), N) != 1 or (c, d) in idx:
                    continue
                k = len(reps)
                reps.append((c, d))
                for u in units:
                    idx[(u * c % N, u * d % N)] = k
        self.idx, self.reps = idx, reps
        m = len(reps)
        var = [None] * m
        nv = 0
        self.var_rep = []
        for i, (c, d) in enumerate(reps):
            if var[i] is not None:
                continue
            j = self.p1(d, -c)
            if j == i:
                var[i] = (None, 0)
            else:
                var[i] = (nv, 1)
                var[j] = (nv, -1)
                self.var_rep.append(i)
                nv += 1
        self.var, self.nv = var, nv
        seen, rels = set(), []
        for i, (c, d) in enumerate(reps):
            if i in seen:
                continue
            j, k2 = self.p1(d, -c - d), self.p1(-c - d, c)
            seen.update((i, j, k2))
            row = [0] * nv
            for t in (i, j, k2):
                v, s = var[t]
                if v is not None:
                    row[v] += s
            if any(row):
                rels.append(row)
        RT = [[rel[v] for rel in rels] for v in range(nv)]
        Y = int_left_kernel(RT, len(rels))
        self.k = len(Y)
        self.img = [[Y[j][v] for j in range(self.k)] for v in range(nv)]
        self.cusps = []
        D = []
        self.paths = []
        for v in range(nv):
            a, b, c, d = self.lift(*reps[self.var_rep[v]])
            self.paths.append(((b, d), (a, c)))
            D.append((self.cusp(a, c), self.cusp(b, d)))
        nc = len(self.cusps)
        Dm = [[0] * nc for _ in range(nv)]
        for v, (ci, cj) in enumerate(D):
            Dm[v][ci] += 1
            Dm[v][cj] -= 1
        ker = int_left_kernel(Dm, nc)
        self.closed = lattice_basis([self.phi(x) for x in ker], self.k)
        self.Lbasis = lattice_basis(self.img, self.k)
        indep, rows = [], []
        for v in range(nv):
            trial = rows + [self.img[v]]
            if len(lattice_basis(trial, self.k)) == len(trial):
                indep.append(v)
                rows = trial
            if len(rows) == self.k:
                break
        self.indep = indep
        self.Xinv = frac_inverse(rows)
        self.C = Coords(self.closed)

    def p1(self, c, d):
        g = math.gcd(c, d)
        if g > 1:
            c //= g
            d //= g
        return self.idx[(c % self.N, d % self.N)]

    def lift(self, c, d):
        N = self.N
        if c % N == 0:
            c2, d2 = N, d % N
            while math.gcd(c2, d2) != 1:
                d2 += N
        else:
            c2, d2 = c % N, d % N
            while math.gcd(c2, d2) != 1:
                d2 += N
        g, x, y = egcd(d2, c2)
        return x, -y, c2, d2

    def cusp(self, a, c):
        if c < 0:
            a, c = -a, -c
        g = math.gcd(a, c)
        a //= g
        c //= g
        if c == 0:
            a, s = 1, 1
        elif c == 1:
            s = 0
        else:
            s = pow(a % c, -1, c)
        for i, (c2, s2) in enumerate(self.cusps):
            if (s * c2 - s2 * c) % math.gcd(c * c2, self.N) == 0:
                return i
        self.cusps.append((c, s))
        return len(self.cusps) - 1

    def phi(self, x):
        out = [0] * self.k
        for v, coef in enumerate(x):
            if coef:
                im = self.img[v]
                for j in range(self.k):
                    out[j] += coef * im[j]
        return out

    def sym_inf(self, num, den, acc=None, sign=1):
        """Add sign*{i infinity, num/den} into acc (variable space)."""
        if acc is None:
            acc = [0] * self.nv
        if den == 0:
            return acc
        if den < 0:
            num, den = -num, -den
        g = math.gcd(num, den)
        num //= g
        den //= g
        pm2, qm2, pm1, qm1 = 0, 1, 1, 0
        a, b = num, den
        k = 0
        while b:
            q = a // b
            a, b = b, a - q * b
            pk, qk = q * pm1 + pm2, q * qm1 + qm2
            det = pk * qm1 - pm1 * qk
            v, s = self.var[self.p1(det * qk, qm1)]
            if v is not None:
                acc[v] += sign * s
            pm2, qm2, pm1, qm1 = pm1, qm1, pk, qk
            k += 1
        return acc

    def path(self, x, y):
        acc = self.sym_inf(y[0], y[1])
        return self.sym_inf(x[0], x[1], acc, -1)

    def op_matrix(self, f):
        """Matrix A (rational) with phi(Op v) = phi(v) A, Op given on cusps."""
        rows = []
        for v in self.indep:
            x, y = self.paths[v]
            rows.append(self.phi(self.op_path(f, x, y)))
        return mat_mul(self.Xinv, rows)

    def op_path(self, f, x, y):
        acc = [0] * self.nv
        for fx, fy in f(x, y):
            self.sym_inf(fy[0], fy[1], acc, 1)
            self.sym_inf(fx[0], fx[1], acc, -1)
        return acc


def hecke_cusps(p):
    def f(x, y):
        out = [((p * x[0], x[1]), (p * y[0], y[1]))]
        for j in range(p):
            out.append(((x[0] + j * x[1], p * x[1]), (y[0] + j * y[1], p * y[1])))
        return out
    return f


def atkin_cusps(N):
    def w(z):
        return (1, 0) if z[0] == 0 else (-z[1], N * z[0])

    def f(x, y):
        return [(w(x), w(y))]
    return f


def star_cusps(x, y):
    return [((-x[0], x[1]), (-y[0], y[1]))]


def apply(A, v):
    return vec_mat([Fr(t) for t in v], A)


def to_int(v):
    ok(all(Fr(x).denominator == 1 for x in v), "operator image not integral")
    return [int(x) for x in v]


# ---------------------------------------------------------------- Dedekind / Rademacher
def dedekind(a, c):
    a %= c
    s, sign = Fr(0), 1
    while c > 1 and a:
        s += sign * (Fr(-1, 4) + Fr(a * a + c * c + 1, 12 * a * c))
        sign = -sign
        a, c = c % a, a
    return s


def dedekind_brute(a, c):
    def saw(x):
        return Fr(0) if x.denominator == 1 else x - math.floor(x) - Fr(1, 2)
    return sum(saw(Fr(k, c)) * saw(Fr(a * k, c)) for k in range(1, c))


def phi_std(a, b, c, d):
    ok(a * d - b * c == 1, "not SL2")
    if c == 0:
        return Fr(b, d)
    sg = 1 if c > 0 else -1
    v = Fr(a + d, c) - 12 * sg * dedekind(d, abs(c))
    ok(v.denominator == 1, "Rademacher Phi not integral")
    return v


def R_of(gam, N, cvec):
    a, b, c, d = gam
    return -sum(cd * phi_std(a, dd * b, c // dd, d) for dd, cd in cvec.items() if cd)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def kron_M(primes):
    M = [[1]]
    for p in primes:
        B = [[p, 1], [1, p]]
        M = [[M[i // 2][j // 2] * B[i % 2][j % 2] for j in range(2 * len(M))] for i in range(2 * len(M))]
    return M


def sigma_samples(N, Q):
    out = []
    for q in range(1, Q + 1):
        for u in range(-q, q + 1):
            if math.gcd(q, N * u) != 1:
                continue
            g, x, y = egcd(q, N * u)
            out.append((x, u, -N * y, q))
    return out


# ================================================================= SEAT 3
SPACES = {}


def build_spaces():
    if SPACES:
        return SPACES
    levels = {11: (3, 2, 2), 37: (5, 2, 4), 43: (7, 2, 6), 53: (9, 2, 8), 110: (37, 8, 30)}
    for N, (k, nc, two_g) in levels.items():
        ms = MS(N)
        SPACES[N] = ms
        ok((ms.k, len(ms.cusps), len(ms.closed)) == (k, nc, two_g), f"dims at {N}")
    return SPACES


def seat3_modular(mut):
    spaces = build_spaces()
    # Voronoi involution (1.2) on relative homology.
    for N, ms in spaces.items():
        Qv = 22 if N == 110 else 30
        for q in range(1, Qv + 1):
            if math.gcd(q, N) != 1:
                continue
            for u in range(q):
                if math.gcd(u, q) != 1:
                    continue
                lhs = ms.phi(ms.path((0, 1), (-q, N * u)))
                if mut == "voronoi_inverse_of_u":
                    b = -pow(u, -1, q) % q if q > 1 else 0
                else:
                    b = -pow(N * u, -1, q) % q if q > 1 else 0
                rhs = ms.phi(ms.sym_inf(b, q))
                sg = 1 if mut == "voronoi_plus_sign" else -1
                ok(lhs == [sg * t for t in rhs], f"Voronoi (1.2) at N={N}, {u}/{q}")
    # (1.6) operator identity and (1.7) powerful transport.
    for N, ms in spaces.items():
        x0 = ms.phi(ms.sym_inf(0, 1))
        for p in (2, 3, 5, 7):
            if N % p == 0:
                continue
            Tp = ms.op_matrix(hecke_cusps(p))
            pows = [x0]
            for _ in range(3):
                pows.append(apply(Tp, pows[-1]))
            a = {-1: None, 0: [Fr(1)], 1: [Fr(0), Fr(1)]}
            for r in range(2, 4):
                a[r] = [Fr(0)] + a[r - 1]
                a[r] = [s - p * t for s, t in zip(a[r], a[r - 2] + [Fr(0)] * 2)]
            mid = -1 if mut == "ramanujan_mid_minus1" else -2
            for kk in (1, 2, 3):
                P = [Fr(0)] * 4
                for coef, poly in ((1, a[kk]), (mid, a[kk - 1]), (1, a[kk - 2])):
                    if poly is None:
                        continue
                    for i, c in enumerate(poly):
                        P[i] += coef * c
                rhs = [sum(P[i] * pows[i][j] for i in range(4)) for j in range(ms.k)]
                q = p ** kk
                acc = [0] * ms.nv
                for u in range(q):
                    if u % p:
                        ms.sym_inf(u, q, acc)
                ok([Fr(t) for t in ms.phi(acc)] == rhs, f"(1.6) at N={N} p={p} k={kk}")
    cases = [(11, (23,), 2), (11, (23,), 3), (37, (149,), 2), (43, (173,), 2), (53, (107,), 2),
             (110, (331,), 2), (11, (23, 67), 2)]
    for N, ps, kk in cases:
        ms = spaces[N]
        m = 1
        for p in ps:
            ok(p % N == 1, "transport primes must be 1 mod N")
            m *= p ** kk
        x0 = ms.phi(ms.sym_inf(0, 1))
        # LHS times prod p: expand the tensor of pi_{p^k}.
        total = [Fr(0)] * ms.k
        nps = len(ps)
        for mask in range(1 << nps):
            sub = [ps[i] for i in range(nps) if mask >> i & 1]
            step = m
            for p in sub:
                step //= p
            weight = Fr((-1) ** len(sub), math.prod(sub)) if sub else Fr(1)
            acc = [0] * ms.nv
            cnt = 0
            v = 1
            for t in range(math.prod(sub) if sub else 1):
                ms.sym_inf(1 + t * step, m, acc)
                cnt += 1
            vec = ms.phi(acc)
            total = [s + weight * x for s, x in zip(total, vec)]
        rhs = [Fr(t) for t in x0]
        for p in ps:
            Tp = ms.op_matrix(hecke_cusps(p))
            shift = 0 if mut == "transport_drop_plus_one" else 1
            img = apply(Tp, rhs)
            rhs = [((p + shift) * s - t) / p for s, t in zip(rhs, img)]
        ok(total == rhs, f"(1.7) transport at N={N} m={ps}^{kk}")
    return spaces


def seat3_kronecker(mut):
    spaces = build_spaces()
    # Kronecker factorisation and eigenvalues.
    for N, primes in ((11, (11,)), (37, (37,)), (43, (43,)), (53, (53,)), (110, (2, 5, 11))):
        divs = sorted(divisors(N))
        bits = {}
        for d in divs:
            bits[d] = sum((1 << (len(primes) - 1 - i)) for i, p in enumerate(primes) if d % p == 0)
        K = kron_M(primes)
        for e in divs:
            for d in divs:
                w = Fr(N * math.gcd(d, e) ** 2, d * e)
                diag = 1 if mut == "kron_diag_p_plus_one" else 0
                ok(K[bits[e]][bits[d]] + (diag if bits[e] == bits[d] else 0) == w, "M_N entry")
        for signs in __import__("itertools").product((1, -1), repeat=len(primes)):
            if all(s == 1 for s in signs):
                continue
            c = [math.prod(signs[i] for i in range(len(primes)) if b >> (len(primes) - 1 - i) & 1) for b in range(1 << len(primes))]
            lam = math.prod(p + s for p, s in zip(primes, signs))
            if mut == "kron_eigen_p_minus_eps":
                lam = math.prod(p - s for p, s in zip(primes, signs))
            Mc = [sum(K[i][j] * c[j] for j in range(len(c))) for i in range(len(c))]
            ok(Mc == [lam * x for x in c], "Kronecker eigenvector")
    # Naive N = 110 jumps.
    N = 110
    divs = sorted(divisors(N))
    naive = {1: 1, N: -1}
    jumps = []
    for e in divs:
        w = N // e
        gam = (1 - N, w, -e * N, 1 + N)
        jumps.append(int(R_of(gam, N, naive)))
    want = [e - N // e for e in divs]
    if mut == "naive_110_plus_one":
        want = [x + 1 for x in want]
    ok(jumps == want and jumps == [-109, -53, -17, -1, 1, 17, 53, 109], "naive jumps")
    ok(math.gcd(*jumps) == 1, "naive gcd")
    # Rademacher homomorphisms, jumps, gcd of image, descent.
    claimed_prime = {11: 5, 37: 3, 43: 7, 53: 13}
    claimed_110 = {(-1, -1, -1): 5, (1, 1, -1): 15, (1, -1, 1): 6, (-1, 1, 1): 3, (-1, -1, 1): 2}
    report = {}
    random.seed(20261213)
    for N, primes in ((11, (11,)), (37, (37,)), (43, (43,)), (53, (53,)), (110, (2, 5, 11))):
        ms = spaces[N]
        divs = sorted(divisors(N))
        Q = 40 if N == 110 else 45
        samples = sigma_samples(N, Q)
        x0 = ms.sym_inf(0, 1)
        Cpos = int_left_kernel([[int(t) - (i == j) for j, t in enumerate(r)]
                                for i, r in enumerate(star_on_closed(ms))], len(ms.closed))
        Cneg = int_left_kernel([[int(t) + (i == j) for j, t in enumerate(r)]
                                for i, r in enumerate(star_on_closed(ms))], len(ms.closed))
        classes = []
        for (a, b, c, d) in samples:
            acc = ms.sym_inf(b, d)
            acc = [s - t for s, t in zip(acc, x0)]
            classes.append(ms.C.of(ms.phi(acc)))
        for signs in __import__("itertools").product((1, -1), repeat=len(primes)):
            if all(s == 1 for s in signs):
                continue
            cvec = {d: math.prod(s for p, s in zip(primes, signs) if d % p == 0) for d in divs}
            lam = math.prod(p + s for p, s in zip(primes, signs))
            vals = [R_of(g, N, cvec) for g in samples]
            for _ in range(60):
                g1, g2 = random.choice(samples), random.choice(samples)
                prodm = (g1[0] * g2[0] + g1[1] * g2[2], g1[0] * g2[1] + g1[1] * g2[3],
                         g1[2] * g2[0] + g1[3] * g2[2], g1[2] * g2[1] + g1[3] * g2[3])
                ok(R_of(prodm, N, cvec) == R_of(g1, N, cvec) + R_of(g2, N, cvec), "R homomorphism")
                gm = (g1[0], -g1[1], -g1[2], g1[3])
                ok(R_of(gm, N, cvec) == -R_of(g1, N, cvec), "R oddness")
            jv = []
            for e in divs:
                w = N // e
                jv.append(int(R_of((1 - N, w, -e * N, 1 + N), N, cvec)))
            ok(all(abs(x) == lam for x in jv), f"uniform jump {lam} at N={N}")
            g = 0
            for v in vals + [Fr(x) for x in jv]:
                g = math.gcd(g, int(v))
            ok(lam % g == 0, "gcd divides lambda")
            n = lam // g
            report[(N, signs)] = (lam, g, n)
            ell_ok = {}
            for ell in [p for p in range(2, n + 1) if n % p == 0 and all(p % r for r in range(2, p))]:
                rhs = [int(v) // g for v in vals]
                w = solve_mod(classes, rhs, ell)
                ok(w is not None, f"descent through H_1 fails at N={N} {signs} mod {ell}")
                on_pos = [sum(x * y for x, y in zip(r, w)) % ell for r in Cpos]
                on_neg = [sum(x * y for x, y in zip(r, w)) % ell for r in Cneg]
                ok(all(t == 0 for t in on_pos), "functional must vanish on H^+")
                if mut == "dedekind_on_plus":
                    ok(any(t for t in on_pos), "planted: nonzero on H^+")
                ok(any(t for t in w), "functional surjective on the minus quotient")
                ell_ok[ell] = any(t for t in on_neg)
            report[(N, signs)] = (lam, g, n, ell_ok)
    for N, n in claimed_prime.items():
        lam, g, nn, _ = report[(N, (-1,))]
        want = (N - 1) // math.gcd(6 if mut == "prime_modulus_gcd6" else 12, N - 1)
        ok(nn == n == want and g == math.gcd(12, N - 1), f"prime level modulus at {N}")
    for signs, n in claimed_110.items():
        nn = report[(110, signs)][2]
        if mut == "n110_wrong" and signs == (1, -1, 1):
            n = 12
        ok(nn == n, f"N=110 modulus {signs}")
    # The two sectors not listed in Seat 3 also descend, with modulus 5.
    ok(report[(110, (1, -1, -1))][:3] == (120, 24, 5), "omitted sector (+,-,-)")
    ok(report[(110, (-1, 1, -1))][:3] == (60, 12, 5), "omitted sector (-,+,-)")
    # Minus quotient versus minus sublattice ker(1 + *): the 2-primary part dies on the sublattice.
    want2 = True if mut == "minus_sublattice_surjective" else False
    ok(report[(110, (-1, -1, 1))][3] == {2: want2}, "n = 2 sector on ker(1+*)")
    ok(report[(110, (1, -1, 1))][3] == {2: want2, 3: True}, "n = 6 sector on ker(1+*)")
    for key, val in report.items():
        if key not in ((110, (-1, -1, 1)), (110, (1, -1, 1))):
            ok(all(val[3].values()), "odd moduli stay surjective on ker(1+*)")
    return report


def star_on_closed(ms):
    A = ms.op_matrix(star_cusps)
    out = []
    for row in ms.closed:
        out.append(ms.C.of(to_int(apply(A, row))))
    return out


def seat3_x37_and_11a1(mut):
    spaces = build_spaces()
    ms = spaces[37]
    W = ms.op_matrix(atkin_cusps(37))
    T2 = ms.op_matrix(hecke_cusps(2))
    WC = [ms.C.of(to_int(apply(W, row))) for row in ms.closed]
    TC = [ms.C.of(to_int(apply(T2, row))) for row in ms.closed]
    Kp = int_left_kernel([[t - (i == j) for j, t in enumerate(r)] for i, r in enumerate(WC)], 4)
    Km = int_left_kernel([[t + (i == j) for j, t in enumerate(r)] for i, r in enumerate(WC)], 4)
    ok(len(Kp) == 2 and len(Km) == 2, "W eigen-sublattices of rank 2")
    for v in Kp:
        ok(vec_mat(v, TC) == [-2 * t for t in v], "a_2 = -2 on ker(W-1) (37a)")
    for v in Km:
        ok(vec_mat(v, TC) == [0 for t in v], "a_2 = 0 on ker(W+1) (37b)")
    stack = Kp + Km
    idx = abs(det_frac(stack))
    r2 = rank_mod(stack, 2)
    claim_cyclic = mut == "x37_cyclic_cokernel"
    ok(idx == 4, "X_0(37) congruence cokernel order 4")
    ok((r2 == 3) if claim_cyclic else (r2 == 2), "cokernel is (Z/2)^2")
    # 11a1: Fourier support at q in {23, 31, 37}.
    ms = spaces[11]
    T2 = ms.op_matrix(hecke_cusps(2))
    S = ms.op_matrix(star_cusps)
    k = ms.k

    def colnull(mats):
        rows = []
        for M, lam in mats:
            for i in range(k):
                rows.append([M[i][j] - (lam if i == j else 0) for j in range(k)])
        # column vectors w with rows . w = 0 ; solve via rational elimination
        A = [r[:] for r in rows]
        piv = []
        rr = 0
        for c in range(k):
            pv = next((i for i in range(rr, len(A)) if A[i][c] != 0), None)
            if pv is None:
                continue
            A[rr], A[pv] = A[pv], A[rr]
            lv = A[rr][c]
            A[rr] = [x / lv for x in A[rr]]
            for i in range(len(A)):
                if i != rr and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [x - f * y for x, y in zip(A[i], A[rr])]
            piv.append(c)
            rr += 1
        free = [c for c in range(k) if c not in piv]
        ok(len(free) == 1, "one-dimensional eigen functional")
        w = [Fr(0)] * k
        w[free[0]] = Fr(1)
        for i, c in enumerate(piv):
            w[c] = -A[i][free[0]]
        return w
    wp = colnull([(S, 1), (T2, -2)])
    wm = colnull([(S, -1)])
    vals0 = ms.phi(ms.sym_inf(0, 1))
    ok(sum(a * b for a, b in zip(vals0, wp)) != 0, "L(11a1,1) nonzero via plus symbol")
    support = {}
    for q in (23, 31, 37):
        g = next(x for x in range(2, q) if len({pow(x, e, q) for e in range(q - 1)}) == q - 1)
        lg = {pow(g, e, q): e for e in range(q - 1)}
        lp = {u: sum(a * b for a, b in zip(ms.phi(ms.sym_inf(u, q)), wp)) for u in range(1, q)}
        lm = {u: sum(a * b for a, b in zip(ms.phi(ms.sym_inf(u, q)), wm)) for u in range(1, q)}
        nz, mn = 0, 1e9
        for j in range(q - 1):
            odd = j % 2 == 1
            tab = lm if odd else lp
            s = sum(cmath.exp(-2j * math.pi * j * lg[u] / (q - 1)) * float(tab[u]) for u in range(1, q))
            mn = min(mn, abs(s))
            nz += abs(s) > 1e-7
        support[q] = (nz, mn)
        ok(nz == q - 1, f"full Fourier support at q={q}")
    # Hyperbolic orbit (1.15) on X_0(11).
    g0 = (9, 2, 22, 5)
    x0 = ms.sym_inf(0, 1)

    def cls(gm):
        acc = ms.sym_inf(gm[1], gm[3])
        return ms.C.of(ms.phi([s - t for s, t in zip(acc, x0)]))
    base = cls(g0)
    ok(any(base), "[gamma_0] nonzero in H_1(X_0(11))")
    gm = g0
    for r in range(1, 7):
        ok(cls(gm) == [r * t for t in base], "homology class of gamma_0^r")
        gm = (gm[0] * g0[0] + gm[1] * g0[2], gm[0] * g0[1] + gm[1] * g0[3],
              gm[2] * g0[0] + gm[3] * g0[2], gm[2] * g0[1] + gm[3] * g0[3])
    ok(R_of(g0, 11, {1: 1, 11: -1}) == 8, "Rademacher value of gamma_0")
    return support


def seat3_elementary(mut):
    for c in range(1, 60):
        for a in range(c):
            if math.gcd(a, c) == 1:
                ok(dedekind(a, c) == dedekind_brute(a, c), "Dedekind reciprocity code")
    for q in range(3, 3001):
        den = Fr((q - 1) * (q - 2), 12 * q).denominator
        ok(den >= (q + 1) // 2, "denominator lower bound")
        if q % 2:
            g3 = math.gcd(3, q)
            want = q * g3 if q % 4 == 1 else 2 * q * g3
            if mut == "dedekind_denominator_branch_swap":
                want = 2 * q * g3 if q % 4 == 1 else q * g3
            ok(den == want, f"exact denominator q={q}")
        ok(dedekind(1, q) == Fr((q - 1) * (q - 2), 12 * q), "s(1,q) closed form")
    for q in (5, 7, 11, 13, 23, 31):
        g = next(x for x in range(2, q) if len({pow(x, e, q) for e in range(q - 1)}) == q - 1)
        lg = {pow(g, e, q): e for e in range(q - 1)}
        sv = {u: dedekind(u, q) for u in range(1, q)}
        ok(sum(sv.values()) == 0, "unit sum of Dedekind sums")
        nz = 0
        for j in range(q - 1):
            chi = {u: cmath.exp(2j * math.pi * j * lg[u] / (q - 1)) for u in range(1, q)}
            lhs = sum(chi[u] * float(sv[u]) for u in range(1, q))
            B1 = sum(chi[u] * u for u in range(1, q)) / q
            odd = j % 2 == 1
            want = abs(B1) ** 2 if (odd or mut == "dedekind_even_nonzero") else 0.0
            ok(abs(lhs - want) < 1e-9, f"(1.16) at q={q}, j={j}")
            nz += abs(lhs) > 1e-9
        ok(nz == (q - 1) // 2, "half-full support")
    # Rademacher normalisation against the eta multiplier.
    z = complex(0.1, 1.3)

    def eta(t):
        qq = cmath.exp(2j * math.pi * t)
        pr = cmath.exp(2j * math.pi * t / 24)
        for n in range(1, 600):
            pr *= 1 - qq ** n
        return pr
    for (a, b, c, d) in ((2, 1, 1, 1), (1, 0, 3, 1), (3, 1, 2, 1), (2, 1, 3, 2)):
        gz = (a * z + b) / (c * z + d)
        mult = eta(gz) / eta(z) / cmath.sqrt(-1j * (c * z + d))
        ph = float(phi_std(a, b, c, d))
        ok(abs(mult - cmath.exp(1j * math.pi * ph / 12)) < 1e-9, "eta multiplier uses Phi_std")
        ok(abs(mult - cmath.exp(1j * math.pi * (ph - 3) / 12)) > 0.1, "Phi_std - 3 does not fit")
    # Clamped Samuelson inequality (1.18).
    random.seed(7)
    for trial in range(3000):
        D = random.randint(2, 9)
        lam = sorted(math.exp(random.uniform(-4, 4)) for _ in range(D))
        t = sum(lam)
        eta_ = D * sum(x * x for x in lam) / t / t - 1
        det = math.prod(lam)
        for k in range(1, D):
            s = 1 - math.sqrt((D - k) * eta_ / k)
            if mut != "samuelson_unclamped":
                s = max(0.0, s)
            if s < 0:
                ok(False, "unclamped factor negative")
            bound = det ** (1 / D) * (((D - k) * s) / (D - k * s)) ** ((D - k) / D) if s > 0 else 0.0
            ok(lam[k - 1] >= bound * (1 - 1e-9), "clamped Samuelson bound")
    D, k = 15, 1
    for eps in (1e-2, 1e-4, 1e-6):
        lam = [eps] * k + [eps ** (-k / (D - k))] * (D - k)
        t = sum(lam)
        eta_ = D * sum(x * x for x in lam) / t / t - 1
        thr = k / (D - k + (1 if mut == "samuelson_threshold_shift" else 0))
        ok(eta_ < k / (D - k) + 1e-12, "witness anisotropy below the sharp threshold")
    ok(abs(eta_ - thr) < 1e-3, "collapse witness converges to the stated threshold")
    lam = [1, 1, 10]
    t = 12
    ok(Fr(3 * 102, 144) - 1 == Fr(9, 8), "diag(1,1,10) anisotropy")
    # Legendre-Hodge decomposition (1.11).
    tau = complex(0.31, 1.07)
    qn = cmath.exp(2j * math.pi * tau)
    E2 = 1 - 24 * sum(n * qn ** n / (1 - qn ** n) for n in range(1, 200))
    eta1 = math.pi ** 2 / 3 * E2
    eta2 = tau * eta1 - 2j * math.pi
    A = (1 * tau).imag
    # Solve -eta_j = kappa w_j + beta conj(w_j)
    w1, w2 = 1, tau
    det = w1 * w2.conjugate() - w2 * w1
    beta = (w1 * (-eta2) - w2 * (-eta1)) / (w1 * w2.conjugate() - w2 * 1)
    kappa = (-eta1) - beta
    want_beta = (math.pi / A) if mut == "legendre_plus_sign" else (-math.pi / A)
    ok(abs(beta - want_beta) < 1e-9, "Legendre-Hodge beta = -pi/A")
    ok(abs(kappa - (-eta1 + math.pi / A)) < 1e-9, "kappa formula")
    # Decoy 5b: trace-only Hasse window for nodal lifts.
    primes = [p for p in range(2, 1000) if all(p % r for r in range(2, int(p ** .5) + 1))]
    ok([p for p in primes if (p - 1) ** 2 <= 4 * p] == [2, 3, 5], "nodal trace window")


# ================================================================= ASTRA R11
def characters(p, k):
    q = p ** k
    n = q - q // p
    g = next(x for x in range(2, p * p) if x % p and len({pow(x, e, p * p) for e in range(p * (p - 1))}) == p * (p - 1))
    lg = {pow(g, e, q): e for e in range(n)}
    return q, n, lg


def astra_gauss(mut):
    for p, k in ((3, 2), (3, 3), (5, 2), (5, 3), (7, 2), (11, 2), (3, 5)):
        q, n, lg = characters(p, k)
        units = sorted(lg)
        h = n - n // p
        e = {x: cmath.exp(-2j * math.pi * x / q) for x in units}
        chis = []
        for j in range(n):
            ch = {x: cmath.exp(2j * math.pi * j * lg[x] / n) for x in units}
            prim = abs(ch[1 + q // p] - 1) > 1e-9
            tau = sum(ch[x].conjugate() * e[x] for x in units)
            if prim:
                ok(abs(abs(tau) ** 2 - q) < 1e-6 * q, "primitive Gauss norm")
            else:
                ok(abs(tau) < 1e-6 * q, "imprimitive Gauss sum vanishes")
            chis.append((ch, tau, prim))
        for x in units[:12]:
            s = sum(ch[x] * tau for ch, tau, _ in chis) / n
            ok(abs(s - e[x]) < 1e-9, "additive expansion into characters")
        test = units[:min(len(units), 25)]
        for u in test:
            for v in test:
                s = sum(ch[u] * ch[v].conjugate() for ch, _, pr in chis if pr)
                want = n * ((u - v) % q == 0) - (n // p) * ((u - v) % (q // p) == 0)
                ok(abs(s - want) < 1e-6, "primitive orthogonality")
        rows = [u for u in units if u < q // p][:20]
        for u in rows:
            for v in rows:
                gr = sum(ch[u] * tau.conjugate() * (ch[v] * tau.conjugate()).conjugate() for ch, tau, pr in chis if pr) / n / n
                if mut == "orthonormal_h_is_n":
                    gr = gr * h / n
                ok(abs(gr - (u == v)) < 1e-9, "orthonormal numerator rows")
    # Annihilator algebra at q = 625 with three numerators.
    p, k = 5, 4
    q, n, lg = characters(p, k)
    Us = [6, 11, 16]
    prods = {}
    for mask in range(8):
        prods[mask] = math.prod(Us[i] for i in range(3) if mask >> i & 1) % q
    ok(len({x % (q // p) for x in prods.values()}) == 8, "distinct products mod q/p")
    random.seed(11)
    prim_js = [j for j in range(n) if j % p]
    for trial in range(20):
        js = random.sample(prim_js, 3)
        if mut == "annihilator_imprimitive":
            js[0] = p * random.randint(1, n // p - 1)
        bcoef = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in js]

        def chi(j, x):
            return cmath.exp(2j * math.pi * j * lg[x % q] / n)

        def B(x):
            return sum(b * chi(j, x) for b, j in zip(bcoef, js))
        comb = 0
        const = 0
        for mask in range(8):
            w = 1
            for i in range(3):
                if not mask >> i & 1:
                    w *= -chi(js[i], Us[i])
            comb += w * B(prods[mask])
            const += w
        ok(abs(comb) < 1e-9, "annihilator kills the character expansion")
        Ulift = Us if mut != "annihilator_imprimitive" else [126] + Us[1:]
        pr = math.prod(1 - chi(js[i], Ulift[i]) for i in range(3))
        ok(abs(pr) > 1e-6, "constant row survives the annihilator")


def mobius(n):
    mu, m, r = 1, n, 2
    while r * r <= m:
        if m % r == 0:
            m //= r
            if m % r == 0:
                return 0
            mu = -mu
        r += 1
    return -mu if m > 1 else mu


def cyclotomic_value(n, x):
    num, den = 1, 1
    for d in divisors(n):
        mu = mobius(n // d)
        if mu == 1:
            num *= x ** d - 1
        elif mu == -1:
            den *= x ** d - 1
    ok(num % den == 0, "cyclotomic exact division")
    return num // den


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def astra_numerators(mut):
    out = {}
    for label, P2, p, t, Lval, base, divs_used, Nprimes in (
            ("41959", 41959, 16 * 41959 ** 2 + 1, 2, 4620, 4, [d for d in divisors(1155) if d > 1], (2, 41959)),
            ("16,17", None, 17, 2, 4620, 4, [d for d in divisors(1155) if d > 1], (2,)),
            ("toy 3,7", None, 7, 2, 150, 25, divisors(6), (3,))):
        ok(is_prime(p), "prime p")
        if label == "41959":
            ok(p == 28168922897, "p = 16 P^2 + 1")
            ok((p - 1) % (16 * 41959 ** 2) == 0, "p = 1 mod N")
        if mut == "include_d1" and label == "41959":
            divs_used = [1] + divs_used
        b = base
        if mut == "use_phi_2d" and label == "41959":
            b = 2
        Us = [cyclotomic_value(b * d, p) for d in divs_used]
        k = t + Lval
        for U in Us:
            ok(U > 1 and (U - 1) % p ** t == 0, "U_d = 1 mod p^t")
            ok(all(math.gcd(U, r) == 1 for r in Nprimes), "U_d prime to N")
        Pi = math.prod(Us)
        ok(pow(p, Lval, Pi) == 1, "product divides p^L - 1")
        ok(Pi < p ** (k - 1), "products below p^(k-1)")
        res = {}
        for M in ((1 << 89) - 1, (1 << 107) - 1):
            vals = [1]
            for U in Us:
                r = U % M
                vals = vals + [v * r % M for v in vals]
            res[M] = len(set(vals))
        ok(all(v == 2 ** len(Us) for v in res.values()), "distinct subset products")
        out[label] = (len(Us), 2 ** len(Us), len(Us) + 1)
    ok(out["41959"] == (15, 32768, 16), "41959: 15 factors, 32768 numerators, >= 16 twists")
    return out


# ================================================================= COACH 3 C1 / A4
def coach_c1(mut):
    mn = 9.0
    for i in range(1, 401):
        rad = i / 400
        for j in range(256):
            w = rad * cmath.exp(2j * math.pi * j / 256)
            mn = min(mn, abs(cmath.exp(w) - 1) / abs(w))
            ok(1 + abs(cmath.exp(w)) <= 4, "1 + |e^w| <= 4")
    const = Fr(2, 3) if mut == "c1_exp_constant" else Fr(1, 2)
    ok(mn >= float(const), "|e^w - 1| >= c |w| on the unit disk")
    ok(mn > 0.58, "margin above the stated 1/2")
    for dn in range(1, 500):
        d = Fr(dn, 1000)
        top = 3 if mut == "c1_power_range" else 2
        for kt in (Fr(1), Fr(top)):
            ok(max(2 - (1 - 2 * d) * kt, 2 * d * kt) <= 1 + 2 * d, "large-sieve exponent")
        for ln in (1, 7, 49):
            l = Fr(ln, 1000)
            beta = 1 - d
            ok(2 - (1 - l) * (1 - 2 * d) + 2 * l * d == 1 + 2 * d + l, "transition exponent")
            ok(4 - 4 * beta + 2 * l * d + (1 + l) * (2 * beta - 1) == 1 + 2 * d + l, "dual exponent")
    beta = Fr(7205, 10000)
    d = 1 - beta
    a = Fr(67701, 100000)
    e0 = Fr(5, 10 ** 6)
    ok(6 * d < 1 + a and 1 + 2 * d < 1 + a - e0, "R8 consequence hypotheses at .7205")
    ok(1 + a - e0 - (1 + 2 * d) == Fr(118005, 10 ** 6), "C1 margin .118005")
    for T in (2, 5, 10, 100, 10 ** 6):
        ok(1 + (T + 1) ** 2 < (T + 4) ** 2, "|h z| < 1 in the residue box")
    random.seed(3)
    for trial in range(30):
        zs = [complex(random.uniform(-1, .5), random.uniform(-5, 5)) for _ in range(3)]
        zs.append(zs[0])
        h = 1 / 9

        def P(u):
            return (sum(complex(1, i) * cmath.exp(u * z) for i, z in enumerate(zs[:3]))
                    + 0.7 * u * cmath.exp(u * zs[0]))

        def apply_op(f):
            vals = [f(j * h) for j in range(len(zs) + 1)]
            poly = [1]
            for z in zs:
                c = cmath.exp(h * z)
                poly = [0] + poly
                for i in range(len(poly) - 1):
                    poly[i] -= c * poly[i + 1]
            return sum(poly[i] * vals[i] for i in range(len(poly)))
        ok(abs(apply_op(P)) < 1e-9 * (1 + max(abs(P(j * h)) for j in range(6))), "shift annihilator kills jets")
        want = math.prod(1 - cmath.exp(h * z) for z in zs)
        ok(abs(apply_op(lambda u: 1) - want) < 1e-12, "annihilator on the constant")


def coach_a4(mut):
    random.seed(5)
    for _ in range(200):
        j = Fr(random.randint(-10 ** 6, 10 ** 6), random.randint(1, 10 ** 4))
        if j in (0, 1728):
            continue
        a = j / (1728 - j)
        A, B = 3 * a, (-4 * a if mut == "a4_wrong_model" else 2 * a)
        disc = 4 * A ** 3 + 27 * B ** 2
        ok(disc != 0 and a != -1, "nonsingular model")
        ok(1728 * 4 * A ** 3 / disc == j, "model has invariant j")
    for M in range(1, 61):
        mean = sum(Fr(1, 2) * (Fr(r, M) ** 2 - Fr(r, M) + Fr(1, 6)) for r in range(M)) / M
        claim = Fr(1, 6 * M * M) if mut == "a4_fourier_coefficient" else Fr(1, 12 * M * M)
        ok(mean == claim, "aggregated Fourier coefficient at k = 0 mod M")
        ok(float(mean) >= 1 / (4 * math.pi ** 2 * M * M), "dominates 1/(4 pi^2 k^2)")
    arcs = 3 if mut == "a4_sector_120" else 6
    worst = math.cos(math.pi / arcs)
    ok(worst > 0.5 + 1e-9, "sector mean exceeds 1/2 (worst case: mass split at the two arc ends)")
    for g in range(1, 65):
        Mx = 2 ** 24 * g ** 7
        l2 = math.log2
        ok(1024 * g ** 3 * (64 * g * g * l2(14 * g) + 2 * l2(2 * g)) + 1024 * g ** 3 * (g + 4) * Mx <= Mx * Mx,
           "Gaudron-Remond kappa below V")
        ok(4 * l2(15) + (g + 2) * Mx <= Mx * Mx / 16, "15^4 d <= V^(1/16)")
        ok(l2(10 ** 4) + 2 * (4 * l2(15) + (g + 2) * Mx) + Mx < 2 * Mx * Mx, "10^4 d'^2 U < V^2")
        ok(g * l2(3) * g ** 3 <= 2 * Mx, "3^(g^4) D <= U^2")
        ok(l2(100 * g) + 2 * l2(Mx) < 300 * (g + 1) ** 2, "100 g M^2 < 2^(300(g+1)^2)")
    V = Fr(2) ** 20
    N = V ** 8
    for H in (0, 1, 10 ** 6):
        lhs = 4 * (1 + H) / V ** 3 + (Fr(8) * 20 * Fr(6931, 10000) / 2 + Fr(H, 12) + Fr(16, 5)) / N
        ok(lhs < (1 + H) / V ** 2, "discrepancy budget with V = 2^20 proxy")
    ok(36 <= V ** 2, "small-point multiples")
    Vp = 2 ** 64
    for g in (1, 2):
        for s in range(0, 4):
            for T in (1, 2, 10 ** 6):
                left = Vp ** (10 * g) * (1 + 2 * Vp ** 12 * math.isqrt(T) + 2 * Vp ** 12) ** s
                Bv = Vp ** (100 * g)
                right = Bv * (math.isqrt(Bv * T) + 1) ** s
                ok(left <= right, "packing bound below the archive count")


# ================================================================= driver
STAGES = [
    ("seat3_modular", seat3_modular, ["voronoi_plus_sign", "voronoi_inverse_of_u", "ramanujan_mid_minus1",
                                      "transport_drop_plus_one"]),
    ("seat3_kronecker", seat3_kronecker, ["kron_diag_p_plus_one", "kron_eigen_p_minus_eps", "naive_110_plus_one",
                                          "dedekind_on_plus", "prime_modulus_gcd6", "n110_wrong",
                                          "minus_sublattice_surjective"]),
    ("seat3_x37_11a1", seat3_x37_and_11a1, ["x37_cyclic_cokernel"]),
    ("seat3_elementary", seat3_elementary, ["dedekind_denominator_branch_swap", "dedekind_even_nonzero",
                                            "samuelson_unclamped", "samuelson_threshold_shift",
                                            "legendre_plus_sign"]),
    ("astra_gauss", astra_gauss, ["orthonormal_h_is_n", "annihilator_imprimitive"]),
    ("astra_numerators", astra_numerators, ["include_d1", "use_phi_2d"]),
    ("coach_c1", coach_c1, ["c1_exp_constant", "c1_power_range"]),
    ("coach_a4", coach_a4, ["a4_wrong_model", "a4_fourier_coefficient", "a4_sector_120"]),
]


def main():
    import time
    results = {}
    for name, fn, _ in STAGES:
        t0 = time.time()
        results[name] = fn(None)
        print(f"stage {name}: ok ({time.time() - t0:.1f}s, cumulative checks {CHECKS[0]})")
    rep = results["seat3_kronecker"]
    for key in sorted(rep, key=str):
        lam, g, n, ell = rep[key]
        print("Rademacher sector", key, "lambda", lam, "gcd", g, "n", n, "minus-sublattice surjective", ell)
    print("11a1 Fourier support (count, min modulus)", results["seat3_x37_11a1"])
    print("numerator certificates (factors, numerators, forced twists)", results["astra_numerators"])
    npos = CHECKS[0]
    total = rejected = 0
    for name, fn, muts in STAGES:
        for mut in muts:
            total += 1
            try:
                fn(mut)
            except AssertionError:
                rejected += 1
                continue
            print("MUTATION SURVIVED:", name, mut)
    print(f"positive checks {npos}; planted mutations rejected {rejected}/{total}")
    if rejected != total or total < 16:
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
