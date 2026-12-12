#!/usr/bin/env python3
"""ms_engine.py -- exact weight-2 modular symbols for Gamma_0(N), N squarefree, N < 120.

Independent implementation (Manin symbols, plus quotient, Merel-Heilbronn Hecke action).
It produces, in exact arithmetic,
  * the Hecke operators T_n on the g-dimensional cuspidal plus space,
  * a Z-basis t_1..t_g of the Hecke order T = Z[T_1, T_2, ...],
  * the integer matrix C (g x M) with T_n = sum_j C[j][n-1] t_j, whose rows are the
    q-expansions (first M coefficients) of a Z-basis of S_2(Gamma_0(N), Z) = Hom(T, Z).

Firewall: any level N >= 120 raises.  Run as a script for the self-test.
Usage:  uv run --offline --with sympy python3 -B ms_engine.py
"""
from fractions import Fraction as Fr
from math import gcd
import hashlib
import sys

FIREWALL = 120


def prime_factors(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def is_squarefree(n):
    return all(n % (p * p) for p in prime_factors(n))


def psi(N):
    r = N
    for p in prime_factors(N):
        r = r // p * (p + 1)
    return r


def kron4(p):
    return 0 if p == 2 else (1 if p % 4 == 1 else -1)


def kron3(p):
    return 0 if p == 3 else (1 if p % 3 == 1 else -1)


def genus(N):
    pf = prime_factors(N)
    e2 = e3 = 1
    for p in pf:
        e2 *= 1 + kron4(p)
        e3 *= 1 + kron3(p)
    g12 = 12 + psi(N) - 3 * e2 - 4 * e3 - 6 * 2 ** len(pf)
    assert g12 % 12 == 0
    return g12 // 12


def frontier_params(N):
    """(I, D, B, M, K) exactly as in the Wave 20 short-frame definition."""
    I = psi(N)
    D = genus(N)
    B = I // 6
    M = max(2 * B, 4 * D)
    K = 1
    while 4 * K * K < M:
        K += 1
    return I, D, B, M, K


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


# ---------------------------------------------------------------- rational linear algebra
def rref(rows, ncols):
    A = [list(r) for r in rows]
    piv, r = [], 0
    for c in range(ncols):
        if r == len(A):
            break
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = 1 / Fr(A[r][c])
        A[r] = [x * inv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    return A[:r], piv


def nullspace(rows, ncols):
    R, piv = rref(rows, ncols)
    ps = set(piv)
    basis = []
    for f in range(ncols):
        if f in ps:
            continue
        v = [Fr(0)] * ncols
        v[f] = Fr(1)
        for i, p in enumerate(piv):
            v[p] = -R[i][f]
        basis.append(v)
    return basis


def matmul(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]


def det_bareiss(A):
    """Exact determinant of an integer (or Fraction) square matrix."""
    A = [list(r) for r in A]
    n = len(A)
    if n == 0:
        return 1
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            s = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if s is None:
                return 0
            A[k], A[s] = A[s], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) / prev if isinstance(A[i][j], Fr) \
                    else (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


# ---------------------------------------------------------------- integer lattices
def echelon_lattice(vecs, ncols=None):
    """Z-basis in echelon form of the lattice spanned by integer vectors.
    Returns list of (pivot_col, row); later rows vanish at earlier pivot columns."""
    work = [list(v) for v in vecs if any(v)]
    if ncols is None:
        ncols = len(vecs[0])
    basis = []
    for c in range(ncols):
        nz = [r for r in work if r[c] != 0]
        if not nz:
            continue
        rest = [r for r in work if r[c] == 0]
        while len(nz) > 1:
            nz.sort(key=lambda r: abs(r[c]))
            p = nz[0]
            new = [p]
            for r in nz[1:]:
                q = r[c] // p[c]
                r2 = [x - q * y for x, y in zip(r, p)]
                if r2[c] != 0:
                    new.append(r2)
                elif any(r2):
                    rest.append(r2)
            nz = new
        p = nz[0]
        if p[c] < 0:
            p = [-x for x in p]
        basis.append((c, p))
        work = rest
    return basis


def coords_in(basis, v):
    """Integer coordinates of v in an echelon basis, or None if v is not in the lattice."""
    v = list(v)
    out = []
    for c, p in basis:
        if v[c] % p[c]:
            return None
        q = v[c] // p[c]
        out.append(q)
        if q:
            v = [x - q * y for x, y in zip(v, p)]
    return None if any(v) else out


def kernel_Z(C):
    """Z-basis (list of rows) of {u in Z^M : C u = 0} for an integer g x M matrix C."""
    g, M = len(C), len(C[0])
    work = [[C[j][n] for j in range(g)] + [1 if k == n else 0 for k in range(M)] for n in range(M)]
    for c in range(g):
        nz = [r for r in work if r[c] != 0]
        rest = [r for r in work if r[c] == 0]
        while len(nz) > 1:
            nz.sort(key=lambda r: abs(r[c]))
            p = nz[0]
            new = [p]
            for r in nz[1:]:
                q = r[c] // p[c]
                r2 = [x - q * y for x, y in zip(r, p)]
                (new if r2[c] != 0 else rest).append(r2)
            nz = new
        work = rest          # the single pivot row is dropped; rest has zeros in columns <= c
    return [r[g:] for r in work]


def lll_rows(rows):
    """LLL-reduce integer rows (exact, via SymPy)."""
    from sympy import ZZ
    from sympy.polys.matrices import DomainMatrix
    if not rows:
        return []
    dm = DomainMatrix([[ZZ(x) for x in r] for r in rows], (len(rows), len(rows[0])), ZZ)
    red = dm.lll()
    return [[int(x) for x in r] for r in red.to_Matrix().tolist()]


# ---------------------------------------------------------------- Manin symbols
def merel(n):
    """Merel's set: integer matrices (a,b,c,d), ad-bc=n, a>b>=0, d>c>=0."""
    out = []
    for a in range(1, n + 1):
        if n % a == 0:
            d = n // a
            out.extend((a, b, 0, d) for b in range(a))          # c = 0
            out.extend((a, 0, c, d) for c in range(1, d))       # b = 0, c >= 1
        for b in range(1, a):
            c = 1
            while c * (a - b) < n:
                if (n + b * c) % a == 0:
                    out.append((a, b, c, (n + b * c) // a))
                c += 1
    return out


class Level:
    def __init__(self, N):
        if not (2 <= N < FIREWALL):
            raise ValueError("firewall: only levels 2 <= N < 120 are computed")
        if not is_squarefree(N):
            raise ValueError("squarefree levels only")
        self.N = N
        self.g = genus(N)
        self._build()
        self._Tp = {}
        self._Tn = {1: [[Fr(int(i == j)) for j in range(self.g)] for i in range(self.g)]}

    # P^1(Z/N), 2-term and 3-term relations, plus quotient, boundary kernel
    def _build(self):
        N = self.N
        units = [u for u in range(1, N) if gcd(u, N) == 1]
        idx, reps = {}, []
        for c in range(N):
            for d in range(N):
                if gcd(gcd(c, d), N) != 1 or (c, d) in idx:
                    continue
                k = len(reps)
                reps.append((c, d))
                for u in units:
                    idx[(u * c % N, u * d % N)] = k
        assert len(reps) == psi(N)
        self.idx = idx
        n = len(reps)
        parent, sgn, dead = list(range(n)), [1] * n, [False] * n

        def find(x):
            s = 1
            while parent[x] != x:
                s *= sgn[x]
                x = parent[x]
            return x, s

        def union(x, y, s):                      # impose x = s*y
            rx, sx = find(x)
            ry, sy = find(y)
            if rx == ry:
                if sx != s * sy:
                    dead[rx] = True
                return
            parent[rx] = ry
            sgn[rx] = sx * s * sy
            dead[ry] = dead[ry] or dead[rx]

        for k, (c, d) in enumerate(reps):
            union(k, idx[(d % N, -c % N)], -1)   # x + xS = 0
            union(k, idx[(-c % N, d % N)], +1)   # x = x*  (plus quotient)
        roots = sorted({find(k)[0] for k in range(n) if not dead[find(k)[0]]})
        rid = {r: i for i, r in enumerate(roots)}

        def gen(k):                               # (generator index, sign) or None
            r, s = find(k)
            return None if dead[r] else (rid[r], s)

        rows, seen = [], set()
        for k, (c, d) in enumerate(reps):
            k2 = idx[(d % N, (-c - d) % N)]
            c2, d2 = reps[k2]
            k3 = idx[(d2 % N, (-c2 - d2) % N)]
            key = tuple(sorted((k, k2, k3)))
            if key in seen:
                continue
            seen.add(key)
            row = [Fr(0)] * len(roots)
            for t in (k, k2, k3):
                gt = gen(t)
                if gt:
                    row[gt[0]] += gt[1]
            if any(row):
                rows.append(row)
        R, piv = rref(rows, len(roots))
        ps = set(piv)
        free = [c for c in range(len(roots)) if c not in ps]
        fpos = {f: i for i, f in enumerate(free)}
        nf = len(free)
        gvec = []
        for c in range(len(roots)):
            v = [Fr(0)] * nf
            if c in fpos:
                v[fpos[c]] = Fr(1)
            else:
                i = piv.index(c)
                for f in free:
                    if R[i][f] != 0:
                        v[fpos[f]] = -R[i][f]
            gvec.append(v)
        zero = [Fr(0)] * nf
        self.symvec = []
        for k in range(n):
            gt = gen(k)
            self.symvec.append(zero if gt is None else ([x * gt[1] for x in gvec[gt[0]]] if gt[1] < 0 else gvec[gt[0]]))
        self.nf = nf
        self.free_reps = [reps[roots[f]] for f in free]
        divs = [d for d in range(1, N + 1) if N % d == 0]
        dpos = {d: i for i, d in enumerate(divs)}
        brows = [[Fr(0)] * nf for _ in divs]
        for j, (c, d) in enumerate(self.free_reps):
            brows[dpos[gcd(c, N)]][j] += 1
            brows[dpos[gcd(d, N)]][j] -= 1
        K = nullspace(brows, nf)
        K, kpiv = rref(K, nf)
        assert len(K) == self.g, (N, len(K), self.g)
        self.K, self.kpiv = K, kpiv

    def _hecke_prime(self, p):
        if p in self._Tp:
            return self._Tp[p]
        N, nf = self.N, self.nf
        hm = merel(p)
        img = []
        for (c, d) in self.free_reps:
            v = [Fr(0)] * nf
            for (a, b, c2, d2) in hm:
                u, w = (c * a + d * c2) % N, (c * b + d * d2) % N
                k = self.idx.get((u, w))
                if k is not None:
                    sv = self.symvec[k]
                    v = [x + y for x, y in zip(v, sv)]
            img.append(v)
        g = self.g
        A = [[Fr(0)] * g for _ in range(g)]
        for j in range(g):
            kj = self.K[j]
            v = [Fr(0)] * nf
            for f in range(nf):
                if kj[f] != 0:
                    v = [x + kj[f] * y for x, y in zip(v, img[f])]
            for i in range(g):
                A[i][j] = v[self.kpiv[i]]
            # image must lie in the cuspidal space
            chk = [v[t] - sum(A[i][j] * self.K[i][t] for i in range(g)) for t in range(nf)]
            assert not any(chk), "cuspidal space not preserved"
        self._Tp[p] = A
        return A

    def T(self, n):
        """Hecke operator T_n (U_p at p | N) on the cuspidal plus space, g x g rational matrix."""
        if n in self._Tn:
            return self._Tn[n]
        p = prime_factors(n)[0]
        e, m = 0, n
        while m % p == 0:
            m //= p
            e += 1
        if m > 1:
            A = matmul(self.T(p ** e), self.T(m))
        elif e == 1:
            A = self._hecke_prime(p)
        else:
            A = matmul(self.T(p), self.T(p ** (e - 1)))
            if self.N % p:
                Bm = self.T(p ** (e - 2))
                A = [[A[i][j] - p * Bm[i][j] for j in range(self.g)] for i in range(self.g)]
        self._Tn[n] = A
        return A

    def integral_data(self, M):
        """Returns (C, tb, L): C is the g x M integer matrix of a Z-basis of S_2(Z);
        tb the echelon Z-basis of L*T (flattened g*g integer vectors), L the common denominator."""
        g = self.g
        B = psi(self.N) // 6
        top = max(M, B)
        mats = [self.T(n) for n in range(1, top + 1)]
        L = 1
        for A in mats:
            for r in A:
                for x in r:
                    L = L * x.denominator // gcd(L, x.denominator)
        flat = [[int(x * L) for r in A for x in r] for A in mats]
        tb = echelon_lattice(flat[:B], g * g)
        assert len(tb) == g, "Hecke order does not have rank g"
        C = [[0] * M for _ in range(g)]
        for n in range(1, top + 1):
            co = coords_in(tb, flat[n - 1])
            assert co is not None, "T_n outside the lattice generated through the Sturm bound"
            if n <= M:
                for j in range(g):
                    C[j][n - 1] = co[j]
        return C, tb, L

    def basis_matrices(self, tb, L):
        g = self.g
        return [[[Fr(p[i * g + j], L) for j in range(g)] for i in range(g)] for _, p in tb]

    def rational_newforms(self, bound=None):
        """Rational eigen-systems of the full Hecke algebra (= rational newforms of exact level N).
        Returns list of (right eigenvector v, left eigenvector l)."""
        g = self.g
        if g == 0:
            return []
        B = bound or max(psi(self.N) // 6, 2)

        def split(space, plist):          # space: list of basis vectors (columns in Q^g)
            if len(space) == 1 or not plist:
                return [space]
            p = plist[0]
            A = self.T(p)
            R, piv = rref(space, g)
            # matrix of A restricted to span(R) in the basis R
            m = len(R)
            Ar = [[Fr(0)] * m for _ in range(m)]
            for j in range(m):
                w = [sum(A[i][t] * R[j][t] for t in range(g)) for i in range(g)]
                for i in range(m):
                    Ar[i][j] = w[piv[i]]
            bound_a = 1 if self.N % p == 0 else int((4 * p) ** 0.5)
            out = []
            for a in range(-bound_a, bound_a + 1):
                rows = [[Ar[i][j] - (a if i == j else 0) for j in range(m)] for i in range(m)]
                ker = nullspace(rows, m)
                if ker:
                    sub = [[sum(k[j] * R[j][t] for j in range(m)) for t in range(g)] for k in ker]
                    out.extend(split(sub, plist[1:]))
            return out

        ident = [[Fr(int(i == j)) for j in range(g)] for i in range(g)]
        pl = primes_upto(B)
        res = []
        for sp in split(ident, pl):
            if len(sp) != 1:
                continue
            v = sp[0]
            eig = {}
            ok = True
            for p in pl:
                A = self.T(p)
                w = [sum(A[i][t] * v[t] for t in range(g)) for i in range(g)]
                i0 = next(i for i in range(g) if v[i] != 0)
                a = w[i0] / v[i0]
                if any(w[i] != a * v[i] for i in range(g)) or a.denominator != 1:
                    ok = False
                    break
                eig[p] = int(a)
            if not ok:
                continue
            # left eigenvector: common kernel of (T_p^t - a_p)
            rows = []
            for p in pl:
                A = self.T(p)
                rows.extend([[A[j][i] - (eig[p] if i == j else 0) for j in range(g)] for i in range(g)])
            lk = nullspace(rows, g)
            assert len(lk) == 1
            res.append((v, lk[0], eig))
        return res

    def idempotent_denominator(self, v, l, tb, L):
        """Denominator of e_f = v l^t / (l.v) with respect to the Hecke order: the congruence number."""
        g = self.g
        s = sum(a * b for a, b in zip(l, v))
        E = [v[i] * l[j] / s * L for i in range(g) for j in range(g)]
        den = 1
        for c, p in tb:
            q = Fr(E[c]) / p[c]
            den = den * q.denominator // gcd(den, q.denominator)
            if q:
                E = [x - q * y for x, y in zip(E, p)]
        assert not any(E), "idempotent not in T tensor Q"
        return den


def squarefree_levels(lo=11, hi=FIREWALL):
    return [N for N in range(lo, hi) if is_squarefree(N) and genus(N) >= 1]


def digest(obj):
    return hashlib.sha256(repr(obj).encode()).hexdigest()[:16]


def _selftest():
    lv = Level(11)
    C, tb, L = lv.integral_data(12)
    assert C == [[1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2]], C
    lv = Level(37)
    C, tb, L = lv.integral_data(12)
    nf = lv.rational_newforms(bound=11)
    eigs = sorted(tuple(e[p] for p in (2, 3, 5, 7)) for _, _, e in nf)
    assert eigs == [(-2, -3, -2, -1), (0, 1, 0, -1)], eigs
    dens = sorted(lv.idempotent_denominator(v, l, tb, L) for v, l, _ in nf)
    assert dens == [2, 2], dens
    # the eta relation a_3 - 2 a_2 - a_1 = 0 on S_2(Gamma_0(37), Z)
    assert all(row[2] - 2 * row[1] - row[0] == 0 for row in C)
    # Merel versus recursion on a composite index and on a bad prime power
    for N, n in ((37, 4), (37, 6), (26, 4), (26, 13), (30, 9)):
        A = Level(N).T(n)                       # recursion from prime operators
        Bm = Level(N)._hecke_prime(n)           # direct Merel evaluation at the composite index
        assert A == Bm, (N, n)
    levels = squarefree_levels()
    assert len(levels) == 67 and sum(genus(N) for N in levels) == 429
    print("ms_engine self-test: PASS (N=11, 37 expansions; 37a/37b congruence number 2;",
          "Merel vs recursion; 67 levels, total genus 429)")


if __name__ == "__main__":
    _selftest()
    sys.exit(0)
