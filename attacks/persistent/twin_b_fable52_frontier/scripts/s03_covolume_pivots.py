#!/usr/bin/env python3
"""s03_covolume_pivots.py -- exact covolumes, Hecke discriminants, unimodular Hecke pivot bases,
covering bounds and the targeted sandwich, for all squarefree levels N < 120.

Per level (window M = max(2B,4D), cap K = ceil(sqrt(M)/2)):
  1. det Lambda_full(M)^2 = det(C C^t)  (checked against the Gram determinant of a kernel basis);
     Siegel deficits floor(log Delta / log(K+1)) and floor(log Delta / log 2);
  2. disc(T) = det(Tr(t_i t_j)) and the index iota of Z<T_1..T_g> in T;
  3. a unimodular pivot set J (the T_j, j in J, form a Z-basis of T) and E = C_J^{-1} C:
     the relations e_m - sum_j E[j][m] e_j (m not in J) are then a Z-basis of Lambda_full(M);
     height K_J = max|E| and the Babai covering bound beta_J;
  4. LLL basis: sup height and Babai covering bound beta_LLL;
  5. rational newforms f: congruence number r_f (= modular degree for squarefree N),
     exact corank-one identity  det Gram([a_f; W_C]) = r_f^2 det Gram(S_2(Z)),
     l2 dual distance d_2, the real optimum u* and the certified sandwich bounds.
Usage:  uv run --offline --with sympy python3 -B s03_covolume_pivots.py
"""
import sys
import random
from fractions import Fraction as Fr
from math import log, gcd
import ms_engine as E


def gram(A):
    return [[sum(x * y for x, y in zip(r, s)) for s in A] for r in A]


def solve_square(A, B):
    """X with A X = B, A square invertible (Fractions)."""
    n = len(A)
    R, piv = E.rref([[Fr(x) for x in A[i]] + [Fr(x) for x in B[i]] for i in range(n)], n)
    assert piv == list(range(n))
    return [row[n:] for row in R]


def unimodular_pivots(U, M, rng, tries=40):
    """Find column sets Jc (|Jc| = rank) on which the kernel basis U is unimodular,
    by elimination that only ever pivots on entries +-1.  Returns list of candidate Jc."""
    out = []
    for t in range(tries):
        rows = [list(r) for r in U]
        if t:
            rng.shuffle(rows)
        used, piv_rows, ok = [], [], True
        for r in rows:
            for c, pr in piv_rows:
                if r[c]:
                    f = r[c] * pr[c]            # pr[c] = +-1
                    r = [x - f * y for x, y in zip(r, pr)]
            cand = [c for c in range(M) if abs(r[c]) == 1 and c not in used]
            if not cand:
                ok = False
                break
            c = cand[-1] if t == 0 else (cand[0] if t == 1 else rng.choice(cand))
            used.append(c)
            piv_rows.append((c, r))
        if ok:
            out.append(tuple(sorted(used)))
    return sorted(set(out))


def main():
    rng = random.Random(20261212)
    table = []
    n_newforms, levels_with = 0, 0
    all_iota_one, tern_pivot = [], []
    for N in E.squarefree_levels():
        I, D, B, M, K = E.frontier_params(N)
        lv = E.Level(N)
        C, tb, L = lv.integral_data(M)
        g = lv.g
        # 1. covolume
        G = gram(C)
        detG = E.det_bareiss(G)
        U = E.kernel_Z(C)
        assert len(U) == M - g
        assert E.det_bareiss(gram(U)) == detG, "orthogonal-lattice determinant identity"
        logD = 0.5 * log(detG)
        defK, def1 = int(logD / log(K + 1) + 1e-12), int(logD / log(2) + 1e-12)
        # 2. discriminant and index of the first g operators
        tm = lv.basis_matrices(tb, L)
        tr = [[sum(sum(tm[i][a][b] * tm[j][b][a] for b in range(g)) for a in range(g)) for j in range(g)]
              for i in range(g)]
        disc = E.det_bareiss(tr)
        assert disc.denominator == 1 and disc != 0
        disc = int(disc)
        iota = abs(E.det_bareiss([row[:g] for row in C]))
        assert iota >= 1
        if iota == 1:
            all_iota_one.append(N)
        # 4. LLL basis
        Ul = E.lll_rows(U)
        hL = max(abs(x) for r in Ul for x in r)
        betaL = Fr(max(sum(abs(r[n]) for r in Ul) for n in range(M)), 2)
        # 3. unimodular pivot sets
        best = None
        cands = unimodular_pivots(Ul, M, rng)
        if iota == 1:
            cands.append(tuple(range(g, M)))
        for Jc in set(cands):
            J = [n for n in range(M) if n not in Jc]
            CJ = [[C[i][j] for j in J] for i in range(g)]
            dJ = E.det_bareiss(CJ)
            assert abs(dJ) == 1, "pivot set is not unimodular"
            EJ = solve_square(CJ, C)
            assert all(x.denominator == 1 for r in EJ for x in r)
            KJ = max(1, max(abs(int(x)) for r in EJ for x in r))
            bJ = max(Fr(1, 2), Fr(max(sum(abs(int(r[m])) for m in Jc) for r in EJ), 2))
            # the pivot relations form a Z-basis: verify they are relations
            for m in Jc[:3]:
                u = [0] * M
                u[m] = 1
                for jj, j in enumerate(J):
                    u[j] -= int(EJ[jj][m])
                assert all(sum(C[i][n] * u[n] for n in range(M)) == 0 for i in range(g))
            key = (KJ, bJ, J)
            if best is None or key < best:
                best = key
        if best and best[0] == 1:
            tern_pivot.append(N)
        # 5. rational newforms
        nfs = lv.rational_newforms()
        info = []
        for v, l, eig in nfs:
            r = lv.idempotent_denominator(v, l, tb, L)
            s = sum(a * b for a, b in zip(l, v))
            # eigenvalues of the basis t_j on f, and coordinates eps of r*e_f in the basis t_j
            i0 = next(i for i in range(g) if v[i] != 0)
            lam = []
            for A in tm:
                w = [sum(A[i][t] * v[t] for t in range(g)) for i in range(g)]
                lam.append(w[i0] / v[i0])
            assert all(x.denominator == 1 for x in lam)
            lam = [int(x) for x in lam]
            a = [sum(lam[j] * C[j][n] for j in range(g)) for n in range(M)]
            assert a[0] == 1 and all(a[p - 1] == eig[p] for p in eig if p <= M)
            Ef = [v[i] * l[j] / s * L * r for i in range(g) for j in range(g)]
            eps = []
            for c, p in tb:
                q = Fr(Ef[c]) / p[c]
                assert q.denominator == 1
                eps.append(int(q))
                Ef = [x - q * y for x, y in zip(Ef, p)]
            assert not any(Ef) and sum(e * x for e, x in zip(eps, lam)) == r
            gg = 0
            for e in eps:
                gg = gcd(gg, e)
            assert gg == 1
            if g > 1:
                Y = E.kernel_Z([eps])
                CC = [[sum(y[j] * C[j][n] for j in range(g)) for n in range(M)] for y in Y]
                dC = E.det_bareiss(gram(CC))
                dS = E.det_bareiss(gram([a] + CC))
                assert dS == r * r * detG, "corank-one identity"
                d2sq = Fr(dS, dC)
                # real l2-optimal targeted functional u* = r (a - proj)/d2^2
                Gc = gram(CC)
                rhs = [[sum(x * y for x, y in zip(row, a))] for row in CC]
                coef = solve_square(Gc, rhs)
                resid = [a[n] - sum(coef[i][0] * CC[i][n] for i in range(g - 1)) for n in range(M)]
                assert sum(x * x for x in resid) == d2sq
            else:
                d2sq = Fr(sum(x * x for x in a))
                resid = [Fr(x) for x in a]
            ustar_sup = float(r * max(abs(x) for x in resid) / d2sq)
            l1 = sum(abs(x) for x in a)
            lower = r / l1                               # K_target >= r_f / ||a||_1
            upper = ustar_sup + float(min(betaL, best[1]) if best else betaL)
            assert lower <= 1 <= upper + 1e-9, "sandwich inconsistent with the certified K_target = 1"
            info.append((r, float(r / float(d2sq) ** 0.5), ustar_sup, upper))
        n_newforms += len(nfs)
        levels_with += bool(nfs)
        row = (N, g, M, K, detG, defK, def1, disc, iota, best[:2] if best else None, hL, betaL,
               [(i[0]) for i in info])
        table.append(row)
        bj = f"K_J={best[0]} beta_J={float(best[1]):.1f}" if best else "no unimodular pivot set found"
        nf = " ".join(f"[r={i[0]} r/d2={i[1]:.3f} |u*|={i[2]:.3f} Kt<={i[3]:.2f}]" for i in info)
        print(f"N={N:3d} g={g:2d} M={M:2d} K={K} logDelta={logD:7.2f} def(K)={defK:2d} def(1)={def1:2d} 2g={2*g:2d} "
              f"|disc|={abs(disc)} iota={iota} {bj} LLL:h={hL} beta={float(betaL):.1f} {nf}", flush=True)
    print("rational newforms:", n_newforms, "on", levels_with, "levels")
    print("levels where T_1..T_g is a Z-basis of T:", len(all_iota_one), "of", len(table))
    print("levels with a ternary unimodular Hecke pivot basis (K_J = 1):", len(tern_pivot), "of", len(table))
    print("levels without it:", [r[0] for r in table if not (r[9] and r[9][0] == 1)])
    print("DIGEST s03", E.digest(table))
    return 0


if __name__ == "__main__":
    sys.exit(main())
