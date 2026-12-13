#!/usr/bin/env python3
"""Exact check for the Wave 21 alpha-lock launch sheet (Fable 5.2 design seat).

Claim checked. Let G = A5 and let Theta = sum_chi theta_chi * chi be a class
function with integer coefficients ("order vector"). Put K(g, h) = Theta(g^-1 h),
a 60 x 60 integer matrix. Then K acts on the chi-block of the regular
representation (dimension chi(1)^2) as the scalar 60 * theta_chi / chi(1).
Consequently, for every rational c,

    rank(K + c I) = 60 - sum of chi(1)^2 over the blocks with 60*theta_chi/chi(1) = -c.

For the two formal models (5, 3, 3, +3, 1) and (5, 3, 3, -3, 1) in the basis
(1, 3, 3', 4, 5) this gives rank(K + 45 I) = 60 and 44, equal squares K^2, and
orders 21 and -3 of the degree-37 combination theta_3 + theta_3' + 4 theta_4 +
3 theta_5. The rank test at shift 15 j therefore reads off whether theta_4 = -j.
It carries no information beyond the sign of the four-dimensional coefficient.

Scope. The script uses equal triplet coefficients, as both models do, so that
only the rational character 3 + 3' is needed. It does not check the Hecke
inequalities or the principal three-point tests of the models.

Run: python3 -B attacks/checks/fable52_w21_alpha_lock_a5_block_spectrum_check.py
Pure Python 3.9+, exact integer arithmetic, no dependencies, a few seconds.
"""
import itertools
import sys

N = 60
PRIME = 1_000_003


def parity(p):
    s = 0
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s ^= 1
    return s


GROUP = [p for p in itertools.permutations(range(5)) if parity(p) == 0]
INDEX = {g: k for k, g in enumerate(GROUP)}


def mul(g, h):
    return tuple(g[h[i]] for i in range(5))


def inv(g):
    r = [0] * 5
    for i, gi in enumerate(g):
        r[gi] = i
    return tuple(r)


def chi4(g):
    return sum(1 for i in range(5) if g[i] == i) - 1


def chi6(g):
    """Exterior square of chi4, equal to the sum of the two triplets."""
    return (chi4(g) ** 2 - chi4(mul(g, g))) // 2


def chi5(g):
    """Symmetric square of chi4 minus chi4 minus the trivial character."""
    return (chi4(g) ** 2 + chi4(mul(g, g))) // 2 - chi4(g) - 1


def chi1(g):
    return 1


CHARS = {"1": (chi1, 1), "33": (chi6, 3), "4": (chi4, 4), "5": (chi5, 5)}
BLOCK_DIM = {"1": 1, "33": 18, "4": 16, "5": 25}
DIFF = [[mul(inv(g), h) for h in GROUP] for g in GROUP]


def class_matrix(fn):
    return [[fn(DIFF[a][b]) for b in range(N)] for a in range(N)]


def matmul(A, B):
    Bt = list(zip(*B))
    return [[sum(x * y for x, y in zip(row, col)) for col in Bt] for row in A]


def scale(A, c):
    return [[c * x for x in row] for row in A]


def add_identity(A, c):
    return [[A[i][j] + (c if i == j else 0) for j in range(N)] for i in range(N)]


def rank_exact(A):
    """Fraction-free (Bareiss) elimination over the integers."""
    M = [row[:] for row in A]
    rank, prev = 0, 1
    rows, cols = len(M), len(M[0])
    for col in range(cols):
        piv = next((r for r in range(rank, rows) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        for r in range(rank + 1, rows):
            for c in range(col + 1, cols):
                M[r][c] = (M[r][c] * M[rank][col] - M[r][col] * M[rank][c]) // prev
            M[r][col] = 0
        prev = M[rank][col]
        rank += 1
        if rank == rows:
            break
    return rank


def rank_mod(A, p=PRIME):
    M = [[x % p for x in row] for row in A]
    rank = 0
    for col in range(N):
        piv = next((r for r in range(rank, N) if M[r][col]), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        iv = pow(M[rank][col], p - 2, p)
        M[rank] = [(x * iv) % p for x in M[rank]]
        for r in range(N):
            if r != rank and M[r][col]:
                f = M[r][col]
                M[r] = [(x - f * y) % p for x, y in zip(M[r], M[rank])]
        rank += 1
    return rank


def theta_fn(th):
    t1, t3, t4, t5 = th
    return lambda g: t1 + t3 * chi6(g) + t4 * chi4(g) + t5 * chi5(g)


def eigenvalues(th):
    t1, t3, t4, t5 = th
    return {"1": 60 * t1, "33": 20 * t3, "4": 15 * t4, "5": 12 * t5}


def predicted_rank(th, c):
    ev = eigenvalues(th)
    return N - sum(BLOCK_DIM[k] for k in ev if ev[k] == -c)


def order37(th):
    t1, t3, t4, t5 = th
    return 2 * t3 + 4 * t4 + 3 * t5


def main():
    checks = 0

    assert len(GROUP) == N
    checks += 1

    # 1. Characters: degrees, orthogonality, and the splitting 3 + 3'.
    ident = tuple(range(5))
    names = list(CHARS)
    for a in names:
        fa, da = CHARS[a]
        assert fa(ident) == (6 if a == "33" else da)
        for b in names:
            fb, _ = CHARS[b]
            ip = sum(fa(g) * fb(inv(g)) for g in GROUP)
            want = 0 if a != b else (2 * N if a == "33" else N)
            assert ip == want, (a, b, ip)
            checks += 1
    assert 1 + 16 + 25 + 18 == N
    checks += 1

    # 2. Central idempotents of the regular representation, scaled by 60.
    MATS = {k: scale(class_matrix(CHARS[k][0]), CHARS[k][1]) for k in names}
    for a in names:
        for b in names:
            prod = matmul(MATS[a], MATS[b])
            want = scale(MATS[a], N) if a == b else [[0] * N for _ in range(N)]
            assert prod == want, (a, b)
            checks += 1
        assert sum(MATS[a][i][i] for i in range(N)) == N * BLOCK_DIM[a]
        assert rank_exact(MATS[a]) == BLOCK_DIM[a]
        checks += 2
    total = [[sum(MATS[k][i][j] for k in names) for j in range(N)] for i in range(N)]
    assert total == [[N if i == j else 0 for j in range(N)] for i in range(N)]
    checks += 1

    # 3. The two formal models.
    plus, minus = (5, 3, 3, 1), (5, 3, -3, 1)
    Kp, Km = class_matrix(theta_fn(plus)), class_matrix(theta_fn(minus))
    for th, K in ((plus, Kp), (minus, Km)):
        ev = eigenvalues(th)
        for k in names:
            lhs = scale(matmul(K, MATS[k]), 1)
            assert lhs == scale(MATS[k], ev[k]), (th, k)
            checks += 1
    assert eigenvalues(plus) == {"1": 300, "33": 60, "4": 45, "5": 12}
    assert eigenvalues(minus) == {"1": 300, "33": 60, "4": -45, "5": 12}
    assert matmul(Kp, Kp) == matmul(Km, Km)
    assert Kp != Km
    assert (order37(plus), order37(minus)) == (21, -3)
    assert (theta_fn(plus)(ident), theta_fn(minus)(ident)) == (40, 16)
    checks += 6
    rp, rm = rank_exact(add_identity(Kp, 45)), rank_exact(add_identity(Km, 45))
    assert (rp, rm) == (60, 44), (rp, rm)
    assert (rank_mod(add_identity(Kp, 45)), rank_mod(add_identity(Km, 45))) == (60, 44)
    checks += 2

    # 4. Rank formula on a grid of order vectors and shifts 15 j.
    grid = 0
    for t1 in (5, -1):
        for t3 in (3, -3):
            for t4 in range(-4, 5):
                for t5 in (-5, 0, 1):
                    th = (t1, t3, t4, t5)
                    ev = eigenvalues(th)
                    K = class_matrix(theta_fn(th))
                    for j in (1, 2, 3, 4):
                        c = 15 * j
                        assert all(abs(v + c) < PRIME for v in ev.values())
                        got = rank_mod(add_identity(K, c))
                        assert got == predicted_rank(th, c), (th, j, got)
                        # With the other three blocks nonsingular, rank >= 45 iff theta_4 != -j.
                        if all(ev[k] != -c for k in ("1", "33", "5")):
                            assert (got >= 45) == (t4 != -j)
                        grid += 1
    checks += grid

    # 5. Mutations: each altered input must break the headline predicate.
    muts = 0
    alt = (5, 3, -2, 1)
    Ka = class_matrix(theta_fn(alt))
    assert rank_exact(add_identity(Ka, 45)) == 60 and rank_exact(add_identity(Ka, 30)) == 44
    muts += 1
    assert rank_exact(add_identity(Km, 44)) == 60
    muts += 1
    assert predicted_rank(minus, 45) != N - BLOCK_DIM["5"]
    muts += 1
    alt5 = (5, 3, 3, -5)
    assert rank_exact(add_identity(class_matrix(theta_fn(alt5)), 60)) == 60 - 25
    muts += 1

    print(f"group order {N}, grid cases {grid}, checks {checks}, mutations {muts}/4")
    print("eigenvalues plus  ", eigenvalues(plus))
    print("eigenvalues minus ", eigenvalues(minus))
    print("rank(K+45I) plus/minus", rp, rm, "| order37 plus/minus", order37(plus), order37(minus))
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
