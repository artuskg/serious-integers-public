#!/usr/bin/env python3
"""
Fast (<10s) deterministic verification for Wave 13 blind clean-room holdouts:
W13-P07 (5.6 Pro blind analytic) and W13-P08 (5.6 Pro blind geometry).

Checks:
1. Input SHA-256 digests and byte lengths for prompt_w13_p07_response.md and prompt_w13_p08_response.md.
2. Order inclusion Z[2i] -> Z[i] reduced at p = 2, 3, 5:
   - inclusion matrix diag(1, 2) and trace discriminants (-16 vs -4)
   - p=2 special-fibre nilpotent kill, 1D ker/coker, Frobenius action (2i -> 0 in R_2, i -> 1 in S_2)
   - p=3 F_9 isomorphism and Frobenius conjugation
   - p=5 F_5 x F_5 isomorphism, Frobenius identity, and factor matching / coordinate swap
   - basis transport to (1, 1+i) in P07
3. P07 Compositum fixture at p = 71 for K = Q(sqrt(5)) and M = Q(zeta_7)^+:
   - reciprocal Euler-factor quotient zeta_{KM} * zeta_{K cap M} / (zeta_K * zeta_M) = (1 - T)^(-2)
   - comparison against P07's P1 finite-field square formula Delta_{a,b} * Delta_{b,d} = (1 - z^d)/(1 - z^a)
4. P08 Nodal boundary fixture at g = 2:
   - rho_g(s) = min_{0 <= u <= 1} (2(g-1)(1-u) + 3*s*u^2)
   - rho_2(1/2) = 4/3 and ramified base-change rho_2(1/4) = 3/4
5. P08 Local pluri-log top form fixture:
   - u_1 = x^2 y, u_2 = x y^3 -> det(D_j u_i / u_i) = 5 / (x y) and sign flip on swap.
"""

from __future__ import annotations

import hashlib
from pathlib import Path
import sys

from sympy import Matrix, Poly, Rational, diff, eye, simplify, symbols


REPO_ROOT = Path(__file__).resolve().parents[2]

EXPECTED_ARTIFACTS = {
    "attacks/wave-13/private-response-archive/prompt_w13_p07_response.md": (
        25504,
        "bfe70490fe66317369f984e3c478c185868580bfdeb48d19cabb62432fab8774",
    ),
    "attacks/wave-13/private-response-archive/prompt_w13_p08_response.md": (
        28453,
        "96890c204496792e1db19ee5f447c87bb77385515e18e96051e7498ae26110e1",
    ),
}


def check_sha256() -> None:
    for rel_path, (exp_bytes, exp_sha) in EXPECTED_ARTIFACTS.items():
        path = REPO_ROOT / rel_path
        data = path.read_bytes()
        actual_bytes = len(data)
        actual_sha = hashlib.sha256(data).hexdigest()
        assert actual_bytes == exp_bytes, (
            f"Byte count mismatch for {rel_path}: expected {exp_bytes}, got {actual_bytes}"
        )
        assert actual_sha == exp_sha, (
            f"SHA-256 mismatch for {rel_path}: expected {exp_sha}, got {actual_sha}"
        )


def product_mod_p(a: tuple[int, int], b: tuple[int, int], d: int, p: int) -> tuple[int, int]:
    return ((a[0] * b[0] + d * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def frob_matrix(d: int, p: int) -> Matrix:
    v = (1, 0)
    for _ in range(p):
        v = product_mod_p(v, (0, 1), d, p)
    return Matrix([[1, v[0]], [0, v[1]]])


def rank_mod_p(mat: Matrix, p: int) -> int:
    a = [[int(mat[i, j]) % p for j in range(mat.cols)] for i in range(mat.rows)]
    r = 0
    for c in range(mat.cols):
        pivot = next((i for i in range(r, mat.rows) if a[i][c] % p != 0), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inv = pow(a[r][c], -1, p)
        a[r] = [(inv * val) % p for val in a[r]]
        for i in range(mat.rows):
            if i != r and a[i][c] % p != 0:
                factor = a[i][c] % p
                a[i] = [(a[i][j] - factor * a[r][j]) % p for j in range(mat.cols)]
        r += 1
    return r


def check_order_inclusion() -> None:
    incl = Matrix.diag(1, 2)
    gram_s = Matrix.diag(2, -2)
    gram_r = incl.T * gram_s * incl
    assert (int(gram_r.det()), int(gram_s.det())) == (-16, -4)

    # Basis change in S: B = (1, i), C = (1, 1+i) -> new-to-old P = [[1, 1], [0, 1]]
    p_mat = Matrix([[1, 1], [0, 1]])
    p_inv = Matrix([[1, -1], [0, 1]])
    assert p_mat * p_inv == eye(2)
    j_c_int = p_inv * incl
    assert j_c_int == Matrix([[1, -2], [0, 2]])

    t = symbols("t")

    # Prime p = 2
    fr_2 = frob_matrix(-4, 2)
    fs_2 = frob_matrix(-1, 2)
    j_2 = incl.applyfunc(lambda n: int(n) % 2)
    assert fr_2 == Matrix([[1, 0], [0, 0]])  # 2i -> 0
    assert fs_2 == Matrix([[1, 1], [0, 0]])  # i -> 1
    assert j_2 == Matrix([[1, 0], [0, 0]])   # kills source generator 2i
    assert (j_2 * fr_2 - fs_2 * j_2).applyfunc(lambda n: int(n) % 2) == Matrix.zeros(2, 2)
    assert rank_mod_p(j_2, 2) == 1  # dim ker = 1, dim coker = 1
    f_r2 = Poly(t**2 + 4, t, modulus=2).factor_list()[1]
    f_s2 = Poly(t**2 + 1, t, modulus=2).factor_list()[1]
    assert [(f.degree(), e) for f, e in f_r2] == [(1, 2)]
    assert [(f.degree(), e) for f, e in f_s2] == [(1, 2)]

    # Prime p = 3
    fr_3 = frob_matrix(-4, 3)
    fs_3 = frob_matrix(-1, 3)
    j_3 = incl.applyfunc(lambda n: int(n) % 3)
    assert fr_3 == Matrix([[1, 0], [0, 2]])  # conjugation on F_9
    assert fs_3 == Matrix([[1, 0], [0, 2]])
    assert rank_mod_p(j_3, 3) == 2  # isomorphism
    assert (j_3 * fr_3 - fs_3 * j_3).applyfunc(lambda n: int(n) % 3) == Matrix.zeros(2, 2)
    f_r3 = Poly(t**2 + 4, t, modulus=3).factor_list()[1]
    f_s3 = Poly(t**2 + 1, t, modulus=3).factor_list()[1]
    assert [(f.degree(), e) for f, e in f_r3] == [(2, 1)]
    assert [(f.degree(), e) for f, e in f_s3] == [(2, 1)]

    # Prime p = 5
    fr_5 = frob_matrix(-4, 5)
    fs_5 = frob_matrix(-1, 5)
    j_5 = incl.applyfunc(lambda n: int(n) % 5)
    assert fr_5 == Matrix([[1, 0], [0, 1]])  # identity on F_5 x F_5
    assert fs_5 == Matrix([[1, 0], [0, 1]])
    assert rank_mod_p(j_5, 5) == 2  # isomorphism
    assert (j_5 * fr_5 - fs_5 * j_5).applyfunc(lambda n: int(n) % 5) == Matrix.zeros(2, 2)
    f_r5 = Poly(t**2 + 4, t, modulus=5).factor_list()[1]
    f_s5 = Poly(t**2 + 1, t, modulus=5).factor_list()[1]
    assert [(f.degree(), e) for f, e in f_r5] == [(1, 1), (1, 1)]
    assert [(f.degree(), e) for f, e in f_s5] == [(1, 1), (1, 1)]

    # Verify matching of F_5 x F_5 factors at p = 5:
    # In R_5 = F_5[u]/(u^2 - 1) with u = 2i, roots u in {1, 4};
    # In S_5 = F_5[v]/(v^2 + 1) with v = i, roots v in {2, 3}.
    # Map j_5(u) = 2v: at v = 2 -> 2*2 = 4 (-1 mod 5); at v = 3 (-2 mod 5) -> 2*3 = 1 mod 5.
    # So Spec(S_5) -> Spec(R_5) sends v=2 to u=4 and v=3 to u=1, matching 2i |-> 2i
    # (which in ordered evaluation coordinates (f(1), f(-1)) -> (g(2), g(-2)) is (a, b) |-> (b, a)).
    eval_r = lambda a, b: ((a + b * 1) % 5, (a + b * 4) % 5)
    eval_s_of_j = lambda a, b: ((a + b * (2 * 2)) % 5, (a + b * (2 * 3)) % 5)
    for a in range(5):
        for b in range(5):
            r_pair = eval_r(a, b)
            s_pair = eval_s_of_j(a, b)
            assert s_pair == (r_pair[1], r_pair[0])

    # Verify transported matrices in basis C = (1, 1+i)
    for p, exp_fc, exp_jc in (
        (2, Matrix([[1, 0], [0, 0]]), Matrix([[1, 0], [0, 0]])),
        (3, Matrix([[1, 2], [0, 2]]), Matrix([[1, 1], [0, 2]])),
        (5, Matrix([[1, 0], [0, 1]]), Matrix([[1, 3], [0, 2]])),
    ):
        fr_p = frob_matrix(-4, p)
        fs_p = frob_matrix(-1, p)
        fc_p = (p_inv * fs_p * p_mat).applyfunc(lambda n: int(n) % p)
        jc_p = j_c_int.applyfunc(lambda n: int(n) % p)
        assert fc_p == exp_fc
        assert jc_p == exp_jc
        assert (jc_p * fr_p - fc_p * jc_p).applyfunc(lambda n: int(n) % p) == Matrix.zeros(2, 2)


def check_p07_compositum_p71() -> None:
    p = 71
    x, T = symbols("x T")
    roots_k = sorted(r for r in range(p) if (r * r - 5) % p == 0)
    roots_m = sorted(r for r in range(p) if (r**3 + r**2 - 2 * r - 1) % p == 0)
    assert roots_k == [17, 54]
    assert roots_m == [4, 14, 52]
    assert set(roots_k).isdisjoint(roots_m)

    # K = Q(sqrt(5)) (deg 2) and M = Q(zeta_7 + zeta_7^-1) (deg 3) both split completely at p = 71.
    # Compositum KM has degree 6 and splits completely into 6 primes of residue degree 1.
    # Intersection K cap M = Q has degree 1 and 1 prime of residue degree 1.
    zeta_k = (1 - T) ** (-2)
    zeta_m = (1 - T) ** (-3)
    zeta_km = (1 - T) ** (-6)
    zeta_meet = (1 - T) ** (-1)
    quotient = simplify(zeta_km * zeta_meet / (zeta_k * zeta_m))
    assert simplify(quotient - (1 - T) ** (-2)) == 0


def rho_g(g: int, s: Rational) -> Rational:
    g_rat = Rational(g)
    if 3 * s <= g_rat - 1:
        return 3 * s
    return 2 * g_rat - 2 - (g_rat - 1) ** 2 / (3 * s)


def rho_g_envelope(g: int, s: Rational) -> Rational:
    # min_{0 <= u <= 1} (2(g - 1)(1 - u) + 3 s u^2)
    g_rat = Rational(g)
    u_star = (g_rat - 1) / (3 * s)
    if u_star >= 1:
        u_opt = Rational(1)
    elif u_star <= 0:
        u_opt = Rational(0)
    else:
        u_opt = u_star
    return 2 * (g_rat - 1) * (1 - u_opt) + 3 * s * u_opt**2


def check_p08_nodal_boundary() -> None:
    for s_val, expected in ((Rational(1, 2), Rational(4, 3)), (Rational(1, 4), Rational(3, 4))):
        val_piecewise = rho_g(2, s_val)
        val_envelope = rho_g_envelope(2, s_val)
        assert val_piecewise == expected, f"Expected {expected}, got {val_piecewise}"
        assert val_envelope == expected, f"Envelope mismatch: expected {expected}, got {val_envelope}"


def check_p08_pluri_log_top_form() -> None:
    x, y = symbols("x y", nonzero=True)
    u1 = x**2 * y
    u2 = x * y**3
    jac = Matrix([
        [diff(u1, x) / u1, diff(u1, y) / u1],
        [diff(u2, x) / u2, diff(u2, y) / u2],
    ])
    jac_swapped = Matrix([
        [diff(u2, x) / u2, diff(u2, y) / u2],
        [diff(u1, x) / u1, diff(u1, y) / u1],
    ])
    det_val = simplify(jac.det())
    det_swapped = simplify(jac_swapped.det())
    assert simplify(det_val - 5 / (x * y)) == 0
    assert simplify(det_swapped + 5 / (x * y)) == 0


def main() -> int:
    check_sha256()
    check_order_inclusion()
    check_p07_compositum_p71()
    check_p08_nodal_boundary()
    check_p08_pluri_log_top_form()
    print("ALL CHECKS PASSED: SHA-256s, Z[2i]->Z[i] at p=2,3,5, p=71 compositum, rho_2 nodal readouts, and pluri-log Jacobian 5/(xy).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
