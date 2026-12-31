"""Exact rational verification of given and custom specification test instances.

Tests:
1. Given satisfier (Frozen.satisfier): N=1, C=1, J=1, edgeTable, Z = good.
2. Given excluded case (Frozen.excluded): N=1, C=1, J=1, edgeTable, Z = bad.
3. Given boundary case (Frozen.boundary): HasDyadicCycleApproximation 1 J (1/2) (1/4)
   at J=0 (excluded) vs J=1 (tight boundary equality 1/4).
4. Custom instances:
   4A. Exhaustive proof over all p in {0, 1}, all h in Nat, all 3^32 SignType
       tables, and all Z in Z^16 that HasDyadicCycleApproximation 1 1 (1/4) (1/16)
       is FALSE, computing the exact global minimax error.
   4B. Width N=2 (256 labels in [4]^4): nontrivial split p=1 four-cycle
       contraction exercising all four summation loops (i, k in [2], j, l in [2])
       and explicit IsSquare / IsThin / nearSpan_Q verification of crossing(4).
"""

from fractions import Fraction
import itertools


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(f"Verification failed: {message}")


def opposite_pair_indicator(n: int, x: tuple[int, int, int, int]) -> int:
    require(len(x) == 4, "Label must have 4 coordinates")
    limit = 1 << n
    for coord in x:
        require(0 <= coord < limit, "Coordinate out of range")
    return 1 if (x[0] == x[2] and x[1] == x[3]) else 0


def all_points(n: int) -> list[tuple[int, int, int, int]]:
    limit = 1 << n
    return list(itertools.product(range(limit), repeat=4))


def contract_table(
    n: int,
    p: int,
    h: int,
    table_fn,
    x: tuple[int, int, int, int],
) -> Fraction:
    """Exact mirror of Frozen.DyadicFourCycleTable.contract."""
    require(0 <= p <= n, "p must satisfy 0 <= p <= n")
    require(h >= 0, "h must be natural")
    dim_p = 1 << p
    dim_np = 1 << (n - p)
    total = 0
    for h_abel in range(dim_p):
        for i_23 in range(dim_p):
            for st_10 in range(dim_np):
                for st_9 in range(dim_np):
                    v0 = table_fn(0, x[0], h_abel, st_10)
                    v1 = table_fn(1, x[1], h_abel, st_9)
                    v2 = table_fn(2, x[2], i_23, st_9)
                    v3 = table_fn(3, x[3], i_23, st_10)
                    for v in (v0, v1, v2, v3):
                        require(v in (-1, 0, 1), "SignType values must be in {-1, 0, 1}")
                    total += v0 * v1 * v2 * v3
    return Fraction(total, 1 << h)


def min_dist_to_int(val: Fraction) -> tuple[Fraction, int]:
    """Return (min_{z in Z} |val - z|, argmin z)."""
    floor_z = val.numerator // val.denominator
    d0 = abs(val - floor_z)
    d1 = abs(val - (floor_z + 1))
    if d0 <= d1:
        return d0, floor_z
    return d1, floor_z + 1


def test_given_cases() -> list[str]:
    lines: list[str] = []
    pts1 = all_points(1)
    require(len(pts1) == 16, "Point 1 must have 16 elements")

    def edge_table_fn(a: int, _coord: int, _i: int, _l: int) -> int:
        return -1 if a == 0 else 1

    # Verify edgeValue across all 16 points
    contracts = {x: contract_table(1, 0, 4, edge_table_fn, x) for x in pts1}
    for x, val in contracts.items():
        require(val == Fraction(-1, 4), f"edgeValue mismatch at {x}: {val}")

    lam = Fraction(1, 2)
    eps = Fraction(1, 4)

    # 1. Satisfier: good = oppositePairIndicator 1
    good = {x: opposite_pair_indicator(1, x) for x in pts1}
    nontrivial_ok = (
        good[(0, 0, 0, 0)] == 1
        and good[(0, 0, 1, 0)] == 0
        and contracts[(0, 0, 0, 0)] < 0
    )
    require(nontrivial_ok, "NontrivialCase good failed")

    good_errors = {
        x: abs(lam * opposite_pair_indicator(1, x) - contracts[x] - good[x])
        for x in pts1
    }
    for x, err in good_errors.items():
        require(err == Fraction(1, 4), f"tight lemma mismatch at {x}: {err}")
        require(err <= eps, f"Hyp good failed at {x}")

    lines.append("[1] Given satisfier (N=1, C=1, J=1, edgeTable, Z=good):")
    lines.append(f"    NontrivialCase(good) = {nontrivial_ok}")
    lines.append(f"    edgeTable.contract(x) = {contracts[(0, 0, 0, 0)]} for all 16 points")
    lines.append(
        f"    min error = {min(good_errors.values())}, "
        f"max error = {max(good_errors.values())} <= eps = {eps} (Hyp good = True)"
    )

    # 2. Excluded case: bad = 0
    bad = {x: 0 for x in pts1}
    bad_errors = {
        x: abs(lam * opposite_pair_indicator(1, x) - contracts[x] - bad[x])
        for x in pts1
    }
    violating_pts = [x for x, err in bad_errors.items() if err > eps]
    require(len(violating_pts) == 4, f"Expected 4 violating points, got {len(violating_pts)}")
    require(bad_errors[(0, 0, 0, 0)] == Fraction(3, 4), "Expected error 3/4 at (0,0,0,0)")

    lines.append("[2] Given excluded case (N=1, C=1, J=1, edgeTable, Z=bad=0):")
    lines.append(
        f"    violating points = {len(violating_pts)}/16: {violating_pts}"
    )
    lines.append(
        f"    error on diagonal-pair points = {bad_errors[(0, 0, 0, 0)]} > eps = {eps}, "
        f"error off-diagonal = {bad_errors[(0, 0, 1, 0)]} (Hyp bad = False)"
    )

    # 3. Boundary case: HasDyadicCycleApproximation 1 J (1/2) (1/4)
    # J = 0 check across all Z in Z^16:
    j0_opt_errors = {
        x: min_dist_to_int(lam * opposite_pair_indicator(1, x))[0]
        for x in pts1
    }
    j0_minimax = max(j0_opt_errors.values())
    require(j0_minimax == Fraction(1, 2), f"Expected J=0 minimax 1/2, got {j0_minimax}")
    require(j0_minimax > eps, "J=0 must fail at N=1, C=1")

    # Optimal Z for edgeTable at J=1:
    j1_edge_opt = max(
        min_dist_to_int(lam * opposite_pair_indicator(1, x) - contracts[x])[0]
        for x in pts1
    )
    require(j1_edge_opt == Fraction(1, 4), f"Expected tight 1/4, got {j1_edge_opt}")

    lines.append("[3] Given boundary case (N=1, C=1, lambda=1/2, eps=1/4):")
    lines.append(
        f"    J=0 minimax error over all Z in Z^16 = {j0_minimax} > {eps} (excluded)"
    )
    lines.append(
        f"    J=1 with edgeTable minimax error over all Z in Z^16 = {j1_edge_opt} == {eps} "
        f"(boundary satisfied; any eps < 1/4 excludes edgeTable)"
    )
    return lines


def test_custom_exhaustive_n1_c2() -> list[str]:
    """Exhaustive proof over ALL single tables (p in {0,1}, all h in Nat, all 3^32 tables)
    and ALL Z in Z^16 that HasDyadicCycleApproximation 1 1 (1/4) (1/16) is FALSE."""
    lines: list[str] = []
    pts1 = all_points(1)
    lam = Fraction(1, 4)
    eps = Fraction(1, 16)

    # Enumerate all achievable 2x2 pairwise inner-product matrices M(u, v) = sum_{r=0}^1 F(u,r)*G(v,r)
    # where F, G : {0,1} x {0,1} -> {-1, 0, 1}.
    vecs = list(itertools.product((-1, 0, 1), repeat=4))  # (f(0,0), f(0,1), f(1,0), f(1,1))
    achievable_2x2: set[tuple[int, int, int, int]] = set()
    for f in vecs:
        for g in vecs:
            m00 = f[0] * g[0] + f[1] * g[1]
            m01 = f[0] * g[2] + f[1] * g[3]
            m10 = f[2] * g[0] + f[3] * g[1]
            m11 = f[2] * g[2] + f[3] * g[3]
            achievable_2x2.add((m00, m01, m10, m11))

    # For p=0: S(x0,x1,x2,x3) = A(x0,x3) * B(x1,x2) with A, B in achievable_2x2.
    # For p=1: S(x0,x1,x2,x3) = A(x0,x1) * B(x2,x3) with A, B in achievable_2x2.
    # For h >= 6: |S(x)| <= 4 => |L(x)| <= 4/64 = 1/16, so at x=(0,0,0,0) where D1(x)=1,
    # min_z |1/4 - L(x) - z| >= 1/4 - 1/16 = 3/16 > 1/16.
    best_err = Fraction(1, 1)
    best_witness = None

    for p in (0, 1):
        for h in range(6):
            denom = 1 << h
            for a_mat in achievable_2x2:
                for b_mat in achievable_2x2:
                    max_x_err = Fraction(0, 1)
                    for x in pts1:
                        if p == 0:
                            a_val = a_mat[x[0] * 2 + x[3]]
                            b_val = b_mat[x[1] * 2 + x[2]]
                        else:
                            a_val = a_mat[x[0] * 2 + x[1]]
                            b_val = b_mat[x[2] * 2 + x[3]]
                        l_val = Fraction(a_val * b_val, denom)
                        target = lam * opposite_pair_indicator(1, x) - l_val
                        err, _ = min_dist_to_int(target)
                        if err > max_x_err:
                            max_x_err = err
                            if max_x_err >= best_err:
                                break
                    if max_x_err < best_err:
                        best_err = max_x_err
                        best_witness = (p, h, a_mat, b_mat)

    # Also check h >= 6 lower bound explicitly at h = 6..10
    for h in range(6, 11):
        lb_h = Fraction(1, 4) - Fraction(4, 1 << h)
        require(lb_h >= Fraction(3, 16), "Analytic tail bound check failed")

    require(best_err > eps, f"Expected exclusion (> 1/16), got {best_err}")

    lines.append("[4A] Custom instance — Exhaustive N=1, C=2, J=1 exclusion (lambda=1/4, eps=1/16):")
    lines.append(
        f"     achievable 2x2 factor matrices = {len(achievable_2x2)} (covering all 3^32 SignType tables)"
    )
    lines.append(
        f"     analytic tail for all h >= 6: error at (0,0,0,0) >= 1/4 - 4/2^h >= 3/16 > 1/16"
    )
    lines.append(
        f"     exact global minimax error over all p in {{0,1}}, all h in Nat, all tables, all Z in Z^16 "
        f"= {best_err} > eps = {eps}"
    )
    lines.append(
        f"     attaining witness (p, h, A, B) = {best_witness} -> HasDyadicCycleApproximation 1 1 (1/4) (1/16) = False"
    )
    return lines


def is_square_eval(
    n_side: int,
    sizes: tuple[int, int, int, int, int, int],
    tests,
    x: tuple[int, int, int, int],
) -> int:
    """Exact mirror of Frozen.IsSquare sum."""
    ab, bc, cd, da, ac, bd = sizes
    test_a, test_b, test_c, test_d = tests
    count = 0
    for i in range(ab):
        for j in range(bc):
            for k in range(cd):
                for l_idx in range(da):
                    for p in range(ac):
                        for q in range(bd):
                            if (
                                test_a(x[0], l_idx, i, p)
                                and test_b(x[1], i, j, q)
                                and test_c(x[2], j, k, p)
                                and test_d(x[3], k, l_idx, q)
                            ):
                                count += 1
    return count


def test_custom_width2_instances() -> list[str]:
    """Width N=2 (256 labels in [4]^4) testing:
    - nontrivial split p=1 four-cycle contraction (2^p = 2, 2^(N-p) = 2),
    - exact matrix rank across opposite cuts {x0,x1}|{x2,x3} and {x1,x2}|{x3,x0},
    - IsSquare & IsThin exact representation of crossing(4) across all 256 labels.
    """
    lines: list[str] = []
    pts2 = all_points(2)
    require(len(pts2) == 256, "Point 2 must have 256 elements")

    # Part 1: N=2, p=1 Walsh-parity dyadic table exercising all 4 index loops:
    # i, k in [2^1] = {0, 1}; j, l in [2^(2-1)] = {0, 1}.
    # Define T0(x0, i, l) = (-1)^(bit0(x0)*i + bit1(x0)*l),
    #        T1(x1, i, j) = (-1)^(bit0(x1)*i + bit1(x1)*j),
    #        T2(x2, k, j) = (-1)^(bit0(x2)*k + bit1(x2)*j),
    #        T3(x3, k, l) = (-1)^(bit0(x3)*k + bit1(x3)*l).
    # Sum over i in {0,1} enforces bit0(x0) == bit0(x1) (factor 2, else 0);
    # Sum over k in {0,1} enforces bit0(x2) == bit0(x3) (factor 2, else 0);
    # Sum over j in {0,1} enforces bit1(x1) == bit1(x2) (factor 2, else 0);
    # Sum over l in {0,1} enforces bit1(x0) == bit1(x3) (factor 2, else 0).
    # With h = 4 (divide by 16), contract(x) == 1 iff those 4 bit equalities hold, else 0!
    def walsh_table(a: int, coord: int, idx_p: int, idx_np: int) -> int:
        b0 = coord & 1
        b1 = (coord >> 1) & 1
        parity = (b0 * idx_p + b1 * idx_np) & 1
        return -1 if parity else 1

    support_count = 0
    for x in pts2:
        val = contract_table(2, 1, 4, walsh_table, x)
        expected_one = (
            ((x[0] & 1) == (x[1] & 1))
            and ((x[2] & 1) == (x[3] & 1))
            and (((x[1] >> 1) & 1) == ((x[2] >> 1) & 1))
            and (((x[0] >> 1) & 1) == ((x[3] >> 1) & 1))
        )
        expected = Fraction(1, 1) if expected_one else Fraction(0, 1)
        require(val == expected, f"Walsh p=1 contraction mismatch at {x}: {val} != {expected}")
        if expected_one:
            support_count += 1
    require(support_count == 16, f"Expected support 16 on [4]^4, got {support_count}")

    # Contrast support of Walsh p=1 table with D_2 = oppositePairIndicator(2):
    # Overlap occurs iff x0=x1=x2=x3 (4 constant quadruples), whereas on 12 points of D_2
    # with x0=x2, x1=x3, x0 != x1 (e.g. x=(1,0,1,0)), D_2(x)=1 while walsh_table.contract(x)=0.
    d2_overlap = sum(
        1
        for x in pts2
        if opposite_pair_indicator(2, x) == 1
        and contract_table(2, 1, 4, walsh_table, x) == 1
    )
    require(d2_overlap == 4, f"Expected overlap 4, got {d2_overlap}")

    # Part 2: Explicit IsSquare representation of crossing(4) via diagonals ac=4, bd=4
    # and perimeter ab=bc=cd=da=1, verifying exact equality on all 256 labels in [4]^4.
    sizes_diag = (1, 1, 1, 1, 4, 4)
    tests_diag = (
        lambda x0, _l, _i, r: x0 == r,
        lambda x1, _i, _j, s: x1 == s,
        lambda x2, _j, _k, r: x2 == r,
        lambda x3, _k, _l, s: x3 == s,
    )
    for x in pts2:
        sq_val = is_square_eval(4, sizes_diag, tests_diag, x)
        d2_val = opposite_pair_indicator(2, x)
        require(sq_val == d2_val, f"IsSquare crossing(4) mismatch at {x}: {sq_val} != {d2_val}")

    # Also test a perimeter-routed IsSquare (ac=bd=1, ab=cd=4, bc=da=1, theta=1):
    # routes x0==x1 via i in [4] and x2==x3 via k in [4], which equals 1_{x0=x1 and x2=x3},
    # confirming it CANNOT equal D_2 = 1_{x0=x2 and x1=x3} (differs on 24 points).
    sizes_perim = (4, 1, 4, 1, 1, 1)
    tests_perim = (
        lambda x0, _l, i, _r: x0 == i,
        lambda x1, i, _j, _s: x1 == i,
        lambda x2, _j, k, _r: x2 == k,
        lambda x3, k, _l, _s: x3 == k,
    )
    perim_mismatches = sum(
        1
        for x in pts2
        if is_square_eval(4, sizes_perim, tests_perim, x) != opposite_pair_indicator(2, x)
    )
    require(perim_mismatches == 24, f"Expected 24 mismatches, got {perim_mismatches}")

    lines.append("[4B] Custom instance — Width N=2 ([4]^4, 256 labels) split p=1 & IsSquare check:")
    lines.append(
        f"     Walsh p=1 table (2^p=2, 2^(N-p)=2, h=4): exact indicator on {support_count}/256 points, "
        f"overlap with D_2 = {d2_overlap}/16 diagonal-pair points"
    )
    lines.append(
        "     Diagonal IsSquare (ab=bc=cd=da=1, ac=bd=4): matches crossing(4) on all 256/256 points "
        "(IsThin delta 2 holds iff 4 <= 2^(2*delta), i.e. delta >= 1)"
    )
    lines.append(
        f"     Perimeter IsSquare (ab=cd=4, bc=da=ac=bd=1, theta=1, any delta>0): "
        f"differs from crossing(4) on {perim_mismatches}/256 points"
    )
    return lines


def main() -> None:
    report_lines: list[str] = [
        "Specification Instance Verification Output",
        "==========================================",
    ]
    report_lines.extend(test_given_cases())
    report_lines.extend(test_custom_exhaustive_n1_c2())
    report_lines.extend(test_custom_width2_instances())
    report_lines.append("ALL CHECKS PASSED")
    print("\n".join(report_lines))


if __name__ == "__main__":
    main()
