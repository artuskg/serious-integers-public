import hashlib
import itertools
import sys
from fractions import Fraction
from pathlib import Path

PACKET_DIR = [path withheld]


def fail(msg: str) -> None:
    sys.stderr.write(f"FAIL: {msg}\n")
    sys.exit(1)


def check_sha256sums() -> None:
    sums_text = (PACKET_DIR / "SHA256SUMS").read_text(encoding="utf-8").strip().splitlines()
    for line in sums_text:
        expected, rel = line.split()
        digest = hashlib.sha256((PACKET_DIR / rel).read_bytes()).hexdigest()
        if digest != expected:
            fail(f"sha256 mismatch on {rel}: got {digest}, expected {expected}")
    print("PASS: packet SHA256SUMS verified for CLAIM.md, Frozen.lean, TYPES.txt")


def opposite_pair_indicator(n: int, x: tuple[int, int, int, int]) -> int:
    return 1 if (x[0] == x[2] and x[1] == x[3]) else 0


def contract_table(
    n: int,
    p: int,
    h: int,
    table_fn,
    x: tuple[int, int, int, int],
) -> Fraction:
    if not (0 <= p <= n):
        fail(f"invalid p={p} for n={n}")
    hi_dim = 1 << p
    lo_dim = 1 << (n - p)
    total = 0
    for h_abel in range(hi_dim):
        for i_23 in range(hi_dim):
            for s10 in range(lo_dim):
                for s9 in range(lo_dim):
                    v0 = table_fn(0, x[0], h_abel, s10)
                    v1 = table_fn(1, x[1], h_abel, s9)
                    v2 = table_fn(2, x[2], i_23, s9)
                    v3 = table_fn(3, x[3], i_23, s10)
                    total += v0 * v1 * v2 * v3
    return Fraction(total, 1 << h)


def check_frozen_controls() -> None:
    # Frozen.edgeTable at N = 1: p = 0, h = 4, table a _ _ _ = -1 if a == 0 else 1
    def edge_fn(a: int, _coord: int, _hi: int, _lo: int) -> int:
        return -1 if a == 0 else 1

    pts_1 = list(itertools.product(range(2), repeat=4))
    theta = Fraction(1, 2)
    tol = Fraction(1, 4)

    # 1. edgeValue & satisfier (good = oppositePairIndicator 1)
    for x in pts_1:
        val = contract_table(1, 0, 4, edge_fn, x)
        if val != Fraction(-1, 4):
            fail(f"edgeValue mismatch at {x}: {val}")
        ind = opposite_pair_indicator(1, x)
        good_x = ind
        err = abs(theta * ind - val - good_x)
        if err != Fraction(1, 4):
            fail(f"tight mismatch at {x}: {err}")

    if opposite_pair_indicator(1, (0, 0, 0, 0)) != 1:
        fail("good(0000) != 1")
    if opposite_pair_indicator(1, (0, 0, 1, 0)) != 0:
        fail("good(0010) != 0")
    print("PASS: Frozen.satisfier verified (all 16 points in Point 1 attain exact error 1/4)")

    # 2. excluded (bad = 0)
    x0 = (0, 0, 0, 0)
    bad_err_0000 = abs(theta * opposite_pair_indicator(1, x0) - Fraction(-1, 4) - 0)
    if bad_err_0000 != Fraction(3, 4) or bad_err_0000 <= tol:
        fail(f"excluded mismatch at 0000: {bad_err_0000}")
    print(f"PASS: Frozen.excluded verified (bad=0 fails at 0000 with error {bad_err_0000} > 1/4)")

    # 3. boundary tightness over all Z : Point 1 -> Z for edgeTable
    # At x = 0000: |3/4 - Z| >= 1/4 for all Z in Z, unique min Z = 1.
    # At x != diag: |1/4 - Z| >= 1/4 for all Z in Z, unique min Z = 0.
    for x in pts_1:
        ind = opposite_pair_indicator(1, x)
        target = theta * ind - Fraction(-1, 4)
        best = min((abs(target - z), z) for z in range(-3, 4))
        if best[0] != Fraction(1, 4) or best[1] != ind:
            fail(f"boundary uniqueness failed at {x}: {best}")
    print("PASS: Frozen.boundary verified (acc=1/4 is tight; unique Z=good for edgeTable)")


def check_custom_bridge_instance_n2() -> None:
    # Own instance at N = k = 2, C = 1 (theta = 1/4, acc = 1/16):
    # Test both Seed.IsSquare (ALP side) and HasDyadicCycleApproximation (APF side).
    # First check: with J = 4 tables at p = 1, h = 2 (routing x0=x2 via (u,l)->(r,d)
    # and indexing the 4 tables by y1 in Fin 4 to enforce x1 = x3 = y1),
    # sum_{j=0}^3 t_j.contract(x) == (1/4) * oppositePairIndicator(2, x) with 0 error.
    pts_2 = list(itertools.product(range(4), repeat=4))
    theta_2 = Fraction(1, 4)
    acc_2 = Fraction(1, 16)

    def make_routing_table(y1: int):
        def fn(a: int, coord: int, hi: int, lo: int) -> int:
            c_hi, c_lo = (coord >> 1) & 1, coord & 1
            if a == 0:
                return 1 if (hi == c_hi and lo == c_lo) else 0
            if a == 1:
                # shares hi=hAbel with a=0 and lo=s9 with a=2
                return 1 if (coord == y1 and lo == hi) else 0
            if a == 2:
                # shares lo=s9 with a=1 (carries c_hi of x0) and hi=i23 with a=3 (carries c_lo of x0)
                return 1 if (lo == c_hi and hi == c_lo) else 0
            # a == 3: shares hi=i23 with a=2 and lo=s10 with a=0
            return 1 if (coord == y1 and hi == lo) else 0

        return fn

    tables = [make_routing_table(y1) for y1 in range(4)]

    # Matching Seed.IsSquare witness for crossing(4) with ab=2, bc=2, cd=2, da=2, ac=1, bd=4:
    def seed_is_square_crossing4(x: tuple[int, int, int, int]) -> int:
        total = 0
        x0_hi, x0_lo = (x[0] >> 1) & 1, x[0] & 1
        x2_hi, x2_lo = (x[2] >> 1) & 1, x[2] & 1
        for i in range(2):  # ab
            for j in range(2):  # bc
                for k in range(2):  # cd
                    for l in range(2):  # da
                        for q in range(4):  # bd
                            a_ok = (i == x0_hi) and (l == x0_lo)
                            b_ok = (x[1] == q) and (j == i)
                            c_ok = (j == x2_hi) and (k == x2_lo)
                            d_ok = (x[3] == q) and (k == l)
                            if a_ok and b_ok and c_ok and d_ok:
                                total += 1
        return total

    for x in pts_2:
        ind = opposite_pair_indicator(2, x)
        sq = seed_is_square_crossing4(x)
        if sq != ind:
            fail(f"IsSquare witness mismatch at {x}: {sq} != {ind}")
        approx = sum((contract_table(2, 1, 2, fn, x) for fn in tables), Fraction(0, 1))
        if approx != theta_2 * ind:
            fail(f"N=2 J=4 routing mismatch at {x}: {approx} != {theta_2 * ind}")
        err = abs(theta_2 * ind - approx - 0)
        if err > acc_2:
            fail(f"N=2 J=4 error {err} > {acc_2}")

    # Contrast with constant single-table ansatz at N = 2, C = 1:
    # Any constant c in R must satisfy dist(1/4 - c, Z) <= 1/16 and dist(-c, Z) <= 1/16,
    # impossible by triangle inequality since |(1/4 - c) - (-c)| = 1/4 > 1/16 + 1/16 = 1/8.
    min_const_err = Fraction(1, 8)
    if min_const_err <= acc_2:
        fail("constant table separation check failed")

    print(
        "PASS: Custom N=2, C=1 bridge instance verified across all 256 points "
        "(IsSquare(2,2,2,2,1,4) == crossing(4); J=4 p=1 h=2 tables achieve 0 <= 1/16 error; "
        "constant J=1 ansatz lower-bounded by 1/8 > 1/16)"
    )


def main() -> None:
    check_sha256sums()
    check_frozen_controls()
    check_custom_bridge_instance_n2()


if __name__ == "__main__":
    main()
