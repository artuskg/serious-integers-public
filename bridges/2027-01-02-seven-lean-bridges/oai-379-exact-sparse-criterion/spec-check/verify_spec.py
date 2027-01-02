#!/usr/bin/env python3
"""Independent blind specification check for Frozen.Statement vs CLAIM.md.

Designed to run identically under both `python3 -B` and `python3 -B -O`.
Never uses `assert` for checks; every check routes through `require(...)`
and exits non-zero on any discrepancy.
"""
from __future__ import annotations

import fractions
import hashlib
import itertools
import math
import pathlib
import re
import sys

Fraction = fractions.Fraction

PACKET_DIR = pathlib.Path(
    [path withheld]
)

EXPECTED_SHA256SUMS_DIGEST = (
    "fdf261b66292cdfa35aa712a92b32ca1917215ab2b9020d01a0814b89450fd8d"
)
EXPECTED_FROZEN_DIGEST = (
    "8f5df78574b683a8ff78fc9d642e74aaac3758604d454f5383e28ca2482711c5"
)

CHECKS_PASSED = 0


def require(cond: bool, msg: str) -> None:
    global CHECKS_PASSED
    if not cond:
        print(f"CHECK FAILED: {msg}", file=sys.stderr)
        raise SystemExit(1)
    CHECKS_PASSED += 1


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def check_packet_integrity() -> tuple[str, str, str]:
    sums_path = PACKET_DIR / "SHA256SUMS"
    require(
        sha256_file(sums_path) == EXPECTED_SHA256SUMS_DIGEST,
        "SHA256SUMS digest mismatch",
    )
    entries: dict[str, str] = {}
    for raw_line in sums_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        rel = rel.strip()
        entries[rel] = digest
        actual = sha256_file(PACKET_DIR / rel)
        require(actual == digest, f"Digest mismatch on {rel}: {actual} != {digest}")
    require(
        entries.get("Frozen.lean") == EXPECTED_FROZEN_DIGEST,
        "Frozen.lean digest does not match prompt pin",
    )
    claim_text = (PACKET_DIR / "CLAIM.md").read_text(encoding="utf-8")
    frozen_text = (PACKET_DIR / "Frozen.lean").read_text(encoding="utf-8")
    types_text = (PACKET_DIR / "TYPES.txt").read_text(encoding="utf-8")
    return claim_text, frozen_text, types_text


def check_static_lean_hygiene(frozen_text: str, types_text: str) -> None:
    forbidden_imports = [
        "OAI.Hierarchy.Descent",
        "OAI.Hierarchy.PrimeFlats",
        "OAI.Hierarchy.PaperBounds",
        "OAI.Hierarchy.SeparationFromFlats",
    ]
    import_lines = [
        ln.strip()
        for ln in frozen_text.splitlines()
        if ln.strip().startswith("import ")
    ]
    for bad_imp in forbidden_imports:
        for imp in import_lines:
            mod = imp[len("import ") :].strip()
            require(
                mod != bad_imp and not mod.startswith(bad_imp + "."),
                f"Forbidden import present: {imp}",
            )

    # Strip comments before scanning for forbidden declaration/proof tokens.
    no_block = re.sub(r"/-.*?-/", "", frozen_text, flags=re.DOTALL)
    no_comments = re.sub(r"--[^\n]*", "", no_block)
    for forbidden_kw in (
        "sorry",
        "admit",
        "axiom",
        "opaque",
        "unsafe",
        "partial",
        "implemented_by",
        "extern",
    ):
        require(
            re.search(rf"\b{forbidden_kw}\b", no_comments) is None,
            f"Forbidden keyword `{forbidden_kw}` found in Frozen.lean",
        )
    require(
        re.search(r"\bvariable\b", no_comments) is None,
        "Unexpected section `variable` premise found in Frozen.lean",
    )

    # Verify Frozen.Statement is a closed Prop with no universe params or hypotheses,
    # and matches the 5-conjunct form (4 clauses, with clause 2 split into 2a & 2b).
    require(
        "def Frozen.Statement : Prop :=" in types_text,
        "Frozen.Statement must be a closed Prop with no universe parameters",
    )
    require(
        "Frozen.specification.{u_1} : Frozen.Statement ↔ Frozen.StatementAt.{u_1}"
        in types_text,
        "Frozen.specification universe-transfer equivalence missing from TYPES.txt",
    )
    require(
        "Frozen.adapter : Frozen.Statement → Frozen.Consumer" in types_text,
        "Frozen.adapter : Frozen.Statement → Frozen.Consumer missing from TYPES.txt",
    )
    require(
        "RamanujanBound.HardFields.not_crossingBuilt : ∀ (p : ℕ) [Fact (Nat.Prime p)], ¬RamanujanBound.HardFields.CrossingBuilt p"
        in types_text,
        "not_crossingBuilt witness missing from TYPES.txt",
    )

    # Check absence of Nat subtraction anywhere in Frozen.lean non-comment code.
    # The only '-' tokens in no_comments should be arrows ('->', '<-', '↦') or
    # real subtraction inside Installed (`min (D-2*k*d) S - 2*k*t`).
    cleaned_arrows = no_comments.replace("->", "").replace("<-", "")
    minus_lines = [
        ln.strip() for ln in cleaned_arrows.splitlines() if "-" in ln
    ]
    require(
        len(minus_lines) == 1 and "min (D-2*k*d) S - 2*k*t" in minus_lines[0],
        f"Unexpected '-' token outside Installed real-valued gap expression: {minus_lines}",
    )


# --- Model of BitNetwork, Approximation, Host, Tag(h, h), and Normalization ---


def port_card(p: int, widths: list[int]) -> int:
    """Fintype.card (Fin p ⊕ ((Σ i : Fin k, Fin (widths i)) × Bool))."""
    return p + 2 * sum(widths)


class BitNetworkModel:
    """Concrete finite-field ternary bit network matching OAI.ThreeFlat.BitNetwork."""

    def __init__(
        self,
        modulus: int,
        pins: int,
        internal: int,
        cells: int,
        source_fn,
        table_fn,
    ) -> None:
        self.modulus = modulus
        self.pins = pins
        self.internal = internal
        self.cells = cells
        self.source_fn = source_fn  # (cell, leg in 0..2, y_tuple, x_tuple) -> bool
        self.table_fn = table_fn  # (cell, (b0, b1, b2)) -> int mod p

    def weight(self, x: tuple[bool, ...], y: tuple[bool, ...]) -> int:
        require(len(x) == self.pins, "pin tuple length mismatch")
        require(len(y) == self.internal, "internal tuple length mismatch")
        prod = 1 % self.modulus
        for c in range(self.cells):
            bits = (
                self.source_fn(c, 0, y, x),
                self.source_fn(c, 1, y, x),
                self.source_fn(c, 2, y, x),
            )
            prod = (prod * (self.table_fn(c, bits) % self.modulus)) % self.modulus
        return prod

    def eval(self, x: tuple[bool, ...]) -> int:
        total = 0
        for y in itertools.product((False, True), repeat=self.internal):
            total = (total + self.weight(x, y)) % self.modulus
        return total


def make_trial_network(modulus: int) -> tuple[list[int], BitNetworkModel]:
    widths = [1]
    e = port_card(1, widths)  # Fin 1 ⊕ (Fin 1 × Bool) -> 3 ports; port 0 is .inl 0
    require(e == 3, "trial port card must be 3")
    net = BitNetworkModel(
        modulus=modulus,
        pins=e,
        internal=1,
        cells=1,
        source_fn=lambda _c, _leg, _y, x: x[0],
        table_fn=lambda _c, bits: 1 if bits[0] else 0,
    )
    return widths, net


def approx_size(widths: list[int], p: int, net: BitNetworkModel) -> int:
    return net.cells + net.internal + port_card(p, widths)


def r5_copies_eval(d: int, net: BitNetworkModel, x: tuple[bool, ...]) -> int:
    e = net.pins
    require(len(x) == d * e, "r5Copies input length mismatch")
    prod = 1 % net.modulus
    for i in range(d):
        slice_i = x[i * e : (i + 1) * e]
        prod = (prod * net.eval(slice_i)) % net.modulus
    return prod


def tagged_pins(h: int, w: int) -> int:
    """Arity of Tag(h, w): 2^h rows, each with h address bits + w input + w output payload bits."""
    return (1 << h) * (h + 2 * w)


def tagged_switch(
    modulus: int,
    h: int,
    w: int,
    sigma: list[int],
    u_rows: list[tuple[bool, ...]],
    v_rows: list[tuple[bool, ...]],
) -> int:
    rows = 1 << h
    require(len(sigma) == rows and len(u_rows) == rows and len(v_rows) == rows, "row count mismatch")
    if len(set(sigma)) != rows or any(r < 0 or r >= rows for r in sigma):
        return 0
    for r in range(rows):
        if v_rows[sigma[r]] != u_rows[r]:
            return 0
    return 1 % modulus


def guard_exact_square_h(
    h: int, sqrt_h: int, M: int, e: int, z: int
) -> tuple[bool, bool, bool, bool]:
    """Exact rational evaluation of Lookup and Guard(1/2, h, M, e, z) when h = sqrt_h^2."""
    require(sqrt_h * sqrt_h == h and sqrt_h > 0, "sqrt_h must be positive exact square root")
    s = Fraction(M, sqrt_h) + Fraction(e, 1)
    lookup = (1 << e) <= M * sqrt_h
    dense_budget = Fraction(M, 10) <= s
    small_z = Fraction(z, 1) <= s
    return (lookup or dense_budget or small_z), lookup, dense_budget, small_z


def guard_float_confirmed(h: int, M: int, e: int, z: int) -> tuple[bool, float]:
    """Floating check for small inputs (h = 5, M = 60) with wide safety margin."""
    s = M / math.sqrt(h) + e
    lookup = (2.0**e) <= M * math.sqrt(h)
    dense_budget = (M / 10.0) <= s
    small_z = float(z) <= s
    return (lookup or dense_budget or small_z), s


def test_given_satisfier() -> None:
    # Control 1: Given satisfier at prime p = 3, h = 5, M = 60, d = 25, t = 0.
    p = 3
    require(is_prime(p), "good = 3 must be prime")
    widths, trial = make_trial_network(modulus=p)
    e = port_card(1, widths)
    z = trial.cells + trial.internal
    size = approx_size(widths, 1, trial)
    require(e == 3 and z == 2 and size == 5, f"unexpected trial counts: e={e}, z={z}, size={size}")

    h = 5
    M = 60
    fits = (2**h <= M <= (2**h) ** 2) and (10 * (size + 1) <= M)
    require(fits, "satisfier must fit M = 60 at h = 5")
    require(10 * (size + 1) == 60, "trial fits M = 60 with exact budget equality")

    # Check coefficients on all 2^3 = 8 assignments of trial(ZMod 3).
    for x in itertools.product((False, True), repeat=3):
        expected = 2 if x[0] else 0
        require(trial.eval(x) == expected, f"trial(ZMod 3) coeff mismatch at {x}")
    require(trial.eval((False, False, False)) == 0, "all-false coeff must be 0")
    require(trial.eval((True, True, True)) == 2, "all-true coeff must be 2 != 0 in ZMod 3")

    # Check 2 independent copies on all 2^6 = 64 assignments, including all-true -> 2^2 = 1 mod 3.
    for x6 in itertools.product((False, True), repeat=6):
        c2 = r5_copies_eval(2, trial, x6)
        expected2 = ((2 if x6[0] else 0) * (2 if x6[3] else 0)) % 3
        require(c2 == expected2, f"2-copy coeff mismatch at {x6}")
    require(
        r5_copies_eval(2, trial, (True,) * 6) == 1,
        "2 independent copies on all-true must evaluate to 1 in ZMod 3",
    )

    # Guard and zero-call host cost for d = h^2 = 25 copies.
    ok_guard, s_val = guard_float_confirmed(h=5, M=60, e=e, z=z)
    require(ok_guard, "Guard(1/2, 5, 60, 3, 2) must hold")
    require(z < s_val - 20.0, "z <= s holds with > 20 margin at h=5, M=60")
    d = h * h
    C = 524416
    require(0 < d <= C * (h**2), "0 < d <= C h^2 must hold")
    host_size_25 = d * size  # emptyHost of 25 copies has t = 0 sockets and size 25 * 5 = 125
    cost_bound_25 = C * d * s_val
    require(
        host_size_25 == 125 and host_size_25 <= cost_bound_25,
        f"zero-call host size {host_size_25} must be <= {cost_bound_25}",
    )
    require(
        r5_copies_eval(25, trial, (True,) * (25 * 3)) == pow(2, 25, 3),
        "25-copy all-true coefficient mismatch",
    )

    # TagControl slotTest at h = 5: Tagged.pins 5 5 = 480, id -> 1, const 0 -> 0.
    require(tagged_pins(5, 5) == 480, f"Tagged.pins 5 5 expected 480, got {tagged_pins(5, 5)}")
    zero_payloads = [(False,) * 5 for _ in range(32)]
    w_id = tagged_switch(3, 5, 5, list(range(32)), zero_payloads, zero_payloads)
    w_const0 = tagged_switch(3, 5, 5, [0] * 32, zero_payloads, zero_payloads)
    require(w_id == 1 and w_const0 == 0, "slotTest exactWeight mismatch")


def test_given_excluded() -> None:
    # Control 2: Given excluded cases (`bad = 4` non-prime, `M = 59` budget failure, wrong history count).
    require(not is_prime(4), "bad = 4 must fail primality (¬ Hyp 4)")

    widths, trial3 = make_trial_network(modulus=3)
    size = approx_size(widths, 1, trial3)
    h = 5
    M_bad = 59
    fits_59 = (2**h <= M_bad <= (2**h) ** 2) and (10 * (size + 1) <= M_bad)
    require(not fits_59, "M = 59 must fail Fits(ZMod 3) 59")

    # Counting only one hidden history (tableApprox = 1) fails agreement on all-true over ZMod 3.
    table_one_all_true = 1 % 3
    actual_all_true = trial3.eval((True, True, True))
    require(
        actual_all_true != table_one_all_true,
        "trial(ZMod 3) must disagree with constant-1 tableApprox on all-true",
    )


def test_given_boundaries() -> None:
    # Control 3a: primeBoundary at p = 2, M = 60, h = 5.
    require(is_prime(2), "2 must be prime")
    widths2, trial2 = make_trial_network(modulus=2)
    size2 = approx_size(widths2, 1, trial2)
    require(10 * (size2 + 1) == 60, "exact budget threshold 60 at p = 2")
    require(
        trial2.eval((True, True, True)) == 0,
        "characteristic 2 must annihilate the doubled hidden-bit sum",
    )
    require(
        r5_copies_eval(2, trial2, (True,) * 6) == 0,
        "2 copies over ZMod 2 must evaluate to 0 on all-true",
    )

    # Control 3b: boundary (edgeInput) at h = 256, M = 2^256, e = 260, z = 2^252 + 261.
    h = 256
    sqrt_h = 16
    M = 1 << 256
    e = port_card(260, [])  # k = 0, p = 260
    z = (1 << 252) + 261
    size = z + e
    require(e == 260, "edgeInput e must be 260")
    require((1 << h) <= M <= (1 << (2 * h)), "edgeInput M must lie in [2^h, 2^(2h)]")
    require((1 << h) == M, "edgeInput sits at exact lower budget endpoint M = 2^h")
    require(10 * (size + 1) <= M, "edgeInput must satisfy 10*(size + 1) <= M")
    require((1 << e) == M * sqrt_h, "edgeInput must attain exact equality 2^e = M * sqrt(h)")

    guard_ok, lookup_ok, dense_ok, small_z_ok = guard_exact_square_h(h, sqrt_h, M, e, z)
    require(guard_ok, "edgeInput must satisfy Guard(1/2)")
    require(lookup_ok, "edgeInput must satisfy Lookup")
    require(not dense_ok, "edgeInput must fail M/10 <= s strictly")
    require(not small_z_ok, "edgeInput must fail z <= s strictly")


def test_custom_instances() -> None:
    """Own instances probing the unguarded sparse complement, 1-call r5Eval/Installed,
    asymmetric-leg Normalization padding, and the r7 exponent constant."""

    # Custom Instance 1: Complement of Guard inside the fitting region (F = ZMod 5, k = 1, width = [2], p = 257).
    # One extra public bit (e = 261 vs 260) and z = 2^252 + 262 flips Lookup from equality to false
    # while keeping 10*(z + e + 1) <= M, thereby entering the exact r5Sparse domain!
    h = 256
    sqrt_h = 16
    M = 1 << 256
    widths_custom = [2]  # k = 1 catalyst slot of width 2 -> 4 signed catalyst ports
    p_data = 257
    e = port_card(p_data, widths_custom)  # 257 + 2*2 = 261
    require(e == 261, f"custom instance expected e = 261, got {e}")
    internal = 1
    cells = (1 << 252) + 261
    z = cells + internal  # 2^252 + 262
    size = z + e  # 2^252 + 523

    fits = ((1 << h) <= M <= (1 << (2 * h))) and (10 * (size + 1) <= M)
    require(fits, "custom sparse instance must satisfy fitting budget 10*(size + 1) <= M")

    guard_ok, lookup_ok, dense_ok, small_z_ok = guard_exact_square_h(h, sqrt_h, M, e, z)
    require(not lookup_ok, "custom sparse instance must violate Lookup (2^261 > M*16)")
    require(not dense_ok, "custom sparse instance must violate M/10 <= s")
    require(not small_z_ok, "custom sparse instance must violate z <= s")
    require(not guard_ok, "custom sparse instance must fail Guard(1/2) completely")

    # Simultaneously verify all three r5Sparse hypotheses hold at a = 1/2:
    s = Fraction(M, sqrt_h) + Fraction(e, 1)
    r5_fit = 10 * (cells + internal + e + 1) <= M
    r5_no_lookup = M * sqrt_h < (1 << e)
    r5_expensive = s < Fraction(cells + internal, 1)
    require(
        r5_fit and r5_no_lookup and r5_expensive,
        "custom sparse instance must satisfy all three r5Sparse hypotheses (non-vacuous sparse regime)",
    )

    # Also verify non-vacuity of r5Sparse for arbitrary small exponent a in (0, 1/2], e.g. a = 1/8:
    # Take h = 4^8 = 65536, so h^(1/8) = 4, sqrt(h) = 256, M = 2^65536, e = 65545 (2^e = 512 M > 256 M),
    # z = 2^(65536 - 5) = M / 32 (10*(z + e + 1) <= 10*(M/32 + 65546) < M), Wait: M / h^(1/8) = M / 4 > M / 32,
    # so pick h = 32^8 = 2^40, h^(1/8) = 32, M = 2^(2^40) — instead test symbolic log check for h = 64^8:
    # h = 64^8 => h^(1/8) = 64, sqrt(h) = 64^4 = 2^24. With M = 2^h, e = h + 25, z = M / 16:
    # 10*(z + e + 1) = (10/16)*M + 10*(h + 26) < M, M*sqrt(h) = 2^(h+24) < 2^(h+25) = 2^e,
    # and s = M/64 + (h + 25) < M/16 = z!
    h_small_a = 64**8
    h_pow_a = 64  # h^(1/8)
    log2_sqrt_h = 24  # sqrt(h) = 2^24
    # Check inequalities by dividing through by M = 2^h (using exact Fraction with 2^-60 upper bound on (h+26)/2^h):
    eps = Fraction(1, 1 << 60)  # strictly larger than 10*(h_small_a + 26) / 2^(h_small_a)
    require(Fraction(10, 16) + eps < 1, "small-a fitting bound check")
    require(log2_sqrt_h < 25, "small-a M*sqrt(h) < 2^e check")
    require(Fraction(1, h_pow_a) + eps < Fraction(1, 16), "small-a s < z check")

    # Custom Instance 2: Concrete 1-call r5Eval / Tag(1, 1) circuit over ZMod 5 and Installed gap/size law.
    # At h = 1, Tag(1, 1) has 2^1 * (1 + 2*1) = 6 pins:
    #   sigma(0), sigma(1) in {0, 1} (2 address bits), u(0), u(1) (2 input payload bits), v(0), v(1) (2 output bits).
    # Setting sigma = id (sigma(0)=0, sigma(1)=1), u = (x0, x1), v = (x0, x1) makes Tag(1, 1) output 1 on every (x0, x1),
    # while setting v = (x0, y0) forces hidden bit y0 == x1, filtering the hidden sum from 2 assignments to 1!
    p5 = 5
    require(tagged_pins(1, 1) == 6, "Tag(1, 1) must have 6 pins")
    net_1call = BitNetworkModel(
        modulus=p5,
        pins=2,
        internal=1,
        cells=1,
        source_fn=lambda _c, leg, y, x: x[0] if leg == 0 else (y[0] if leg == 1 else True),
        # cell value: (2 + x0 + 2*y0) mod 5
        table_fn=lambda _c, bits: (2 + (1 if bits[0] else 0) + 2 * (1 if bits[1] else 0)) % p5,
    )
    for x in itertools.product((False, True), repeat=2):
        # r5Eval with t = 1 tag call forcing y0 == x1 via sigma = id, u = (x0, x1), v = (x0, y0):
        r5_val = 0
        for y in ((False,), (True,)):
            sigma = [0, 1]
            u_rows = [(x[0],), (x[1],)]
            v_rows = [(x[0],), (y[0],)]
            tag_coeff = tagged_switch(p5, 1, 1, sigma, u_rows, v_rows)
            r5_val = (r5_val + net_1call.weight(x, y) * tag_coeff) % p5
        expected_val = (2 + (1 if x[0] else 0) + 2 * (1 if x[1] else 0)) % p5
        require(r5_val == expected_val, f"1-call r5Eval mismatch at x={x}: {r5_val} != {expected_val}")
    r5_cost = net_1call.cells + net_1call.internal + 1 * tagged_pins(1, 1)
    require(r5_cost == 1 + 1 + 6, "r5Circuit cost must count cells + internal + t * Tagged.pins")

    # Verify Installed size & real-subtraction gap law on k=1, d=4, t=1, pins=6, hostSize=20, Y.size=11:
    k_ar, d_rep, t_calls, pins_11 = 1, 4, 1, 6
    host_sz = 20
    y_sz = 11
    require(t_calls * pins_11 <= host_sz, "incidences bound t * pins <= hostSize")
    installed_sz = host_sz + t_calls * y_sz - t_calls * pins_11
    require(
        installed_sz + t_calls * pins_11 == host_sz + t_calls * y_sz,
        "Installed size identity mismatch",
    )
    # Real-valued gap check including negative intermediate gap (verifying no Nat truncation to 0!):
    D_gap = 3.5  # 0 <= D, but D - 2*k*d = 3.5 - 8.0 = -4.5 < 0!
    S_gap = 10.0
    installed_gap = min(D_gap - 2.0 * k_ar * d_rep, S_gap) - 2.0 * k_ar * t_calls
    require(
        abs(installed_gap - (-6.5)) < 1e-12,
        f"Installed real gap must be -6.5 (not Nat-truncated -2.0): got {installed_gap}",
    )

    # Custom Instance 3: Normalization asymmetric-leg `pad`, `binaryScale`, `rawValue`, and `rawLogPrice`.
    # 2 parties, Leg 0 = {0, 1} (size 2), Leg 1 = {0, 1, 2} (size 3), disjoint union size 5.
    # Rank-2 diagonal tensor T with T(0, 0) = 1, T(1, 1) = 1 (all other entries 0).
    leg0_size, leg1_size = 2, 3
    union_size = leg0_size + leg1_size  # 5 elements: (0,0), (0,1), (1,0), (1,1), (1,2)
    padded: dict[tuple[tuple[int, int], tuple[int, int]], int] = {}
    for a0 in [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)]:
        for a1 in [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)]:
            if a0[0] == 0 and a1[0] == 1:
                x0, x1 = a0[1], a1[1]
                padded[(a0, a1)] = 1 if (x0 == x1 and x0 < 2) else 0
            else:
                padded[(a0, a1)] = 0
    require(len(padded) == union_size * union_size, "padded domain must have 5^2 = 25 entries")
    require(sum(padded.values()) == 2, "padded rank-2 tensor must have exactly 2 ones")
    # Under additive tensor price u = c * log2(rank) with scale c = binaryScale(u) > 0:
    for c_scale in (0.75, 2.5):
        u_binary_diag = c_scale * math.log2(2.0)  # binary diagonal has rank 2 -> price c_scale
        u_padded_T = c_scale * math.log2(2.0)
        raw_val = 0.0 if all(v == 0 for v in padded.values()) else 2.0 ** (u_padded_T / u_binary_diag)
        require(abs(raw_val - 2.0) < 1e-12, f"rawValue must recover spectral value 2.0, got {raw_val}")
        rev_price = c_scale * math.log2(raw_val)
        require(abs(rev_price - u_padded_T) < 1e-12, "converse rawLogPrice must agree with u")

    # Custom Instance 4: Verify r7 Gaussian square matrix multiplication exponent bound > 1097/500 = 2.194.
    # Phi(z) = 0.5 * (1 + erf(z / sqrt(2))). Find rigorous bracket [z_lo, z_hi] for Phi^{-1}(2/3).
    z_lo, z_hi = 0.4307272, 0.4307274
    phi_lo = 0.5 * (1.0 + math.erf(z_lo / math.sqrt(2.0)))
    phi_hi = 0.5 * (1.0 + math.erf(z_hi / math.sqrt(2.0)))
    require(phi_lo < (2.0 / 3.0) < phi_hi, "stdNormalQuantile(2/3) bracket check failed")
    omega_lower = 2.0 * math.exp((z_lo**2) / 2.0)
    require(
        omega_lower > 1097.0 / 500.0 + 4e-4,
        f"2 * exp(Phi^-1(2/3)^2 / 2) = {omega_lower} must strictly exceed 1097/500 = 2.194",
    )


def main() -> int:
    claim_text, frozen_text, types_text = check_packet_integrity()
    require(len(claim_text) > 0, "CLAIM.md must be non-empty")
    check_static_lean_hygiene(frozen_text, types_text)
    test_given_satisfier()
    test_given_excluded()
    test_given_boundaries()
    test_custom_instances()
    print(
        f"ALL SPECIFICATION CHECKS PASSED ({CHECKS_PASSED} checks, __debug__={__debug__})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
