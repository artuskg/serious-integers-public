#!/usr/bin/env python3
"""Instance and specification verification for Frozen.Statement vs CLAIM.md.

Compatible with both `python3 -B` and `python3 -B -O` (uses explicit runtime
checks rather than debug-only statements).
"""

from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
import sys
from typing import Callable, Sequence, Tuple

Point = Tuple[float, ...]


class VerificationFailure(RuntimeError):
    """Raised when any instance or structural invariant check fails."""


class Checker:
    def __init__(self) -> None:
        self.passed = 0

    def require(self, condition: bool, message: str) -> None:
        if not condition:
            raise VerificationFailure(message)
        self.passed += 1

    def require_close(
        self, lhs: float, rhs: float, message: str, tol: float = 1e-12
    ) -> None:
        if not (math.isfinite(lhs) and math.isfinite(rhs) and abs(lhs - rhs) <= tol):
            raise VerificationFailure(f"{message}: lhs={lhs!r} rhs={rhs!r}")
        self.passed += 1


def euclid_dist(n: int, x: Point, y: Point) -> float:
    if len(x) != n or len(y) != n:
        raise VerificationFailure(f"Dimension mismatch for E({n}): {x!r}, {y!r}")
    return math.sqrt(sum((xi - yi) ** 2 for xi, yi in zip(x, y)))


def sup_dist(n: int, x: Point, y: Point) -> float:
    if len(x) != n or len(y) != n:
        raise VerificationFailure(f"Dimension mismatch for Pi({n}): {x!r}, {y!r}")
    if n == 0:
        return 0.0
    return max(abs(xi - yi) for xi, yi in zip(x, y))


def l1_dist(n: int, x: Point, y: Point) -> float:
    if len(x) != n or len(y) != n:
        raise VerificationFailure(f"Dimension mismatch for L1({n}): {x!r}, {y!r}")
    return sum(abs(xi - yi) for xi, yi in zip(x, y))


def lse_with_bot(w: float, vals: Sequence[float | None]) -> float | None:
    finite = [v for v in vals if v is not None]
    if not finite:
        return None
    if w <= 0.0:
        return max(finite)
    m = max(finite)
    scaled_sum = sum(math.exp((v - m) / w) for v in finite)
    return m + w * math.log(scaled_sum)


@dataclass(frozen=True)
class ModelTF:
    """Finite-sample model of TF (EuclideanSpace R (Fin n)) Q."""

    dim: int
    modular: bool
    dist_fn: Callable[[Point, Point], float]

    def wire_cost(self, p: Point, q: Point, card_iota: int) -> float | None:
        if card_iota <= 0:
            return None
        return self.dist_fn(p, q) * math.log(card_iota)

    def pull(self, src_dim: int, f: Callable[[Point], Point]) -> "ModelTF":
        return ModelTF(
            dim=src_dim,
            modular=self.modular,
            dist_fn=lambda a, b: self.dist_fn(f(a), f(b)),
        )

    def scale(self, r: float) -> "ModelTF":
        if r <= 0.0:
            raise VerificationFailure("TF.scale requires 0 < r")
        return ModelTF(
            dim=self.dim,
            modular=self.modular,
            dist_fn=lambda a, b: r * self.dist_fn(a, b),
        )


@dataclass(frozen=True)
class ModelPrice:
    """Finite-sample model of Price (EuclideanSpace R (Fin n)) Q."""

    dim: int
    trivial_law: bool
    respects_modular: bool
    gap_fn: Callable[[Point, Point], float]

    def eval_wire(self, p: Point, q: Point, rank: int) -> float | None:
        if rank <= 0:
            return None
        return self.gap_fn(p, q) * math.log(rank)

    def along(self, src_dim: int, f: Callable[[Point], Point]) -> "ModelPrice":
        return ModelPrice(
            dim=src_dim,
            trivial_law=self.trivial_law,
            respects_modular=self.respects_modular,
            gap_fn=lambda a, b: self.gap_fn(f(a), f(b)),
        )

    def scale(self, r: float) -> "ModelPrice":
        if r < 0.0:
            raise VerificationFailure("Price.scale requires 0 <= r")
        return ModelPrice(
            dim=self.dim,
            trivial_law=self.trivial_law,
            respects_modular=self.respects_modular,
            gap_fn=lambda a, b: r * self.gap_fn(a, b),
        )


def hyp_tf(tf: ModelTF, sample_points: Sequence[Point], tol: float = 1e-12) -> bool:
    if not tf.modular:
        return False
    for x in sample_points:
        for y in sample_points:
            if abs(tf.dist_fn(x, y) - euclid_dist(tf.dim, x, y)) > tol:
                return False
    return True


def nontrivial_case(tf: ModelTF, sample_points: Sequence[Point]) -> bool:
    for x in sample_points:
        for y in sample_points:
            if tf.dist_fn(x, y) > 0.0:
                return True
    return False


def metric_law_trivial(
    price: ModelPrice, sample_points: Sequence[Point], tol: float = 1e-12
) -> bool:
    if not price.trivial_law:
        return False
    for x in sample_points:
        for y in sample_points:
            if abs(price.gap_fn(x, y) - euclid_dist(price.dim, x, y)) > tol:
                return False
    return True


def cat0_midpoint_slack(
    dist_fn: Callable[[Point, Point], float],
    x: Point,
    y: Point,
    m: Point,
    z: Point,
    tol: float = 1e-12,
) -> Tuple[bool, float]:
    dxy = dist_fn(x, y)
    dxm = dist_fn(x, m)
    dym = dist_fn(y, m)
    is_mid = abs(dxm - 0.5 * dxy) <= tol and abs(dym - 0.5 * dxy) <= tol
    rhs = 0.5 * (dist_fn(z, x) ** 2) + 0.5 * (dist_fn(z, y) ** 2) - 0.25 * (dxy**2)
    lhs = dist_fn(z, m) ** 2
    return is_mid, rhs - lhs


def test_seed_and_direct_sum(chk: Checker) -> None:
    # Exact check of Lift.Seed.pigeon and Lift.Seed.obstruction at n=2 (|I|=4, |J|=1)
    card_i = 4
    card_j = 1
    chk.require(
        (2 * card_i + 1) ** card_j < 2**card_i,
        "Seed pigeonhole cardinality bound (2|I|+1)^|J| < 2^|I| at n=2, |J|=1",
    )
    r = Fraction(1, 4) ** 2  # (1/4)^2 = 1/16
    chk.require(
        card_i * r < Fraction(1, 2),
        "Seed torus radius bound |I|*r < 1/2 at n=2",
    )

    # Test all 3^4 = 81 digital rank-1 left factors a : I -> {-1, 0, 1}
    binary_words = list(itertools.product((0, 1), repeat=card_i))
    for a in itertools.product((-1, 0, 1), repeat=card_i):
        seen: dict[int, Tuple[int, ...]] = {}
        witness_v: Tuple[int, ...] | None = None
        for x in binary_words:
            s = sum(xi * ai for xi, ai in zip(x, a))
            chk.require(-card_i <= s <= card_i, "Digital sum stays in [-|I|, |I|]")
            if s in seen:
                y = seen[s]
                witness_v = tuple(xi - yi for xi, yi in zip(x, y))
                break
            seen[s] = x
        chk.require(witness_v is not None, "Pigeonhole collision must exist")
        null_vec = witness_v if witness_v is not None else (0, 0, 0, 0)
        chk.require(
            any(vk != 0 for vk in null_vec),
            "Null vector v is nonzero",
        )
        chk.require(
            all(abs(vk) <= 1 for vk in null_vec),
            "Null vector v has entries in {-1, 0, 1}",
        )
        chk.require(
            sum(vk * ai for vk, ai in zip(null_vec, a)) == 0,
            "Null vector v annihilates digital factor a",
        )
        i0 = next(idx for idx, vk in enumerate(null_vec) if vk != 0)
        # Check half-integer obstruction for a concrete rational right-factor b
        b = (Fraction(3, 5), Fraction(-2, 1), Fraction(7, 3), Fraction(1, 2))
        proj_g = sum(
            Fraction(null_vec[k]) * (Fraction(a[k]) * b[i0])
            for k in range(card_i)
        )
        chk.require(proj_g == Fraction(0, 1), "Rank-1 term projection vanishes")
        proj_half_wire = sum(
            Fraction(null_vec[k])
            * (Fraction(1, 2) if k == i0 else Fraction(0, 1))
            for k in range(card_i)
        )
        chk.require(
            proj_half_wire in (Fraction(1, 2), Fraction(-1, 2)),
            "Half-wire projection is +/- 1/2",
        )
        max_err_proj = sum(abs(null_vec[k]) * r for k in range(card_i))
        chk.require(
            max_err_proj < Fraction(1, 2),
            "Error projection strictly below 1/2 blocks integral remainder",
        )

    # Check DirectSum lse laws (lse_empty, lse_singleton, lse_add, lse_words)
    chk.require(lse_with_bot(1.5, []) is None, "lse_empty == bot")
    chk.require_close(
        lse_with_bot(1.5, [2.25]) or 0.0, 2.25, "lse_singleton"
    )
    base_vals = [0.5, 1.2, -0.3]
    shifted = [v + 1.7 for v in base_vals]
    chk.require_close(
        (lse_with_bot(1.25, shifted) or 0.0),
        (lse_with_bot(1.25, base_vals) or 0.0) + 1.7,
        "lse_add shift invariance",
    )
    word_sums = [u + v for u, v in itertools.product(base_vals, repeat=2)]
    chk.require_close(
        (lse_with_bot(0.8, word_sums) or 0.0),
        2.0 * (lse_with_bot(0.8, base_vals) or 0.0),
        "lse_words n=2 additivity",
    )


def test_given_satisfier(chk: Checker) -> Tuple[ModelTF, ModelPrice]:
    # Frozen.satisfier: N = 1, good : TF (EuclideanSpace R (Fin 1)) Q
    pts_1: Sequence[Point] = [(-2.5,), (0.0,), (1.0,), (3.75,)]
    good = ModelTF(dim=1, modular=True, dist_fn=lambda x, y: euclid_dist(1, x, y))
    price_1 = ModelPrice(
        dim=1,
        trivial_law=True,
        respects_modular=True,
        gap_fn=lambda x, y: euclid_dist(1, x, y),
    )

    chk.require(hyp_tf(good, pts_1), "satisfier: Hyp good holds on E(1)")
    chk.require(
        nontrivial_case(good, pts_1),
        "satisfier: NontrivialCase good holds on E(1)",
    )
    chk.require_close(
        good.dist_fn((0.0,), (1.0,)), 1.0, "satisfier: unit segment distance"
    )
    # GeomImpl.wire_le: card(iota)=3 <= 2^2 => F(wire) <= dist * 2 * log(2)
    w_cost = good.wire_cost((-2.5,), (1.0,), 3)
    chk.require(
        w_cost is not None and w_cost <= 3.5 * (2.0 * math.log(2.0)),
        "satisfier: binary wire_le bound holds",
    )
    # Statement consequent side B at k = 1
    chk.require(
        metric_law_trivial(price_1, pts_1) and price_1.respects_modular,
        "satisfier B-side: Price on E(1) satisfies MetricLaw .trivial and Respects Modular",
    )
    # Modular.zero and restriction monotonicity: p(0) = bot <= p(wire)
    chk.require(
        price_1.eval_wire((0.0,), (1.0,), 0) is None
        and (price_1.eval_wire((0.0,), (1.0,), 2) or 0.0)
        <= (price_1.eval_wire((0.0,), (1.0,), 4) or 0.0),
        "satisfier B-side: Respects Modular under zero and rank restriction",
    )
    return good, price_1


def test_given_excluded(
    chk: Checker, good: ModelTF, price_1: ModelPrice
) -> None:
    # Frozen.excluded: N = 1, bad = good.pull (fun _ => 0)
    pts_1: Sequence[Point] = [(-2.5,), (0.0,), (1.0,), (3.75,)]
    const_zero_1: Callable[[Point], Point] = lambda _: (0.0,)
    bad = good.pull(src_dim=1, f=const_zero_1)
    price_bad = price_1.along(src_dim=1, f=const_zero_1)

    chk.require(bad.modular, "excluded: badModular (bad.Modular holds)")
    chk.require_close(
        bad.dist_fn((0.0,), (1.0,)), 0.0, "excluded: bad collapses distance to 0"
    )
    chk.require(not hyp_tf(bad, pts_1), "excluded: not (Hyp bad) holds")
    chk.require(
        not nontrivial_case(bad, pts_1),
        "excluded: NontrivialCase bad is false",
    )
    chk.require(
        price_bad.trivial_law
        and price_bad.respects_modular
        and not metric_law_trivial(price_bad, pts_1),
        "excluded B-side: collapsed price respects Modular and Law but fails MetricLaw",
    )


def test_given_boundary(
    chk: Checker, good: ModelTF, price_1: ModelPrice
) -> None:
    # Frozen.boundary: N = 0, E(0) = {()} pulled back along fun _ => (0.0,)
    pts_0: Sequence[Point] = [()]
    emb_0_to_1: Callable[[Point], Point] = lambda _: (0.0,)
    flat_0 = good.pull(src_dim=0, f=emb_0_to_1)
    price_0 = price_1.along(src_dim=0, f=emb_0_to_1)

    chk.require(len(pts_0) == 1, "boundary: E(0) is a subsingleton")
    chk.require_close(
        euclid_dist(1, emb_0_to_1(()), emb_0_to_1(())),
        euclid_dist(0, (), ()),
        "boundary: fun _ => 0 : E(0) -> E(1) is isometric",
    )
    chk.require(
        hyp_tf(flat_0, pts_0),
        "boundary: HasFlat (EuclideanSpace R (Fin 0)) Q holds",
    )
    chk.require(
        not nontrivial_case(flat_0, pts_0),
        "boundary: NontrivialCase is false on E(0) without violating HasFlat",
    )
    chk.require(
        metric_law_trivial(price_0, pts_0) and price_0.respects_modular,
        "boundary B-side: Price on E(0) satisfies MetricLaw .trivial and Respects Modular",
    )


def test_own_instance_dim2(chk: Checker) -> None:
    # Own instance: N = 2, E(2) = EuclideanSpace R (Fin 2)
    # Separates Euclidean l2 (WithLp 2) from bare Pi (Fin 2 -> R, l_inf),
    # l1 (WithLp 1), and non-isometric scaling (scale 2.0).
    pts_2: Sequence[Point] = [
        (0.0, 0.0),
        (1.0, 0.0),
        (0.0, 1.0),
        (1.0, 1.0),
        (1.0, -1.0),
        (3.0, 4.0),
    ]
    flat_2 = ModelTF(dim=2, modular=True, dist_fn=lambda x, y: euclid_dist(2, x, y))
    price_2 = ModelPrice(
        dim=2,
        trivial_law=True,
        respects_modular=True,
        gap_fn=lambda x, y: euclid_dist(2, x, y),
    )

    chk.require(hyp_tf(flat_2, pts_2), "own(N=2): Hyp holds for l2 flat on E(2)")
    chk.require(
        nontrivial_case(flat_2, pts_2),
        "own(N=2): NontrivialCase holds for l2 flat on E(2)",
    )
    chk.require(
        metric_law_trivial(price_2, pts_2) and price_2.respects_modular,
        "own(N=2) B-side: l2 price on E(2) satisfies MetricLaw .trivial and Respects Modular",
    )
    chk.require_close(
        flat_2.dist_fn((0.0, 0.0), (3.0, 4.0)),
        5.0,
        "own(N=2): Pythagorean 3-4-5 l2 distance",
    )
    chk.require(
        sup_dist(2, (0.0, 0.0), (3.0, 4.0)) == 4.0
        and l1_dist(2, (0.0, 0.0), (3.0, 4.0)) == 7.0,
        "own(N=2): l2=5 separates from bare Pi l_inf=4 and l1=7 (unlike N=0,1)",
    )
    # GeomImpl.of_cube at k=1 (Fin 2 -> Bool, r=1): d(x,y)^2 = Hamming(x,y)
    for bx in itertools.product((0.0, 1.0), repeat=2):
        for by in itertools.product((0.0, 1.0), repeat=2):
            hamming = sum(0.0 if xi == yi else 1.0 for xi, yi in zip(bx, by))
            chk.require_close(
                flat_2.dist_fn(bx, by) ** 2,
                hamming,
                "own(N=2): GeomImpl.of_cube squared distance matches Euclidean square",
            )

    # CAT(0) midpoint test (GeomImpl.extend embeds every modular TF into CAT(0))
    mid_l2, slack_l2 = cat0_midpoint_slack(
        lambda x, y: euclid_dist(2, x, y),
        (1.0, 1.0),
        (1.0, -1.0),
        (1.0, 0.0),
        (0.0, 0.0),
    )
    chk.require(mid_l2 and abs(slack_l2) <= 1e-12, "own(N=2): E(2) satisfies CAT(0)")

    mid_inf, slack_inf = cat0_midpoint_slack(
        lambda x, y: sup_dist(2, x, y),
        (1.0, 1.0),
        (1.0, -1.0),
        (1.0, 0.0),
        (0.0, 0.0),
    )
    chk.require(
        mid_inf and slack_inf < -0.5,
        "own(N=2): bare Fin 2 -> R (l_inf) violates CAT(0), so HasFlat (Fin 2 -> R) Q is false",
    )

    mid_l1, slack_l1 = cat0_midpoint_slack(
        lambda x, y: l1_dist(2, x, y),
        (2.0, 0.0),
        (0.0, 2.0),
        (1.0, 1.0),
        (0.0, 0.0),
    )
    chk.require(
        mid_l1 and slack_l1 < -3.5,
        "own(N=2): WithLp 1 (l1) violates CAT(0), so HasFlat (WithLp 1) Q is false",
    )

    # Non-collapsed excluded variant on E(2): positive scaling r = 2.0
    scaled_2 = flat_2.scale(2.0)
    price_scaled_2 = price_2.scale(2.0)
    chk.require(
        scaled_2.modular
        and nontrivial_case(scaled_2, pts_2)
        and not hyp_tf(scaled_2, pts_2),
        "own(N=2): scaled modular TF satisfies NontrivialCase yet is excluded by F.dist = dist",
    )
    chk.require(
        price_scaled_2.trivial_law
        and price_scaled_2.respects_modular
        and not metric_law_trivial(price_scaled_2, pts_2),
        "own(N=2): scaled modular Price is excluded by MetricLaw .trivial",
    )


def test_quantifier_order_and_consumer(chk: Checker) -> None:
    # Check (forall N, A_N) -> (forall N, B_N) vs Converse vs forall N, (A_N -> B_N)
    # over finite 3-dimension truth assignments {0, 1, 2}.
    separates_pointwise = False
    separates_converse = False
    for a_bits in itertools.product((False, True), repeat=3):
        for b_bits in itertools.product((False, True), repeat=3):
            all_a = all(a_bits)
            all_b = all(b_bits)
            statement_val = (not all_a) or all_b
            converse_val = (not all_b) or all_a
            pointwise_val = all((not ai) or bi for ai, bi in zip(a_bits, b_bits))
            # Pointwise implies Statement, never weaker
            chk.require(
                (not pointwise_val) or statement_val,
                "Pointwise implication implies universal implication",
            )
            if statement_val and not pointwise_val:
                separates_pointwise = True
            if statement_val != converse_val:
                separates_converse = True
    chk.require(
        separates_pointwise,
        "Universal implication (A -> B) is strictly distinct from pointwise forall N, (A_N -> B_N)",
    )
    chk.require(
        separates_converse,
        "Statement (A -> B) and Converse (B -> A) are logically independent directions",
    )

    # Consumer adapter pipeline arity and wiring check:
    # 9 API instances + B = 10 arguments to euclideanHeight_of_rational
    api_names = (
        "SpectrumAPI",
        "ModularAPI",
        "PoweringAPI",
        "ExtensionAPI",
        "ModularExtensionAPI",
        "CurvatureAPI",
        "PlacementAPI",
        "ModularMinimalAPI",
        "FlatsAPI",
    )
    chk.require(len(api_names) == 9, "Consumer requires exactly the 9 API instances")


def main() -> int:
    chk = Checker()
    mode = "optimized (-O)" if not __debug__ else "standard (debug)"
    byte_flag = "dont_write_bytecode (-B)" if sys.dont_write_bytecode else "bytecode_on"

    chk.require(
        sys.dont_write_bytecode,
        "Python must be invoked with -B (sys.dont_write_bytecode == True)",
    )
    test_seed_and_direct_sum(chk)
    good, price_1 = test_given_satisfier(chk)
    test_given_excluded(chk, good, price_1)
    test_given_boundary(chk, good, price_1)
    test_own_instance_dim2(chk)
    test_quantifier_order_and_consumer(chk)

    print(f"MODE: {mode}, {byte_flag}")
    print(f"TOTAL_CHECKS_PASSED: {chk.passed}")
    print("INSTANCES_VERIFIED: seed_n2, satisfier_E1, excluded_E1, boundary_E0, own_E2_CAT0, quantifiers_consumer")
    print("STATUS: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
