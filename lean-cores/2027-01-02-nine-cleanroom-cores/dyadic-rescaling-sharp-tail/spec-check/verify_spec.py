#!/usr/bin/env python3
"""Independent exact-rational specification check for Dyadic rescaling with a sharp omitted tail.

Executes identically under `python3 -B` and `python3 -B -O` with explicit failure raising
and an active 8000 MB memory ceiling check.
"""

from dataclasses import dataclass
from fractions import Fraction
import itertools
import os
import resource
import sys
import tracemalloc
from typing import List, Tuple

MEMORY_CAP_BYTES = 8000 * 1024 * 1024


class SpecCheckFailure(RuntimeError):
    """Raised when an explicit verification condition fails."""


@dataclass
class CheckRegistry:
    passed: int = 0
    failed: int = 0

    def require(self, condition: bool, label: str, detail: str = "") -> None:
        if not condition:
            self.failed += 1
            msg = f"[FAIL] {label}" + (f": {detail}" if detail else "")
            print(msg)
            raise SpecCheckFailure(msg)
        self.passed += 1


def configure_and_report_memory_cap() -> str:
    tracemalloc.start()
    notes: List[str] = []
    for limit_name in ("RLIMIT_AS", "RLIMIT_DATA", "RLIMIT_RSS"):
        res_id = getattr(resource, limit_name, None)
        if res_id is None:
            continue
        soft, hard = resource.getrlimit(res_id)
        target = MEMORY_CAP_BYTES if (hard == resource.RLIM_INFINITY or hard >= MEMORY_CAP_BYTES) else hard
        try:
            resource.setrlimit(res_id, (target, hard))
            notes.append(f"{limit_name}=set({target})")
        except (ValueError, OSError) as exc:
            notes.append(f"{limit_name}=kernel_declined({exc})")
    return ", ".join(notes)


def current_rss_bytes() -> int:
    raw = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform == "darwin":
        return int(raw)
    return int(raw) * 1024


def enforce_memory_cap(reg: CheckRegistry, stage: str) -> Tuple[int, int]:
    rss = current_rss_bytes()
    _, traced_peak = tracemalloc.get_traced_memory()
    reg.require(
        rss <= MEMORY_CAP_BYTES and traced_peak <= MEMORY_CAP_BYTES,
        f"memory_cap[{stage}]",
        f"rss={rss} B, traced_peak={traced_peak} B, cap={MEMORY_CAP_BYTES} B",
    )
    return rss, traced_peak


def dyadic_pow(exp: int) -> Fraction:
    if exp >= 0:
        return Fraction(1 << exp, 1)
    return Fraction(1, 1 << (-exp))


@dataclass(frozen=True)
class ScalarInstance:
    name: str
    J: int
    A: int
    w: int
    b: int
    h: Tuple[int, ...]
    v: Tuple[Fraction, ...]
    y: Fraction
    z: int


@dataclass(frozen=True)
class EvalMetrics:
    P: int
    M: int
    cutoff: int
    hyp_dims_ok: bool
    hyp_v_bound_ok: bool
    hyp_err: Fraction
    hyp_rhs: Fraction
    hyp_holds: bool
    parts: Tuple[Fraction, ...]
    post1_lhs: Fraction
    post1_rhs: Fraction
    post1_holds: bool
    post2_lhs: Fraction
    post2_rhs: Fraction
    post2_holds: bool
    post_holds: bool


def eval_claim_prose(inst: ScalarInstance) -> EvalMetrics:
    """Direct evaluation from the prose formulas in CLAIM.md."""
    if len(inst.h) != inst.J or len(inst.v) != inst.J:
        raise SpecCheckFailure(f"Length mismatch in {inst.name}")
    P = (inst.A + 1) * inst.w
    M = (inst.A + 2) * inst.w + inst.b
    cutoff = P + M

    dims_ok = (inst.w >= 1) and (0 <= inst.b <= inst.w) and (0 <= inst.J <= (1 << inst.b))
    v_cap = dyadic_pow(2 * inst.w)
    v_ok = all(abs(vj) <= v_cap for vj in inst.v)

    series_sum = sum((inst.v[j] / dyadic_pow(inst.h[j]) for j in range(inst.J)), Fraction(0, 1))
    hyp_err = abs(inst.y / dyadic_pow(P) - series_sum - Fraction(inst.z, 1))
    hyp_rhs = dyadic_pow(-2 * P)
    hyp_holds = dims_ok and v_ok and (hyp_err <= hyp_rhs)

    t_list: List[Fraction] = []
    for j in range(inst.J):
        if inst.h[j] <= cutoff:
            signed_exp = int(P) - int(inst.h[j])
            t_list.append(dyadic_pow(signed_exp) * inst.v[j])
        else:
            t_list.append(Fraction(0, 1))
    parts = tuple(t_list)

    post1_lhs = sum(
        (
            abs(dyadic_pow(P) * (inst.v[j] / dyadic_pow(inst.h[j])) - parts[j])
            for j in range(inst.J)
        ),
        Fraction(0, 1),
    )
    post1_rhs = dyadic_pow(-(inst.A * inst.w) - 1)
    post1_holds = post1_lhs <= post1_rhs

    offset_term = dyadic_pow(inst.A * inst.w) * (dyadic_pow(inst.w) * Fraction(inst.z, 1))
    post2_lhs = abs(inst.y - sum(parts, Fraction(0, 1)) - offset_term)
    post2_rhs = dyadic_pow(-(inst.A * inst.w))
    post2_holds = post2_lhs <= post2_rhs

    return EvalMetrics(
        P=P,
        M=M,
        cutoff=cutoff,
        hyp_dims_ok=dims_ok,
        hyp_v_bound_ok=v_ok,
        hyp_err=hyp_err,
        hyp_rhs=hyp_rhs,
        hyp_holds=hyp_holds,
        parts=parts,
        post1_lhs=post1_lhs,
        post1_rhs=post1_rhs,
        post1_holds=post1_holds,
        post2_lhs=post2_lhs,
        post2_rhs=post2_rhs,
        post2_holds=post2_holds,
        post_holds=(post1_holds and post2_holds),
    )


def frozen_scale(A: int, w: int) -> int:
    return (A + 1) * w


def frozen_span(A: int, w: int, b: int) -> int:
    return (A + 2) * w + b


def frozen_expo(A: int, w: int, h: int) -> int:
    return int(frozen_scale(A, w)) - int(h)


def frozen_part(A: int, w: int, b: int, h: int, v: Fraction) -> Fraction:
    if h <= frozen_scale(A, w) + frozen_span(A, w, b):
        return dyadic_pow(frozen_expo(A, w, h)) * v
    return Fraction(0, 1)


def eval_frozen_lean(inst: ScalarInstance) -> EvalMetrics:
    """Term-by-term mirror of Frozen.lean / TYPES.txt declarations."""
    sc = frozen_scale(inst.A, inst.w)
    sp = frozen_span(inst.A, inst.w, inst.b)
    cutoff = sc + sp

    dims_ok = (1 <= inst.w) and (inst.b <= inst.w) and (inst.J <= (2 ** inst.b))
    v_ok = all(abs(inst.v[j]) <= Fraction(2, 1) ** (2 * inst.w) for j in range(inst.J))

    # ((1 / 2 ^ scale A w) * y) - (sum j, v j / 2 ^ h j) - (z : R)
    term_y = (Fraction(1, 1) / (Fraction(2, 1) ** sc)) * inst.y
    term_sum = sum(
        (inst.v[j] / (Fraction(2, 1) ** inst.h[j]) for j in range(inst.J)),
        Fraction(0, 1),
    )
    hyp_err = abs((term_y - term_sum) - Fraction(inst.z, 1))
    hyp_rhs = Fraction(1, 1) / (Fraction(2, 1) ** (2 * (inst.A + 1) * inst.w))
    hyp_holds = dims_ok and v_ok and (hyp_err <= hyp_rhs)

    parts = tuple(
        frozen_part(inst.A, inst.w, inst.b, inst.h[j], inst.v[j])
        for j in range(inst.J)
    )

    post1_lhs = sum(
        (
            abs(
                (Fraction(2, 1) ** sc) * (inst.v[j] / (Fraction(2, 1) ** inst.h[j]))
                - parts[j]
            )
            for j in range(inst.J)
        ),
        Fraction(0, 1),
    )
    post1_rhs = Fraction(1, 1) / (Fraction(2, 1) ** (inst.A * inst.w + 1))
    post1_holds = post1_lhs <= post1_rhs

    int_inner = int((2 ** inst.w) * inst.z)
    offset_term = (Fraction(2, 1) ** (inst.A * inst.w)) * Fraction(int_inner, 1)
    post2_lhs = abs((inst.y - sum(parts, Fraction(0, 1))) - offset_term)
    post2_rhs = Fraction(1, 1) / (Fraction(2, 1) ** (inst.A * inst.w))
    post2_holds = post2_lhs <= post2_rhs

    return EvalMetrics(
        P=sc,
        M=sp,
        cutoff=cutoff,
        hyp_dims_ok=dims_ok,
        hyp_v_bound_ok=v_ok,
        hyp_err=hyp_err,
        hyp_rhs=hyp_rhs,
        hyp_holds=hyp_holds,
        parts=parts,
        post1_lhs=post1_lhs,
        post1_rhs=post1_rhs,
        post1_holds=post1_holds,
        post2_lhs=post2_lhs,
        post2_rhs=post2_rhs,
        post2_holds=post2_holds,
        post_holds=(post1_holds and post2_holds),
    )


def compare_claim_vs_frozen(reg: CheckRegistry, inst: ScalarInstance) -> EvalMetrics:
    c_res = eval_claim_prose(inst)
    f_res = eval_frozen_lean(inst)
    reg.require(
        c_res == f_res,
        f"claim_eq_frozen[{inst.name}]",
        f"claim={c_res} vs frozen={f_res}",
    )
    if f_res.hyp_holds:
        reg.require(
            f_res.post_holds,
            f"implication_Hyp_to_Post[{inst.name}]",
            f"Hyp held on {inst.name} but Post failed: {f_res}",
        )
    return f_res


def verify_consumer_transfer(reg: CheckRegistry) -> None:
    """Verify Square -> encode -> Code transfer across all 16 inputs at width w=1."""
    w = 1
    A = 1
    b = 1
    sc = frozen_scale(A, w)
    sp = frozen_span(A, w, b)
    cutoff = sc + sp

    # Test both a retained square (h = cutoff = 6, p = 1) and an omitted square (h = 7, p = 0)
    for sq_name, p, h_exp in (("retained_sq", 1, cutoff), ("omitted_sq", 0, cutoff + 1)):
        q = w - p
        dim_p = 1 << p
        dim_q = 1 << q
        dim_w = 1 << w

        # Deterministic SignType table taking values in {-1, 0, +1}
        def sign_table(a: int, x_val: int, i_idx: int, k_idx: int) -> int:
            code = (3 * a + 5 * x_val + 7 * i_idx + 11 * k_idx + h_exp) % 3
            return code - 1

        enc_e = frozen_expo(A, w, h_exp) if h_exp <= cutoff else 0

        def enc_f(a: int, x_val: int, i_idx: int, k_idx: int) -> int:
            if h_exp <= cutoff:
                return sign_table(a, x_val, i_idx, k_idx)
            return 0

        # Small check: |e| <= span A w b and |f| <= 1
        reg.require(
            abs(enc_e) <= sp,
            f"consumer_small_e[{sq_name}]",
            f"|{enc_e}| <= {sp}",
        )
        for a in range(4):
            for xv in range(dim_w):
                for ii in range(dim_p):
                    for kk in range(dim_q):
                        reg.require(
                            abs(enc_f(a, xv, ii, kk)) <= 1,
                            f"consumer_small_f[{sq_name}]",
                        )

        for x in itertools.product(range(dim_w), repeat=4):
            # native uses loop order (i, j, k, l)
            native_num = 0
            for i_idx in range(dim_p):
                for j_idx in range(dim_p):
                    for k_idx in range(dim_q):
                        for l_idx in range(dim_q):
                            native_num += (
                                sign_table(0, x[0], i_idx, k_idx)
                                * sign_table(1, x[1], i_idx, l_idx)
                                * sign_table(2, x[2], j_idx, l_idx)
                                * sign_table(3, x[3], j_idx, k_idx)
                            )
            native_val = Fraction(native_num, 1) / dyadic_pow(h_exp)

            # numerator & evaluate use loop order (i, j, l, k)
            num_lk = 0
            eval_lk = 0
            for i_idx in range(dim_p):
                for j_idx in range(dim_p):
                    for l_idx in range(dim_q):
                        for k_idx in range(dim_q):
                            num_lk += (
                                sign_table(0, x[0], i_idx, k_idx)
                                * sign_table(1, x[1], i_idx, l_idx)
                                * sign_table(2, x[2], j_idx, l_idx)
                                * sign_table(3, x[3], j_idx, k_idx)
                            )
                            eval_lk += (
                                enc_f(0, x[0], i_idx, k_idx)
                                * enc_f(1, x[1], i_idx, l_idx)
                                * enc_f(2, x[2], j_idx, l_idx)
                                * enc_f(3, x[3], j_idx, k_idx)
                            )

            reg.require(
                native_val == Fraction(num_lk, 1) / dyadic_pow(h_exp),
                f"consumer_order[{sq_name},{x}]",
            )
            reg.require(
                abs(num_lk) <= (1 << (2 * w)),
                f"consumer_countBound[{sq_name},{x}]",
                f"|{num_lk}| <= {1 << (2 * w)}",
            )
            code_term = dyadic_pow(enc_e) * Fraction(eval_lk, 1)
            part_term = frozen_part(A, w, b, h_exp, Fraction(num_lk, 1))
            reg.require(
                code_term == part_term,
                f"consumer_value_eq_part[{sq_name},{x}]",
                f"{code_term} == {part_term}",
            )


def main() -> int:
    mem_setup = configure_and_report_memory_cap()
    reg = CheckRegistry()

    print("=== Independent Specification Verification ===")
    print(f"python_version: {sys.version.split()[0]}")
    print(f"debug_flag (__debug__): {__debug__}")
    print(f"dont_write_bytecode: {sys.dont_write_bytecode}")
    print(f"process_nice: {os.nice(0)}")
    print(f"memory_cap_bytes: {MEMORY_CAP_BYTES} (8000 MB)")
    print(f"rlimit_setup: {mem_setup}")
    enforce_memory_cap(reg, "startup")

    # 1. Given satisfier (`good`)
    good = ScalarInstance(
        name="satisfier_good",
        J=2,
        A=1,
        w=1,
        b=1,
        h=(1, 6),
        v=(Fraction(-2, 1), Fraction(4, 1)),
        y=Fraction(0, 1),
        z=1,
    )
    m_good = compare_claim_vs_frozen(reg, good)
    nontrivial_good = (
        good.z != 0
        and good.v[0] < 0
        and Fraction(0, 1) < good.v[1]
        and good.h[1] == m_good.cutoff
    )
    reg.require(nontrivial_good, "good_nontrivial_case")
    reg.require(m_good.P == 2 and m_good.cutoff == 6, "good_P_and_cutoff")
    reg.require(m_good.hyp_holds, "good_hyp_holds")
    reg.require(m_good.hyp_err == Fraction(1, 16), "good_hyp_err_1_16", str(m_good.hyp_err))
    reg.require(m_good.parts == (Fraction(-4, 1), Fraction(1, 4)), "good_parts", str(m_good.parts))
    reg.require(m_good.post1_lhs == Fraction(0, 1), "good_post1_zero", str(m_good.post1_lhs))
    reg.require(m_good.post2_lhs == Fraction(1, 4), "good_post2_val", str(m_good.post2_lhs))
    reg.require(m_good.post_holds, "good_post_holds")
    print(
        f"[CASE 1: satisfier (good)] Hyp={m_good.hyp_holds} (err={m_good.hyp_err} <= {m_good.hyp_rhs}), "
        f"Post={m_good.post_holds} (tail={m_good.post1_lhs} <= {m_good.post1_rhs}, "
        f"rescaled={m_good.post2_lhs} <= {m_good.post2_rhs})"
    )

    # 2. Given excluded case (`bad`)
    bad = ScalarInstance(
        name="excluded_bad",
        J=2,
        A=1,
        w=1,
        b=1,
        h=(1, 5),
        v=(Fraction(-2, 1), Fraction(4, 1)),
        y=Fraction(0, 1),
        z=1,
    )
    m_bad = compare_claim_vs_frozen(reg, bad)
    reg.require(not m_bad.hyp_holds, "bad_excluded_from_hyp")
    reg.require(m_bad.hyp_err == Fraction(1, 8), "bad_hyp_err_1_8", str(m_bad.hyp_err))
    reg.require(m_bad.hyp_err > m_bad.hyp_rhs, "bad_violates_2_neg_2P")
    print(
        f"[CASE 2: excluded (bad)]   Hyp={m_bad.hyp_holds} (err={m_bad.hyp_err} > {m_bad.hyp_rhs})"
    )

    # 3. Given boundary case (`edge`)
    edge = ScalarInstance(
        name="boundary_edge",
        J=2,
        A=1,
        w=1,
        b=1,
        h=(7, 7),
        v=(Fraction(4, 1), Fraction(4, 1)),
        y=Fraction(0, 1),
        z=0,
    )
    m_edge = compare_claim_vs_frozen(reg, edge)
    reg.require(m_edge.hyp_holds, "edge_hyp_holds")
    reg.require(m_edge.hyp_err == Fraction(1, 16), "edge_hyp_err_1_16", str(m_edge.hyp_err))
    reg.require(m_edge.parts == (Fraction(0, 1), Fraction(0, 1)), "edge_parts_omitted")
    reg.require(m_edge.post1_lhs == Fraction(1, 4), "edge_attains_1_4", str(m_edge.post1_lhs))
    reg.require(m_edge.post1_lhs == m_edge.post1_rhs, "edge_sharp_upper_bound")
    reg.require(m_edge.post2_lhs == Fraction(0, 1), "edge_post2_zero")
    reg.require(m_edge.post_holds, "edge_post_holds")
    print(
        f"[CASE 3: boundary (edge)]  Hyp={m_edge.hyp_holds} (err={m_edge.hyp_err} <= {m_edge.hyp_rhs}), "
        f"Post={m_edge.post_holds} (tail={m_edge.post1_lhs} == {m_edge.post1_rhs} [SHARP], "
        f"rescaled={m_edge.post2_lhs} <= {m_edge.post2_rhs})"
    )

    # 4. Own independent instance: non-dyadic rational y and v, mixed signs, negative Z,
    # heights spanning h < P, h == P, h == P + M, and h == P + M + 1, with constructive error addition.
    own_A, own_w, own_b, own_J = 2, 3, 2, 4
    own_P = (own_A + 1) * own_w  # 9
    own_M = (own_A + 2) * own_w + own_b  # 14, so P + M = 23
    own_h = (0, 9, 23, 24)
    own_v = (
        Fraction(37, 3),     # non-dyadic rational, |v_0| = 12 + 1/3 <= 64
        Fraction(-125, 2),   # negative half-integer, |v_1| = 62.5 <= 64
        Fraction(64, 1),     # boundary magnitude 2^(2w) = 64 at retained endpoint h = P + M = 23
        Fraction(64, 1),     # boundary magnitude 2^(2w) = 64 at first omitted height h = P + M + 1 = 24
    )
    own_z = -5
    own_series = sum((own_v[j] / dyadic_pow(own_h[j]) for j in range(own_J)), Fraction(0, 1))
    # Set y/2^P - sum(v_j/2^h_j) - z = -2^(-2P) so that y - sum(2^P v_j/2^h_j) - 2^P z = -2^(-P) = -1/512,
    # while omitting t_3 (whose un-omitted term is +2^9 * 64 / 2^24 = +1/512) makes y - sum(t_j) - 2^P z
    # Wait: let's set y/2^P - sum(v_j/2^h_j) - z = +2^(-2P) so (y - sum_all - 2^P z) = +1/512 and
    # (sum_all - sum_retained) = +1/512 ADD CONSTRUCTIVELY to +2/512 = 1/256!
    own_y = dyadic_pow(own_P) * (own_series + Fraction(own_z, 1) + dyadic_pow(-2 * own_P))
    own = ScalarInstance(
        name="own_non_dyadic_constructive",
        J=own_J,
        A=own_A,
        w=own_w,
        b=own_b,
        h=own_h,
        v=own_v,
        y=own_y,
        z=own_z,
    )
    m_own = compare_claim_vs_frozen(reg, own)
    reg.require(own_y.denominator % 3 == 0, "own_y_is_non_dyadic", f"y={own_y}")
    reg.require(m_own.hyp_holds, "own_hyp_holds")
    reg.require(m_own.hyp_err == Fraction(1, 1 << 18), "own_hyp_err_exact", str(m_own.hyp_err))
    reg.require(
        m_own.parts[2] == Fraction(1, 256) and m_own.parts[3] == Fraction(0, 1),
        "own_cutoff_transition",
        str(m_own.parts),
    )
    reg.require(m_own.post1_lhs == Fraction(1, 512), "own_post1_val", str(m_own.post1_lhs))
    reg.require(m_own.post1_rhs == Fraction(1, 128), "own_post1_rhs", str(m_own.post1_rhs))
    reg.require(m_own.post2_lhs == Fraction(1, 256), "own_post2_constructive_sum", str(m_own.post2_lhs))
    reg.require(m_own.post2_rhs == Fraction(1, 64), "own_post2_rhs", str(m_own.post2_rhs))
    reg.require(m_own.post_holds, "own_post_holds")
    print(
        f"[CASE 4: own_instance]     y={own_y} (non-dyadic), z={own_z}, "
        f"Hyp={m_own.hyp_holds} (err={m_own.hyp_err} == {m_own.hyp_rhs}), "
        f"Post={m_own.post_holds} (tail={m_own.post1_lhs} <= {m_own.post1_rhs}, "
        f"rescaled={m_own.post2_lhs} <= {m_own.post2_rhs})"
    )

    # Mutation check: verify that truncated Nat subtraction in `expo` (`max(0, P - h)`) would fail on `good` and `own`
    buggy_t1_good = dyadic_pow(max(0, m_good.P - good.h[1])) * good.v[1]
    buggy_post2_good = abs(
        good.y - (m_good.parts[0] + buggy_t1_good) - Fraction((1 << (good.A * good.w)) * ((1 << good.w) * good.z), 1)
    )
    reg.require(
        buggy_post2_good > m_good.post2_rhs,
        "mutation_nat_sub_detected_on_good",
        f"buggy_err={buggy_post2_good} > {m_good.post2_rhs}",
    )
    buggy_t2_own = dyadic_pow(max(0, m_own.P - own.h[2])) * own.v[2]
    reg.require(
        buggy_t2_own != m_own.parts[2],
        "mutation_nat_sub_detected_on_own",
        f"buggy_t2={buggy_t2_own} != {m_own.parts[2]}",
    )

    # 5. Degenerate / boundary regime checks mentioned in CLAIM.md: A=0, b=0, J=0 and arbitrary large height, plus w=0 guard
    empty_case = ScalarInstance(
        name="degenerate_A0_b0_J0",
        J=0,
        A=0,
        w=1,
        b=0,
        h=(),
        v=(),
        y=Fraction(1, 2),  # |y / 2^1 - 0 - 0| = 1/4 = 2^(-2*1)
        z=0,
    )
    m_empty = compare_claim_vs_frozen(reg, empty_case)
    reg.require(
        m_empty.hyp_holds and m_empty.post_holds and m_empty.post2_lhs == Fraction(1, 2),
        "degenerate_A0_b0_J0_ok",
    )

    large_h_case = ScalarInstance(
        name="large_height_A0_b0_J1",
        J=1,
        A=0,
        w=1,
        b=0,
        h=(500,),
        v=(Fraction(4, 1),),
        y=Fraction(1, 2),
        z=0,
    )
    m_large = compare_claim_vs_frozen(reg, large_h_case)
    reg.require(m_large.hyp_holds and m_large.post_holds, "large_height_ok")

    w_zero_invalid = ScalarInstance(
        name="invalid_w0_guard",
        J=1,
        A=0,
        w=0,
        b=0,
        h=(1,),
        v=(Fraction(1, 1),),
        y=Fraction(3, 2),
        z=0,
    )
    m_w0 = compare_claim_vs_frozen(reg, w_zero_invalid)
    reg.require(
        (not m_w0.hyp_holds) and (not m_w0.post2_holds),
        "w0_guard_essential",
        f"w=0 correctly rejected by Hyp; Post2 LHS={m_w0.post2_lhs} > RHS={m_w0.post2_rhs}",
    )
    print(
        f"[SUPPLEMENTARY]            A=0,b=0,J=0 Post={m_empty.post_holds}; "
        f"h=500 Post={m_large.post_holds}; w=0 guard rejects Hyp={m_w0.hyp_holds} (Post2={m_w0.post2_lhs} > {m_w0.post2_rhs})"
    )

    # 6. Consumer finiteTransfer square encoding check across all inputs in Input(1)
    verify_consumer_transfer(reg)
    print("[CONSUMER TRANSFER]        Square -> encode -> Code verified across all 16 inputs in Input(1)")

    rss_end, peak_end = enforce_memory_cap(reg, "completion")
    print(
        f"SUMMARY: passed={reg.passed} failed={reg.failed} "
        f"max_rss_bytes={rss_end} traced_peak_bytes={peak_end}"
    )
    return 0 if reg.failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
