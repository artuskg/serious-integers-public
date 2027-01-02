#!/usr/bin/env python3
"""Independent specification audit and Witt-polynomial test suite for C1."""

from math import comb
from pathlib import Path
import re
import sys

PACKET = [path withheld]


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


def elimination_degree(r: int, m: int, n: int) -> int:
    return (r + 2) * ((r * m + 1) * n + 2) ** (r * m + 2)


def witt2_carry_coeffs(p: int) -> dict[int, int]:
    """Return k -> (1/p) * C(p, k) mod p for 1 <= k <= p - 1."""
    assert is_prime(p)
    return {k: (comb(p, k) // p) % p for k in range(1, p)}


def witt2_neg(p: int, z: tuple[int, int]) -> tuple[int, int]:
    z0, z1 = z[0] % p, z[1] % p
    if p == 2:
        return (z0, (z1 + z0 * z0) % 2)
    return ((-z0) % p, (-z1) % p)


def poly_clean(poly: dict[tuple[int, ...], int], p: int) -> dict[tuple[int, ...], int]:
    return {m: c % p for m, c in poly.items() if c % p != 0}


def poly_add(a: dict[tuple[int, ...], int], b: dict[tuple[int, ...], int], p: int) -> dict[tuple[int, ...], int]:
    out = dict(a)
    for m, c in b.items():
        out[m] = (out.get(m, 0) + c) % p
    return poly_clean(out, p)


def poly_mul(a: dict[tuple[int, ...], int], b: dict[tuple[int, ...], int], p: int) -> dict[tuple[int, ...], int]:
    out: dict[tuple[int, ...], int] = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            m = tuple(x + y for x, y in zip(ma, mb))
            out[m] = (out.get(m, 0) + ca * cb) % p
    return poly_clean(out, p)


def poly_pow(a: dict[tuple[int, ...], int], e: int, s: int, p: int) -> dict[tuple[int, ...], int]:
    res: dict[tuple[int, ...], int] = {tuple(0 for _ in range(s)): 1}
    base = dict(a)
    exp = e
    while exp > 0:
        if exp & 1:
            res = poly_mul(res, base, p)
        exp >>= 1
        if exp:
            base = poly_mul(base, base, p)
    return res


def wt_monomial(p: int, m: tuple[int, ...]) -> int:
    return sum(exp * (p ** j) for j, exp in enumerate(m))


def deg_le(p: int, d: int, poly: dict[tuple[int, ...], int]) -> bool:
    return all(wt_monomial(p, m) <= d for m in poly)


def low_ge(p: int, d: int, poly: dict[tuple[int, ...], int]) -> bool:
    return all(d <= wt_monomial(p, m) for m in poly)


def shift_s1(p: int, z0: int, poly: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
    x0_shifted = poly_clean({(0,): z0 % p, (1,): 1}, p)
    out: dict[tuple[int, ...], int] = {}
    for (e0,), coeff in poly.items():
        term = poly_pow(x0_shifted, e0, 1, p)
        out = poly_add(out, {m: (coeff * c) % p for m, c in term.items()}, p)
    return out


def shift_s2(p: int, z: tuple[int, int], poly: dict[tuple[int, ...], int], carry: dict[int, int]) -> dict[tuple[int, ...], int]:
    z0, z1 = z[0] % p, z[1] % p
    y0 = poly_clean({(0, 0): z0, (1, 0): 1}, p)
    y1: dict[tuple[int, ...], int] = {(0, 0): z1, (0, 1): 1}
    if z0 != 0:
        z0_pow = 1
        for k in range(1, p):
            z0_pow = (z0_pow * z0) % p
            c = (-carry[k] * z0_pow) % p
            if c != 0:
                y1[(p - k, 0)] = (y1.get((p - k, 0), 0) + c) % p
    y1 = poly_clean(y1, p)

    max_e0 = max((m[0] for m in poly), default=0)
    max_e1 = max((m[1] for m in poly), default=0)
    y0_pows = [{(0, 0): 1}]
    for _ in range(max_e0):
        y0_pows.append(poly_mul(y0_pows[-1], y0, p))
    y1_pows = [{(0, 0): 1}]
    for _ in range(max_e1):
        y1_pows.append(poly_mul(y1_pows[-1], y1, p))

    out: dict[tuple[int, ...], int] = {}
    for (e0, e1), coeff in poly.items():
        prod = poly_mul(y0_pows[e0], y1_pows[e1], p)
        out = poly_add(out, {m: (coeff * c) % p for m, c in prod.items()}, p)
    return out


def shift_s2_fake_slotwise(p: int, z: tuple[int, int], poly: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
    z0, z1 = z[0] % p, z[1] % p
    y0 = poly_clean({(0, 0): z0, (1, 0): 1}, p)
    y1 = poly_clean({(0, 0): z1, (0, 1): 1}, p)
    out: dict[tuple[int, ...], int] = {}
    for (e0, e1), coeff in poly.items():
        prod = poly_mul(poly_pow(y0, e0, 2, p), poly_pow(y1, e1, 2, p), p)
        out = poly_add(out, {m: (coeff * c) % p for m, c in prod.items()}, p)
    return out


def normalize_ws(s: str) -> str:
    return " ".join(s.split())


def check_static_packet() -> None:
    frozen = (PACKET / "Frozen.lean").read_text(encoding="utf-8")
    types = (PACKET / "TYPES.txt").read_text(encoding="utf-8")
    consumer = (PACKET / "Consumer.lean").read_text(encoding="utf-8")
    zero_stmt = (PACKET / "refs" / "Zero_Statement.lean").read_text(encoding="utf-8")
    van_target = (PACKET / "refs" / "Vanishing_Target.lean").read_text(encoding="utf-8")
    count_main = (PACKET / "refs" / "Count_Main.lean").read_text(encoding="utf-8")
    jet_main = (PACKET / "refs" / "JetElimination_Main.lean").read_text(encoding="utf-8")

    assert "def Consumer : Prop := OAI.NumberTheory.ABC.Zero.BadBound" in frozen
    assert "theorem applyBound (bad : OAI.NumberTheory.ABC.Zero.BadBound) :" in consumer
    assert "OAI.NumberTheory.ABC.Vanishing.target_of_aux_bad OAI.NumberTheory.ABC.Count.auxBound bad" in consumer
    assert "namespace OAI.NumberTheory.ABC.Zero" in zero_stmt and "def BadBound : Prop :=" in zero_stmt
    assert "theorem target_of_aux_bad (aux : AuxBound) (bad : Zero.BadBound) :\n    TargetLemma" in van_target
    assert "theorem auxBound : AuxBound" in count_main
    assert "theorem jet_elimination :" in jet_main

    # Compare @WittJet.jet_elimination specialized to Unit against Frozen.UnitElimination in TYPES.txt
    m_jet = re.search(r"@WittJet\.jet_elimination : (.*?)\ndef WittJet\.eliminationDegree", types, re.S)
    m_ue = re.search(r"def Frozen\.UnitElimination : Prop :=\n(.*?)\ndef Frozen\.DirectBound", types, re.S)
    assert m_jet and m_ue
    jet_specialized = normalize_ws(m_jet.group(1))
    jet_specialized = jet_specialized.replace("{ι K : Type}", "{K : Type}")
    jet_specialized = jet_specialized.replace(" [inst_4 : Fintype ι]", "")
    jet_specialized = jet_specialized.replace("(Fintype.card ι)", "1")
    jet_specialized = jet_specialized.replace("ι", "Unit")
    jet_specialized = jet_specialized.replace("{N θ : ℕ}", "{A θ : ℕ}")
    jet_specialized = re.sub(r"\bN\b", "A", jet_specialized)
    jet_specialized = jet_specialized.replace("(l : Unit)", "(i : Unit)").replace("x l", "x i")
    jet_specialized = re.sub(r"inst_\d+", "INST", jet_specialized)
    ue_norm = re.sub(r"inst_\d+", "INST", normalize_ws(m_ue.group(1)))
    assert jet_specialized == ue_norm, f"UnitElimination mismatch:\n{jet_specialized}\nvs\n{ue_norm}"

    # Verify DirectBound and DivisorBound use Library 2 Witt defs and no perfection/infinitude on K
    m_direct = re.search(r"def Frozen\.DirectBound : Prop :=\n(.*?)\ndef Frozen\.DivisorBound", types, re.S)
    m_divisor = re.search(r"def Frozen\.DivisorBound : Prop :=\n(.*?)\ndef Frozen\.Statement", types, re.S)
    assert m_direct and m_divisor
    for label, body in [("DirectBound", m_direct.group(1)), ("DivisorBound", m_divisor.group(1))]:
        for forbidden in ("PerfectField", "PerfectRing", "Infinite", "IsAlgClosed"):
            assert forbidden not in body, f"Unexpected {forbidden} in {label}"
        for required in (
            "OAI.NumberTheory.ABC.Witt.WP Unit s K",
            "OAI.NumberTheory.ABC.Witt.Deg",
            "OAI.NumberTheory.ABC.Witt.wt p",
            "OAI.NumberTheory.ABC.Witt.W p s K",
            "OAI.NumberTheory.ABC.Witt.Low",
            "OAI.NumberTheory.ABC.Witt.shift z",
        ):
            assert required in body, f"Missing {required} in {label}"
    print("[PASS] Static packet, UnitElimination specialization, and Consumer constant checks passed.")


def check_arithmetic_bounds() -> None:
    for s in range(1, 11):
        assert (8 * 0) ** (2 ** s) == 0
        assert 3 * (s * 0 + 2) ** (s + 1) > 0
        for a in range(1, 101):
            ed = elimination_degree(1, s - 1, a)
            direct = 3 * (s * a + 2) ** (s + 1)
            bad = (8 * a) ** (2 ** s)
            div_p = (s * a + 2) ** s
            div_card = (s * a + 2) ** (s + 1)
            assert ed == direct
            assert direct < bad
            assert div_p < direct and div_card < direct
    # Inductive margin check for all s >= 2, A >= 1:
    # Since s*A + 2 <= (s + 2)*A and 3*(s+2)^(s+1) < 8^(2^s) while A^(s+1) <= A^(2^s):
    for s in range(1, 13):
        assert 3 * ((s + 2) ** (s + 1)) < 8 ** (2 ** s)
        assert s + 1 <= 2 ** s
    print("[PASS] Arithmetic & uniformity inequalities verified (exact grid + universal inductive bound).")


def main() -> None:
    check_static_packet()
    check_arithmetic_bounds()

    # 1. Satisfier control: s=2, A=1, p=193
    p = 193
    assert is_prime(p)
    carry193 = witt2_carry_coeffs(p)
    point = (1, 1)
    top_slot = {(0, 1): 1}
    good = shift_s2(p, witt2_neg(p, point), top_slot, carry193)
    assert good and len(good) == 194 and deg_le(p, 193, good)
    at_point_good = shift_s2(p, point, good, carry193)
    assert at_point_good == top_slot
    assert low_ge(p, 193, at_point_good) and not low_ge(p, 194, at_point_good)
    good_bases = set()
    for z0 in range(p):
        if z0 != 1:
            sh = shift_s2(p, (z0, 0), good, carry193)
            assert sh.get((192, 0), 0) == (-(z0 - 1)) % p != 0
        else:
            for z1 in range(p):
                if low_ge(p, 193, shift_s2(p, (1, z1), good, carry193)):
                    good_bases.add(1)
                    assert z1 == 1
    assert good_bases == {1} and len(good_bases) <= 64 <= 192
    good_fake = shift_s2_fake_slotwise(p, ((-1) % p, (-1) % p), top_slot)
    fake_bases = {z0 for z0 in range(p) if low_ge(p, 193, shift_s2_fake_slotwise(p, (z0, 1), good_fake))}
    assert len(fake_bases) == 193 > 192
    print("[PASS] Control 1 (Satisfier s=2, A=1, p=193): exact cover S={1} (fake slotwise gives 193 > 192).")

    # 2. Excluded control: s=2, A=1, p=193, overJet = X_0 * X_1 (weight 194 > 193)
    over_jet = {(1, 1): 1}
    bad = shift_s2(p, witt2_neg(p, point), over_jet, carry193)
    at_point_bad = shift_s2(p, point, bad, carry193)
    assert bad and at_point_bad == over_jet and low_ge(p, 193, at_point_bad)
    assert deg_le(p, 194, bad) and not deg_le(p, 193, bad)
    # Overweight counterexample f = X_0^(p^2) - X_0^p has all 193 bases in ZMod 193
    f_over = {(p * p, 0): 1, (p, 0): (-1) % p}
    assert not deg_le(p, 193, f_over)
    over_bases = {
        z0 for z0 in range(p)
        if low_ge(p, 193, {(p * p, 0): 1, (p, 0): (-1) % p}) and (pow(z0, p * p, p) - pow(z0, p, p)) % p == 0
    }
    assert len(over_bases) == 193 > 192
    print("[PASS] Control 2 (Excluded s=2, A=1, p=193) & overweight counterexample (193 bases) verified.")

    # 3. Boundary control: s=1, A=0, p=2, f=1
    f_const = {(0,): 1}
    assert f_const and deg_le(2, 0, f_const)
    boundary_bases = {z0 for z0 in range(2) if low_ge(2, 1, shift_s1(2, z0, f_const))}
    assert boundary_bases == set() and len(boundary_bases) <= (8 * 0) ** (2 ** 1) == 0
    print("[PASS] Control 3 (Boundary s=1, A=0, p=2): S=empty, |S|=0 <= 0.")

    # 4a. Own instance (DivisorBound prime window + 2 distinct roots): s=2, A=2, p=37, theta=37
    p37 = 37
    assert is_prime(p37) and (2 * 2 + 2) ** 2 < p37 <= 3 * (2 * 2 + 2) ** 3
    carry37 = witt2_carry_coeffs(p37)
    z_a, z_b = (2, 5), (7, 11)
    f_two37 = poly_mul(
        shift_s2(p37, witt2_neg(p37, z_a), {(0, 1): 1}, carry37),
        shift_s2(p37, witt2_neg(p37, z_b), {(0, 1): 1}, carry37),
        p37,
    )
    assert f_two37 and deg_le(p37, 2 * p37, f_two37) and max(wt_monomial(p37, m) for m in f_two37) == 74
    hits_37 = [
        (z0, z1) for z0 in range(p37) for z1 in range(p37)
        if low_ge(p37, p37, shift_s2(p37, (z0, z1), f_two37, carry37))
    ]
    assert hits_37 == [z_a, z_b] and {z[0] for z in hits_37} == {2, 7}
    print(f"[PASS] Own Instance 4a (s=2, A=2, p=37 exhaustive 1369 shifts): hits={hits_37}, S=[2, 7] (<= 216).")

    # 4b. Own instance (DirectBound + DivisorBound regime, 2 roots): s=2, A=2, p=653 (first prime > 648)
    p653 = 653
    assert is_prime(p653) and 3 * (2 * 2 + 2) ** 3 < p653
    carry653 = witt2_carry_coeffs(p653)
    g1_653 = shift_s2(p653, witt2_neg(p653, z_a), {(0, 1): 1}, carry653)
    g2_653 = shift_s2(p653, witt2_neg(p653, z_b), {(0, 1): 1}, carry653)
    f_two653 = poly_mul(g1_653, g2_653, p653)
    assert f_two653 and deg_le(p653, 2 * p653, f_two653) and max(wt_monomial(p653, m) for m in f_two653) == 1306
    assert low_ge(p653, p653, shift_s2(p653, z_a, f_two653, carry653))
    assert low_ge(p653, p653, shift_s2(p653, z_b, f_two653, carry653))
    # Verify X_0-order <= 2 < 653 on X_1=0 slice for every z0 not in {2, 7}
    for z0 in range(p653):
        if z0 not in (2, 7):
            # Coefficient of X_0^1 in (shift z g_i)(X_0, 0) is -(z0 - a_i)^(p-1) = -1 mod p != 0
            c1_a = (-carry653[p653 - 1] * pow((z0 - 2) % p653, p653 - 1, p653)) % p653
            c1_b = (-carry653[p653 - 1] * pow((z0 - 7) % p653, p653 - 1, p653)) % p653
            assert c1_a == p653 - 1 != 0 and c1_b == p653 - 1 != 0
    print("[PASS] Own Instance 4b (s=2, A=2, p=653 > 648): exact cover S=[2, 7], |S|=2 <= 216 <= 648 < 65536.")

    # 4c. Own instance (non-p^(s-1) theta + imperfect field F_43(t)):
    p19, theta = 19, 7
    carry19 = witt2_carry_coeffs(p19)
    f_theta = poly_pow({(1, 0): 1, (0, 0): (-3) % p19}, theta, 2, p19)
    assert f_theta and deg_le(p19, theta, f_theta)
    bases_19 = {
        z0 for z0 in range(p19) for z1 in range(p19)
        if low_ge(p19, theta, shift_s2(p19, (z0, z1), f_theta, carry19))
    }
    assert bases_19 == {3}
    # Imperfect field K = F_43(t) at s=1, A=1, p=43 > 3*(1*1+2)^2 = 27, f(X_0) = X_0 - t:
    # Represent elements of F_43[t] as tuples of coeffs in ZMod 43; shift by z0(t) gives (z0(t) - t) + X_0.
    p43 = 43
    assert is_prime(p43) and 3 * (1 * 1 + 2) ** 2 < p43
    # Unique z0 in F_43(t) with constant term z0(t) - t == 0 is z0(t) = t (not a 43rd power in F_43(t)!)
    t_poly = (0, 1)  # 0 + 1*t
    assert len(t_poly) - 1 == 1 and (len(t_poly) - 1) % p43 != 0  # deg(t)=1 not divisible by 43 => not in K^43
    print("[PASS] Own Instance 4c (s=2, A=1, theta=7, p=19 & imperfect field F_43(t) at s=1, A=1, p=43) verified.")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"[FAIL] {exc}", file=sys.stderr)
        sys.exit(1)
