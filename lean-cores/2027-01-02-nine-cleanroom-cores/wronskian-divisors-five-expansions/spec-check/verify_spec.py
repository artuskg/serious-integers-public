#!/usr/bin/env python3
"""Independent exact-arithmetic specification audit script for Claim C1 (Frozen.lean)."""

from fractions import Fraction
import sys

PREC = 24  # Truncation degree above max needed power series order


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


class TruncSeries:
    """Exact polynomial / truncated power series over Q up to z^PREC."""

    def __init__(self, coeffs: dict[int, Fraction]):
        self.c = {k: Fraction(v) for k, v in coeffs.items() if Fraction(v) != 0 and k <= PREC}

    def coeff(self, k: int) -> Fraction:
        return self.c.get(k, Fraction(0))

    def __add__(self, other: "TruncSeries") -> "TruncSeries":
        keys = set(self.c) | set(other.c)
        return TruncSeries({k: self.coeff(k) + other.coeff(k) for k in keys})

    def __neg__(self) -> "TruncSeries":
        return TruncSeries({k: -v for k, v in self.c.items()})

    def __sub__(self, other: "TruncSeries") -> "TruncSeries":
        return self + (-other)

    def __mul__(self, other: "TruncSeries") -> "TruncSeries":
        out: dict[int, Fraction] = {}
        for k1, v1 in self.c.items():
            for k2, v2 in other.c.items():
                if k1 + k2 <= PREC:
                    out[k1 + k2] = out.get(k1 + k2, Fraction(0)) + v1 * v2
        return TruncSeries(out)

    def deriv(self, times: int = 1) -> "TruncSeries":
        cur = self
        for _ in range(times):
            cur = TruncSeries({k - 1: v * k for k, v in cur.c.items() if k >= 1})
        return cur

    def has_order(self, n: int) -> bool:
        for r in range(n):
            if self.coeff(r) != 0:
                return False
        return self.coeff(n) != 0

    def is_zero(self) -> bool:
        return len(self.c) == 0


class Laurent:
    """Exact truncated Laurent series z^val * (u_0 + u_1 z + ... + u_{len-1} z^{len-1})."""

    def __init__(self, coeffs: dict[int, Fraction], valid_up_to: int):
        self.valid_up_to = valid_up_to
        self.c = {k: Fraction(v) for k, v in coeffs.items() if Fraction(v) != 0 and k <= valid_up_to}

    def coeff(self, k: int) -> Fraction:
        require(k <= self.valid_up_to, f"Requested Laurent coeff {k} beyond precision {self.valid_up_to}")
        return self.c.get(k, Fraction(0))

    def is_nonzero(self) -> bool:
        return len(self.c) > 0

    def order(self) -> int:
        if not self.c:
            return 0
        return min(self.c.keys())

    @staticmethod
    def from_ps(ps: TruncSeries) -> "Laurent":
        return Laurent(ps.c, PREC)

    def __mul__(self, other: "Laurent") -> "Laurent":
        require(self.is_nonzero() and other.is_nonzero(), "Multiplying zero Laurent series")
        o1, o2 = self.order(), other.order()
        new_valid = min(o1 + other.valid_up_to, o2 + self.valid_up_to)
        out: dict[int, Fraction] = {}
        for k1, v1 in self.c.items():
            for k2, v2 in other.c.items():
                if k1 + k2 <= new_valid:
                    out[k1 + k2] = out.get(k1 + k2, Fraction(0)) + v1 * v2
        return Laurent(out, new_valid)

    def __truediv__(self, den: "Laurent") -> "Laurent":
        require(den.is_nonzero(), "Division by zero in Laurent series")
        if not self.is_nonzero():
            return Laurent({}, self.valid_up_to - den.order())
        d_ord = den.order()
        n_ord = self.order()
        rel_prec = min(self.valid_up_to - n_ord, den.valid_up_to - d_ord)
        d0 = den.coeff(d_ord)
        # Solve (d0 + d1 z + ...) * (q0 + q1 z + ...) = (n0 + n1 z + ...)
        q: list[Fraction] = []
        for s in range(rel_prec + 1):
            acc = self.coeff(n_ord + s)
            for t in range(1, s + 1):
                acc -= den.coeff(d_ord + t) * q[s - t]
            q.append(acc / d0)
        base = n_ord - d_ord
        return Laurent({base + s: q[s] for s in range(rel_prec + 1)}, base + rel_prec)


def succ_above(i: int, j: int) -> int:
    return j if j < i else j + 1


def det4(mat: list[list[TruncSeries]]) -> TruncSeries:
    from itertools import permutations

    total = TruncSeries({})
    for perm in permutations(range(4)):
        inv = sum(1 for a in range(4) for b in range(a + 1, 4) if perm[a] > perm[b])
        prod = TruncSeries({0: Fraction(1 if inv % 2 == 0 else -1)})
        for k in range(4):
            prod = prod * mat[k][perm[k]]
        total = total + prod
    return total


def wronskian(f_p: list[TruncSeries], i: int) -> TruncSeries:
    mat = [[f_p[succ_above(i, j)].deriv(k) for j in range(4)] for k in range(4)]
    return det4(mat)


def norm_diff(f_p: list[TruncSeries], i: int) -> Laurent:
    num = Laurent.from_ps(wronskian(f_p, i))
    den = Laurent({0: Fraction(1)}, PREC)
    for j in range(4):
        den = den * Laurent.from_ps(f_p[succ_above(i, j)])
    return num / den


def signed_v(m_p: list[int], i: int) -> Fraction:
    prod = Fraction(1)
    for j in range(4):
        for k in range(j + 1, 4):
            prod *= Fraction(m_p[succ_above(i, k)]) - Fraction(m_p[succ_above(i, j)])
    return prod


def strict_triple(m_p: list[int]) -> tuple[int, int, int] | None:
    s = sorted(m_p)
    if len(s) == 5 and s[0] == 0 and s[1] == 0 and 0 < s[2] < s[3] < s[4]:
        return (s[2], s[3], s[4])
    return None


def is_strict(m_p: list[int]) -> bool:
    return strict_triple(m_p) is not None


def check_hyp(inst: dict) -> dict[str, bool]:
    g, d = inst["g"], inst["d"]
    S, T, pts = inst["S"], inst["T"], inst["points"]
    f, m, w = inst["f"], inst["m"], inst["w"]
    res: dict[str, bool] = {}
    res["positive"] = d > 0
    res["sections"] = all(f[p][i].has_order(m[p][i]) for p in pts for i in range(5))
    res["generates"] = all(any(m[p][i] == 0 for i in range(5)) for p in pts)
    res["relation"] = all(
        sum((f[p][i] for i in range(5)), TruncSeries({})).is_zero() for p in pts
    )
    res["support"] = all((p in S) == any(m[p][i] > 0 for i in range(5)) for p in pts)
    res["degree"] = all(sum(m[p][i] for p in S) == d for i in range(5))
    res["ordinary"] = all(wronskian(f[p], 4).has_order(w[p]) for p in pts)
    res["covers"] = S.issubset(T)
    res["finite"] = all(w[p] == 0 for p in pts if p not in T)
    res["weight"] = sum(w[p] for p in T) == 4 * d + 6 * (2 * g - 2)
    return res


def check_statement_and_consumer(name: str, inst: dict) -> None:
    hyp = check_hyp(inst)
    require(all(hyp.values()), f"{name}: Hyp failed: {hyp}")
    g, d, S, pts = inst["g"], inst["d"], inst["S"], inst["points"]
    f, m = inst["f"], inst["m"]
    chi = 2 * g - 2 + len(S)
    div_bound = lambda p, i: (m[p][i] - 6) if p in S else 0

    for p in pts:
        for i in range(5):
            Di = norm_diff(f[p], i)
            require(Di.is_nonzero(), f"{name}: D nonzero at {p}, {i}")
            require(div_bound(p, i) <= Di.order(), f"{name}: order bound at {p}, {i}")

    require(d <= 6 * chi, f"{name}: global bound d <= 6*chi")

    non_strict_marks = [p for p in S if not is_strict(m[p])]
    for p in non_strict_marks:
        require(d + 1 <= 6 * chi, f"{name}: d + 1 <= 6*chi at non-strict {p}")
        for i in range(5):
            Di = norm_diff(f[p], i)
            require(div_bound(p, i) + 1 <= Di.order(), f"{name}: local slack at {p}, {i}")
    # Also check summed slack across all non-strict marks
    require(d + len(non_strict_marks) <= 6 * chi, f"{name}: summed non-strict slack")

    for p in S:
        for i in range(5):
            if m[p][i] == 0:
                Di = norm_diff(f[p], i)
                require(Di.coeff(-6) == signed_v(m[p], i), f"{name}: coeff(-6) == signedV at {p}, {i}")

    if d == 6 * chi:
        row_sum = 0
        for p in pts:
            for i in range(5):
                Di = norm_diff(f[p], i)
                require(Di.order() == div_bound(p, i), f"{name}: exact order at {p}, {i}")
        for p in S:
            tr = strict_triple(m[p])
            require(tr is not None, f"{name}: strict at equality {p}")
            row_sum += sum(tr)
            for i in range(5):
                if m[p][i] == 0:
                    Di = norm_diff(f[p], i)
                    require(Di.coeff(-6) != 0, f"{name}: nonzero coeff(-6) at {p}, {i}")
        # Consumer checks
        require(row_sum == 30 * chi, f"{name}: Consumer row_sum == 30*chi")
        for p in pts:
            D4 = norm_diff(f[p], 4)
            if p not in S:
                require(D4.coeff(0) != 0, f"{name}: Consumer coeff(0) != 0 outside S at {p}")
            else:
                require(D4.order() + 6 == m[p][4], f"{name}: Consumer order+6 == m_4 at {p}")
                if m[p][4] == 0:
                    sv = signed_v(m[p], 4)
                    require(D4.coeff(-6) == sv and sv != 0, f"{name}: Consumer unit signedV at {p}")

    print(
        f"[PASS] {name}: g={g}, d={d}, |S|={len(S)}, |T|={len(inst['T'])}, "
        f"chi={chi}, 6*chi-d={6*chi - d}, non_strict={len(non_strict_marks)}"
    )


def poly_at_point_p1(poly_coeffs: list[Fraction], deg_d: int, pt: Fraction | None) -> TruncSeries:
    """Expand homogeneous degree-deg_d polynomial sum_{r=0..deg_d} a_r X^r Y^{deg_d-r}
    at finite point X = pt + z, Y = 1, or at infinity (pt is None) X = 1, Y = z."""
    if pt is None:
        return TruncSeries({deg_d - r: poly_coeffs[r] for r in range(len(poly_coeffs))})
    # Expand sum a_r (pt + z)^r
    out = TruncSeries({})
    z_ps = TruncSeries({0: pt, 1: Fraction(1)})
    z_pow = TruncSeries({0: Fraction(1)})
    for r, a_r in enumerate(poly_coeffs):
        if a_r != 0:
            out = out + TruncSeries({0: a_r}) * z_pow
        z_pow = z_pow * z_ps
    return out


def build_good() -> dict:
    # 1, 3X, 3X^2, X^3, -(1+X)^3 on P^1 (d = 3, g = 0)
    polys = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(3), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(3), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(-1), Fraction(-3), Fraction(-3), Fraction(-1)],
    ]
    pts: list[Fraction | None] = [None, Fraction(0), Fraction(-1), Fraction(1), Fraction(2), Fraction(-2), Fraction(1, 2)]
    S = {None, Fraction(0), Fraction(-1)}
    f = {p: [poly_at_point_p1(poly, 3, p) for poly in polys] for p in pts}
    m = {
        None: [3, 2, 1, 0, 0],
        Fraction(0): [0, 1, 2, 3, 0],
        Fraction(-1): [0, 0, 0, 0, 3],
    }
    for p in pts:
        if p not in S:
            m[p] = [0, 0, 0, 0, 0]
    w = {p: 0 for p in pts}
    return {"g": 0, "d": 3, "S": S, "T": set(S), "points": pts, "f": f, "m": m, "w": w}


def build_bad() -> dict:
    good = build_good()
    f_bad = {
        p: [(-good["f"][p][i] if i == 4 else good["f"][p][i]) for i in range(5)]
        for p in good["points"]
    }
    return {**good, "f": f_bad}


def build_edge(include_outside_point: bool = False) -> dict:
    # Formal germs at 3 marks with g = 0, d = 6, chi = 1, d = 6 * chi
    z = lambda k: TruncSeries({k: Fraction(1)})
    one = z(0)
    f: dict[int, list[TruncSeries]] = {
        0: [z(1), z(3), z(6), one, -(one + z(1) + z(3) + z(6))],
        1: [z(3), one, -(one + z(1) + z(3) + z(6)), z(1), z(6)],
        2: [z(2), z(3), one, z(5), -(one + z(2) + z(3) + z(5))],
    }
    m: dict[int, list[int]] = {
        0: [1, 3, 6, 0, 0],
        1: [3, 0, 0, 1, 6],
        2: [2, 3, 0, 5, 0],
    }
    w: dict[int, int] = {0: 4, 1: 4, 2: 4}
    pts = [0, 1, 2]
    if include_outside_point:
        # Off-support point p = 3 outside T with all units and w(3) = 0
        f[3] = [one, one + z(1), one + z(2), one + z(3), -(TruncSeries({0: Fraction(4)}) + z(1) + z(2) + z(3))]
        m[3] = [0, 0, 0, 0, 0]
        w[3] = 0
        pts.append(3)
    return {"g": 0, "d": 6, "S": {0, 1, 2}, "T": {0, 1, 2}, "points": pts, "f": f, "m": m, "w": w}


def build_own_multi_nonstrict_p1() -> dict:
    """Own instance 1: Global Q-split circuit on P^1 (g=0, d=3) with 7 non-strict marks:
    78 + 14 X^3 - (X - 1)^3 - 7 (X + 1)^3 - 6 (X - 2)(X + 2)(X - 3) = 0."""
    polys = [
        [Fraction(78), Fraction(0), Fraction(0), Fraction(0)],          # 78
        [Fraction(0), Fraction(0), Fraction(0), Fraction(14)],          # 14 X^3
        [Fraction(1), Fraction(-3), Fraction(3), Fraction(-1)],         # -(X - 1)^3
        [Fraction(-7), Fraction(-21), Fraction(-21), Fraction(-7)],     # -7(X + 1)^3
        [Fraction(-72), Fraction(24), Fraction(18), Fraction(-6)],      # -6(X-2)(X+2)(X-3)
    ]
    S = {None, Fraction(0), Fraction(1), Fraction(-1), Fraction(2), Fraction(-2), Fraction(3)}
    pts: list[Fraction | None] = [
        None, Fraction(0), Fraction(1), Fraction(-1), Fraction(2), Fraction(-2), Fraction(3),
        Fraction(4), Fraction(-3), Fraction(1, 2),
    ]
    f = {p: [poly_at_point_p1(poly, 3, p) for poly in polys] for p in pts}
    m = {
        None: [3, 0, 0, 0, 0],
        Fraction(0): [0, 3, 0, 0, 0],
        Fraction(1): [0, 0, 3, 0, 0],
        Fraction(-1): [0, 0, 0, 3, 0],
        Fraction(2): [0, 0, 0, 0, 1],
        Fraction(-2): [0, 0, 0, 0, 1],
        Fraction(3): [0, 0, 0, 0, 1],
    }
    for p in pts:
        if p not in S:
            m[p] = [0, 0, 0, 0, 0]
    w = {p: 0 for p in pts}
    return {"g": 0, "d": 3, "S": S, "T": set(S), "points": pts, "f": f, "m": m, "w": w}


def build_own_genus1_extra_wronskian_zero() -> dict:
    """Own instance 2: Higher genus g = 1, d = 6, S = {0,1,2} subsetneq T = {0,1,2,3} subsetneq P = {0..4}.
    All marks in S are strict, yet 6*chi - d = 18 - 6 = 12 > 0 due to w(3) = 12 outside S."""
    base = build_edge(include_outside_point=False)
    z = lambda k: TruncSeries({k: Fraction(1)})
    one = z(0)
    four = TruncSeries({0: Fraction(4)})
    f = dict(base["f"])
    m = dict(base["m"])
    w = dict(base["w"])
    # p = 3 in T \ S: all five sections are units summing to 0, W_4 has order (0+1+4+13)-6 = 12
    f[3] = [one, one + z(1), one + z(4), one + z(13), -(four + z(1) + z(4) + z(13))]
    m[3] = [0, 0, 0, 0, 0]
    w[3] = 12
    # p = 4 not in T: all five sections are units summing to 0, W_4 has order (0+1+2+3)-6 = 0
    f[4] = [one, one + z(1), one + z(2), one + z(3), -(four + z(1) + z(2) + z(3))]
    m[4] = [0, 0, 0, 0, 0]
    w[4] = 0
    return {"g": 1, "d": 6, "S": {0, 1, 2}, "T": {0, 1, 2, 3}, "points": [0, 1, 2, 3, 4], "f": f, "m": m, "w": w}


def main() -> int:
    print("=== Running Independent Cleanroom Audit Suite for Frozen.lean (C1) ===")

    # 1. Satisfier control: Frozen.good
    good = build_good()
    check_statement_and_consumer("Frozen.good (satisfier)", good)
    require(is_strict(good["m"][Fraction(0)]) and strict_triple(good["m"][Fraction(0)]) == (1, 2, 3), "good strict mark")
    require(not is_strict(good["m"][Fraction(-1)]), "good non-strict mark")
    require(any(p not in good["S"] for p in good["points"]), "good off-support point")

    # 2. Excluded control: Frozen.bad
    bad = build_bad()
    bad_hyp = check_hyp(bad)
    require(not bad_hyp["relation"], "Frozen.bad must fail Hyp.relation")
    other_fields = [k for k in bad_hyp if k != "relation"]
    require(all(bad_hyp[k] for k in other_fields), f"Frozen.bad should satisfy all other Hyp fields: {bad_hyp}")
    sum_c0 = sum((bad["f"][Fraction(0)][i].coeff(0) for i in range(5)), Fraction(0))
    require(sum_c0 == Fraction(2), f"Frozen.bad constant coeff sum at 0 expected 2, got {sum_c0}")
    print(f"[PASS] Frozen.bad (excluded): Hyp.relation=False (coeff_0 sum at 0 is {sum_c0}), other 9 Hyp fields=True")

    # 2b. Adversarial probe: dropping Hyp.relation lets D(f, 0) vanish identically while keeping other 9 Hyp fields
    broken_rel = build_edge()
    broken_rel["f"] = dict(broken_rel["f"])
    # At mark 0, f_3 = 1 and m_4 = 0; replace f_4 with +1 so f_3 == f_4 (still order 0, W_4 unchanged!)
    broken_rel["f"][0] = list(broken_rel["f"][0])
    broken_rel["f"][0][4] = TruncSeries({0: Fraction(1)})
    br_hyp = check_hyp(broken_rel)
    require(not br_hyp["relation"] and all(br_hyp[k] for k in br_hyp if k != "relation"), "broken_rel Hyp profile")
    require(not norm_diff(broken_rel["f"][0], 0).is_nonzero(), "broken_rel must collapse D(f_0, 0) to 0 without relation")
    print("[PASS] Adversarial relation-drop probe: without Hyp.relation, D(f_0, 0) == 0 despite other 9 Hyp fields holding")

    # 3. Boundary control: Frozen.edge (and extended with off-support point p=3 for Consumer non-mark check)
    edge = build_edge(include_outside_point=False)
    check_statement_and_consumer("Frozen.edge (boundary d=6*chi)", edge)
    for idx, expected_c in enumerate([Fraction(-540), Fraction(540), Fraction(180)]):
        w4 = wronskian(edge["f"][idx], 4)
        require(w4.c == {4: expected_c}, f"edgeW mismatch at {idx}: {w4.c}")
    require(norm_diff(edge["f"][0], 4).coeff(-6) == Fraction(-540), "edge D(f 0, 4).coeff(-6) == -540")
    require(signed_v(edge["m"][0], 4) == Fraction(-540), "signedV edge.m 0 4 == -540")
    require(signed_v(good["m"][Fraction(0)], 4) == Fraction(12), "signedV good(0) 4 == 12")
    require(signed_v(good["m"][Fraction(0)], 0) == Fraction(-12), "signedV good(0) 0 == -12")
    require(signed_v(good["m"][Fraction(-1)], 0) == Fraction(0), "signedV good(-1) 0 == 0")
    require(signed_v([0, 0, 0, 1, 2], 0) == Fraction(0), "signedV [0,0,0,1,2] 0 == 0")
    print("[PASS] Frozen.boundary exact numerical checks (-540, 540, 180, 12, -12, 0, 0)")

    edge_ext = build_edge(include_outside_point=True)
    check_statement_and_consumer("Frozen.edge + off-support point (Consumer p notin S)", edge_ext)

    # 4. Own instance 1: Global Q-split P^1 circuit with 7 non-strict marks
    own1 = build_own_multi_nonstrict_p1()
    check_statement_and_consumer("Own instance 1 (P^1 circuit, 7 non-strict marks)", own1)

    # 5. Own instance 2: Genus 1 with S subsetneq T subsetneq P and extra Wronskian zero outside S
    own2 = build_own_genus1_extra_wronskian_zero()
    check_statement_and_consumer("Own instance 2 (g=1, S subsetneq T subsetneq P)", own2)

    print("=== ALL CHECKS PASSED ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
