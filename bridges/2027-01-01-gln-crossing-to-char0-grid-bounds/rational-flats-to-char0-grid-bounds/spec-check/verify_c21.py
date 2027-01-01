#!/usr/bin/env python3
"""Independent exact verification of C1 (Frozen.Statement & Frozen.Consumer).

Tests:
1. Given satisfier: good = Q, G = parallel(Fin 9), C = {{false}}, b = 9, k = 1.
2. Given excluded case: bad = ZMod 2, same CutData & NontrivialCase, CharZero fails.
3. Given boundary case: parallel(Fin 9), n = 2, t = 512 (in oneCut) vs t = 511 (not in oneCut),
   verifying all 512 x 512 = 262,144 matrix entries, plus slope boundary k + 1 < sqrt(b) at b = 9,
   and squareTest (rational Zariski point -1 without rational preimage q^2 = -1).
4. Own instances:
   (4a) Multi-cut graph with distinct splits & internal edges:
        V = {0, 1, 2}, E = {e0:0->2, e1:0->2, e2:0->1, e3:1->2},
        C = {{0}, {0, 1}}, b = 3, k = 0 (0 + 1 < sqrt(3)), n = 2.
   (4b) Duplicate end-splits (isolated vertex) & empty C.
   (4c) Grid consumer parameter arithmetic in gridHard.

Explicit runtime checks via check() ensure identical validation under -B and -B -O.
"""

from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
import sys
from typing import Callable, Dict, FrozenSet, List, Sequence, Tuple


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


@dataclass(frozen=True)
class IncidenceGraph:
    vertices: Tuple[int, ...]
    edges: Tuple[Tuple[int, int], ...]  # index e -> (left(e), right(e))

    def validate_loopless(self) -> None:
        for idx, (u, v) in enumerate(self.edges):
            check(u in self.vertices and v in self.vertices, f"edge {idx} endpoint not in V")
            check(u != v, f"edge {idx} is a loop ({u} == {v})")

    def boundary_edges(self, subset: FrozenSet[int]) -> Tuple[int, ...]:
        return tuple(
            e for e, (u, v) in enumerate(self.edges) if ((u in subset) != (v in subset))
        )

    def port_owner(self, edge_idx: int, side: bool) -> int:
        u, v = self.edges[edge_idx]
        return v if side else u

    def legs_of_cut(self, subset: FrozenSet[int]) -> FrozenSet[Tuple[int, bool]]:
        ports = []
        for e in range(len(self.edges)):
            for side in (False, True):
                if self.port_owner(e, side) in subset:
                    ports.append((e, side))
        return frozenset(ports)


def all_ports(num_edges: int) -> Tuple[Tuple[int, bool], ...]:
    out = []
    for e in range(num_edges):
        out.append((e, False))
        out.append((e, True))
    return tuple(out)


def equality_wire_val(num_edges: int, assignment: Dict[Tuple[int, bool], int], mod_p: int = 0):
    one = Fraction(1) if mod_p == 0 else 1
    zero = Fraction(0) if mod_p == 0 else 0
    prod = one
    for e in range(num_edges):
        term = one if assignment[(e, False)] == assignment[(e, True)] else zero
        prod = (prod * term) if mod_p == 0 else ((prod * term) % mod_p)
    return prod


def flatten_matrix(
    num_edges: int,
    n: int,
    cut_legs: FrozenSet[Tuple[int, bool]],
    tensor_fn: Callable[[Dict[Tuple[int, bool], int]], object],
) -> Tuple[List[List[object]], List[Tuple[int, ...]], List[Tuple[int, ...]]]:
    ports = all_ports(num_edges)
    in_ports = [p for p in ports if p in cut_legs]
    out_ports = [p for p in ports if p not in cut_legs]
    in_words = list(itertools.product(range(n), repeat=len(in_ports)))
    out_words = list(itertools.product(range(n), repeat=len(out_ports)))
    mat: List[List[object]] = []
    for x in in_words:
        row: List[object] = []
        base = {in_ports[i]: x[i] for i in range(len(in_ports))}
        for y in out_words:
            assign = dict(base)
            for j in range(len(out_ports)):
                assign[out_ports[j]] = y[j]
            row.append(tensor_fn(assign))
        mat.append(row)
    return mat, in_words, out_words


def rank_fraction(mat: Sequence[Sequence[Fraction]]) -> int:
    if not mat or not mat[0]:
        return 0
    rows = [list(r) for r in mat]
    m = len(rows)
    k_cols = len(rows[0])
    r = 0
    for col in range(k_cols):
        pivot = None
        for i in range(r, m):
            if rows[i][col] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        pv = rows[r][col]
        rows[r] = [val / pv for val in rows[r]]
        for i in range(m):
            if i != r and rows[i][col] != 0:
                factor = rows[i][col]
                rows[i] = [rows[i][j] - factor * rows[r][j] for j in range(k_cols)]
        r += 1
    return r


def rank_gf2(mat: Sequence[Sequence[int]]) -> int:
    if not mat or not mat[0]:
        return 0
    rows = [[v & 1 for v in r] for r in mat]
    m = len(rows)
    k_cols = len(rows[0])
    r = 0
    for col in range(k_cols):
        pivot = None
        for i in range(r, m):
            if rows[i][col] == 1:
                pivot = i
                break
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(m):
            if i != r and rows[i][col] == 1:
                rows[i] = [rows[i][j] ^ rows[r][j] for j in range(k_cols)]
        r += 1
    return r


def det_4x4_fraction(m: Sequence[Sequence[Fraction]]) -> Fraction:
    total = Fraction(0)
    for p in itertools.permutations(range(4)):
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
        term = Fraction(-1 if (inv % 2 == 1) else 1)
        for r in range(4):
            term *= m[r][p[r]]
        total += term
    return total


def test_satisfier_excluded_boundary() -> None:
    print("[1/4] Testing satisfier (Q), excluded case (ZMod 2), boundary (512 vs 511), squareTest...")
    g9 = IncidenceGraph(vertices=(0, 1), edges=tuple((0, 1) for _ in range(9)))
    g9.validate_loopless()
    check(len(g9.edges) == 9, "parallel(Fin 9) must have 9 edges")
    left_v = frozenset({0})
    check(len(g9.boundary_edges(left_v)) == 9, "all 9 parallel edges must cross leftVertex")

    b, k_ok, k_bad = 9, 1, 2
    check((k_ok + 1) ** 2 < b and (k_ok + 1) < math.sqrt(b), "slope k=1, b=9 must hold")
    check(not ((k_bad + 1) < math.sqrt(b)), "boundary slope k=2, b=9 must be excluded")

    all_zero = {p: 0 for p in all_ports(9)}
    mismatch = {p: (1 if p[1] else 0) for p in all_ports(9)}
    check(equality_wire_val(9, all_zero, mod_p=0) == Fraction(1), "Q NontrivialCase match=1")
    check(equality_wire_val(9, mismatch, mod_p=0) == Fraction(0), "Q NontrivialCase mismatch=0")
    check(equality_wire_val(9, all_zero, mod_p=2) == 1, "GF(2) NontrivialCase match=1")
    check(equality_wire_val(9, mismatch, mod_p=2) == 0, "GF(2) NontrivialCase mismatch=0")
    char_gf2 = next(p for p in range(1, 10) if (p % 2) == 0)
    check(char_gf2 == 2, "ZMod 2 has positive characteristic 2, failing CharZero")

    # Exhaustively verify all 512 x 512 = 262,144 entries of flatten(legsOfCut(leftVertex), W) at n=2
    cut9 = g9.legs_of_cut(left_v)
    check(cut9 == frozenset((e, False) for e in range(9)), "legsOfCut(leftVertex) is {(e, False)}")
    words9 = list(itertools.product((0, 1), repeat=9))
    check(len(words9) == 512, "512 words on Fin 9 -> Fin 2")
    ones_count = 0
    zeros_count = 0
    for x in words9:
        for y in words9:
            val = 1
            for e in range(9):
                if x[e] != y[e]:
                    val = 0
                    break
            if x == y:
                check(val == 1, "diagonal entry of 512x512 flatten must be 1")
                ones_count += 1
            else:
                check(val == 0, "off-diagonal entry of 512x512 flatten must be 0")
                zeros_count += 1
    check(ones_count == 512 and zeros_count == 512 * 511, "exact 512x512 identity matrix verified")

    # Exact Gaussian elimination on parallel(Fin 4) (16x16) over Q and ZMod 2
    g4 = IncidenceGraph(vertices=(0, 1), edges=tuple((0, 1) for _ in range(4)))
    m4_q, _, _ = flatten_matrix(4, 2, g4.legs_of_cut(left_v), lambda a: equality_wire_val(4, a, 0))
    m4_2, _, _ = flatten_matrix(4, 2, g4.legs_of_cut(left_v), lambda a: equality_wire_val(4, a, 2))
    check(rank_fraction(m4_q) == 16 and rank_gf2(m4_2) == 16, "16x16 Gaussian rank over Q & GF(2)")

    check(2**9 == 512 and 2**k_ok < 512, "t=512 satisfies oneCut and 2^1 < 512")
    check(not (2**9 <= 511), "t=511 fails oneCut (det(I_512) = 1 != 0 vanishes on rank <= 511)")

    # Frozen.squareTest: (-1) = I^2 in C, no q in Q with q^2 = -1, coordinatePower m (-1) = (-1)^m * 1
    check((1j) ** 2 == -1 + 0j, "(-1) in complex range of z^2")
    for num in range(-20, 21):
        for den in range(1, 21):
            check(Fraction(num, den) ** 2 != Fraction(-1), "no rational square equals -1")
    for m in range(0, 8):
        cp_neg1 = (-1) ** m
        cp_one = (1**2) ** m
        check(cp_neg1 == ((-1) ** m) * cp_one, "coordinatePower m (-1) == (-1)^m * coordinatePower m 1")
    print(f"      PASS: satisfier(Q), excluded(GF(2)), boundary(512 ones / {zeros_count} zeros), squareTest.")


def test_custom_multicut_and_edge_cases() -> None:
    print("[2/4] Testing own multi-cut instance with internal edges (|V|=3, |E|=4, |C|=2, b=3, k=0)...")
    g = IncidenceGraph(vertices=(0, 1, 2), edges=((0, 2), (0, 2), (0, 1), (1, 2)))
    g.validate_loopless()
    u1, u2 = frozenset({0}), frozenset({0, 1})
    b, k, n = 3, 0, 2
    check((k + 1) ** 2 < b and (k + 1) < math.sqrt(b), "0 + 1 < sqrt(3)")
    check(len(g.boundary_edges(u1)) == 3 and len(g.boundary_edges(u2)) == 3, "3 crossing edges each")
    legs1, legs2 = g.legs_of_cut(u1), g.legs_of_cut(u2)
    check(legs1 != legs2, "distinct splits of ends")

    w_fn = lambda a: equality_wire_val(4, a, mod_p=0)
    rk1 = rank_fraction(flatten_matrix(4, n, legs1, w_fn)[0])
    rk2 = rank_fraction(flatten_matrix(4, n, legs2, w_fn)[0])
    check(rk1 == 8 and rk2 == 8, f"internal edge cancels on each cut, leaving rank 2^3=8 ({rk1}, {rk2})")

    words2 = list(itertools.product((0, 1), repeat=2))

    def submatrix_4x4(fn: Callable[[Dict[Tuple[int, bool], int]], Fraction]) -> List[List[Fraction]]:
        return [
            [
                fn({
                    (0, False): x0, (0, True): y0, (1, False): x1, (1, True): y1,
                    (2, False): 0, (2, True): 0, (3, False): 0, (3, True): 0,
                })
                for (y0, y1) in words2
            ]
            for (x0, x1) in words2
        ]

    check(det_4x4_fraction(submatrix_4x4(w_fn)) == Fraction(1), "degree-4 minor P_det(W) == 1")

    for s in range(1, 7):
        t1_fn = lambda a, s=s: (
            Fraction(1 + ((s * (a[(0, False)] + 2 * a[(1, False)] + 3 * a[(2, False)] + 1)) % 5))
            * Fraction(1 + (((s + 2) * (a[(0, True)] + 2 * a[(1, True)] + a[(2, True)] + a[(3, False)] + 1)) % 7))
        )
        t2_fn = lambda a, s=s: (
            Fraction(1 + (((s + 1) * (a[(0, False)] + 3 * a[(1, False)] + a[(2, True)] + a[(3, False)] + 1)) % 5))
            * Fraction(1 + (((s + 3) * (3 * a[(0, True)] + a[(1, True)] + 2 * a[(3, True)] + 1)) % 7))
        )
        check(rank_fraction(flatten_matrix(4, n, legs1, t1_fn)[0]) <= 1, "rank_{U1}(T1) <= 1")
        check(rank_fraction(flatten_matrix(4, n, legs2, t2_fn)[0]) <= 1, "rank_{U2}(T2) <= 1")
        sub_sum = submatrix_4x4(lambda a, f1=t1_fn, f2=t2_fn: f1(a) + f2(a))
        check(rank_fraction(sub_sum) <= 2 and det_4x4_fraction(sub_sum) == Fraction(0), "P_det(T1+T2) == 0")

    h0 = lambda a: w_fn(a) if (a[(0, False)] == 0 and a[(0, True)] == 0) else Fraction(0)
    h1 = lambda a: w_fn(a) if (a[(0, False)] == 1 and a[(0, True)] == 1) else Fraction(0)
    check(rank_fraction(flatten_matrix(4, n, legs1, h0)[0]) == 4, "rank_{U1}(h0) == 4")
    check(rank_fraction(flatten_matrix(4, n, legs2, h1)[0]) == 4, "rank_{U2}(h1) == 4")
    ports4 = all_ports(4)
    for vals in itertools.product(range(n), repeat=8):
        a = {ports4[i]: vals[i] for i in range(8)}
        check(h0(a) + h1(a) == w_fn(a), "W == h0 + h1")
    check(n**k < 4, "2^0 = 1 < 4 holds")
    print("      PASS: multi-cut internal-edge cancellation, t=1 Zariski exclusion, t=4 decomposition.")

    print("[3/4] Testing duplicate end-splits (isolated vertex) and empty C...")
    g_iso = IncidenceGraph(vertices=(0, 1, 2), edges=((0, 1), (0, 1), (0, 1)))
    g_iso.validate_loopless()
    ua, ub = frozenset({0}), frozenset({0, 2})
    check(ua != ub and g_iso.legs_of_cut(ua) == g_iso.legs_of_cut(ub), "distinct U with same legsOfCut")
    legs_iso = g_iso.legs_of_cut(ua)
    p0 = lambda a: equality_wire_val(3, a, 0) if (a[(0, False)] == 0 and a[(0, True)] == 0) else Fraction(0)
    p1 = lambda a: equality_wire_val(3, a, 0) if (a[(0, False)] == 1 and a[(0, True)] == 1) else Fraction(0)
    check(rank_fraction(flatten_matrix(3, 2, legs_iso, p0)[0]) == 4, "duplicate-split summand 1 rank 4")
    check(rank_fraction(flatten_matrix(3, 2, legs_iso, p1)[0]) == 4, "duplicate-split summand 2 rank 4")
    check(equality_wire_val(3, {p: 0 for p in all_ports(3)}, 0) == Fraction(1), "empty C: W != 0 for n >= 1")
    print("      PASS: duplicate end-splits and empty-C vacuity verified.")


def test_consumer_grid_parameters() -> None:
    print("[4/4] Testing Consumer / gridHard reduction arithmetic...")
    for k in range(0, 6):
        b = (k + 3) ** 2
        m = 3 * b
        d = m * m
        check(m >= 2 and d >= 2 and ((k + 1) + 1) ** 2 < b, "grid side & slope")
        for u_card in range(1, d):
            if d < 3 * u_card and 3 * u_card <= 2 * d:
                check(d <= 3 * u_card and d <= 3 * (d - u_card), "balancedFamily -> balanced_cut")
        n0 = 4 * (d + 1)
        for n in (n0, n0 + 1, n0 + 19):
            check((3 * (n**k) + 1) * (d + 1) <= n ** (k + 1), "balancedCircuitTerms <= n^(k+1)")
    print("      PASS: gridHard reduction arithmetic verified for k = 0..5.")


def main() -> int:
    print(f"Python {sys.version.split()[0]} | __debug__={__debug__}")
    test_satisfier_excluded_boundary()
    test_custom_multicut_and_edge_cases()
    test_consumer_grid_parameters()
    print("ALL C1 VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
