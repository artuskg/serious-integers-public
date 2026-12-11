#!/usr/bin/env python3
"""Integral old/new gluing on the discriminant-two Brandt character lattice.

uv run --offline --with sympy python3 -B attacks/checks/astra_w17_axiomd_oldnew_vs_newnew_check.py --selftest
Use --resume for a checked checkpoint, or --stage NAME for a single calculation.
"""
import argparse
import fcntl
import hashlib
import itertools
import json
import math
import os
import signal
import subprocess
import sys
import tarfile
import time
from collections import Counter, defaultdict, deque
from functools import lru_cache
from pathlib import Path

sys.dont_write_bytecode = True
import sympy as sp

CHECKS = Path(__file__).resolve().parent
ROOT = CHECKS.parents[1]
PIN = "904c497ac844b3982910fa622b30a5dafd3f1121"
INFRA = "02e4a64ec062c0b3ddf32805e8c94a6e88021fcf"
WIKI = "7e43a11e90ebb9026911786c1a0a47339ca63f90"
SEAL = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
SOURCES = ("attacks/checks/front2_fable_check.py",
           "attacks/checks/webui_audit_w6_01_04_carbon_check.py",
           "attacks/checks/webui_audit_w4_01_02_carbon_check.py",
           "attacks/checks/astra_w17_wild_mason_and_frey_rival3p_check.py",
           "attacks/wave-17/astra_w17_wild_mason_and_frey_rival3p.md",
           "attacks/wave-01/front2_fable.md", "STRENGTH_LEDGER.md")
# Given optimal geometric component orders. The degrees are output comparisons only.
CASES = dict(zip("3456789or", [(8, 4), (16, 128), (24, 1536), (32, 8192),
                             (40, 368640), (48, 6291456), (56, 10149888),
                             (4, 335872), (4, 573440)]))


def require(test, reason):
    if not test:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def custody():
    require(digest(TAR.read_bytes()) == SEAL, "archive SHA-256")
    with tarfile.open(TAR, "r:") as archive:
        members = [m for m in archive if m.isfile()]
        names = ["statements_only/" + m.name for m in members]
        tree = git("ls-tree", "-r", "--name-only", PIN, "statements_only").decode().splitlines()
        require(len(members) == 41 and set(names) == {p for p in tree if p.endswith(".lean")},
                "archive census")
        for m, name in zip(members, names):
            require(archive.extractfile(m).read() == git("show", f"{PIN}:{name}")
                    == (ROOT / name).read_bytes(), "archive member")
    sources = {}
    for path in SOURCES:
        data = git("show", f"{PIN}:{path}")
        require(data == (ROOT / path).read_bytes(), "pinned input " + path)
        if path.startswith("attacks/checks/"):
            require(data == git("show", f"{INFRA}:{path}"), "infrastructure pin")
        sources[path] = digest(data)
    index = git("show", f"{WIKI}:wiki/INDEX.md")
    require(b"Wiki v19" in index, "curation pin")
    return dict(pin=PIN, infrastructure=INFRA, wiki=WIKI, wiki_index=digest(index),
                archive=SEAL, bytes=TAR.stat().st_size, members=len(members), sources=sources)


@lru_cache(maxsize=None)
def brandt(M):
    from webui_audit_w6_01_04_carbon_check import PureHurwitzBrandt
    return PureHurwitzBrandt(M)


def subsets(items, proper=False):
    return (sub for size in range(len(items) + int(not proper))
            for sub in itertools.combinations(items, size))


def divisors(M):
    return sorted(math.prod(s) for s in subsets(brandt(M).qs, proper=True))


@lru_cache(maxsize=None)
def primitive_rank(M):
    # Remove the single Eisenstein line before inverting cusp multiplicities.
    return brandt(M).V - 1 - sum(2**len(brandt(M//D).qs) * primitive_rank(D)
                                for D in divisors(M))


def trace_rank(M, faces):
    return 1 + sum(2**len(brandt(M//D).qs) * primitive_rank(D)
                   for D in divisors(M) if any(d % D == 0 for d in faces))


def curve_data(label):
    from front2_fable_check import frey, frey_conductor, frey_minimal
    if label.isdigit():
        a = 1 << int(label)
        triple = (a*a-1, 1, a*a)
    else:
        triple = {"o": (1507, 32, 1539), "r": (11, 2592, 2603)}[label]
    A, B, _ = frey(*triple)
    N, _ = frey_conductor(A, B)
    return N, frey_minimal(A, B)


def geometry(label):
    from front2_fable_check import ap_weierstrass
    N, model = curve_data(label)
    high = brandt(N//2)
    perms = {q: high.atkin_lehner_perm(q) for q in (2, *high.qs)}
    signs = {q: ap_weierstrass(model, q) * (1 if q == 2 else -1) for q in perms}
    return high, perms, signs, model


def signed_orbits(size, perms, signs):
    roots, indices, seen = [], {}, set()
    for root in range(size):
        if root in seen:
            continue
        orbit = {root: 1}
        conflict = False
        for q, perm in perms.items():
            moved = {perm[v]: signs[q]*s for v, s in orbit.items()}
            conflict |= any(v in orbit and orbit[v] != s for v, s in moved.items())
            orbit.update(moved)
        seen.update(orbit)
        if not conflict:
            index = len(roots)
            roots.append(root)
            indices.update({v: (index, s) for v, s in orbit.items()})
    return roots, indices


def line(label):
    from front2_fable_check import ap_weierstrass
    from webui_audit_w6_01_04_carbon_check import apply_dests_int, nullvec_1d_mod_prime
    high, perms, signs, model = geometry(label)
    roots, indices = signed_orbits(high.V, perms, signs)
    size, prime = len(roots), 1000003
    matrix = [[0]*size for _ in roots]
    good = [int(p) for p in sp.primerange(3, 60) if 2*high.M % p][:5]
    for power, p in enumerate(good, 1):
        coeff = pow(104729, power, prime)
        adj = high.hecke_col_dests(p)
        ap = ap_weierstrass(model, p)
        for i, u in enumerate(roots):
            matrix[i][i] -= coeff*ap
            for v in adj[u]:
                if v in indices:
                    j, s = indices[v]
                    matrix[i][j] += coeff*s*high.w[v]*pow(high.w[u], -1, prime)
    sol = nullvec_1d_mod_prime(matrix, prime)
    vector = [0]*high.V
    for u, (j, s) in indices.items():
        vector[u] = s*sol[j]
    require(math.gcd(*vector) == 1 and sum(vector) == 0, "primitive augmentation vector")
    for q in [*good, *perms]:
        ap = ap_weierstrass(model, q)
        require(apply_dests_int(high.hecke_col_dests(q), vector) == [ap*x for x in vector],
                "full Brandt eigenvector")
    beta = [w*x for w, x in zip(high.w, vector)]
    norm = sum(x*y for x, y in zip(vector, beta))
    g = math.gcd(*(y-beta[0] for y in beta))
    c, degree = CASES[label]
    require(c*norm == degree*g*g and c % g == 0, "component comparison")
    return dict(N=2*high.M, V=high.V, chamber=size, good=good, U=norm, g=g, c=c,
                degree=degree, vector=vector, vector_sha=digest(canonical(vector)))


def trace_maps(high, perms, D):
    low = brandt(D)
    keep = [(high.qs.index(q), stride) for q, stride in zip(low.qs, low.strides)]
    maps = [[low.s2v[sum(digs[i]*s for i, s in keep)] for digs in high.rep_digs]]
    for q in high.qs:
        if D % q:
            maps += [[f[u] for u in perms[q]] for f in maps]
    return maps


def check_new(vector, maps):
    for phi in maps:
        trace = [0]*(max(phi)+1)
        for j, x in zip(phi, vector):
            trace[j] += x
        require(not any(trace), "nonzero degeneracy trace")


def binary_rows(maps):
    rows, blocks = [], []
    for phi in maps:
        n = max(phi)+1
        local = [0]*n
        for i, j in enumerate(phi):
            local[j] |= 1 << i
        blocks.append((len(rows), n))
        rows.extend(local)
    return rows, blocks


def xor_reduce(basis, row):
    combo = 0
    while row:
        pivot = row.bit_length()-1
        if pivot not in basis:
            break
        b, c = basis[pivot]
        row ^= b
        combo ^= c
    return row, combo


def bit_sum(first, second):
    """Bit planes of a coordinatewise nonnegative integer sum."""
    out, carry = [], 0
    for j in range(max(len(first), len(second))):
        a = first[j] if j < len(first) else 0
        b = second[j] if j < len(second) else 0
        out.append(a ^ b ^ carry)
        carry = (a & b) | (carry & (a ^ b))
    if carry:
        out.append(carry)
    return out


def redundant_rows(high, faces, by_D):
    """Remove odd-unit pivot minors of explicit integral marginal relations."""
    offsets, blocks = {}, []
    offset = 0
    for D in faces:
        for j, phi in enumerate(by_D[D]):
            size = max(phi)+1
            offsets[D, j] = offset
            blocks.append(((1 << size)-1) << offset)
            offset += size
    basis, ternary, relations = {}, {}, []
    def relation(positive, negative):
        relations.append((positive, negative))
        residue, _ = xor_reduce(basis, positive | negative)
        if residue:
            basis[residue.bit_length()-1] = (residue, 0)
        # Rank of the exact *relations* mod 3 gives an independent upper
        # bound on the rational rank of the trace matrix, including at 2.
        a, b = positive, negative
        while a or b:
            pivot = (a | b).bit_length()-1
            bit = 1 << pivot
            if pivot not in ternary:
                ternary[pivot] = (a, b) if a & bit else (b, a)
                break
            c, d = ternary[pivot]
            if a & bit:
                c, d = d, c
            occ, other = a | b, c | d
            a, b = (a & ~other) | (c & ~occ) | (b & d), (b & ~other) | (d & ~occ) | (a & c)
    # The sum over every block is the same constant functional.
    for block in blocks[1:]:
        relation(blocks[0], block)
    for D, E in itertools.combinations(faces, 2):
        q, p = high.M//D, high.M//E
        low_D, low_E = brandt(D), brandt(E)
        common = math.gcd(D, E)
        left = trace_maps(low_D, {p: low_D.atkin_lehner_perm(p)}, common)
        right = trace_maps(low_E, {q: low_E.atkin_lehner_perm(q)}, common)
        for a, b in itertools.product(range(2), repeat=2):
            first, second = left[b], right[a]
            require(all(first[i] == second[j] for i, j in zip(by_D[D][a], by_D[E][b])),
                    "commuting degeneracy square")
            masks_D = binary_rows([first])[0]
            masks_E = binary_rows([second])[0]
            for u, v in zip(masks_D, masks_E):
                relation(u << offsets[D, a], v << offsets[E, b])
    wanted = offset-trace_rank(high.M, faces)
    if max(len(basis), len(ternary)) < wanted:
        # Marginal relations can lose rank in characteristics 2 and 3.
        # Every modular independent minor is a valid rational rank witness.
        pivots = {}
        prime = 101
        for positive, negative in relations:
            row = {}
            for mask, sign in [(positive, 1), (negative, -1)]:
                while mask:
                    bit = mask & -mask
                    row[bit.bit_length()-1] = sign % prime
                    mask ^= bit
            while row:
                j = max(row)
                a = row[j]
                if j not in pivots:
                    inv = pow(a, -1, prime)
                    pivots[j] = {i: x*inv % prime for i, x in row.items()}
                    break
                for i, x in pivots[j].items():
                    y = (row.get(i, 0)-a*x) % prime
                    if y:
                        row[i] = y
                    else:
                        row.pop(i, None)
        require(len(pivots) == wanted, "independent rational upper rank")
    else:
        require(max(len(basis), len(ternary)) == wanted, "marginal relation rank")
    return set(basis)


def two_content(maps, target_rank, beta, cap, omitted):
    rows, blocks = binary_rows(maps)
    basis, relations, extra = {}, [], []
    for i, row in enumerate(rows):
        if i in omitted:
            continue
        residue, combo = xor_reduce(basis, row)
        combo ^= 1 << i
        if residue:
            basis[residue.bit_length()-1] = (residue, combo)
        else:
            relations.append(combo)
    initial = len(basis)
    require(initial <= target_rank, "binary rank exceeds rational rank")

    def sum_rows(mask):
        result = []
        for start, n in blocks:
            bits = (mask >> start) & ((1 << n)-1)
            union = 0
            while bits:
                bit = bits & -bits
                union |= rows[start + bit.bit_length()-1]
                bits ^= bit
            if union:
                result = bit_sum(result, [union])
        bits = mask >> len(rows)
        while bits:
            bit = bits & -bits
            result = bit_sum(result, extra[bit.bit_length()-1])
            bits ^= bit
        return result

    def half(row, combo):
        total = bit_sum(row, sum_rows(combo))
        require(not total or total[0] == 0, "nonintegral halving")
        return total[1:]

    # Each added vector is integral in the rational row span. Reaching the
    # rational rank with independent reductions certifies local saturation.
    depth = 0
    first_halves = []
    for depth in range(1, 9):
        for i, mask in enumerate(relations):
            if len(basis) == target_rank:
                break
            if i == len(first_halves):
                first_halves.append(half([], mask))
            current = first_halves[i]
            for _ in range(depth):
                if not current:
                    break
                residue, combo = xor_reduce(basis, current[0])
                if residue:
                    combo ^= 1 << (len(rows)+len(extra))
                    basis[residue.bit_length()-1] = (residue, combo)
                    extra.append(current)
                    break
                current = half(current, combo)
        if len(basis) == target_rank:
            break
    require(len(basis) == target_rank, "incomplete local saturation")
    shift = min(beta)
    shifted = [v-shift for v in beta]  # Constants are in the trace row space.
    current = [sum(1 << i for i, v in enumerate(shifted) if (v >> j) & 1)
               for j in range(max(shifted).bit_length())]
    power = 0
    while power < cap:
        residue, combo = xor_reduce(basis, current[0] if current else 0)
        if residue:
            break
        current = half(current, combo)
        power += 1
    return 2**power, initial, len(extra), depth


def signed_rows(high, perms, signs, first_maps, beta):
    # At odd primes the character projector is integral. One orientation per
    # divisor suffices on this chamber; the orbit multiplicities in F matter.
    roots, indices = signed_orbits(high.V, perms, signs)
    F = [0]*len(roots)
    for v, (j, s) in indices.items():
        F[j] += s*beta[v]
    rows = set()
    for phi in first_maps:
        counts = defaultdict(Counter)
        for v, (j, s) in indices.items():
            counts[phi[v]][j] += s
        for entries in counts.values():
            row = sorted((j, a) for j, a in entries.items() if a)
            if row:
                g = math.gcd(*(a for _, a in row)) * (1 if row[0][1] > 0 else -1)
                rows.add(tuple((j, a//g) for j, a in row))
    return sorted(rows, key=lambda r: (len(r), r)), F


def local_basis(rows, p):
    """Fraction-free rational elimination with unit pivots at p."""
    basis = []
    for entries in rows:
        row = dict(entries)
        for j, other in basis:
            if j not in row:
                continue
            a, b = row[j], other[j]
            g = math.gcd(a, b)
            a, b = a//g, b//g
            if b != 1:
                row = {i: b*x for i, x in row.items()}
            for i, x in other.items():
                value = row.get(i, 0)-a*x
                if value:
                    row[i] = value
                else:
                    row.pop(i, None)
            if not row:
                break
            g = math.gcd(*row.values())
            if g > 1:
                row = {i: x//g for i, x in row.items()}
        if row:
            g = math.gcd(*row.values())
            row = {i: x//g for i, x in row.items()}
            _, pivot = min((abs(x), i) for i, x in row.items() if x % p)
            basis.append((pivot, row))
    return basis


def local_content(rows, functional, p, cap):
    basis = local_basis(rows, p)
    modulus = p**cap
    residual = [a % modulus for a in functional]
    for j, row in basis:
        a = residual[j]*pow(row[j], -1, modulus) % modulus
        if a:
            for i, x in row.items():
                residual[i] = (residual[i]-a*x) % modulus
    return math.gcd(modulus, *residual), len(basis)


def visible(high, perms, signs, rec, faces, maps_by_D):
    maps = [phi for D in faces for phi in maps_by_D[D]]
    check_new(rec["vector"], maps)
    beta = [w*x for w, x in zip(high.w, rec["vector"])]
    rank = trace_rank(high.M, faces)
    factors = dict(sp.factorint(rec["U"]))
    omitted = redundant_rows(high, faces, maps_by_D)
    h, initial, added, depth = two_content(maps, rank, beta, factors.pop(2), omitted)
    odd = {}
    if factors:
        rows, F = signed_rows(high, perms, signs, [maps_by_D[D][0] for D in faces], beta)
        for p, cap in factors.items():
            part, rank_odd = local_content(rows, F, p, cap)
            h *= part
            odd[str(p)] = [part, rank_odd]
    g, U, c = (rec[k] for k in ("g", "U", "c"))
    require(h % g == 0 and U % h == 0, "lattice content divisibilities")
    old, new, component = h//g, U//h, c//g
    require(old*new*component == rec["degree"], "three-factor identity")
    return dict(h=h, old=old, new=new, component=component, rank=rank,
                rank_mod2=initial, halves=added, depth=depth, odd=odd)


def incidence_rows(maps):
    rows = []
    for phi in maps:
        bucket = defaultdict(list)
        for i, j in enumerate(phi):
            bucket[j].append((i, 1))
        rows.extend(bucket.values())
    return rows


def smith_two_exponents(rows, bits):
    """Smith valuations of a full-column-rank map, certified below the chosen precision."""
    mod, depth = 1 << bits, 0
    exponents = []
    while rows and rows[0]:
        pivot = next(((i, j) for i, r in enumerate(rows) for j, x in enumerate(r) if x & 1), None)
        if pivot is None:
            depth += 1
            require(depth < bits, "Euler test needs more precision")
            mod //= 2
            rows = [[x//2 for x in r] for r in rows]
            continue
        i, j = pivot
        row = rows.pop(i)
        inv = pow(row[j], -1, mod)
        for k, other in enumerate(rows):
            a = inv*other[j] % mod
            rows[k] = [(x-a*y) % mod for t, (x, y) in enumerate(zip(other, row)) if t != j]
        exponents.append(depth)
    return exponents


def primitive_euler(label):
    """Local level-raising test on every primitive lower level of the four small cases."""
    from front2_fable_check import ap_weierstrass
    from webui_audit_w6_01_04_carbon_check import apply_dests_int
    high, _, _, model = geometry(label)
    out = {}
    bits, modulus = 24, 1 << 24
    for D in divisors(high.M):
        size = primitive_rank(D)
        if not size:
            continue
        low = brandt(D)
        perms = {q: low.atkin_lehner_perm(q) for q in low.qs}
        maps = [phi for q in low.qs for phi in trace_maps(low, perms, D//q)]
        constraints = local_basis(incidence_rows(maps), 2)
        pivots = {j for j, _ in constraints}
        free = sorted(set(range(low.V)) - pivots)
        require(len(free) == size, "primitive lower space")
        cols = []
        for j in free:
            vec = [0]*low.V
            vec[j] = 1
            for pivot, row in reversed(constraints):
                vec[pivot] = -sum(a*vec[t] for t, a in row.items())*pow(row[pivot], -1, modulus) % modulus
            cols.append(vec)
        matrices, traces = [], {}
        for q in high.qs:
            if D % q == 0:
                continue
            adj = low.hecke_col_dests(q)
            target = (q+1)*ap_weierstrass(model, q)
            images = [apply_dests_int(adj, col) for col in cols]
            if size == 1:
                trace = images[0][free[0]] % modulus
                if trace > modulus//2:
                    trace -= modulus
                require(trace*trace <= 4*q and 4*q < modulus, "rational lower trace")
                traces[str(q)] = trace
            for u in free:
                matrices.append([(im[u]-target*col[u]) % modulus for im, col in zip(images, cols)])
        vals = smith_two_exponents(matrices, bits)
        require(len(vals) == size, "local Euler Smith rank")
        out[str(D)] = [max(vals), traces]
    return out


def lower_order(low, signs, vec, h):
    """Exact additive order of the restricted lower covector on the primitive new lattice."""
    if not primitive_rank(low.M):
        return 1
    perms = {q: low.atkin_lehner_perm(q) for q in (2, *low.qs)}
    faces = [low.M//q for q in low.qs]
    by_D = {D: trace_maps(low, perms, D) for D in faces}
    maps = [phi for D in faces for phi in by_D[D]]
    content = 1
    for p, cap in sp.factorint(h).items():
        if p == 2:
            omitted = redundant_rows(low, faces, by_D)
            part = two_content(maps, trace_rank(low.M, faces), vec, cap, omitted)[0]
        else:
            for q, perm in perms.items():
                delta = vec[perm[0]]-signs[q]*vec[0]
                require(all((vec[j]-signs[q]*vec[i]-delta) % (p**cap) == 0
                            for i, j in enumerate(perm)), "lower character modulo constants")
            rows, F = signed_rows(low, perms, {q: signs[q] for q in perms},
                                  [by_D[D][0] for D in faces], vec)
            part = local_content(rows, F, p, cap)[0]
        content *= part
    return h//content


def graph_witness(high, signs, D, maps, rec, model, expected):
    """Solve the dual graph potential congruence and verify its lower Hecke action."""
    from front2_fable_check import ap_weierstrass
    low, n = brandt(D), brandt(D).V
    q = high.M//D
    beta = [w*x for w, x in zip(high.w, rec["vector"])]
    values = [(x-beta[0])//rec["g"] for x in beta]
    adj = [[] for _ in range(2*n)]
    for u, v, value in zip(*maps, values):
        adj[u].append((n+v, -value))
        adj[n+v].append((u, value))
    pot = {0: 0}
    todo = deque([0])
    while todo:
        u = todo.popleft()
        for v, delta in adj[u]:
            if v not in pot:
                pot[v] = pot[u]+delta
                todo.append(v)
    require(len(pot) == 2*n, "disconnected two-face graph")
    residual = [x-pot[u]+pot[n+v] for u, v, x in zip(*maps, values)]
    h = math.gcd(*residual)
    require(h == expected, "cycle gcd versus saturated traces")
    if h == 1:
        return [q, D, h]
    left = [pot[i] % h for i in range(n)]
    require(math.gcd(h, *(x-left[0] for x in left)) == 1, "primitive lower covector")
    trace = ap_weierstrass(model, q)*(q+1)
    for p in [q, *rec["good"]]:
        ap = trace if p == q else ap_weierstrass(model, p)
        differences = [sum(left[i] for i in dest)-ap*left[j]
                       for j, dest in enumerate(low.hecke_col_dests(p))]
        require(all((a-differences[0]) % h == 0 for a in differences),
                "lower Hecke action modulo constants")
    restrictions = {}
    for d in [*divisors(D), D]:
        if not primitive_rank(d):
            continue
        small = brandt(d)
        perms = {p: low.atkin_lehner_perm(p) for p in low.qs if d % p}
        orders = []
        for phi in trace_maps(low, perms, d):
            transfer = [0]*small.V
            for i, j in enumerate(phi):
                transfer[j] += left[i]*(small.w[j]//low.w[i])
            orders.append(lower_order(small, signs, transfer, h))
        restrictions[str(d)] = math.lcm(*orders)
    return [q, D, h, trace, digest(canonical(left)), restrictions]


def calculate(label, mode, rec):
    high, perms, signs, model = geometry(label)
    maxfaces = [high.M//q for q in high.qs]
    chosen = divisors(high.M) if mode == "divisors" else maxfaces
    by_D = {D: trace_maps(high, perms, D) for D in chosen}
    if mode == "split":
        return visible(high, perms, signs, rec, maxfaces, by_D)
    if mode == "divisors":
        out, graphs = {}, []
        for D in chosen:
            row = visible(high, perms, signs, rec, [D], by_D)
            out[str(D)] = row["old"]
            if D in maxfaces:
                graphs.append(graph_witness(high, signs, D, by_D[D], rec, model, row["old"]))
        return dict(indices=out, one_prime=graphs)
    count = int(mode[-1])
    joins = {}
    for faces in itertools.combinations(maxfaces, count):
        primes = [high.M//D for D in faces]
        key = ",".join(map(str, primes))
        joins[key] = visible(high, perms, signs, rec, faces, by_D)["old"]
    return joins


def tensor_checks(high, perms, D):
    low = brandt(D)
    maps = trace_maps(high, perms, D)
    missing = [q for q in high.qs if D % q]
    expected = [[Counter({j: 1}) for j in range(low.V)]]
    for q in missing:
        adjacency = low.hecke_col_dests(q)
        new = []
        for columns in expected:
            images = []
            for col in columns:
                image = Counter()
                for u, coeff in col.items():
                    for v in adjacency[u]:
                        image[v] += coeff
                images.append(image)
            new.append(images)
        expected += new
    for mask, (phi, image) in enumerate(zip(maps, expected)):
        observed = [Counter() for _ in range(low.V)]
        for w, source, dest in zip(high.w, maps[0], phi):
            require(low.w[source] % w == 0, "weighted transfer integrality")
            observed[source][dest] += low.w[source]//w
        scale = math.prod(q+1 for j, q in enumerate(missing) if not ((mask >> j) & 1))
        require(all(dict(a) == {j: scale*x for j, x in b.items()}
                    for a, b in zip(observed, image)), "tensor Gram block")
    return len(maps)**2


def gram(label):
    high, perms, _, _ = geometry(label)
    return {str(D): tensor_checks(high, perms, D) for D in divisors(high.M)}


def matrix_content(matrix, denominator):
    g = abs(denominator)
    for x in matrix.iter_values():
        g = math.gcd(g, int(x))
        if g == 1:
            break
    return g


def projectors(label, rec):
    """Independent full-lattice projector and exact Gram exponents at the four small levels."""
    high, perms, _, _ = geometry(label)
    n = high.V-1
    eye = sp.eye(n).to_DM()
    combined, den = eye, 1
    local = {}
    for q in high.qs:
        D, s = high.M//q, q+1
        low = brandt(D)
        h = low.V-1
        if not h:
            local[str(q)] = [1, 1, 1, 1]
            continue
        maps = trace_maps(high, perms, D)
        cols = [Counter(col) for col in low.hecke_col_dests(q)]
        T = sp.Matrix(h, h, lambda i, j: cols[j+1][i+1]-cols[0][i+1])
        polynomial = T.charpoly().as_poly()
        minus = int(polynomial.eval(s))
        plus = (-1)**h * int(polynomial.eval(-s))
        H = (s*s*sp.eye(h)-T*T).to_DM()
        adj, denom = H.inv_den()
        off = -T.to_DM()*adj
        diag = s*adj
        numerator = diag.hstack(off).vstack(off.hstack(diag))
        common = matrix_content(numerator, int(denom))
        exponent = abs(int(denom))//common
        sign = 1 if int(denom) > 0 else -1
        numerator = numerator.applyfunc(lambda x: sign*x//common)
        require(minus > 0 and plus > 0 and minus*plus % exponent == 0, "Gram exponent")
        pushes, lifts = [], []
        for phi in maps:
            push = sp.Matrix(h, n, lambda i, j: int(phi[j+1] == i+1)-int(phi[0] == i+1))
            lift = sp.Matrix(n, h, lambda i, j: (low.w[phi[i+1]]//high.w[i+1]) *
                             (int(phi[i+1] == j+1)-int(phi[i+1] == 0)))
            pushes.append(push.to_DM())
            lifts.append(lift.to_DM())
        push = pushes[0].vstack(pushes[1])
        lift = lifts[0].hstack(lifts[1])
        require((push*lift*numerator).to_Matrix() == exponent*sp.eye(2*h), "inverse Gram action")
        P = exponent*eye-lift*numerator*push
        common = matrix_content(P, exponent)
        local[str(q)] = [minus, plus, exponent, exponent//common]
        P = P.applyfunc(lambda x: x//common)
        combined = P*combined
        den *= exponent//common
        common = matrix_content(combined, den)
        combined = combined.applyfunc(lambda x: x//common)
        den //= common
    require(combined*combined == den*combined, "joint new projector")
    matrix = combined.to_Matrix()
    require(matrix.trace() == den*primitive_rank(high.M), "joint rational rank")
    v = sp.Matrix(rec["vector"][1:])
    require(matrix*v == den*v, "literal projection fixes f")
    beta = [w*x for w, x in zip(high.w, rec["vector"])]
    cols = [sum((beta[i+1]-beta[0])*matrix[i, j] for i in range(n)) for j in range(n)]
    require(cols == [den*(x-beta[0]) for x in beta[1:]], "self-adjoint action at f")
    # Direct full, unsymmetrized local elimination proves the contents independently.
    maps = [phi for q in high.qs for phi in trace_maps(high, perms, high.M//q)]
    rows = incidence_rows(maps)
    h = 1
    for p, cap in sp.factorint(rec["U"]).items():
        part, rank = local_content(rows, beta, p, cap)
        require(rank == high.V-primitive_rank(high.M), "independent full rank")
        h *= part
    require(den % (h//rec["g"]) == 0, "branch versus joint denominator")
    return dict(local=local, joint_den=den, full_content=h, new_rank=primitive_rank(high.M))


def gram_obstruction():
    dets, examples = [1, 4], []
    for n in range(1, 33):
        while len(dets) <= n:
            dets.append(4*dets[-1]-dets[-2])
        D, prev = dets[n], dets[n-1]
        z = list(reversed(dets[:n]))
        hz = [4*x-(z[i-1] if i else 0)-(z[i+1] if i+1 < n else 0)
              for i, x in enumerate(z)]
        u = D*(D-2*prev)
        require(hz == [D]+[0]*(n-1) and z[-1] == 1 and u > 0 and D > 3**n,
                "primitive Gram class and exponential order")
        require(2*sum(a*b for a, b in zip(z, hz))+u == D*D and u % D == 0,
                "integral glued generator")
        examples.append(D)
    return dict(q=3, ranks=list(range(1, 33)), orders=examples)


def expect_failure(call):
    try:
        call()
    except (ValueError, AssertionError):
        return
    raise ValueError("mutation escaped")


def selftest():
    rec = line("4")
    high, perms, signs, _ = geometry("4")
    faces = [high.M//q for q in high.qs]
    by_D = {D: trace_maps(high, perms, D) for D in faces}
    row = visible(high, perms, signs, rec, faces, by_D)
    require((row["rank_mod2"], row["rank"], row["h"], row["new"]) == (25, 27, 4, 2),
            "binary saturation regression")
    expect_failure(lambda: require(row["rank_mod2"] == row["rank"], "unsaturated"))
    beta = [x*w for x, w in zip(rec["vector"], high.w)]
    rows, F = signed_rows(high, perms, signs, [by_D[D][0] for D in faces], beta)
    signed_h, _ = local_content(rows, F, 2, 3)
    require(signed_h == 8, "signed dyadic control")
    expect_failure(lambda: require(signed_h == row["h"], "signed substitution"))
    expect_failure(lambda: require(row["old"]*row["new"] == rec["degree"], "component omitted"))
    expect_failure(lambda: require(row["old"] == 1, "literal projection substituted"))
    v = rec["vector"][:]
    i = next(j for j, x in enumerate(v) if x)
    v[i] += 1
    expect_failure(lambda: check_new(v, [by_D[faces[0]][0]]))
    small, perms, _, _ = geometry("3")
    bad = dict(perms)
    bad[3] = list(range(small.V))
    expect_failure(lambda: tensor_checks(small, bad, 7))
    dummy = dict(data=[1], sha=digest(canonical([2])), ns=1)
    expect_failure(lambda: validate_record(dummy))
    return ["unsaturated mod-2 row rank", "signed-only dyadic content", "component omitted",
            "literal vector projection", "corrupt eigenvector", "wrong second degeneracy",
            "checkpoint payload mutation"]


def validate_record(record):
    require(record["sha"] == digest(canonical(record["data"]))
            and isinstance(record["ns"], int) and 0 < record["ns"] < 15_000_000_000,
            "checkpoint data or stage time")


def timed(call):
    start = time.perf_counter_ns()
    signal.setitimer(signal.ITIMER_REAL, 15)
    try:
        data = call()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    ns = time.perf_counter_ns()-start
    record = dict(data=data, ns=ns, sha=digest(canonical(data)))
    validate_record(record)
    return record


def main():
    require(sys.flags.dont_write_bytecode and __debug__, "use -B and enable assertions")
    def alarm(signum, frame):
        raise TimeoutError("15-second stage limit")
    signal.signal(signal.SIGALRM, alarm)
    fresh = timed(custody)
    stages = {"obstruction": ("obstruction", "")}
    for label in CASES:
        stages["line-"+label] = ("line", label)
        stages["split-"+label] = ("split", label)
        stages["divisors-"+label] = ("divisors", label)
        primes = len(sp.factorint(curve_data(label)[0]//2))
        for size in range(2, primes):
            stages[f"joins{size}-{label}"] = (f"joins{size}", label)
        stages["gram-"+label] = ("gram", label)
        if label in "3456":
            stages["projectors-"+label] = ("projectors", label)
            stages["euler-"+label] = ("euler", label)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=["all", "custody", *stages], default="all")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--checkpoint", type=Path,
                        default=Path.home()/".local/state/astra-wave17/axiomd-oldnew-v1.json")
    args = parser.parse_args()
    identity = dict(tag="astra-axiomd-oldnew-v1", script=digest(Path(__file__).read_bytes()),
                    inputs=fresh["sha"], python=sys.version.split()[0], sympy=sp.__version__)
    cp = args.checkpoint.expanduser().resolve()
    require(cp.suffix == ".json" and not cp.is_relative_to(ROOT), "external JSON checkpoint")
    cp.parent.mkdir(parents=True, exist_ok=True)
    with cp.with_suffix(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        records = {}
        if cp.exists():
            old = json.loads(cp.read_bytes())
            require(old.get("identity", {}).get("tag") == identity["tag"], "unrelated checkpoint")
            if args.resume:
                require(old["identity"] == identity, "checkpoint input identity")
                records = old["stages"]
                for record in records.values():
                    validate_record(record)
        def save(name, record):
            records[name] = record
            pending = cp.with_name(f"{cp.name}.{os.getpid()}.pending")
            with pending.open("x") as stream:
                json.dump(dict(identity=identity, stages=records), stream, separators=(",", ":"))
                stream.flush()
                os.fsync(stream.fileno())
            os.replace(pending, cp)
            print(f"{name} PASS {record['ns']} ns {record['sha']}", flush=True)
        save("custody", fresh)
        if args.stage == "all":
            selected = list(stages)
        elif args.stage == "custody":
            selected = []
        else:
            mode, label = stages[args.stage]
            selected = [args.stage] if mode in ("line", "obstruction") else ["line-"+label, args.stage]
        if args.selftest:
            selected.append("selftest")
        for name in selected:
            if args.resume and name in records:
                print(f"{name} RESUMED {records[name]['sha']}", flush=True)
                continue
            if name == "selftest":
                record = timed(selftest)
            else:
                mode, label = stages[name]
                if mode == "obstruction":
                    record = timed(gram_obstruction)
                elif mode == "line":
                    record = timed(lambda: line(label))
                elif mode == "euler":
                    record = timed(lambda: primitive_euler(label))
                elif mode == "gram":
                    record = timed(lambda: gram(label))
                elif mode == "projectors":
                    record = timed(lambda: projectors(label, records["line-"+label]["data"]))
                else:
                    record = timed(lambda: calculate(label, mode, records["line-"+label]["data"]))
            save(name, record)
        manifest = {name: item["sha"] for name, item in sorted(records.items())}
        print("RESULT", digest(canonical(manifest)))


if __name__ == "__main__":
    main()
