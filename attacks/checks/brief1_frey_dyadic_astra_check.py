#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11,<3.15"
# dependencies = ["sympy==1.14.0", "python-flint==0.9.0", "cypari==2.5.7", "numpy>=1.26"]
# ///
"""Integral modular symbols and degeneracy indices for the dyadic Frey branch.

Run with uv run --script attacks/checks/brief1_frey_dyadic_astra_check.py.
The adjacent Wave 1 checker supplies the integral Manin-symbol presentation.
"""
import argparse
import hashlib
import json
import math
import random
from pathlib import Path

import numpy as np
import sympy as sp
from cypari import pari
from flint import ctx, fmpz_mat, nmod_mat
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

import front2_fable_check as ms


def pair(row, column):
    return sum(a * column.get(i, 0) for i, a in row.items())


def eigenbasis(space, equation):
    """Isolate and saturate both rank-two eigenspaces in the same cycle basis."""
    n = len(space.hgens)
    primes = list(sp.primefactors(space.N))
    signs = [-ms.ap_weierstrass(equation, p) for p in primes]
    assert all(abs(w) == 1 for w in signs)
    operators = [space.atkin_lehner(p) for p in primes]
    hecke = {}
    sides = []
    for dual in (False, True):
        ops = [ms.transpose(op, n) for op in operators] if dual else operators
        projected = []
        trace = 0
        for j in range(n):
            v = {j: 1}
            for op, sign in zip(ops, signs):
                v = ms.vec_comb([v, ms.mat_vec(op, v)], [1, sign])
            projected.append(v)
            trace += v.get(j, 0)
        dim, rem = divmod(trace, 2 ** len(ops))
        assert rem == 0
        chosen = ms.independent_subset(projected, want=dim)
        assert len(chosen) == dim
        span = [projected[j] for j in chosen]
        del projected
        stacked = [{} for _ in span]
        used = []
        for p in sp.primerange(2, 200):
            if space.N % p == 0:
                continue
            if p not in hecke:
                hecke[p] = space.hecke(p)
            op = ms.transpose(hecke[p], n) if dual else hecke[p]
            ap = ms.ap_weierstrass(equation, p)
            for j, v in enumerate(span):
                row = ms.vec_comb([ms.mat_vec(op, v), v], [1, -ap])
                stacked[j].update({len(used) * n + i: x for i, x in row.items()})
            used.append((p, ap))
            rank, nulls = ms.null_combinations(stacked)
            assert rank <= dim - 2
            if rank == dim - 2:
                break
        assert len(nulls) == 2
        raw = [ms.vec_comb(span, [v.get(i, 0) for i in range(dim)]) for v in nulls]
        b1, b2, index = ms.saturate2(*raw)
        for v in (b1, b2):
            for op, sign in zip(ops, signs):
                assert ms.mat_vec(op, v) == {i: sign * x for i, x in v.items()}
            for p, ap in used:
                op = ms.transpose(hecke[p], n) if dual else hecke[p]
                assert ms.mat_vec(op, v) == {i: ap * x for i, x in v.items() if ap * x}
        sides.append(([b1, b2], index, used, dim))
    return sides


def degeneracy_blocks(high):
    """Stack both pushforwards H(N) -> H(N/p) for every p | N."""
    for p in sp.primefactors(high.N):
        low = ms.modsym(high.N // p)
        for scale in (1, p):
            def image(lift):
                a, b, c, d = lift
                return low.ms(scale * b, d, scale * a, c)
            memo = {}
            block = [{} for _ in low.hgens]
            for j, g in enumerate(high.hgens):
                terms = [high._on_gen(g, image, memo)]
                coeff = [1]
                for e, t in high.treecomb[g].items():
                    terms.append(high._on_gen(e, image, memo))
                    coeff.append(-t)
                v = ms.vec_comb(terms, coeff)
                boundary = ms.vec_comb([low.bd[h] for h in v], list(v.values()))
                assert not boundary
                for h, x in v.items():
                    if h in low.hidx:
                        block[low.hidx[h]][j] = x
            yield p, scale, block


def dimensions(N):
    gnew = sum((-2) ** len(sp.primefactors(d)) * ms.genus_X0(N // d)[0]
               for d in sp.divisors(N))
    return 2 * ms.genus_X0(N)[0], 2 * gnew



def pivots(matrix):
    reduced, rank = matrix.rref(inplace=True)
    cols = []
    j = 0
    for i in range(rank):
        while not reduced[i, j]:
            j += 1
        cols.append(j)
        j += 1
    return cols


def dense(rows, n):
    result = fmpz_mat(len(rows), n)
    for i, row in enumerate(rows):
        for j, x in row.items():
            result[i, j] = x
    return result


def modular(rows, n, prime):
    result = nmod_mat(len(rows), n, prime)
    for i, row in enumerate(rows):
        for j, x in row.items():
            result[i, j] = x
    return result


def integral_kernel(rows, n, nullity):
    """Integer kernel by a rational chart followed by dual row-lattice HNF."""
    prime = 65521
    independent = pivots(modular(rows, n, prime).transpose())
    assert len(independent) == n - nullity
    selected = [rows[i] for i in independent]
    cols = pivots(modular(selected, n, prime))
    free = sorted(set(range(n)) - set(cols))
    left = fmpz_mat([[row.get(j, 0) for j in cols] for row in selected])
    right = fmpz_mat([[-row.get(j, 0) for j in free] for row in selected])
    chart, den = left.solve(right).numer_denom()
    numerator = fmpz_mat(n, nullity)
    for i, j in enumerate(cols):
        for u in range(nullity):
            numerator[j, u] = chart[i, u]
    for u, j in enumerate(free):
        numerator[j, u] = den

    # The row lattice of this numerator already contains den * Z^nullity.
    # Its dual parametrizes exactly the integral vectors in the rational chart.
    h = fmpz_mat(nullity, nullity)
    for i in range(nullity):
        h[i, i] = den
    for start in range(0, n, nullity):
        block = [[numerator[j, u] % den for u in range(nullity)]
                 for j in range(start, min(start + nullity, n))]
        echelon = fmpz_mat(h.tolist() + block).hnf().tolist()
        h = fmpz_mat(echelon[:nullity])
    basis, divisor = h.transpose().solve(numerator.transpose()).transpose().numer_denom()
    assert divisor == 1
    assert (dense(rows, n) * basis).is_zero()
    return basis


def invariants(two):
    snf = smith_normal_form(two, domain=sp.ZZ)
    return tuple(abs(int(snf[i, i])) for i in range(2))


def integral_pair(sides, n):
    b, q = [dense(side[0], n) for side in sides]
    # Fix the otherwise arbitrary GL_2(Z) choices. Q is in row HNF.
    q = q.hnf()
    prod = q * b.transpose()
    m = math.isqrt(abs(int(prod.det())))
    assert m > 0 and invariants(sp.Matrix(prod.tolist())) == (m, m)
    transform = (prod / m).inv()
    b, den = (b.transpose() * transform).numer_denom()
    assert den == 1 and q * b == m * fmpz_mat([[1, 0], [0, 1]])
    for rows in (b.transpose(), q):
        # For two rows this HNF is cheap even at rank 11250.
        assert hermite_normal_form(sp.Matrix(rows.tolist())) == sp.eye(2)
    return b, q, m


def new_congruence(equation, level, bound, newdim):
    """Exact restricted Fourier-lattice congruence number via the Sturm bound."""
    elliptic = pari.ellinit(equation)
    space, _, f = pari.mffromell(elliptic)
    assert len(f) == newdim
    coefficients = pari.mfcoefs(space, bound)
    assert coefficients * f == pari.Col([0] + list(pari.ellan(elliptic, bound)))
    # Columns of lattice = rows of the first Sturm coefficients in mfbasis.
    assert coefficients.denominator() == 1
    lattice = pari.mathnf(coefficients.mattranspose())
    eig = pari.matid(newdim)
    used = []
    for p in sp.primerange(2, 200):
        if eig.ncols() == 1:
            break
        ap = ms.ap_weierstrass(equation, p)
        operator = pari.mfheckemat(space, p)
        eig = eig * pari.matker((operator.mattranspose() - ap) * eig)
        used.append((p, ap))
    assert eig.ncols() == 1
    b = eig[0].Vec()
    b /= b * f
    coeff = pari.matsolve(lattice, b.Col())
    r = int(coeff.denominator())
    assert (r * coeff).denominator() == 1
    # On N-new vectors, U_p = -W_p for p | N. Intersect the rational
    # eigenspaces, then impose integrality by all Sturm coefficients again.
    chamber = pari.matid(newdim)
    for p in sp.primefactors(level):
        ap = ms.ap_weierstrass(equation, p)
        chamber *= pari.matker((pari.mfheckemat(space, p) - ap) * chamber)
    chamber *= chamber.denominator()
    restricted = pari.mathnf((coefficients * chamber).mattranspose())
    rsign = int(pari.matsolve(restricted, (b * chamber).Col()).denominator())
    assert r % rsign == 0 and (2 ** len(sp.primefactors(level))) % (r // rsign) == 0
    return r, rsign, chamber.ncols(), used


def exact_large_pair(space, equation):
    """One Hecke combination. Rank modulo a prime and two exact lifts per side."""
    n, prime = len(space.hgens), 65521
    weights = [(5, 1), (7, 11), (11, 43)]
    pencil = nmod_mat(n, n, prime)
    shift = 0
    for p, weight in weights:
        cols = space.hecke(p)
        shift += weight * ms.ap_weierstrass(equation, p)
        for j, col in enumerate(cols):
            for i, x in col.items():
                pencil[i, j] = (int(pencil[i, j]) + weight * x) % prime
        del cols
        space._mscache.clear()
    for j in range(n):
        pencil[j, j] = (int(pencil[j, j]) - shift) % prime
    sides = []
    for dual in (False, True):
        if dual:
            matrix = pencil.transpose()
            del pencil
            reduced, rank = matrix.rref(inplace=True)
        else:
            reduced, rank = pencil.rref()
        assert rank == n - 2
        j, leading = 0, []
        for i in range(rank):
            while not reduced[i, j]:
                j += 1
            leading.append(j)
            j += 1
        free = sorted(set(range(n)) - set(leading))
        null = []
        for j in free:
            v = {k: -int(reduced[i, j]) % prime for i, k in enumerate(leading)}
            v[j] = 1
            null.append(v)
        del reduced
        sample = sorted(random.Random(43).sample(leading, 24)) + free
        rows = [[v.get(j, 0) for j in sample] for v in null]
        rows += [[prime * int(i == j) for j in range(len(sample))]
                 for i in range(len(sample) - 2)]
        # LLL only proposes lifts. Every eigenspace equation is checked below.
        raw = []
        for row in fmpz_mat(rows).lll().tolist()[:2]:
            a, b = map(int, row[-2:])
            v = {j: (a * null[0].get(j, 0) + b * null[1].get(j, 0)
                     + prime // 2) % prime - prime // 2 for j in range(n)}
            raw.append({j: x for j, x in v.items() if x})
        v, w, idx = ms.saturate2(*raw)
        sides.append(([v, w], idx))
    for p, _ in weights:
        cols = space.hecke(p)
        ap = ms.ap_weierstrass(equation, p)
        for v in sides[0][0]:
            assert ms.mat_vec(cols, v) == {j: ap*x for j, x in v.items() if ap*x}
        for v in sides[1][0]:
            assert all(pair(v, col) == ap * v.get(j, 0) for j, col in enumerate(cols))
        del cols
        space._mscache.clear()
    return sides


def bit_indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits -= bit


def binary(row):
    bits = np.packbits(np.asarray(row & 1, dtype=np.uint8), bitorder="little")
    return int.from_bytes(bits.tobytes(), "little")


def combination(rows, bits):
    ids = list(bit_indices(bits))
    result = np.zeros(rows.shape[1], dtype=np.int64)
    for i in range(0, len(ids), 64):
        result += rows[ids[i:i+64]].sum(axis=0, dtype=np.int64)
    return result


def dyadic_image(degeneracy, q, rank, exp):
    """Compute Q(ker D) over Z_2 modulo 2^exp; rank is the proven old rank."""
    n = degeneracy.shape[1]
    rows = np.empty((rank, n), dtype=np.int64)
    echelon = {}
    count = 0

    def eliminate(v, take_remainder=False):
        combination_bits = remainder = 0
        while v:
            bit = v & -v
            if bit in echelon:
                pivot, expression = echelon[bit]
                v ^= pivot
                combination_bits ^= expression
            elif take_remainder:
                remainder |= bit
                v ^= bit
            else:
                break
        return v, combination_bits, remainder

    def insert(row):
        nonlocal count
        v, coeff, _ = eliminate(binary(row))
        if not v:
            return coeff
        rows[count] = row
        echelon[v & -v] = (v, coeff ^ (1 << count))
        count += 1
        return None

    dependent = []
    for i, row in enumerate(degeneracy):
        if insert(row) is not None:
            dependent.append(i)
        if count == rank:
            break
    initial = count
    # A successful rank certificate is independent of candidate order. Each
    # row represents an integral 2-adic row in row_Q(D), to known precision.
    random.Random(42).shuffle(dependent)
    precision = 62
    for i in dependent:
        if count == rank:
            break
        row = degeneracy[i].astype(np.int64)
        available = 62
        for _ in range(6):
            coeff = insert(row)
            if coeff is None:
                precision = min(precision, available)
                break
            available = min(available, precision) - 1
            if available < exp:
                break
            diff = row - combination(rows, coeff)
            assert not np.any(diff & 1)
            # Two's-complement arithmetic is exact modulo 2^available here.
            row = (diff // 2) % (1 << available)
    assert count == rank and precision >= exp
    free = sorted(set(range(n)) - {b.bit_length() - 1 for b in echelon})
    images = []
    for original in q.tolist():
        row = np.asarray(original, dtype=np.int64)
        answer = np.zeros(n, dtype=np.int64)
        for h in range(exp):
            v, coeff, remainder = eliminate(binary(row), True)
            assert not v
            digit = np.zeros(n, dtype=np.int64)
            digit[list(bit_indices(remainder))] = 1
            diff = row - combination(rows, coeff) - digit
            assert not np.any(diff & 1)
            row = diff // 2
            answer += digit * (1 << h)
        images.append(list(map(int, answer[free])))
    generators = sp.Matrix(images).row_join((1 << exp) * sp.eye(2))
    return hermite_normal_form(generators), (initial, count, precision)


def big_degeneracy(space):
    blocks = []
    # Deterministic lexicographic block order for the displayed rank certificate.
    for p, scale, rows in degeneracy_blocks(space):
        block = np.zeros((len(rows), len(space.hgens)), dtype=np.int16)
        for i, row in enumerate(rows):
            assert all(-32768 <= x < 32768 for x in row.values())
            block[i, list(row)] = list(row.values())
        blocks.append((f"{p}-{scale}.npy", block))
    return np.vstack([b for _, b in sorted(blocks)])


MODELS = {
    8: ("42a1", [1, 1, 1, -4, 5]),
    16: ("510e1", [1, 1, 1, -80, 305]),
    32: ("2046g1", [1, 1, 1, -1344, 19425]),
    64: ("2730v1", [1, 1, 1, -21760, 1242785]),
    128: ("32766i1", [1, 1, 1, -349184, 79536545]),
}
EXPECTED = {
    8: (4, (4, 4), (1, 1), 1),
    16: (128, (32, 64), (2, 4), 4),
    32: (1536, (96, 384), (4, 16), 16),
    64: (8192, (512, 2048), (4, 16), 32),
    # The two intermediate groups in this row are their 2-primary parts.
    128: (368640, (32, 128), (64, 256), None),
}


def local_data(equation, primes):
    c4, _, disc = ms.w_invariants(*equation)
    assert math.gcd(c4, disc) == 1 and set(sp.primefactors(abs(disc))) == set(primes)
    geometric = [ms.vp(disc, p) for p in primes]
    traces = [ms.ap_weierstrass(equation, p) for p in primes]
    assert all(abs(a) == 1 for a in traces)
    rational = [v if a == 1 else math.gcd(2, v) for a, v in zip(traces, geometric)]
    return geometric, rational, traces


def controls():
    # X_0^6(7) is a smooth genus-one quartic (Gonzalez--Rotger, Table 1).
    # Its binary biquadratic Jacobian and 42a3 have invariants related by u=4.
    a, b, c = -3, -34, -2187
    quartic_jac = (0, -2*b, 0, b*b - 4*a*c, 0)
    shimura = (1, 1, 1, -104, 101)
    large = ms.w_invariants(*quartic_jac)
    small = ms.w_invariants(*shimura)
    assert all(x == 4**w * y for x, y, w in zip(large, small, (4, 6, 12)))
    assert sp.discriminant(a*sp.Symbol("x")**4+b*sp.Symbol("x")**2+c, sp.Symbol("x")) != 0
    ps = [2, 3, 7]
    f, t, _ = local_data(ms.frey_minimal(-1, 64), ps)
    g, _, _ = local_data(MODELS[8][1], ps)
    h, _, _ = local_data(shimura, ps)
    assert f == [4, 4, 2] and t == [4, 2, 2] and g == [8, 2, 1] and h == [2, 8, 4]
    # Both j's equal one since the quaternionic optimal quotient is an
    # isomorphism. Solve the two RT identities for the classical image orders.
    degree, delta = EXPECTED[8][0], 1
    i2, i3 = (math.isqrt(x//degree) for x in (g[0]*h[1], g[1]*h[0]))
    assert (i2, i3) == (4, 1)
    assert degree*i2**2 == g[0]*h[1]*delta and degree*i3**2 == g[1]*h[0]*delta
    assert sp.Rational(degree, delta*f[0]*f[1]) == sp.Rational(1, 4)
    assert [ms.genus_X0(t)[0] for t in (14, 21, 42)] == [1, 1, 5]


def separated_models(b, q):
    """Twice a basis of the second principally polarized lattice at level 42."""
    B, Q = sp.Matrix(b.tolist()), sp.Matrix(q.tolist())
    n = B.rows
    h, T = q.transpose().hnf(transform=True)
    assert h.tolist()[:2] == [[1, 0], [0, 1]]
    K = sp.Matrix(T.tolist()[2:]).T
    assert Q*K == sp.zeros(2, n-2)
    e = B*Q/4
    twice = hermite_normal_form(B.row_join(2*K).row_join(4*sp.eye(n)-B*Q))
    second = twice / 2
    assert abs(second.det()) == 1 and e*e == e
    assert all(x.is_Integer for x in 2*second.inv())
    assert all(x.is_Integer for x in second.inv()*e*second)
    assert all(x.is_Integer for x in Q*second/2)
    assert hermite_normal_form((Q*second/2).applyfunc(int)) == sp.eye(2)
    return twice.tolist()


def same_sign_companion(A, N, equation, rsign, chamber_dimension):
    curves = {32: [1, 1, 1, -97, -241], 64: [1, 1, 1, -375, 2637]}
    if A not in curves:
        return
    other = curves[A]
    ps = list(sp.primefactors(N))
    assert local_data(other, ps)[2] == local_data(equation, ps)[2] and chamber_dimension == 2
    bound = ms.psi(N)//6
    one = pari.ellan(pari.ellinit(equation), bound)
    two = pari.ellan(pari.ellinit(other), bound)
    assert math.gcd(*(int(x-y) for x, y in zip(one, two))) == rsign


def digested(value):
    data = json.dumps(value, separators=(",", ":"), sort_keys=True).encode()
    return hashlib.sha256(data).hexdigest()


def transfer_columns(high, p):
    """Two homological transfers, using coset fibers and the involution W_p."""
    low = ms.modsym(high.N // p)
    fibers = [[] for _ in low.pts]
    for i, (c, d) in enumerate(high.pts):
        fibers[low.idx[low.norm(c, d)]].append(i)
    assert all(len(ids) == p+1 for ids in fibers)
    memo = {}

    def transfer(g):
        if g not in memo:
            if g in low.newdef:
                i, a, j = low.newdef[g]
                memo[g] = ms.vec_comb([transfer(i), transfer(j)], [1, a])
            else:
                ids = fibers[low.gen_sym[g]]
                memo[g] = ms.vec_comb([high.symvec(i) for i in ids], [1]*len(ids))
        return memo[g]

    first = []
    for g in low.hgens:
        tree = low.treecomb[g]
        v = ms.vec_comb([transfer(g)] + [transfer(h) for h in tree],
                        [1] + [-x for x in tree.values()])
        assert not ms.vec_comb([high.bd[h] for h in v], list(v.values()))
        first.append({high.hidx[h]: x for h, x in v.items() if h in high.hidx})
    w = high.atkin_lehner(p)
    return first, [ms.mat_vec(w, col) for col in first]


def old_basis_chart(thin):
    """Compact integral basis for ker(thin^t), with a unimodular certificate."""
    thin = thin.transpose().lll().transpose()
    n, s = thin.nrows(), thin.ncols()
    entries = thin.tolist()
    perm = list(range(n))
    random.Random(17).shuffle(perm)
    size = min(n, s+12)
    while True:
        head = fmpz_mat([entries[i] for i in perm[:size]])
        h = head.hnf()
        if fmpz_mat(h.tolist()[:s]).det() == 1:
            break
        assert size < n
        size = min(n, size+16)
    h, t = head.hnf(transform=True)
    assert t * head == h and abs(t.det()) == 1
    assert all(h[i, j] == int(i == j) for i in range(size) for j in range(s))
    return {"thin_columns": [list(map(int, row)) for row in thin.transpose().tolist()],
            "permutation": perm, "prefix_size": size,
            "T": [list(map(int, row)) for row in t.tolist()]}


def old_charts(space, new, q):
    transfers = []
    for p in sp.primefactors(space.N):
        first, second = transfer_columns(space, p)
        transfers.extend(first)
        transfers.extend(second)
    n, s = new.nrows(), new.ncols()
    dual_new = integral_kernel(transfers, n, s)
    assert (dense(transfers, n) * q.transpose()).is_zero()
    return {"primal_old": old_basis_chart(dual_new),
            "dual_old": old_basis_chart(new)}


def export_space(space, b, q, image, kernel, directory):
    """Manin coordinates for H, its dual, and the two saturated f-bases."""
    data = {
        "N": int(space.N), "genus": int(space.genus),
        "manin_pts": space.pts, "generator_manin_indices": space.gen_sym,
        "change_of_generators": sorted(space.newdef.items()),
        "cycles": [[g, sorted(space.treecomb[g].items())] for g in space.hgens],
        "B_columns": [list(map(int, row)) for row in b.transpose().tolist()],
        "Q_rows": [list(map(int, row)) for row in q.tolist()],
        "column_HNF_Q_new": image.tolist(), "dyadic_only": kernel is None,
    }
    compact = {key: data[key] for key in ("B_columns", "Q_rows")}
    checksum = digested(compact)
    if directory is not None:
        data["basis_sha256"] = checksum
        if kernel is not None:
            data.update(old_charts(space, kernel, q))
            # The dual-old chart records the primal new basis as its thin columns.
            data["integral_new_columns_key"] = "dual_old.thin_columns"
        directory.mkdir(parents=True, exist_ok=True)
        name = directory / f"frey-{space.N}.json"
        tmp = name.with_suffix(".json.tmp")
        tmp.write_text(json.dumps(data, separators=(",", ":"), default=int) + "\n")
        tmp.replace(name)
    return checksum


def verify(A, directory):
    N = 2 * math.prod(sp.primefactors(A*A - 1))
    equation = ms.frey_minimal(-1, A*A)
    assert ms.frey_conductor(-1, A*A)[0] == N and ms.frey(*ms.y_N(A)) == (-1, A*A, A*A-1)
    label, optimal = MODELS[A]
    velu = [1, -A*A//8, 0, A**4//256, 0]
    assert ms.w_invariants(*velu) == ms.w_invariants(*optimal)
    ps = list(sp.primefactors(N))
    local, rational, bad_a = local_data(equation, ps)
    optlocal, optrat, opt_a = local_data(optimal, ps)
    assert bad_a == opt_a and optlocal == [2*local[0]] + [v//2 for v in local[1:]]
    witness = next(p for p in sp.primerange(3, 101)
                   if N % p and ms.vp(p+1-ms.ap_weierstrass(equation, p), 2) == 3)
    space = ms.modsym(N)
    n, s = dimensions(N)
    if A < 128:
        sides = eigenbasis(space, equation)
    else:
        sides = exact_large_pair(space, equation)
    b, q, m = integral_pair(sides, n)
    if A < 128:
        rows = [row for _, _, block in degeneracy_blocks(space) for row in block]
        kernel = integral_kernel(rows, n, s)
        assert (dense(rows, n) * b).is_zero()
        image = hermite_normal_form(sp.Matrix((q * kernel).tolist()))
        r, rsign, signdim, used = new_congruence(equation, N, ms.psi(N)//6, s//2)
        assert m % r == 0
        same_sign_companion(A, N, equation, rsign, signdim)
        congr = f"r_new={r} r_sign={rsign} sign_dimension={signdim} Sturm={ms.psi(N)//6}"
        modulus = m
    else:
        kernel = None
        d = big_degeneracy(space)
        # Check the eigencycles lie in the exact rational newspace as well.
        bb = np.asarray([[int(x) for x in row] for row in b.tolist()], dtype=np.int64)
        assert int(abs(bb).max()) * int(abs(d).max()) * n < 2**63
        assert not np.any(d @ bb)
        image, ranks = dyadic_image(d, q, n-s, ms.vp(m, 2))
        r = None
        congr = f"dyadic row ranks and precision={ranks}"
        modulus = m & -m
    inner = image.inv() * modulus
    assert all(x.is_Integer for x in inner) and image * inner == modulus*sp.eye(2)
    old, new = invariants(image), invariants(inner)
    assert (m, old, new, r) == EXPECTED[A]
    if A == 8:
        print(f"  twice the split lattice basis={separated_models(b, q)}")
    digest = export_space(space, b, q, image, kernel, directory)
    print(f"A={A} N={N} H={n} Hnew={s} m=r_full={m} odd={m//(m & -m)} field=Q")
    print(f"  U={image.tolist()} V={inner.tolist()} old={old} new={new}; {congr}")
    print(f"  B,Q SHA256={digest} raw saturation indices={sides[0][1]},{sides[1][1]}")
    print(f"  {label} bad primes={ps} a_p={bad_a} geometric={local}/{optlocal} "
          f"rational={rational}/{optrat} Eisenstein-depth witness={witness}", flush=True)
    ms._MS.clear()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--A", type=int, choices=MODELS, nargs="+", default=list(MODELS))
    parser.add_argument("--dump-bases", type=Path, metavar="DIRECTORY")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run with assertions enabled.")
    ctx.threads = 4
    pari.allocatemem(500_000_000, 2_000_000_000, silent=True)
    controls()
    for a in args.A:
        verify(a, args.dump_bases)
    print("All exact checks passed.", flush=True)


if __name__ == "__main__":
    main()
