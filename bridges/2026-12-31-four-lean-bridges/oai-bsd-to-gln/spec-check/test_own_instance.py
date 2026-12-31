#!/usr/bin/env python3
"""Own instance for claim C1: the body of GaussianFoundations.Seed.CrossingBuilt at one bit (k = 1).

    Body(delta, C, k) :=  exists family : Finset ((Fin 4 -> Fin (2^k)) -> Z),
            card family <= 2^(delta*k)
         /\\ (forall F in family, IsThin delta k F)
         /\\ ofInt Q (crossing (2^k)) in nearSpan Q (2^(-(C*k))) family

    Seed.Claim  =  not (forall delta > 0, forall C, eventually in k, Body(delta, C, k)).

The packet's boundary control proves Body(1, C, 1) for every real C.  This script decides Body at two
points strictly inside the slack range, by exhaustive exact enumeration of every admissible family:

    Body(1/10, 4, 1)  is FALSE     (primary own instance)
    Body(1/2,  6, 1)  is FALSE     (larger thin class: all four ring bonds may have size 2)

and shows that inside the very same thin classes the two NON-crossing pairings of the four corners
are thin squares, so the search is not vacuous.  It also re-derives the two regions where Body is
trivially TRUE (delta >= 1; C <= 0), which the outer quantifiers of CrossingBuilt range over.

Definitions are transcribed from TYPES.txt.  Exact arithmetic only (int / Fraction).  No `assert`.
Exit status 0 iff every check passes.
"""
from fractions import Fraction
from itertools import product
from math import gcd
import random
import sys
import time

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok), detail))
    line = ("PASS" if ok else "FAIL") + " | " + name
    if detail:
        line += " | " + detail
    print(line)
    sys.stdout.flush()


def info(text):
    print("INFO | " + text)
    sys.stdout.flush()


# ------------------------------------------------------------------------------------------
# transcribed definitions
# ------------------------------------------------------------------------------------------
def le_two_rpow(n, r):
    """Exact truth value of (n : R) <= 2 ^ r, natural n, rational r (Real.rpow, base 2)."""
    r = Fraction(r)
    if n == 0:
        return True
    u, v = r.numerator, r.denominator
    if u < 0:
        return False
    return n ** v <= 2 ** u


def thin_caps_at_theta(delta, k, theta, dims):
    ab, bc, cd, da, ac, bd = dims
    d, t = Fraction(delta), Fraction(theta)
    return (0 <= t and t <= 1
            and le_two_rpow(ab, (t + d) * k) and le_two_rpow(cd, (t + d) * k)
            and le_two_rpow(bc, (1 - t + d) * k) and le_two_rpow(da, (1 - t + d) * k)
            and le_two_rpow(ac, d * k) and le_two_rpow(bd, d * k))


def thin_dims_feasible(delta, k, dims):
    """Exists a real theta in [0,1] with all six IsThin caps (k >= 1).  Exact (see test_controls.py)."""
    ab, bc, cd, da, ac, bd = dims
    d = Fraction(delta)
    if not (le_two_rpow(ac, d * k) and le_two_rpow(bd, d * k)):
        return False
    lows = [n for n in (ab, cd) if n >= 1]
    ups = [n for n in (bc, da) if n >= 1]
    for n in lows + ups:
        if not le_two_rpow(n, (1 + d) * k):
            return False
    for n in lows:
        for m in ups:
            if not le_two_rpow(n * m, (1 + 2 * d) * k):
                return False
    return True


XS = list(product(range(2), repeat=4))            # x = (x0, x1, x2, x3), index 8*x0 + 4*x1 + 2*x2 + x3
CROSSING = tuple(1 if (x[0] == x[2] and x[1] == x[3]) else 0 for x in XS)   # Seed.crossing 2
PLANAR_01_23 = tuple(1 if (x[0] == x[1] and x[2] == x[3]) else 0 for x in XS)
PLANAR_03_12 = tuple(1 if (x[0] == x[3] and x[1] == x[2]) else 0 for x in XS)
TARGETS = [("crossing 0-2/1-3", CROSSING), ("planar 0-1/2-3", PLANAR_01_23), ("planar 0-3/1-2", PLANAR_03_12)]


def square_value(dims, A, B, C, D, x):
    """IsSquare right-hand side, literally: sum over i<ab, j<bc, k<cd, l<da, p<ac, q<bd of
    [A (x 0) l i p /\\ B (x 1) i j q /\\ C (x 2) j k p /\\ D (x 3) k l q]   (tensors as nested tuples)."""
    ab, bc, cd, da, ac, bd = dims
    a_, b_, c_, d_ = A[x[0]], B[x[1]], C[x[2]], D[x[3]]
    total = 0
    for i in range(ab):
        for j in range(bc):
            for k in range(cd):
                for l in range(da):
                    for p in range(ac):
                        for q in range(bd):
                            if a_[l][i][p] and b_[i][j][q] and c_[j][k][p] and d_[k][l][q]:
                                total += 1
    return total


def pos_multiple(F, T):
    """Return m >= 1 if F = m * T entrywise (T a 0/1 tensor), else 0."""
    m = 0
    for f, t in zip(F, T):
        if t:
            m = f
            break
    if m < 1:
        return 0
    for f, t in zip(F, T):
        if f != m * t:
            return 0
    return m


# ------------------------------------------------------------------------------------------
# matrices
# ------------------------------------------------------------------------------------------
def all_matrices(rows, cols):
    out = []
    for bits in product((0, 1), repeat=rows * cols):
        out.append(tuple(tuple(bits[r * cols + c] for c in range(cols)) for r in range(rows)))
    return out


def matmul(X, Y):
    inner = len(Y)
    cols = len(Y[0])
    return tuple(tuple(sum(row[t] * Y[t][c] for t in range(inner)) for c in range(cols)) for row in X)


def lift(mats):
    """(M_0, M_1) with M_x[r][c]  ->  T[x][r][c][0]  (trailing diagonal alphabet of size 1)."""
    return tuple(tuple(tuple((v,) for v in row) for row in m) for m in mats)


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def minor(m, r, c):
    return [[m[i][j] for j in range(4) if j != c] for i in range(4) if i != r]


def det4(m):
    return sum(((-1) ** c) * m[0][c] * det3(minor(m, 0, c)) for c in range(4) if m[0][c])


def adj4(m):
    """Adjugate: m * adj4(m) = det(m) * I."""
    return tuple(tuple(((-1) ** (i + j)) * det3(minor(m, j, i)) for j in range(4)) for i in range(4))


def transpose(m):
    return tuple(tuple(m[r][c] for r in range(len(m))) for c in range(len(m[0])))


def primitive(m):
    g = 0
    for row in m:
        for v in row:
            g = gcd(g, abs(v))
    if g == 0:
        return None
    return tuple(tuple(v // g for v in row) for row in m)


def rank_exact(m):
    rows = [[Fraction(v) for v in row] for row in m]
    rk = 0
    ncols = len(rows[0]) if rows else 0
    for c in range(ncols):
        piv = None
        for r in range(rk, len(rows)):
            if rows[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for r in range(len(rows)):
            if r != rk and rows[r][c] != 0:
                f = rows[r][c] / rows[rk][c]
                rows[r] = [a - f * b for a, b in zip(rows[r], rows[rk])]
        rk += 1
    return rk


def as_perm(T):
    """4x4 matrix of a 0/1 tensor in the (x0,x1 | x2,x3) flattening."""
    return tuple(tuple(T[4 * r + s] for s in range(4)) for r in range(4))


# ------------------------------------------------------------------------------------------
# ring networks: N = 2, diagonal alphabets ac = bd = 1, ring bonds (ab, bc, cd, da)
#   F(x) = sum_{l,j} G[(x0,x1)][(l,j)] * H[(x2,x3)][(l,j)]
#   G[(a,b)][(l,j)] = sum_i A_a[l][i] B_b[i][j]        H[(c,d)][(l,j)] = sum_k C_c[j][k] D_d[k][l]
# ------------------------------------------------------------------------------------------
def half_sets(ring):
    ab, bc, cd, da = ring
    mA, mB, mC, mD = all_matrices(da, ab), all_matrices(ab, bc), all_matrices(bc, cd), all_matrices(cd, da)
    pab = [[tuple(v for row in matmul(A, B) for v in row) for B in mB] for A in mA]          # (l, j) row-major
    pcd = []
    for C in mC:
        row = []
        for D in mD:
            prod = matmul(C, D)                                                             # [j][l]
            row.append(tuple(prod[j][l] for l in range(da) for j in range(bc)))
        pcd.append(row)
    G, H = {}, {}
    for a0 in range(len(mA)):
        for a1 in range(len(mA)):
            for b0 in range(len(mB)):
                for b1 in range(len(mB)):
                    g = (pab[a0][b0], pab[a0][b1], pab[a1][b0], pab[a1][b1])
                    if g not in G:
                        G[g] = (mA[a0], mA[a1], mB[b0], mB[b1])
    for c0 in range(len(mC)):
        for c1 in range(len(mC)):
            for d0 in range(len(mD)):
                for d1 in range(len(mD)):
                    h = (pcd[c0][d0], pcd[c0][d1], pcd[c1][d0], pcd[c1][d1])
                    if h not in H:
                        H[h] = (mC[c0], mC[c1], mD[d0], mD[d1])
    return G, H


def contract(g, h):
    return tuple(sum(a * b for a, b in zip(g[r], h[s])) for r in range(4) for s in range(4))


def literal_value_table(ring, A, B, C, D):
    dims = (ring[0], ring[1], ring[2], ring[3], 1, 1)
    return tuple(square_value(dims, A, B, C, D, x) for x in XS)


def literal_bruteforce(ring):
    """Every Boolean (A, B, C, D) with these ring bonds; returns (#configs, set of distinct F)."""
    ab, bc, cd, da = ring
    pA = [lift(p) for p in product(all_matrices(da, ab), repeat=2)]
    pB = [lift(p) for p in product(all_matrices(ab, bc), repeat=2)]
    pC = [lift(p) for p in product(all_matrices(bc, cd), repeat=2)]
    pD = [lift(p) for p in product(all_matrices(cd, da), repeat=2)]
    distinct = set()
    n = 0
    for A in pA:
        for B in pB:
            for C in pC:
                for D in pD:
                    distinct.add(literal_value_table(ring, A, B, C, D))
                    n += 1
    return n, distinct


def solve_perm_target(G, H, T):
    """All (g, h) in G x H with g * h^T = m * T, m >= 1, for a permutation target T (needs 4 columns).

    g * h^T = m T with T invertible forces det g != 0 and h = (m/det g) * (adj(g) * T)^T, so h is the
    unique non-negative ray through  sgn(det g) * (adj(g) T)^T ; conversely any such h works.
    """
    Tm = as_perm(T)
    ray = {}
    for h in H:
        key = primitive(h)
        if key is not None:
            ray.setdefault(key, []).append(h)
    pairs = []
    nonsingular = 0
    adj_ok = True
    for g in G:
        d = det4(g)
        if d == 0:
            continue
        nonsingular += 1
        adj = adj4(g)
        if matmul(g, adj) != tuple(tuple(d if r == c else 0 for c in range(4)) for r in range(4)):
            adj_ok = False
        sgn = 1 if d > 0 else -1
        q = transpose(matmul(adj, Tm))
        q = tuple(tuple(sgn * v for v in row) for row in q)
        if any(v < 0 for row in q for v in row):
            continue
        for h in ray.get(primitive(q), []):
            m = pos_multiple(contract(g, h), T)
            if m >= 1:
                pairs.append((g, h, m))
            else:
                adj_ok = False
    return nonsingular, pairs, adj_ok


def solve_perm_target_from_h(G, H, T):
    """Same count obtained from the other side: g = (m/det h) * T * adj(h)^T."""
    Tm = as_perm(T)
    ray = {}
    for g in G:
        key = primitive(g)
        if key is not None:
            ray.setdefault(key, []).append(g)
    count = 0
    for h in H:
        d = det4(h)
        if d == 0:
            continue
        sgn = 1 if d > 0 else -1
        q = matmul(Tm, transpose(adj4(h)))
        q = tuple(tuple(sgn * v for v in row) for row in q)
        if any(v < 0 for row in q for v in row):
            continue
        for g in ray.get(primitive(q), []):
            if pos_multiple(contract(g, h), T) >= 1:
                count += 1
    return count


# ------------------------------------------------------------------------------------------
# nearSpan of a family of size <= 1
# ------------------------------------------------------------------------------------------
def pairwise_violations(M, eps):
    """(f, g, zf, zg), 1 <= f, g <= M, such that some real t has |t f - zf| <= eps and |t g - zg| <= eps
    although zf * g != zg * f.  No violation means: an integer vector within eps (sup norm) of the real
    line through an integer vector with entries in [0, M] lies on that line (zero coordinates force
    |Z_i| <= eps < 1, hence Z_i = 0).  z ranges over [-f, 2f], a superset of what t in [0, 1] needs;
    t -> t + 1 shifts (zf, zg) by (f, g) and preserves both conditions."""
    viol = []
    for f in range(1, M + 1):
        for g in range(1, M + 1):
            for zf in range(-f, 2 * f + 1):
                lo_f, hi_f = (zf - eps) / f, (zf + eps) / f
                for zg in range(-g, 2 * g + 1):
                    if zf * g == zg * f:
                        continue
                    lo_g, hi_g = (zg - eps) / g, (zg + eps) / g
                    if max(lo_f, lo_g) <= min(hi_f, hi_g):
                        viol.append((f, g, zf, zg))
    return viol


def near_points_on_unit_interval(F, eps):
    """All integer vectors Z with sup |Z - t F| <= eps for some t in [0, 1] (F >= 0 integer, eps < 1/2)."""
    values = sorted(set(v for v in F if v > 0))
    found = []

    def rec(idx, lo, hi, assign):
        if idx == len(values):
            found.append(tuple(assign.get(v, 0) for v in F))
            return
        f = values[idx]
        for z in range(0, f + 1):
            nlo, nhi = max(lo, (z - eps) / f), min(hi, (z + eps) / f)
            if nlo <= nhi:
                assign[f] = z
                rec(idx + 1, nlo, nhi, assign)
                del assign[f]

    rec(0, Fraction(0), Fraction(1), {})
    return found


def parallel(Z, F):
    """Z in Q * F for integer vectors."""
    for i in range(len(F)):
        for j in range(len(F)):
            if Z[i] * F[j] != Z[j] * F[i]:
                return False
    return True


# ------------------------------------------------------------------------------------------
# the two instances
# ------------------------------------------------------------------------------------------
def admissible(delta, k, top):
    """All (ab, bc, cd, da, ac, bd) in [0, top]^6 admitting a real theta."""
    return [dims for dims in product(range(top + 1), repeat=6) if thin_dims_feasible(delta, k, dims)]


def run_instance(label, delta, C, do_literal):
    k = 1
    eps = Fraction(1, 2 ** (C * k))                   # 2 ^ (-(C * k)) for integer C >= 0
    info("%s: delta = %s, C = %d, k = %d, eps = 2^(-(C*k)) = %s" % (label, delta, C, k, eps))

    # -- family size -----------------------------------------------------------------------
    max_card = max(c for c in range(0, 9) if le_two_rpow(c, Fraction(delta) * k))
    check("%s: card cap 2^(delta*k) admits families of size <= 1 only" % label, max_card == 1, "max card %d" % max_card)

    # -- admissible bond dimensions ---------------------------------------------------------
    top = 5
    adm = admissible(delta, k, top)
    biggest = max(max(d) for d in adm)
    check("%s: no admissible bond exceeds 2 and no admissible diagonal exceeds 1 (search box [0,%d]^6)" % (label, top),
          biggest <= 2 and all(d[4] <= 1 and d[5] <= 1 for d in adm), "%d admissible tuples" % len(adm))
    # the box is large enough: a single bond of size 3 (others 0) is already inadmissible, and caps are monotone
    lone3 = [thin_dims_feasible(delta, k, tuple(3 if s == t else 0 for s in range(6))) for t in range(6)]
    down = all(thin_dims_feasible(delta, k, tuple(max(v - (1 if s == t else 0), 0) for s, v in enumerate(d)))
               for d in adm for t in range(6))
    check("%s: a lone bond of size 3 is inadmissible in every slot, and admissibility is downward closed" % label,
          not any(lone3) and down)
    grid = [Fraction(n, 1000) for n in range(0, 1001)]
    box = list(product(range(4), repeat=4))
    agree = all(thin_dims_feasible(delta, k, d + (1, 1)) == any(thin_caps_at_theta(delta, k, t, d + (1, 1)) for t in grid)
                for d in box)
    check("%s: theta-existence test agrees with a theta grid of step 1/1000 on all 256 ring tuples in [0,3]^4" % label, agree)
    rings = sorted(set(d[:4] for d in adm if min(d) >= 1))
    info("%s: admissible ring tuples with all six bonds non-zero (ac = bd = 1): %s" % (label, rings))
    maximal = [r for r in rings if not any(s != r and all(a <= b for a, b in zip(r, s)) for s in rings)]
    info("%s: maximal ring tuples: %s   (any zero bond gives F = 0)" % (label, maximal))

    # -- nearSpan reduction -----------------------------------------------------------------
    M = max(r[0] * r[1] * r[2] * r[3] for r in rings)          # F(x) counts at most ab*bc*cd*da*ac*bd terms
    viol = pairwise_violations(M, eps)
    check("%s: every integer point within eps of the line R*F lies on it, for all entries <= %d (2*M*eps = %s < 1)"
          % (label, M, 2 * M * eps), not viol and 2 * M * eps < 1, "%d violations" % len(viol))
    check("%s: eps < 1, so the empty family and F = 0 have nearSpan = {0}, which misses crossing" % label,
          eps < 1 and any(CROSSING))

    # -- exhaustive search ------------------------------------------------------------------
    hits = dict((name, []) for name, _ in TARGETS)
    for ring in rings:
        t0 = time.perf_counter()
        G, H = half_sets(ring)
        cols = ring[3] * ring[1]
        line = "%s ring %s: %d distinct G, %d distinct H, %d columns" % (label, ring, len(G), len(H), cols)
        if cols == 4:
            for name, T in (TARGETS[0], TARGETS[2]):           # permutation targets in the (x0x1 | x2x3) flattening
                nonsing, pairs, adj_ok = solve_perm_target(G, H, T)
                back = solve_perm_target_from_h(G, H, T)
                check("%s ring %s: adjugate solve for %s is self-consistent (G-side %d pairs = H-side %d pairs)"
                      % (label, ring, name, len(pairs), back), adj_ok and back == len(pairs),
                      "%d nonsingular G" % nonsing)
                for g, h, m in pairs:
                    hits[name].append((ring, G[g], H[h], m))
        else:
            rk = max(rank_exact(g) for g in G)
            check("%s ring %s: G has %d < 4 columns (max rank %d), so G*H^T is never m*crossing or m*planar-03/12"
                  % (label, ring, cols, rk), rk < 4)
        if len(G) * len(H) <= 300000:
            fs = set(contract(g, h) for g in G for h in H)
            for name, T in TARGETS:
                for g in G:
                    for h in H:
                        m = pos_multiple(contract(g, h), T)
                        if m and not any(e[0] == ring for e in hits[name]):
                            hits[name].append((ring, G[g], H[h], m))
            line += ", %d distinct F (all pairs enumerated), max entry %d" % (len(fs), max(max(f) for f in fs))
            if do_literal:
                n, lit = literal_bruteforce(ring)
                check("%s ring %s: literal IsSquare enumeration (%d configurations) gives the same %d distinct F"
                      % (label, ring, n, len(lit)), lit == fs)
                check("%s ring %s: literal enumeration contains no positive multiple of crossing" % (label, ring),
                      not any(pos_multiple(f, CROSSING) for f in lit))
                bad = [f for f in lit if any(v > 0 for v in f)
                       and not all(parallel(z, f) for z in near_points_on_unit_interval(f, eps))]
                check("%s ring %s: for each of the %d distinct F, all integer points eps-near R*F are parallel to F"
                      % (label, ring, len(lit)), not bad)
        info(line + " [%.1fs]" % (time.perf_counter() - t0))

    check("%s: NO thin square is a positive multiple of crossing 2  =>  Body(%s, %d, 1) is FALSE"
          % (label, delta, C), not hits["crossing 0-2/1-3"], "%d hits" % len(hits["crossing 0-2/1-3"]))
    for name in ("planar 0-1/2-3", "planar 0-3/1-2"):
        T = dict(TARGETS)[name]
        ok = False
        if hits[name]:
            ring, ab_, cd_, m = hits[name][0]
            A, B = lift(ab_[:2]), lift(ab_[2:])
            C_, D = lift(cd_[:2]), lift(cd_[2:])
            ok = literal_value_table(ring, A, B, C_, D) == tuple(m * t for t in T)
            info("%s: %s realised on ring %s with multiplicity %d: A=%s B=%s C=%s D=%s"
                 % (label, name, ring, m, ab_[:2], ab_[2:], cd_[:2], cd_[2:]))
        check("%s: positive control, the non-crossing pairing %s IS a thin square in this class (literal re-check)"
              % (label, name), ok)
    return rings


def run_cross_checks():
    # evaluator sanity: the packet's own witness, diagonal alphabets of size 2
    A = tuple(tuple(tuple(tuple(1 if a == p else 0 for p in range(2)) for _ in range(1)) for _ in range(1)) for a in range(2))
    val = tuple(square_value((1, 1, 1, 1, 2, 2), A, A, A, A, x) for x in XS)
    check("evaluator: packet witness (1,1,1,1,2,2) with [x = p] tensors reproduces crossing 2", val == CROSSING)
    # meet-in-the-middle versus literal formula on random networks with all ring bonds 2
    rng = random.Random(20261231)
    mats = all_matrices(2, 2)
    bad = 0
    for _ in range(400):
        a = (rng.choice(mats), rng.choice(mats))
        b = (rng.choice(mats), rng.choice(mats))
        c = (rng.choice(mats), rng.choice(mats))
        d = (rng.choice(mats), rng.choice(mats))
        g = tuple(tuple(v for row in matmul(a[x], b[y]) for v in row) for x in range(2) for y in range(2))
        h = tuple(tuple(matmul(c[x], d[y])[j][l] for l in range(2) for j in range(2)) for x in range(2) for y in range(2))
        if contract(g, h) != literal_value_table((2, 2, 2, 2), lift(a), lift(b), lift(c), lift(d)):
            bad += 1
    check("evaluator: G*H^T equals the literal six-fold IsSquare sum on 400 random (2,2,2,2) networks", bad == 0)
    # why the rate matters: with eps = 1/4 and entries up to 4 an off-line near point exists
    v = pairwise_violations(4, Fraction(1, 4))
    info("rate sensitivity: at eps = 1/4 (C = 2) and entries <= 4 there are %d off-line near pairs, e.g. %s"
         % (len(v), v[:1]))
    check("rate sensitivity: (0,1) is within 1/4 of (1/4)*(1,4) but not on the line, so C = 2 would need a different argument",
          (1, 4, 0, 1) in v)


def run_trivial_regions():
    info("regions where Body is trivially TRUE (they sit inside the outer quantifiers of CrossingBuilt)")
    for k in (1, 2, 3):
        n = 2 ** k
        dims = (1, 1, 1, 1, n, n)
        A = tuple(tuple(tuple(tuple(1 if a == p else 0 for p in range(n)) for _ in range(1)) for _ in range(1)) for a in range(n))
        mism = sum(1 for x in product(range(n), repeat=4)
                   if square_value(dims, A, A, A, A, x) != (1 if (x[0] == x[2] and x[1] == x[3]) else 0))
        check("delta = 1, k = %d: crossing(%d) is itself thin (diagonals %d = 2^(1*%d)), singleton family, any C" % (k, n, n, k),
              mism == 0 and thin_dims_feasible(1, k, dims) and le_two_rpow(1, Fraction(1) * k))
        check("delta = 99/100, k = %d: that witness is no longer thin" % k, not thin_dims_feasible(Fraction(99, 100), k, dims))
    for C in (Fraction(0), Fraction(-1, 2), Fraction(-1), Fraction(-7)):
        ok = all(le_two_rpow(1, -(C * k)) for k in range(0, 6))
        check("C = %s: eps = 2^(-(C*k)) >= 1 >= max|crossing| for k = 0..5, so the EMPTY family already works" % C, ok)
    for C in (Fraction(1, 100), Fraction(1), Fraction(4)):
        ok = not any(le_two_rpow(1, -(C * k)) for k in range(1, 6))
        check("C = %s: eps < 1 for k = 1..5, the empty family no longer reaches crossing" % C, ok)


def main():
    info("python %s optimize=%d" % (sys.version.split()[0], sys.flags.optimize))
    t0 = time.perf_counter()
    run_cross_checks()
    ra = run_instance("A", Fraction(1, 10), 4, True)
    rb = run_instance("B", Fraction(1, 2), 6, False)
    check("thin classes are nested: every ring tuple admissible at delta = 1/10 is admissible at delta = 1/2",
          set(ra) <= set(rb), "%d <= %d" % (len(ra), len(rb)))
    run_trivial_regions()
    info("total time %.1fs" % (time.perf_counter() - t0))
    failed = [r for r in RESULTS if not r[1]]
    print("SUMMARY | %d checks, %d failed" % (len(RESULTS), len(failed)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
