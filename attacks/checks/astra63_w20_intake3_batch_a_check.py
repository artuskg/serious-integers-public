#!/usr/bin/env python3
"""Batch A. stdlib, no Lean, no network. Run without options for six arithmetic tests.
Optional --archive SI.tar --openai GIT_DIR --r11 PYFILE bind real inputs read-only.
With --checkpoint DIR, an interrupted job continues by code digest and seat.
--seals REPORT CARD verifies both canonical slots and the literal checker hash.
"""
import argparse
import ast
import hashlib
import itertools as it
import json
import math
import os
from pathlib import Path
import re
import subprocess
import tarfile
from fractions import Fraction as F

PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
ARCHIVE = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"


def SHA(b):
    return hashlib.sha256(b).hexdigest()


CODE = SHA(Path(__file__).read_bytes())


class Invalid(ValueError):
    """A mathematical check failed."""


def require(ok, msg):
    if not ok:
        raise Invalid(msg)


def trial(check, data, changes):
    """A mutation must fail the designated invariant, not crash the harness."""
    check(**data)
    rejected = []
    for name, patch, invariant in changes:
        require(all(k in data and data[k] != v for k, v in patch.items()), name)
        try:
            check(**(data | patch))
        except Invalid as e:
            require(str(e) == invariant, (name, str(e)))
            rejected.append(name)
        else:
            raise Invalid("survived: " + name)
    require(len(set(rejected)) == len(changes) >= 6, "mutation coverage")
    return rejected


def tensor(weights, q):
    # All factors use the same binary coordinate at the two marked entries.
    A = 2**q
    z, g, low = {}, {}, {}
    for u in it.product(range(2), repeat=len(weights)):
        power = sum(a*b for a, b in zip(weights, u))
        z[u] = F(A)**power
        g[u] = -z[u] if power > 0 else 0
        low[u] = -z[u] if power < 0 else 0
    return z, g, low


def validate_cube(z, g, low, b, q, labels, w, entries, scale, margin, trace):
    require(labels == {(0, 0, 0), (1, 1, 1)}, "one label")
    require(entries == len(z) == 8, "ambient cost")
    require(w * 2 == 3 + 4 + 5, "one perimeter")
    for u, v in z.items():
        require((v * 2**b).denominator == 1, "denominator")
        require(g[u] % 2**q == 0, "high")
        require(abs(low[u]) <= F(1, 2**q), "low")
        require(v + g[u] + low[u] == int(u in labels), "reconstruction")
        require(v * z[0, 0, 0]**2 ==
                z[u[0], 0, 0]*z[0, u[1], 0]*z[0, 0, u[2]], "rank one")
    # A second control, the three maps with common coefficients 1/2.
    # The high grid loses 3 bits, the all-aligned low sum loses none.
    require(F(2**q) * scale**3 % 2**margin == 0, "substitution high")
    require(8 * abs(scale)**3 * F(1, 2**q) <= F(1, 2**margin), "substitution low")
    a, c = 1, 0
    for _ in range(8):
        a, c = a+2*c, a+c
    require(trace == 2*a and a*a-2*c*c == 1 and 2*a-1 > 1000, "trace pair")


def seat1():
    faces = 0
    for q in range(1, 13):
        a = 2**q
        z, g, low = tensor((-1, 1), q)
        require(z[0, 0]*z[1, 1] == z[1, 0]*z[0, 1] == 1, "wire")
        require(all(z[i]+g[i]+low[i] == int(i[0] == i[1]) and
                    g[i] % a == 0 and abs(low[i]) <= F(1, a) for i in z), "wire errors")
        # The intermediate regime retains the last wire exactly, up to rescaling.
        for i, j, k in it.product(range(2), repeat=3):
            require((z[i, j] + g[i, j] + low[i, j]) * (j == k) == (i == j == k),
                    "wire times one reader")
        require(z[0, 0]*z[0, 1] != 0, "rank-two contraction")
        for weights in set(it.permutations((1, 1, -2))):
            z, g, low = tensor(weights, q)
            require(sum(v*v for v in low.values()) == F(2, a*a)+F(1, a**4), "cube error")
            require(max(v.denominator for v in z.values()) == a*a, "attainment")
            require(all(z[u]+g[u]+low[u] == int(len(set(u)) == 1)
                        and g[u] % a == 0 for u in z), "cube reconstruction")
        for b in range(2*q):
            m = 2**b
            err2 = F(2, a*a)+F(1, a**4)
            require(m*m*err2 < a*a and m*err2 < 2 and err2 < 1, "face margins")
            if q <= 3:  # enumerate signed residues on a face, before using the inequality
                for i, u, v, w in it.product(range(1-a, a), repeat=4):
                    if a*a*(i*i+u*u+v*v+w*w) >= 4*m*m or ((m+i)*w-u*v) % (a*m):
                        continue
                    faces += 1
                    require(w == 0, "opposite residue")
    # The queue's norm guard at b=q=3. Compare squares exactly.
    for den in (8, 4):
        # (1+3/(sqrt(2)*den))^2 < 2
        require(((2*den**2-9)**2 > 72*den**2) == (den == 8), "alpha boundary")
    z, g, low = tensor((1, 1, -2), 4)
    patterns = set()
    for signs in it.product((1, -1), repeat=2):
        for j, k, flip in it.product(range(3), range(3), (0, 1)):
            if j == k:
                continue
            base = {(0, 0, 0): F(1), (1, 1, 1): F(1)}
            for u in it.product(range(2), repeat=3):
                i = 3-j-k
                exp = 2*u[i]-u[j]-u[k]
                a = signs[0]**(u[j]+u[i])*signs[1]**(u[k]+u[i])*F(16)**exp
                if exp > 0:
                    require(a % 16 == 0, "large signed entry")
                if exp < 0:
                    base[tuple(v ^ flip for v in u)] = a
            require(sum(x*x for x in base.values())-2 == F(513, 65536), "signed norm")
            patterns.add(tuple(sorted(base.items())))
    require(len(patterns) == 24, "residual patterns")
    # T's integer copy equations on one block, including inconsistent readers.
    copies = 0
    for i, j, u, v in it.product(range(8), repeat=4):
        out = i+v-u
        accepted = (0 <= out < 8 and out*out-i*i == 2*(j*v-i*u) and v*v == u*u)
        require(accepted == (u == v and (i == j or v == 0)), "copy equations")
        copies += accepted
    # A progression-free base-3 alphabet: the only zero exponents are diagonal.
    alphabet = [sum(x*3**j for j, x in enumerate(bits)) for bits in it.product(range(2), repeat=5)]
    require(sum(i+j == 2*k for i, j, k in it.product(alphabet, repeat=3)) == 32, "shared digit")
    # (1+3u)^3 < 2 iff 1-27u² > (9+27u²)u, for u=||L||/sqrt(2).
    u2 = sum(v*v for v in low.values())/2
    require(1-27*u2 > 0 and (1-27*u2)**2 > (9+27*u2)**2*u2, "joint guard")
    data = dict(z=z, g=g, low=low, b=8, q=4, labels={(0, 0, 0), (1, 1, 1)},
                w=6, entries=8, scale=F(1, 2), margin=1, trace=1154)
    bad = trial(validate_cube, data, [
        ("wire-budget", dict(b=4), "denominator"),
        ("drop-third-copy", dict(labels={(0, 0, 0), (1, 1, 0)}), "one label"),
        ("only-nonzeros", dict(entries=2), "ambient cost"),
        ("three-wires", dict(w=12), "one perimeter"),
        ("half-divisor", dict(g=g | {(1, 0, 0): -8}), "high"),
        ("large-remainder", dict(low=low | {(0, 0, 1): F(1, 8)}), "low"),
        ("lost-coordinate", dict(g=g | {(1, 1, 0): 0}), "reconstruction"),
        ("add-diagonal", dict(z=z | {(1, 1, 1): 17}, g=g | {(1, 1, 1): -16}), "rank one"),
        ("discard-conjugate", dict(trace=0), "trace pair"),
        ("forget-denominators", dict(margin=2), "substitution high"),
        ("forget-8-summands", dict(scale=F(2)), "substitution low")])
    return dict(rejected=bad, face_residues=faces, q_range=[1, 12], budget_at_q4=8,
                copies=copies, residuals=len(patterns))


def det(r, s):
    return r[0]*s[1]-r[1]*s[0]


def check_sectors():
    """Order exact values a+b sqrt(2) without floats. Root 2 swaps sign at place 2."""
    def positive(x, y):
        if x*y >= 0:
            return x+y > 0
        return x*x > 2*y*y if x > 0 else 2*y*y > x*x

    def winner(row):
        best = 0
        for j, (a, b) in enumerate(row[1:], 1):
            c, d = row[best]
            if positive(a-c, b-d):
                best = j
        return best

    for n in range(1, 49):
        first, second, joint = [], [], []
        for k in range(n+1):
            a, b = 1, 0
            for _ in range(abs(n-2*k)):
                a, b = 3*a+4*b, 2*a+3*b
            if 2*k > n:
                b = -b
            value = math.comb(n, k)**3 * 2**k
            require(a*a-2*b*b == 1, "unit norm")
            first.append((value*a, value*b))
            second.append((value*a, -value*b))
            joint.append(value)
        i, j = winner(first), winner(second)
        require(i != j, "local choices")
        u, v = first[i]
        w, x = second[j]
        require(positive(u*w+2*v*x-max(joint)**2, u*x+v*w), "strict sector loss")
        if n == 2:
            require((i, j, joint) == (0, 2, [1, 16, 4])
                    and (u*w+2*v*x, u*x+v*w) == (34**2+2*24**2, 2*34*24), "two places")


def seat2():
    check_sectors()
    # Squared edge lengths of four counterclockwise hulls in the reflected chart.
    left, right, top, extra, reflected = (-25, 0), (0, 0), (-1, 1), (24, 0), (-1, -1)
    for hull, sq in [([left, right, top], [625, 2, 577]),
                     ([left, extra, top], [2401, 626, 577]),
                     ([left, reflected, right, top], [577, 2, 2, 577]),
                     ([left, reflected, extra, top], [577, 626, 626, 577])]:
        for a, b, length in zip(hull, hull[1:]+hull[:1], sq, strict=True):
            edge = (b[0]-a[0], b[1]-a[1])
            require(sum(z*z for z in edge) == length and
                    all(det(edge, (c[0]-a[0], c[1]-a[1])) >= 0 for c in hull+[right]),
                    "reflected support")
    require(24**2*626 > 600**2 and 2*626 > 26**2, "arc gain")
    # S in the boundary of a simplex embedded in a proper affine plane.
    sites = [(0, 0, 7), (3, 0, 7), (0, 4, 7)]
    mid = (F(3, 2), 2, 7)
    image = sites + [mid, mid]
    origin = (1, F(4, 3), 7)
    def inside(x, strict):
        a, b, c = x
        m = min(a, b, 12-4*a-3*b)
        return c == 7 and (m > 0 if strict else m >= 0)

    def hom(v, t):
        return tuple(o+t*(x-o) for x, o in zip(v, origin))

    def patch(t, step, budget, convex, perimeter, chosen, volume, minors, integral):
        require(convex and len(set(image)) == 4, "patch")
        require(all(inside(hom(v, t), True) for v in image), "interior")
        require(all(inside(hom(v, t+step), False) for v in image), "outside")
        for v, u in it.product(image, repeat=2):
            a, b = hom(v, t), hom(u, t)
            aux = tuple(x+budget*step*(y-x) for x, y in zip(a, b))
            require(inside(aux, False), "auxiliary")
        require(perimeter == sum(math.isqrt(sum((x-y)**2 for x, y in zip(u, v)))
                                 for u, v in it.combinations(sites, 2)), "hull")
        # Exact envelope of two alternatives, measured in bits.
        require(chosen == max(F(a+b, 2) for a, b in [(4, 0), (0, 4)]), "common block")
        # Row R=(2,0), S=(1,8) on standard Euclidean generators, lambda=1.
        require(2**volume * 2 == abs(det((2, 0), (1, 8))), "conditional volume")
        probe = [(1, 0), (0, 1), (1, 1)]
        require(minors == tuple(det(u, v)**2 for u, v in it.combinations(probe, 2)), "principal minors")
        require(3*integral == 1, "Jacobian")

    # Compare H's principal minors against Cauchy-Binet for signed integer matrices.
    rows = list(it.product(range(-1, 2), repeat=2))
    tested = 0
    for cols in it.product(rows, repeat=3):
        for rs in [cols, ((1, 2), (3, -1), (0, 2)), tuple(reversed(cols))]:
            def entry(i, j):
                return sum(c[i]*r[j] for c, r in zip(cols, rs))
            lhs = entry(0, 0)*entry(1, 1)-entry(0, 1)*entry(1, 0)
            ba = [[sum(x*y for x, y in zip(r, c)) for c in cols] for r in rs]
            a, b = [], []
            for i, j in it.combinations(range(3), 2):
                a.append(ba[i][i]*ba[j][j]-ba[i][j]*ba[j][i])
                b.append(det(cols[i], cols[j])*det(rs[i], rs[j]))
            require(a == b and sum(a) == lhs, "Binet")
            tested += 1
    data = dict(t=F(1, 2), step=F(1, 8), budget=2, convex=True, perimeter=12,
                chosen=2, volume=3, minors=(1, 1, 1), integral=F(1, 3))
    bad = trial(patch, data, [
        ("endpoint-tangent", dict(t=1), "interior"),
        ("exit-simplex", dict(step=F(3, 4)), "outside"),
        ("swap-M-limit", dict(budget=16), "auxiliary"),
        ("vertices-only", dict(convex=False), "patch"),
        ("duplicate-leg", dict(perimeter=17), "hull"),
        ("move-block", dict(chosen=4), "common block"),
        ("rank-for-volume", dict(volume=1), "conditional volume"),
        ("omit-minor", dict(minors=(1, 1, 0)), "principal minors"),
        ("invert-scale", dict(integral=3), "Jacobian")])
    return dict(rejected=bad, signed_Binet=tested, patch_width=6, block_bits=2,
                sector_powers=48, mirror_hulls=4)


def fundamental(d):
    # Positive magnitude d of a negative fundamental discriminant.
    if -d % 4 == 1:
        n = d
    elif d % 4 == 0 and -(d//4) % 4 in (2, 3):
        n = d//4
    else:
        return False
    return all(n % (p*p) for p in range(2, math.isqrt(n)+1))


def forms(d):
    for a in range(1, math.isqrt(d//3)+1):
        for b in range(-a, a+1):
            c, r = divmod(d+b*b, 4*a)
            if r == 0 and a <= c and not (b < 0 and (a == c or abs(b) == a)):
                yield (a, b, c)


def jacobsthal(n):
    # Maximum distance between cyclically consecutive units, including wrap.
    units = [k for k in range(n) if math.gcd(n, k) == 1]
    return max(y-x for x, y in zip(units, units[1:]+[units[0]+n]))


def powered_is_principal(d, a, b, ell):
    """Primitive form [a,b,*] with gcd(a,d)=1. Lift the same root modulo a^ell."""
    norm = a
    inv = pow(b, -1, a)
    for _ in range(ell-1):
        value, r = divmod(b*b+d, 4*norm)
        require(not r, "quadratic root")
        b += 2*norm*((-value*inv) % a)
        norm *= a
    while True:
        b = (b+norm-1) % (2*norm)-norm+1
        c, r = divmod(b*b+d, 4*norm)
        require(not r, "proper reduction")
        if norm <= c:
            return norm == 1
        norm, b = c, -b


def torsion_table():
    n, reps, m3, m5, t2test = 0, 0, 0, 0, False
    samples = {}
    for d in range(1, 12501):
        if not fundamental(d):
            continue
        n += 1
        h, t3, t5 = 0, 0, 0
        for a, b, c in forms(d):
            h += 1
            x = next(i for i in range(d) if math.gcd(a*i*i+b*i+c, d) == 1)
            A, B = a*x*x+b*x+c, -(2*a*x+b)
            require(B*B+d == 4*A*a and math.gcd(B, A) == 1, "SL2 substitution")
            t3 += powered_is_principal(d, A, B, 3)
            t5 += powered_is_principal(d, A, B, 5)
            if (d, a, b, c) == (84, 2, 2, 11):
                t2test = powered_is_principal(d, A, B, 2)
        require(h % t3 == h % t5 == 0 and t3 in (1, 3, 9) and t5 in (1, 5, 25), "torsion sizes")
        reps += h
        m3 += t3*t3
        m5 += t5
        if d in (3299, 12451):
            samples[d] = h, t3, t5
    require(t2test and samples[3299][:2] == (27, 9) and samples[12451][2] == 25, "sentinels")
    require((n, reps, m3, m5) == (3803, 130763, 15227, 7103), "full finite moments")
    return [n, reps, m3, m5, (m5-n)//4]


def seat3():
    discriminants = [d for d in range(1, 501) if fundamental(d)]
    total = 0
    tiny = {}
    for d in discriminants:
        reduced = list(forms(d))
        j = jacobsthal(d)
        for a, b, c in reduced:
            require(b*b-4*a*c == -d and math.gcd(a, b, c) == 1, "primitive")
            require(any(math.gcd(a*x*x+b*x+c, d) == 1 for x in range(j)), "avoidance")
            total += 1
        if d <= 100:
            h = len(reduced)
            require(0 < h < 9, "small class number")
            tiny[d] = (math.gcd(h, 3), math.gcd(h, 5))
    s3 = sum(t*t for t, _ in tiny.values())
    s5 = sum(t for _, t in tiny.values())
    c3 = sum(t >= 3 for t, _ in tiny.values())
    c5 = sum(t >= 5 for _, t in tiny.values())
    # Enumerate surjective maps F3^3 -> F3^2 and their one-dimensional kernels.
    space = list(it.product(range(3), repeat=3))
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y)) % 3
    kernels = {}
    for u, v in it.product(space, repeat=2):
        kernel = tuple(x for x in space if dot(x, u) == dot(x, v) == 0)
        if len(kernel) == 3:
            kernels[kernel] = kernels.get(kernel, 0) + 1
    require(set(kernels.values()) == {48} and len(kernels) == 13, "GL2")
    # Nonidentity affine permutations of the 9 points: translations and reflections.
    plane = list(it.product(range(3), repeat=2))
    indices = set()
    for sign, shift in it.product((1, -1), plane):
        unseen, cycles = set(plane), 0
        while unseen:
            x = next(iter(unseen))
            cycles += 1
            while x in unseen:
                unseen.remove(x)
                x = tuple((sign*a+b) % 3 for a, b in zip(x, shift))
        indices.add(9-cycles)
    require(indices == {0, 4, 6}, "index set")
    cubic = (16*3**5*(2**6+2*6+3)//2)*4**36 + 3**9
    require(cubic < 2**90, "cubic support constant")
    full = torsion_table()

    def counts(m3, m5, e3, e5, sub5, embedded, exponent, jump, gap, avoided):
        require((m3, m5) == (s3, s5), "moments")
        require(e3*8 == m3-len(tiny) and e5*4 == m5-len(tiny), "excess")
        require(4*sub5 == m5-len(tiny), "subgroups")
        require(embedded == 9*len(kernels), "conjugate fields")
        require(exponent*min(indices-{0}) == 1, "Malle")
        require(jump == jacobsthal(30), "cyclic gap")
        require(gap == (F(1, 2)-F(1, 4), 1-F(1, 6)), "pointwise gap")
        # Discriminant -20, form (2,2,3). x=1 gives 7, x=2 gives 15.
        require(math.gcd(2*avoided**2+2*avoided+3, 20) == 1, "ramified")
    data = dict(m3=s3, m5=s5, e3=c3, e5=c5, sub5=c5, embedded=117,
                exponent=F(1, 4), jump=6, gap=(F(1, 4), F(5, 6)), avoided=1)
    bad = trial(counts, data, [
        ("first-for-second", dict(m3=sum(t for t, _ in tiny.values())), "moments"),
        ("drop-unit", dict(e3=s3//8), "excess"),
        ("five-for-four", dict(sub5=s5//5), "subgroups"),
        ("isoclasses-only", dict(embedded=13), "conjugate fields"),
        ("translation-index", dict(exponent=F(1, 6)), "Malle"),
        ("miss-wrap", dict(jump=5), "cyclic gap"),
        ("assume-SI", dict(gap=(0, 0)), "pointwise gap"),
        ("bad-residue", dict(avoided=2), "ramified")])
    return dict(rejected=bad, forms=total, fundamental=len(discriminants), cubic=cubic, full=full,
                through_100=[len(tiny), s3, s5, c3, c5], kernels=len(kernels))


def poly_mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, j in it.product(range(len(a)), range(len(b))):
        c[i+j] += a[i]*b[j]
    return c


def seat4():
    # t=1/sqrt(5), log(phi)=atanh(t).
    # Rational brackets for the uncompleted residue and R = log(phi).
    N = 32
    lo = sum(F(2, (2*j+1)*5**(j+1)) for j in range(N))
    hi = lo + F(2, (2*N+1)*5**(N+1))*F(5, 4)
    d = 10**24
    s = math.isqrt(5*d*d)
    R = (lo*s/(2*d), hi*(s+1)/(2*d))
    # L(1,chi_5) = integral from 0 to 1 of (1-x^2)/Phi_5(x).
    require(poly_mul([1, 0, -1], [1, -1]) == [1, -1, -1, 1], "period")
    require(poly_mul([1, 1, 1, 1, 1], [1, -1]) == [1, 0, 0, 0, 0, -1], "Phi5")
    # Work in Z[phi], phi²=phi+1. Evaluate the polynomial identities on
    # five rational arguments, enough for degree <=4.
    def mul(x, y):
        a, b = x
        c, e = y
        return (a*c+b*e, a*e+b*c+b*e)
    def sub(x, y):
        return (x[0]-y[0], x[1]-y[1])
    for t in range(5):
        above = (1+t*t, t)
        below = (1+t+t*t, -t)
        require(mul(above, below) == (sum(t**i for i in range(5)), 0), "factorization")
        numerator = sub(mul((2*t, 1), below), mul((2*t+1, -1), above))
        require(numerator == mul((-1, 2), (1-t*t, 0)), "log derivative")
        if t == 1:
            require(mul(mul((0, 1), (0, 1)), below) == above, "endpoint ratio")
    # Laurent cancellation in H=s(s-1)[E(s)-c/s+c/(s-1)].
    require([x+y for x, y in zip([1, -1], [0, 1])] == [1, 0], "pole pair")

    def witness(r, c, q0, q1, z5, order, unit, residue, completed, domain, xi):
        require((2*r, 2*c) == (1, 1), "gamma shift")
        require(q0 == r and q1 == 1, "Q endpoints")
        require(z5 == 0 and order == 2-1, "remaining zero")
        require(2**2 * unit * r**2 == F(1, 2), "roots of unity")
        require(2*xi == 2**2 * unit, "xi scale")
        require(residue[0] < lo < hi < residue[1] and
                residue[1]-residue[0] <= F(1, 10**15), "residue interval")
        require(completed[0] < 2*R[0] < 2*R[1] < completed[1] and
                completed[1]-completed[0] <= F(1, 10**15), "completed interval")
        # Positive-real-part sample. 1 is a nonzero removable value.
        require([x for x in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1), F(2))
                 if domain(x)] == [F(1, 4), F(3, 4), 1, 2], "SI domain")

    def box(left):
        return (F(left), F(left)+F(1, 10**15))
    data = dict(r=F(1, 2), c=F(1, 2), q0=F(1, 2), q1=1, z5=0, order=1, unit=F(1, 2),
                residue=box("0.430408940964004"), completed=box("0.962423650119206"),
                domain=lambda x: x > 0 and x != F(1, 2), xi=1)
    bad = trial(witness, data, [
        ("forget-real-two", dict(r=1), "gamma shift"),
        ("forget-complex-two", dict(c=1), "gamma shift"),
        ("total-division", dict(q0=0), "Q endpoints"),
        ("zero-at-pole", dict(q1=0), "Q endpoints"),
        ("remove-two-gammas", dict(order=0), "remaining zero"),
        ("lose-torsion-units", dict(unit=1), "roots of unity"),
        ("identify-xi-H", dict(xi=2), "xi scale"),
        ("use-completed", dict(residue=data["completed"]), "residue interval"),
        ("omit-sqrt5", dict(completed=data["residue"]), "completed interval"),
        ("strip-only", dict(domain=lambda x: 0 < x < 1 and x != F(1, 2)), "SI domain")])
    return dict(rejected=bad, terms=N, scaled_residue_lo=lo*10**20//1,
                scaled_completed_lo=2*R[0]*10**20//1)


R11 = "4add699e54d0620f1c11e242da6116f279bbbaef94d77a6707fcb728b1f352d3"
# 10^-10 rounding of the 28 nonaxial orbits of R11 SEEDS[0].
QUARTETS = [
    (2659344914, 4228151918),
    (3439224321, 7542089399),
    (4133143298, 10385344826),
    (4504487054, 13052843526),
    (4637309016, 15727445107),
    (4682440841, 18493136838),
    (4735142177, 21211373143),
    (4653619802, 23819853207),
    (4363562352, 26390409991),
    (3745541350, 28953824767),
    (2165696359, 31984593944),
    (607054674, 32075769312),
    (2341320071, 36103475012),
    (2096008324, 39526400399),
    (1009441719, 42842784647),
    (546963936, 43378417244),
    (2308009678, 46756249988),
    (2307648780, 49443528639),
    (238572909, 51292340599),
    (1778859380, 52702894719),
    (928350775, 55840715882),
    (678952113, 61273773499),
    (478207033, 64376333707),
    (214702514, 68198411575),
    (202592781, 70568355243),
    (207349785, 70569987378),
    (61588732, 77731636966),
    (81713251, 77732434574),
]


def defect(x, y):
    return 8*x*x/(x*x+y*y)**2


# Reuse the integer Taylor certificate of the pinned Intake 1 checker,
# lines 543-588, 991-1011. Both new dual rows have positive coefficients.
# Each entry rounds a right endpoint of R11 GOALS[0][:39] up in units of 1e-11.
GOAL_UPPER = [4835414948391, 2063721245034, -148452015064, -188045915692, -68514181103, 17990311550,
    -62059157543, -137851942421, 56600882942, 528345964337, 718370031416, 336004924937, 84340935903,
    59787527129, -263138988443, -615376610490, -304801230253, 183769668512, 187557591006,
    -494746934039, -716630456043, -399683428988, -142354039701, 22764412373, 366809347328,
    369174570739, 243028273441, 498286375543, 821022473068, 243575501473, -208214672308,
    -147178072962, -468850103131, -209760618557, 113126478637, -216096047156, -165542536134,
    288616858892, -77819417322]
DUAL = {'X1': (19546871925042, 35778043851890, 33356684312748, 29622677939298, 26089689770334,
    23234334773321, 20796234048666, 18839083140444, 17198128753775, 15699244183495, 14298465525280,
    12926866071795, 11550988624239, 10187715066078, 8853311891492, 7571665701836, 6370723088569,
    5271146734568, 4288079063391, 3429150761042, 2695056444261, 2081387632101, 1578966434861,
    1176183307573, 859949910471, 616577744925, 433278594917, 298047814678, 200297017625,
    131400239662, 83910000753, 51907830788, 31093905729, 17902972489, 9775594831, 5087350161,
    2412199618, 970594604, 410129220, 74794426431), 'X2': (27649162516606, 52704331654144,
    50143860740095, 46173381241468, 41941172551390, 37889951981667, 33951896789609, 30274093182857,
    26833436230677, 23584673894440, 20555333661478, 17737406364549, 15130214955678, 12753635495830,
    10615059352118, 8717974376644, 7062988103689, 5642322738234, 4443050299330, 3447549581016,
    2634904256705, 1982814209378, 1468313710503, 1069400809280, 765541670298, 538110803944,
    371114237886, 250778247594, 165705983398, 106953694743, 67235733917, 40973984805, 24182084733,
    13720635217, 7387175581, 3786199455, 1768753067, 702695036, 289486566, 54758030568)}


def _tf_spline(row, n=80):
    """Integer coefficients and denominator for the spline part of D, through degree n.
    Expand (2/z)^8 (exp(z/4)-exp(-z/4))^8 cosh(j*z/2).
    """
    require(n % 2 == 0 and len(row)==40 and sum(map(abs,row[:-1])) < 20*10**14, 'dual caps')
    # Uniform product transform supported on [-21,21].  21*|z| <= 16 on the entire test box.
    require(20 * 3**16 * 16**(n+1) * 10**13 < math.factorial(n+1), 'Taylor remainder')
    d = 10**14 * math.factorial(n+8) * 2**n
    p = [0]*(n+1)
    for i in range(0,n+1,2):
        s = sum(c * (-1)**k * math.comb(8,k) * (4-k+j)**(i+8)
                for j,c in enumerate(row[:-1]) for k in range(9))
        p[i] = s * (math.factorial(n+8)//math.factorial(i+8)) * 2**(n-i)
    require(p[0]*10**14 == sum(row[:-1])*d, 'spline removable singularity')
    return p, d, row[-1]


def _tf_edge(poly, start, end, floor, sign=1):
    """Homogenize Re D along a segment with vertex coordinates scaled by 10^5.
    sign=-1 certifies the reverse inequality. All coefficients here are integers.
    """
    p, d, u = poly
    n, b = len(p)-1, 100000
    x0,y0 = start
    x1,y1 = end
    require(max(x0*x0+y0*y0,x1*x1+y1*y1)*21**2 <= (16*b)**2, 'support radius')
    x, y = (x0,x1), (y0,y1)
    # Horner in Z=(x0+i*y0)U+(x1+i*y1)V.  Denominator d*b^n*(U+V)^n.
    real, imag = [p[-1]],[0]
    for k in range(1,n+1):
        xx,yy,xy,yx = poly_mul(real,x),poly_mul(imag,y),poly_mul(real,y),poly_mul(imag,x)
        c = p[n-k]*b**k
        real = [f-g+c*math.comb(k,i) for i,(f,g) in enumerate(zip(xx,yy))]
        imag = [f+g for f,g in zip(xy,yx)]
    # R+iI = (3/2)^2 b^2 (U+V)^2 - Z^2.
    R = [9*b*b//4*math.comb(2,i)-a+c for i,(a,c) in enumerate(zip(poly_mul(x,x),poly_mul(y,y)))]
    I = [-2*a for a in poly_mul(x,y)]
    den = [f+g for f,g in zip(poly_mul(R,R),poly_mul(I,I))]
    B = d*b**n
    margin = sign*F(floor) + F(1,10**13)
    require(B % margin.denominator == 0, 'denominator for margin')
    head = [sign*a - int(B*margin)*math.comb(n,i) for i,a in enumerate(real)]
    h = poly_mul(head,den)
    # K = 3/2*b^2*(U+V)^2*R/(R^2+I^2). The denominator cannot vanish on the box.
    a = sign*(B//10**14)*u*(3*b*b//2)
    return [f+a*g for f,g in zip(h,poly_mul([math.comb(n+2,i) for i in range(n+3)],R))]


def moving_edges():
    """Two new polygons. The earlier exclusions and exterior signs are input lemmas."""
    C, H = F(".7193"), F(".1762")
    edges = 0
    for key, c, ys, price in [
            ("X1", C, [318, 460, 490, 500, 510, 515, 520, 525, 530, 540], F("-.004894")),
            ("X2", H, [318, 460, 500, 515, 525, 540, 560, 600], F(0))]:
        row = DUAL[key]
        require(len(row) == 40 and min(row) > 0, "cap signs")
        cap = (row[-1]*(33-F(10, 3)) + sum(v*(F(s, 10**11)-5)
               for v, s in zip(row[:-1], GOAL_UPPER, strict=True)))/10**14
        require(cap < 4*price, "mass budget")
        a, b = c.numerator, c.denominator
        m = 10**5
        points = [(0, 100*ys[0])]
        for y in ys:
            y *= 100
            v = y*y+(key == "X2")*m*m
            x = (b*m-math.isqrt((b*m)**2-4*a*a*v)+2*a-1)//(2*a)
            require(0 < x < m//2 and x*m*b >= a*(x*x+v), "upper chord")
            points.append((x, y))
        points += [(0, 100*ys[-1]), points[0]]
        poly = _tf_spline(row)
        for u, v in zip(points, points[1:]):
            require(min(_tf_edge(poly, u, v, price)) > 0, "positive edge")
            edges += 1
        if key == "X1":
            pt = (23120, 51750)
            require(F(pt[0]*m, sum(x*x for x in pt)) < F(".72")
                    and min(_tf_edge(poly, pt, pt, price, -1)) > 0, "reverse point")
    require(2*defect(F(".2"), F(".54")) > 8*C*C, "two-quartet case")
    require(1/(1-4*H*H) > F(16, 15)**2 and 2*H*F(16, 15) > F(3, 8)
            and 4*H**2/(1/(2*H)-1) > F(1, 16), "phase margins")
    require(33*F(16, 9) < 59 and
            ((4098*F(3, 8)-8*59)/16-59)/2 == F(483, 128), "Fejer margin")
    return edges


def bernstein_boxes(seed):
    """Interval arithmetic on the full 537-orbit model with the stated line tail."""
    scale = 10**22

    def rnd(x):
        return (F(math.floor(x[0]*scale), scale), F(math.ceil(x[1]*scale), scale))

    def mul(x, y):
        terms = [a*b for a, b in it.product(x, y)]
        return min(terms), max(terms)

    def add(x, y):
        return x[0]+y[0], x[1]+y[1]

    def minus(x):
        return -x[1], -x[0]

    def cmul(z, w):
        a, b = z
        c, d = w
        return rnd(add(mul(a, c), minus(mul(b, d)))), rnd(add(mul(a, d), mul(b, c)))

    r = F(".000431")
    total = (0, 0)
    orbits = seed.strip().splitlines()
    require(len(orbits) == 537, "orbit count")
    for line in orbits:
        a, b, k = map(F, line.split())
        x, X = (a-r, a+r) if a else (0, 0)
        y, Y = b-r, b+r
        require(0 <= x <= X < y < Y < 48 and X < F(1, 2) and k == (4 if a else 2), "box")
        l, h = 1+y*y-X*X, 1+Y*Y-x*x
        p, q = 2*x*y, 2*X*Y
        L, U = l*l+p*p, h*h+q*q
        t = rnd((l/U, h/L)), rnd((p/U, q/L))
        v = t
        for _ in range(12):
            v = cmul(v, t)
        w = cmul(v, (add((1, 1), minus(t[0])), minus(t[1])))
        total = add(total, mul((13*k, 13*k), w[0]))
    tail = 13*22*(1+F(9, 4*48**2))/48**24
    require(F("-.564") < total[0] <= total[1]+tail < F("-.062"), "Bernstein box")
    return [math.floor(total[0]*10**6), math.ceil((total[1]+tail)*10**6)]


def seat5():
    # Quartic P with roots + or - x + or - i y, all appended after t^2.
    x, y = F(1, 4), F(1, 2)
    p = poly_mul([x*x+y*y, -2*x, 1], [x*x+y*y, 2*x, 1])
    f = [0, 0]+p
    curv = 2*p[2]/p[0]
    mass = 4/(x*x+y*y)
    require(mass-curv == defect(x, y) == F(128, 25), "quartet")
    # Real interval enclosure. Round each input out by an additional 10^-10.
    r = F(4310001, 10**10)
    bounds = []
    for a, b in QUARTETS:
        u, v = F(a, 10**10), F(b, 10**10)
        require(0 < u-r < u+r < v-r and u+r < F(1, 2), "monotone box")
        bounds.append((defect(u-r, v+r), defect(u+r, v-r)))
    scale = 10**9
    lo = sum(a*scale//1 for a, _ in bounds)
    hi = sum(-(-b*scale//1) for _, b in bounds)
    require(len(bounds) == 28 and lo > 12*scale, "moving total")
    common = defect(F(".23"), F(".54"))
    apart = defect(F(".20"), F(".54"))+defect(F(".23"), F(".60"))
    require(apart > common, "possible overlap")
    examples = []
    for m, a, b, z, w in [(1, 1, 1, -1, 0), (2, 1, 1, -2, 1), (3, 2, 2, -2, 1)]:
        j = a+b+z
        require(min(m, m+z, a+b, j, w, a+z+w, b+z+w) >= 0, "Hecke")
        top, sub = m+3*a+3*b+4*z+5*w, m+a+b+w
        orders = [a+b+2*z+w, top+m-2*sub, 2*(a+b)+4*z+3*w]
        require(orders[1] == a+b+4*z+3*w and 3*orders[0] == orders[1]+2*j
                and orders[2] == orders[1]+a+b, "join meet")
        examples.append(orders)
        b0, b1 = 4+orders[1], 4+F(orders[1], 2)
        require(b0 > 0 and b0-b1 == F(orders[1], 2) < 0, "signed Bernstein control")
    def shifted(h):
        return 1/(1+(1+h)**2) - 1/(1+(1-h)**2)
    require(shifted(F(0)) == 0 and shifted(F(1, 2)) == F(-32, 65), "shift separation")
    spin = [(2, -1), (2, -1), (4, 1), (6, 0)]
    fixed = [(d+2*h)//3 for d, h in spin]
    require(fixed == [0, 0, 2, 2] and sum(w*d for w, (d, _) in zip(fixed, spin)) == 40-20,
            "binary field quotient")

    def check(center, after, factor, count, offset, moving, bound, join, sign):
        require(not any(f[:center]) and f[center] != 0, "central order")
        require(after == F(math.factorial(4), 12)*f[4]/f[2], "jet factor")
        require(count == len(set(it.product([x, -x], [y, -y]))), "reflection")
        require(count/(x*x+y*y)-after == factor*x*x/(x*x+y*y)**2, "square weight")
        require(offset == 5 and moving == len(bounds), "spin orbit")
        require(bound <= min(common, apart), "double count")
        require(join == [a[1] for a in examples], "signed order")
        require(not sign and defect(F(0), F(3)) == 0, "line blindness")

    data = dict(center=2, after=curv, count=4, factor=8, offset=5, moving=28,
                bound=common, join=[-2, -3, -1], sign=False)
    bad = trial(check, data, [
        ("raw-centre", dict(center=0), "central order"),
        ("drop-factorial", dict(after=6*curv), "jet factor"),
        ("half-quartet", dict(count=2), "reflection"),
        ("half-defect", dict(factor=4), "square weight"),
        ("change-spin-order", dict(offset=2), "spin orbit"),
        ("freeze-first-only", dict(moving=1), "spin orbit"),
        ("add-both-regions", dict(bound=apart), "double count"),
        ("clip-negative", dict(join=[0, 0, 0]), "signed order"),
        ("zero-defect-implies-positive", dict(sign=True), "line blindness")])
    return dict(rejected=bad, flux=[str(mass), str(curv), str(mass-curv)],
                first_nano=[bounds[0][0]*scale//1, -(-bounds[0][1]*scale//1)],
                all28_nano=[lo, hi], two_regions=str(common), W=examples, edges=moving_edges())


def remainder(poly, monic, p):
    a = [v % p for v in poly]
    while len(a) >= len(monic):
        v = a.pop()
        start = len(a)+1-len(monic)
        for i, b in enumerate(monic[:-1]):
            a[start+i] = (a[start+i]-v*b) % p
    return tuple(a+[0]*(len(monic)-1-len(a)))


def frobenius(q, phi, p, irreducibles, mult):
    prod = [1]
    tests = []
    for h in irreducibles:
        for d in range(1, (len(h)-1)//2+1):
            for c in it.product(range(p), repeat=d):
                require(any(remainder(h, c+(1,), p)), "irreducibility")
        for _ in range(mult):
            prod = poly_mul(prod, h)

        def residue(u):
            return remainder([0]*u+[1], h, p)

        units = [u for u in range(q) if math.gcd(u, q) == 1]
        tests.append(([u for u in units if residue(u) == residue(1)],
                      [u for u in units if residue(u) == residue(p)]))
    require([v % p for v in prod] == [v % p for v in phi], "cyclotomic reduction")
    return tests


def seat6():
    units = tuple(k for k in range(15) if math.gcd(k, 15) == 1)
    chars = list(it.product(range(2), range(4)))
    # Values recorded as exponents of i. None denotes a ramified zero weight.
    def chi(k, u):
        return (2*k[0]*(u % 3 == 2) + k[1]*[1, 2, 4, 3].index(u % 5)) % 4
    def pair(x, y):
        return ((x[0]+y[0]) % 2, (x[1]+y[1]) % 4)
    groups = []
    for mask in range(256):
        h = {k for j, k in enumerate(chars) if mask >> j & 1}
        if h and all(pair(x, y) in h for x, y in it.product(h, repeat=2)):
            groups.append(h)
    for h, k in it.product(groups, repeat=2):
        comp = {pair(x, y) for x, y in it.product(h, k)}
        rem = comp-(h | k)
        require((0, 0) not in rem and all((x in comp)+(x in h & k) ==
                (x in rem)+(x in h)+(x in k) for x in chars), "character identity")
    require(len(groups) == 8, "subgroups")
    minus3, plus5 = {(0, 0), (1, 0)}, {(0, 0), (0, 2)}
    cyclo5 = {(0, j) for j in range(4)}

    def left(h, k):
        return {pair(x, y) for x, y in it.product(h, k)}-(h | k)

    table, fs = {}, {}
    phi15 = [1, -1, 0, 1, -1, 1, 0, -1, 1]
    dets = 0
    for p in (3, 5):
        m = 15//p
        (inertia, lifts), = frobenius(15, phi15, p, [[1]*m], p-1)
        require(inertia == [u for u in units if u % m == 1], "inertia kernel")
        require(set(lifts) == {lifts[0]*i % 15 for i in inertia}, "coset")
        fs[p] = lifts
        for u in lifts:
            row = [chi(k, u) if all(chi(k, i) == 0 for i in inertia) else None
                   for k in chars]
            # Primitive conductor f of chi: compare the independently evaluated value at p.
            for (a, b), e in zip(chars, row):
                f = (3 if a else 1)*(5 if b else 1)
                expected = None if f % p == 0 else (3*b if p == 3 else 2*a) % 4
                require(e == expected, "primitive character")
            table[p, u] = row
            for h in groups:
                ann = [v for v in units if all(chi(k, v) == 0 for k in h)]
                joint = {v*i % 15 for v, i in it.product(ann, inertia)}
                deg = next(j for j in range(1, 9) if pow(u, j, 15) in joint)
                count, rest = divmod(8, len(joint)*deg)
                spectrum = sorted(v for k, v in zip(chars, row) if k in h and v is not None)
                require(not rest and spectrum == sorted(list(range(0, 4, 4//deg))*count),
                        "subfield determinant")
                dets += 1
    gaussian = []
    for p, factors, mult in [(2, [[1, 1]], 2), (3, [[1, 0, 1]], 1), (5, [[2, 1], [3, 1]], 1)]:
        values = {0 if 3 in I else (1 if u == 1 else -1)
                  for I, lifts in frobenius(4, [1, 0, 1], p, factors, mult) for u in lifts}
        value, = values
        gaussian.append(value)

    def validate(nested, residual, frob, rows, conductor, split2):
        require(nested == left(plus5, cyclo5), "nested")
        require(residual == left(minus3, plus5), "compositum")
        for p in (3, 5):
            require(frob[p] == [u for u in units if (u-p) % (15//p) == 0], "lifts")
            for u in frob[p]:
                row = rows[p, u]
                ev = sorted(x for x in row if x is not None)
                require(ev == ([0, 1, 2, 3] if p == 3 else [0, 2]), "inertia polynomial")
                require(row[1 if p == 3 else 4] == (3 if p == 3 else 2), "orientation")
                require(row == table[p, u], "character label")
        require(conductor == 15 and (1, 2) in residual, "primitive conductor")
        require(split2 == gaussian, "Gaussian local factors")

    def alter(p, change):
        out = dict(table)
        for u in fs[p]:
            out[p, u] = change(list(table[p, u]))
        return out

    data = dict(nested=set(), residual={(1, 2)}, frob=fs, rows=table,
                conductor=15, split2=[0, -1, 1])
    bad = trial(validate, data, [
        ("extra-trivial", dict(nested={(0, 0)}), "nested"),
        ("omit-minus15", dict(residual=set()), "compositum"),
        ("one-lift-3", dict(frob=fs | {3: fs[3][:1]}), "lifts"),
        ("one-lift-5", dict(frob=fs | {5: fs[5][:1]}), "lifts"),
        ("drop-all-5", dict(rows=alter(5, lambda r: [None]*8)), "inertia polynomial"),
        ("all-eight-5", dict(rows=alter(5, lambda r: [chi(k, 11) for k in chars])), "inertia polynomial"),
        ("geometric-3", dict(rows=alter(3, lambda r: [None if x is None else -x % 4 for x in r])), "orientation"),
        ("swap-labels", dict(rows=alter(3, lambda r: [r[2], r[1], r[0]]+r[3:])), "character label"),
        ("lose-conductor", dict(conductor=5), "primitive conductor"),
        ("retain-inertia-2", dict(split2=[1, -1, 1]), "Gaussian local factors")])
    return dict(rejected=bad, pairs=len(groups)**2, lifts3=fs[3], lifts5=fs[5],
                marked_tests=len(table)*len(chars), determinants=dets)



def source_audit(repo):
    """Read only the named files from this commit. No checkout or remote fetch."""
    generic = "lean/OAI/LinearAlgebra/SpectralBooks/"
    shared = "lean/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/"
    erh = "lean/OAI/NumberTheory/ExtendedRiemannHypothesis/"
    def get(paths):
        names = "".join(PIN+":"+s+"\n" for s in paths)
        raw = subprocess.check_output(["git", "--no-optional-locks", "-C", str(repo),
             "cat-file", "--batch"], input=names.encode(),
             env=dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1",
                      GIT_NO_REPLACE_OBJECTS="1"))
        out = {}
        start = 0
        for name in paths:
            j = raw.index(b"\n", start)
            h, kind, length = raw[start:j].split()
            start = j+1+int(length)
            b = raw[j+1:start]
            require(kind == b"blob" and
                    hashlib.sha1(b"blob "+length+b"\0"+b).hexdigest().encode() == h,
                    "git object "+name)
            out[name] = b.decode()
            start += 1
        require(start == len(raw), "git stream")
        return out

    sections = {}
    books = "Energy Extraction Fermion Kernel Rigidity Sector Wick".split()
    for file, body in get([shared+n+".lean" for n in books]).items():
        parts = re.split(r"^section -- (.+)$", body, flags=re.M)
        for n, region in zip(parts[1::2], parts[2::2]):
            path = ("lean/" if n.startswith("OAI/") else generic)+n+".lean"
            require(path not in sections, "duplicate source section")
            sections[path] = region
    require(len(sections) == 67, "source section count")
    delta, lines = [], 0
    for name, body in get(list(sections)).items():
        inner = body.split("namespace SpectralBooks\n", 1)[-1].rsplit("end SpectralBooks", 1)[0].strip()
        if inner and inner in sections[name]:
            lines += len(inner.splitlines())
        else:
            delta.append(Path(name).stem)
    expected = """Basic DualNorming EnergyPartition Fock PascalBinet Rigidity Sector
                  SectorTriangle Shorten WickApproximation WickReversal WickReversalEquiv"""
    require(sorted(delta) == sorted(expected.split()) and lines == 3025, "overlay delta")
    atg = "preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex"
    adc = "preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex"
    e = "preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex"
    paths = {generic+"FlatLaw.lean": "theorem flatDiagonalLaw",
             erh+"TensorRate/FlatLaw.lean": "exact flatDiagonalLaw laws hc s hs",
             erh+"SpectralPrice/Existence.lean": "flatLaw_of_jointConvexity jointConvexity triangleWidthLaw",
             erh+"Reflection/Mirror/Main.lean": "widLaw_of_rates SpectralPrice.triangle SpectralPrice.flat",
             erh+"Main.lean": "theorem dedekindZeta_criticalLine",
             atg: "Flat diagonal law", adc: "difference of ranks", e: "then use that same tensor"}
    src = get(list(paths))
    for name, call in paths.items():
        require(call in src[name], "source marker "+name)
    cites = [len(re.findall(r"\\cite(?:\[[^]]*\])?\{"+key+r"\}", src[file]))
             for file, key in [(atg, "OGeometry"), (atg, "OHamiltonian"), (adc, "OCircuit"), (e, "HC")]]
    require(cites == [60, 5, 2, 2], "reference counts")
    return dict(pin=PIN, changed=sorted(delta), common=67-len(delta), lines=lines, cites=cites)


def source_seeds(path):
    data = path.read_bytes()
    require(SHA(data) == R11, "R11 input digest")
    seed, = [ast.literal_eval(node.value)[0] for node in ast.parse(data).body
             if isinstance(node, ast.Assign) and getattr(node.targets[0], "id", "") == "SEEDS"]
    rounded = [tuple(round(F(t)*10**10) for t in row.split()[:2])
               for row in seed.strip().splitlines() if row.split()[-1] == "4"]
    require(rounded == QUARTETS, "seed binding")
    goals, = [ast.literal_eval(node.value)[0] for node in ast.parse(data).body
              if isinstance(node, ast.Assign) and getattr(node.targets[0], "id", "") == "GOALS"]
    ends = [math.ceil(sum(map(F, row[1:-1].split(" +/- ")))*10**11) for row in goals[:39]]
    require(ends == GOAL_UPPER, "whole observation hash and rounding")
    return R11, {"B13_12_micro": bernstein_boxes(seed)}


def archive_check(path):
    require(SHA(path.read_bytes()) == ARCHIVE, "archive")
    with tarfile.open(path) as t:
        members = [m for m in t if m.isfile() and m.name.endswith(".lean")]
        require(len(members) == len({m.name for m in members}) == 41, "41 members")
        names = {"ExtendedRiemannHypothesis": "babfb014", "ClassGroupsAndFields": "f9639ab9",
                 "ArtinHolomorphy": "0f3662f9", "DedekindConjecture": "80db17ae",
                 "AbcInequalityRationals": "3272d992"}
        for base, pin in names.items():
            require(SHA(t.extractfile("statements_only/"+base+".lean").read()).startswith(pin), base)
    return ARCHIVE


def verify_seals(paths):
    # Canonical form zeros only these two slots in BOTH Markdown records.
    refs, calculated = [], []
    for path in paths:
        b = path.read_bytes()
        pat = rb'(?m)^(    (?:report|inbox): "[^"\n]+ )([0-9a-f]{64})("$)'
        pairs = re.findall(pat, b)
        require(len(pairs) == 2 and b"report:" in pairs[0][0] and b"inbox:" in pairs[1][0],
                "two slots")
        require(('    verifier: "attacks/checks/'+Path(__file__).name+' '+CODE+'"').encode() in b,
                "verifier binding")
        refs.append([m[1].decode() for m in pairs])
        calculated.append(SHA(re.sub(pat, lambda m: m[1]+b"0"*64+m[3], b)))
    require(refs == [calculated, calculated], "dual seals")
    return calculated


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def run(checkpoint):
    # Append-only per-seat journal. A cut-off last line is ignored, and never
    # overwritten. This detects accidental damage, not malicious recomputation.
    outputs = []
    if checkpoint:
        checkpoint.mkdir(parents=True, exist_ok=True)
    for i, task in enumerate([seat1, seat2, seat3, seat4, seat5, seat6], 1):
        record, mode = None, "computed"
        if checkpoint:
            log = checkpoint/(CODE+"-seat%d.jsonl" % i)
            if log.exists():
                for line in log.read_bytes().splitlines():
                    if not line:
                        continue
                    try:
                        candidate, check = json.loads(line)
                    except (ValueError, UnicodeError):
                        continue
                    if (SHA(encode(candidate)) == check and candidate[:2] == [CODE, i]
                            and len(candidate[2]["rejected"]) >= 6):
                        record = candidate
                        mode = "resumed"
        if record is None:
            record = [CODE, i, task()]
            if checkpoint:
                with log.open("ab") as f:
                    f.write(b"\n"+encode([record, SHA(encode(record))])+b"\n")
                    f.flush()
                    os.fsync(f.fileno())
        outputs.append(record[2])
        print(i, mode, encode(record[2]).decode(), flush=True)
    counts = [len(x["rejected"]) for x in outputs]
    require(min(counts) >= 6 and sum(counts) >= 36, "mutation floor")
    print("PASS", counts, sum(counts), "results_sha256", SHA(encode(outputs)), "code", CODE)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("checkpoint", "archive", "openai", "r11"):
        parser.add_argument("--"+key, type=Path)
    parser.add_argument("--seals", type=Path, nargs=2)
    args = parser.parse_args()
    # Replay supplied source locks on every invocation, independently of cached arithmetic.
    if args.archive:
        print("archive", archive_check(args.archive))
    if args.openai:
        print("source", source_audit(args.openai))
    if args.r11:
        print("seeds", source_seeds(args.r11))
    if args.seals:
        print("seals", verify_seals(args.seals))
    run(args.checkpoint)
