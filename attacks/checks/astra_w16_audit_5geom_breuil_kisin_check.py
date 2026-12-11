#!/usr/bin/env python3
"""Exact Wave 16 checks. Run with uv run --offline --with sympy python3 -B.
Supply --checkpoint FILE in scratch for durable stage receipts, then --resume.
Each stage has its own 15-second elapsed-time alarm. No upstream verifier is imported.
"""
import argparse
import hashlib
import io
import itertools
import json
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import tarfile
import tempfile
import time

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
PIN = "29ce3c321c939e341d49b75e87e69c2986a8a135"
QPIN = "987c4bd20ac1a965834d77cefebaccc7e4a06795"
REPORT = "attacks/wave-16/opus_w16_five_foundational_geometries_of_z.md"
COMPANION = "attacks/checks/opus_w16_five_foundational_geometries_of_z_check.py"
QUARTIC = "attacks/wave-16/astra_w16_blind_anti_overanchoring_6p3.md"
ARCHIVE = "attacks/wave-15r/statements_only.tar"
ATLAS = "calibration/ATLAS.md"
SCREEN = "tools/check_calibration_atlas.py"
PINS = {
    REPORT: "be9da2cc8c7beef025748f78e6098e256849c5cd3ad5f8aac747363b6ae0b530",
    COMPANION: "4f4ede5732126241d64b45ab10db6d70f6db2d132bdcd217329287666b8963c2",
    ARCHIVE: "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8",
    ATLAS: "03b6856288444486fd55b4ab3cf9b0e7f9b2fb296db3544f4a5336fb3e64810d",
    SCREEN: "069afefe69fb98f26032e35434b07ab61d90016700cc56a5144156e4566fd274",
}
EXCERPT = "7b25699167685ab18c405c98c269e5fb4b3b6c76f90fa982e771123a5f882cb2"
T, u = sp.symbols("T u")
H = sp.Poly(T**5 - T**4 - 18*T**3 - 15*T**2 + 13*T + 3, T)
Q = sp.Rational


class Mismatch(ValueError):
    pass


def require(condition, label):
    if not condition:
        raise Mismatch(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def packed(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def excerpt(stream):
    return b"".join(itertools.islice(stream, 66, 86))


def custody(mut=""):
    for path in (REPORT, COMPANION, ARCHIVE):
        require(sha((ROOT / path).read_bytes()) == PINS[path], "input pin " + path)
    for path in (REPORT, COMPANION, ATLAS, SCREEN):
        require(sha(git("show", PIN + ":" + path)) == PINS[path], "pinned git blob")
    # In porcelain output only source lines start with a tab. Ask Git for these 20 lines.
    lines = git("blame", "--line-porcelain", "-L", "67,86", QPIN, "--", QUARTIC).splitlines(True)
    pinned = b"".join(line[1:] for line in lines if line.startswith(b"\t"))
    with (ROOT / QUARTIC).open("rb") as local:
        require(pinned == excerpt(local) and sha(pinned) == EXCERPT, "quartic slice")
    lean = ROOT / "statements_only/statements_only"
    blob = git("archive", PIN, "--", "statements_only/statements_only")
    with tarfile.open(fileobj=io.BytesIO(blob)) as tree, tarfile.open(ROOT / ARCHIVE) as archive:
        files = [m for m in archive if m.isfile()]
        paths = [m.name for m in files]
        require(len(files) == len(set(paths)) == (40 if mut == "members" else 41), "41 archive members")
        require(set(paths) == {"statements_only/" + p.name for p in lean.glob("*.lean")}, "archive names")
        for m in files:
            name = "statements_only/" + m.name
            require(archive.extractfile(m).read() == tree.extractfile(name).read() == (ROOT/name).read_bytes(),
                    "archive member " + m.name)
    atlas_text = (ROOT/ATLAS).read_text()
    require(all(f"| SI-{i:02d} |" in atlas_text for i in range(1, 11)), "ten live atlas controls")
    return {"members": len(files), "bytes": (ROOT/ARCHIVE).stat().st_size, "quartic_lines": [67, 86],
            "live_sha256": {p: sha((ROOT/p).read_bytes()) for p in (ATLAS, SCREEN)}}


def vp(n, p):
    if not n:
        return sp.oo
    n = abs(int(n))
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def delta(n, p):
    return (n - n**p) // p


def wr(x, y, p):
    return x*delta(y, p) - y*delta(x, p)


def integers(mut=""):
    triples = [(a, b) for a in range(1, 33) for b in range(1, 33) if math.gcd(a, b) == 1]
    triples += [(2, 109*3**10), (1, 3**7-1), (1, 2**12-1), (1, 2**12+1)]
    regular = bad = even = 0
    signs = set()
    for a, b in triples:
        c = a+b
        n = a*b*c
        factors = sp.factorint(n)
        for p in (3, 5, 7, 11, 13, 17, 19):
            if p not in factors:
                w = wr(a, b, p)
                require(p*w == a*b*(a**(p-1)-b**(p-1)) and w % n == 0 and bool(w) == (a != b),
                        "good prime divisibility")
                regular += 1
        radical = glued = 1
        for p, e in factors.items():
            if p != 2:
                orders = [vp(wr(x, y, p), p) for x, y in ((a, b), (a, c), (b, c))]
                require(orders == [e-(0 if mut == "odd" else 1)]*3, "three odd KS orders")
                order = orders[0]
                bad += 1
            else:
                require(wr(a, c, 2) == wr(b, c, 2) == -n//2, "even companion pairs")
                order = vp(wr(a, c, 2), 2)
            radical *= p**(e-order)
            glued *= p**order
        require(radical == math.prod(factors) and radical*glued == n, "radical and minimal multiple")
        if c % 2 == 0 and a != b:
            defect = vp(wr(a, b, 2), 2) - vp(n, 2) + 1
            predicted = 0 if mut == "constant" else vp(a-b, 2)-vp(c, 2)
            require(defect == predicted and defect != 0, "dyadic anomaly")
            signs.add(int(sp.sign(defect)))
            even += 1
    require(signs == {-1, 1} and wr(1, 1, 2) == 0, "both directions and diagonal")
    return {"triples": len(triples), "good": regular, "bad_odd": bad, "even_distinct": even}


def quotient_poly(expr, modulus):
    return sp.Poly(expr, T, domain=sp.ZZ).rem(H).trunc(modulus)


def first_jet(mut=""):
    h = H.as_expr()
    require(H.set_modulus(2).is_irreducible, "residue field")
    residue = sp.Poly(h.subs(T, T**2), T).rem(H)
    divided = sp.Poly.from_list([int(c)//2 for c in residue.all_coeffs()], T, modulus=2)
    deriv = sp.Poly(sp.diff(h, T).subs(T, T**2), T, modulus=2)
    correction = (-divided * deriv.invert(H.set_modulus(2))).rem(H.set_modulus(2))
    if mut == "jet":
        correction += sp.Poly(1, T, modulus=2)
    require(correction.as_expr() == T+1, "Hensel correction")
    image = T**2 + 2*correction.as_expr()
    require(quotient_poly(h.subs(T, image), 4).is_zero, "lifted root")
    orbit = [sp.Poly(T, T)]
    for _ in range(5):
        orbit.append(quotient_poly(orbit[-1].as_expr().subs(T, image), 4))
    require(orbit[0] == orbit.pop() and len(set(map(str, orbit))) == 5, "Frobenius orbit")
    determinant = sp.Poly(1, T)
    for i, j in itertools.combinations(range(5), 2):
        determinant = quotient_poly((determinant*(orbit[j]-orbit[i])).as_expr(), 4)
    sign = 1 if mut == "orientation" else -1
    require(determinant.degree() == 0 and int(determinant.LC()) % 4 == sign*41959 % 4, "orientation")
    return {"delta_mod2": str(correction.as_expr()), "V_mod4": int(determinant.LC()) % 4, "sign": sign}


def rings(mut=""):
    A, C, X, t = sp.symbols("A C X t")
    relation = A**8-2*C
    lift = A**2+(1 if mut == "frobenius" else 2)*X
    rem = sp.Poly(lift**8, A).rem(sp.Poly(relation, A)).as_expr().expand()
    require(all(c % 4 == 0 for c in sp.Poly(rem, A, C, X).coeffs()), "mod four obstruction")
    require(sp.rem(C**2, A**8, A) == C**2, "C squared survives mod two")
    e = u**8-2
    de = sp.expand((e.subs(u, u**2)-e**2)/2)
    require(de == 2*u**8-3 and de.subs(u, 0) % 2 == 1, "distinguished")
    require(sp.expand((A**16-2*C**2-relation**2)/2) == 2*A**8*C-3*C**2, "graded delta")
    require(sp.expand((2*t)**8-2*(2**7*t**8)) == 0, "graded relation")
    for m in range(81):
        q, r = divmod(m, 8)
        require(7*q+r == int(sp.ceiling(Q(7*m, 8))), "graded normal form")
    ht = sp.groebner([relation, C-(0 if mut == "fibre" else 1)], C, A)
    require(ht.reduce(A**8-2)[1] == 0, "C equals one fibre")
    require(sp.rem(u**8, e, u) == 2 and 2 % 4 != 0, "Frobenius misses graded degree two")
    return {"degrees": 81, "delta_E": str(de), "HT_rank": 8, "graded_generic_dimension": 1}


def compose(a, b):
    return tuple(a[i] for i in b)


def galois(mut=""):
    require(H.discriminant() == 41959**2 and H.count_roots(-sp.oo, sp.oo) == 5, "quintic discriminant and reality")
    group, even = sp.polys.numberfields.galois_group(H)
    require(even and group.order() == 60, "quintic Galois group")
    G = {p for p in itertools.permutations(range(5))
         if sum(i > j for i, j in itertools.combinations(p, 2)) % 2 == 0}
    one = tuple(range(5))
    c = (1, 2, 3, 4, 0)
    powers = [one]
    for _ in range(4):
        powers.append(compose(c, powers[-1]))
    C = frozenset(powers)
    A4 = {g for g in G if g[0] == 0}

    def coset(g, subgroup):
        return frozenset(compose(g, x) for x in subgroup)

    def normalizer(subgroup):
        return {g for g in G if coset(g, subgroup) == {compose(x, g) for x in subgroup}}

    def inverse(g):
        return tuple(g.index(i) for i in one)

    cosets = {coset(g, C) for g in G}
    require(len(normalizer(C))//len(C) == (1 if mut == "aut" else 2), "F12 automorphisms")
    require(normalizer(A4) == A4, "quintic automorphisms")

    def frobs(element):
        pending = set(cosets)
        lengths, exponents = [], []
        while pending:
            start = next(iter(pending))
            point = start
            length = 0
            while point in pending:
                pending.remove(point)
                length += 1
                point = coset(compose(element, next(iter(point))), C)
            require(point == start, "coset orbit closes")
            lengths.append(length)
            if length == 1:
                g = next(iter(start))
                exponents.append(powers.index(compose(compose(inverse(g), element), g)))
        return sorted(lengths), sorted(exponents)

    for k in (1, 2, 3, 4):
        lengths, pair = frobs(powers[k])
        require(lengths == [1, 1, 5, 5], "five-cycle residues")
        expected = [1, 4] if (k in (1, 4)) != (mut == "swap") else [2, 3]
        require(pair == expected, "relative exponent pair")
    three = (1, 2, 0, 3, 4)
    require(frobs(three)[0] == [3]*4, "other obstructed prime")
    require(sorted(f.degree() for f, _ in H.set_modulus(3).factor_list()[1]) == [1, 1, 3], "prime three")
    require(len({compose(compose(g, c), inverse(g)) for g in G}) == 12, "noncentral Frobenius")
    return {"G": 60, "normalizers": [len(normalizer(C)), len(normalizer(A4))],
            "cycle": [1, 1, 5, 5], "relative": [[1, 4], [2, 3]], "cycle_at_3": [3]*4}


def convex(mut=""):
    r = Q(1, 2)
    midpoint_mass = 2*(Q(1, 2)**r)
    require(midpoint_mass > 1, "nonconvex mass example")
    # Parametrize the positive real l^(1/2) unit boundary by (t^2,(1-t)^2).
    t = sp.symbols("t", real=True)
    for a, b in ((1, 1), (3, 7), (0, 5), (9, 2)):
        f = a*t**2+b*(1-t)**2
        require(sp.diff(f, t, 2) >= 0 and max(f.subs(t, 0), f.subs(t, 1)) == max(a, b),
                "same support on the hull")
    original_diagonal = sp.solve(2*t**r-1, t)[0]
    require(original_diagonal == (Q(1, 2) if mut == "intersect" else Q(1, 4)), "restrict before hull")
    lean = (ROOT/"statements_only/statements_only/SharpMordellConjecture.lean").read_text().splitlines()
    for line, token in [(97, "2 / m"), (101, "HasUnitMass"), (224, "HasUnitMass"),
                        (427, "2 / m"), (434, "a ≠ 0"), (438, "C.mass"), (441, "Real.log")]:
        require(token in lean[line-1], "archive readout")
    return {"midpoint_mass": str(midpoint_mass), "diagonal": ["1/4", "1/2"], "fixed_parameter": True}


def blindness(mut=""):
    samples = [((), 2, 3, 2), ((2,), 2, 3, 5), ((7, 11), 1, 3, 2), ((2, 3, 5), 2, 7, 47)]
    rows = []
    for S, precision, ell, r in samples:
        d = int(sp.n_order(r, ell))
        for k in range(3 if S == (7, 11) else 2):
            n = r**(d*ell**k)
            depths = [vp(n-1, p) for p in S]
            M = math.prod(p**max(precision, v+1) for p, v in zip(S, depths))
            p_next = n+M
            while not sp.isprime(p_next):
                p_next += M
            # Fixed-modulus PNT is asymptotic. Small n may be below its dyadic range.
            require((p_next-n) % M == 0 and math.gcd(n, M) == 1, "CRT class")
            require([vp(p_next-1, p) for p in S] == depths, "actual S-depths")
            h = vp(n-1, ell)
            require(h == vp(r**d-1, ell)+k+(1 if mut == "lte" else 0), "LTE")
            # Compare the elementary radical bounds, without factoring huge P-1.
            upper = r*(n-1)//ell**(h-1)
            require(p_next*r >= upper*ell**(h-1), "conductor lower bound")
            if n.bit_length() <= 45:
                rad = lambda n: math.prod(sp.factorint(n))
                require(rad(n*(n-1)) <= upper and rad(p_next*(p_next-1)) >= p_next, "factored bounds")
            rows.append([list(S), k, M, p_next-n, p_next <= 2*n])
    n = 47**6
    p = n+2*8640
    require(sp.isprime(p) and not sp.isprime(n+8640) and (p-1) < 2*(n-1), "published AP witness")
    rn = math.prod(sp.factorint(n*(n-1)))
    rp = math.prod(sp.factorint(p*(p-1)))
    # Piecewise affine transport on the real part. Check the exact mass distortion exponents.
    m = sp.symbols("m", integer=True, positive=True)
    require(sp.simplify((m-3)*2/m + 1 - (3-6/m)) == 0, "numerator distortion")
    require(sp.simplify(3*2*(m-1)/m - (6-6/m)) == 0, "denominator distortion")
    lam = Q(1) if mut == "exactarch" else Q(p-1, n-1)
    def stretch(x):
        return x if x <= 1 else 1+lam*(x-1)
    require([stretch(x) for x in (0, 1, n)] == [0, 1, p], "pointed transport")
    for x, y in itertools.combinations((-4, -1, 0, 1, 6, n), 2):
        ratio = (stretch(y)-stretch(x))*Q(1, y-x)
        require(1 <= ratio <= lam, "bilipschitz stretch")
    return {"cases": rows, "N": n, "P": p, "rad_ratio": str(Q(rp, rn)), "lambda": str(lam)}


def tropical_weil(mut=""):
    window = range(-2, 3)
    bottom = -math.inf
    levels = (bottom, -1, 0, 1)
    survivors = []
    for values in itertools.product(levels, repeat=5):
        g = dict(zip(window, values))
        if all(g[a+b] == max(g[a], g[b]) for a in window for b in window if a+b in window):
            survivors.append(values)
    require(len(survivors) == len(levels) and all(len(set(row)) == 1 for row in survivors), "tropical constants")
    z = sp.symbols("z")
    cyc = sp.cyclotomic_poly(5, z)
    diff = z+z**4-z**2-z**3
    require(sp.rem(diff**2-5, cyc, z) == 0, "boundary character jump")
    for k in (1, 2, 3, 4):
        require(all((k*j % 5 == 0) == (j == 0) for j in range(5)), "equal conductor kernels")
    norms = {p**j for p in sp.primerange(2, 20) for j in range(1, 6)}
    points = norms | {Q(1, n) for n in norms}
    upper = 3 if mut == "window" else 2
    require(not any(Q(1, 2) < n < upper for n in points), "Weil open window")
    require(H.count_roots(-sp.oo, sp.oo) == 5 and H.set_modulus(2).is_irreducible, "infinity and norm two")
    return {"tropical_maps": len(levels)**5, "survivors": len(survivors), "Weil_boundary_jump_squared": 5}


def bk_delta(f):
    return sp.expand((f.subs(u, u**2)-f**2)/2)


def fibre_order(f, degree=8):
    coeffs = sp.Poly(sp.rem(f, u**degree-2, u), u, domain=sp.QQ)
    return min((vp(c.p, 2)-vp(c.q, 2)+Q(i, degree) for (i,), c in coeffs.terms() if c), default=sp.oo)


def lifts(mut=""):
    a, b, X, Y = sp.symbols("a b X Y")
    carry = a*b if mut == "carry" else -a*b
    Z = X+Y+carry
    U = a*Y-b*X
    require(sp.expand(a*Z-(a+b)*X-U+a*a*b) == 0
            and sp.expand(b*Z-(a+b)*Y+U+a*b*b) == 0, "carry in both pairs")
    e = u**8-2
    for f in (u, 1+u, u**2+u**5):
        require(sp.rem(bk_delta(a+e*f)-((a-a**2)/2+f.subs(u, u**2)), e, u) == 0,
                "specialized jet freedom")
    residue_patterns = {(q, (q-1) % 2, (q+1) % 2) for q in (0, 1)}
    require(all(len(set(row)) == 2 for row in residue_patterns), "residue obstruction")
    require(sp.Poly(sp.expand(bk_delta(a*(1+e*u))*b*(1+e*u)
                              - bk_delta(b*(1+e*u))*a*(1+e*u)
                              - (1+e*u)**3*(b*(a-a**2)/2-a*(b-b**2)/2)), u).is_zero,
            "common additive lift")
    rows = []
    for x, y, f in ((1, 3, u), (1, 5, u), (1, 3, sp.S.One), (5, 27, u)):
        lifted = [sp.Integer(x), y+e*f, x+y+e*f]
        jets = [bk_delta(v) for v in lifted]
        ws = [sp.expand(lifted[i]*jets[j]-lifted[j]*jets[i]) for i, j in ((0, 1), (0, 2), (1, 2))]
        orders = [fibre_order(w) for w in ws]
        require(len(set(orders)) > 1, "no equal specialized orders")
        if f == u:
            require(all(sp.Poly(w, u, modulus=2).nth(2) == 1 for w in ws), "height one orders all zero")
        rows.append([x, y, str(f), list(map(str, orders))])
    require(rows[0][3] == ["0", "1/4", "1/4"] and rows[2][3] == ["1", "0", "0"], "explicit lifts")
    triangle = [vp(i-j if mut == "ultrametric" else i+j, 2)-1 for i, j in ((1, 3), (3, 5), (1, 5))]
    require(triangle == [1, 2, 0] and triangle[2] < min(triangle[:2]), "ultrametric obstruction")
    # If the triple relation is discarded, independent jets can prescribe the answer.
    for x, y in ((1, 3), (3, 5), (1, 5)):
        vals = [x, y, x+y]
        g = 2**(vp(x+y, 2)-1)
        jets = [0, g, g]
        fake = [n+e*(j-delta(n, 2)) for n, j in zip(vals, jets)]
        require(sp.expand(fake[0]+fake[1]-fake[2]+e*x*y) == 0, "counterfeit violates addition")
        actual = [sp.rem(bk_delta(v), e, u) for v in fake]
        require(actual == jets and all(vp(vals[i]*jets[j]-vals[j]*jets[i], 2) == vp(x+y, 2)-1
                for i, j in ((0, 1), (0, 2), (1, 2))), "independent jet counterfeit")
    return {"residues": sorted(residue_patterns), "orders": rows, "triangle": triangle}


def weights(mut=""):
    # Fixed-base tests and a common cover. Rows marked lower are necessary conditions only.
    rows = [(2,-1,0,"7/8"), (2,-2,0,"5/4"), (2,1,0,"5/6"), (2,-1,2,"1"),
            (3,0,1,"1/4"), (3,27,18,"5/6")]
    measured = []
    for p, a, b, label in rows:
        disc = -16*(4*a**3+27*b**2)
        stable = Q(vp(disc, p), 12)
        measured.append([p, a, b, str(stable), label, str(Q(label)-stable)])
    require([r[3] for r in measured] == ["1/2","3/4","1/2","7/12","1/4","7/12"], "stable scales")
    dyadic = [Q(row[4]) for row in measured if row[0] == 2]
    require(len(set(dyadic)) == 4 and measured[0][3] == measured[2][3], "same base distinct weights")
    for p, a, b, _ in rows:
        disc = -16*(4*a**3+27*b**2)
        require(3*vp(-48*a, p) > vp(disc, p), "same geometric j reduction")
    # All these potentially good fibres have geometric j=0. Representatives in each
    # characteristic give trace zero and hence both crystalline Newton slopes 1/2.
    counts = []
    for p in (2, 3):
        count = 1 + sum(((y*y+y-x**3 if p == 2 else y*y-x**3+x) % p == 0)
                        for x, y in itertools.product(range(p), repeat=2))
        require(count == p+1, "supersingular fibre trace zero")
        counts.append(count)
    bounds = [Q(9, 16), Q(13, 16)]
    for p, e, weights_here in ((2, 48, dyadic+bounds), (3, 12, [Q(1,4), Q(5,6), Q(1,2)])):
        z = u**e-p
        de = sp.expand((z.subs(u, u**p)-z**p)/p)
        require(int(de.subs(u, 0)) % p != 0, "distinguished independently of numerator")
        for alpha in weights_here:
            k = int(alpha*e) + (1 if mut == "weight" else 0)
            for m in range(1, 2*e+1):
                n = sp.ceiling(m*alpha)
                require(e*(n-1) < k*m <= e*n, "marked lattice contraction")
    # The triadic law supplied by the independent valuation charts, tested on its full type table.
    triadic = []
    for initial, expected in ((3, ["1/3","1/2","2/3"]), (5, ["1/2","2/3","5/6"]),
                              (9, ["5/6","1","7/6"]), (11, ["1","7/6","4/3"])):
        computed = [str(Q(initial+i+sw, 12)) for i, sw in enumerate((1, 2, 3))]
        require(computed == expected, "triadic chart table")
        triadic.append(computed)
    require([Q(d,12) for d in [3,6,9]] == [Q(1,4), Q(1,2), Q(3,4)], "triadic tame controls")
    require(Q(6,12)+Q(3,12) != dyadic[0] and 4*Q(13,16) > 3, "stable and Swan counterexamples")
    return {"cells": measured, "extra_triadic": triadic, "quartic_lower": list(map(str, bounds)),
            "geometric_fibre_counts": counts}


def quartic_kernel(mut=""):
    t, d, Y = sp.symbols("t d Y")
    c = 1+t**2
    D, a = t**2*c, c+t
    x, y, P = d+c, Y+D+a*d, 3*d**2-2*t*D
    red = lambda f: sp.rem(sp.expand(f), t**4-2, t).expand()
    require(red(y**2-x**3+x-Y**2-2*(a*d+D)*Y+d*(P-4*t*D)/3-2*c*t*d**2) == 0, "quartic equation")
    dy = 3*x**2-1-2*a*y
    require(red(dy-(P-4*c*t*d-2*a*Y)) == 0 and sp.diff(P,d)*2*y == 12*d*y, "quartic derivation")
    vt, vP, vD = Q(1,4), (Q(7,4) if mut == "gauss" else Q(2)), Q(1,2)
    vd = min(vP,1+vt+vD)/2
    sides = [vd+min(vP,2+vt+vD), 1+vt+2*vd]
    vY, linear = min(sides)/2, 1+min(vd,vD)
    require(sides == [Q(23,8),3] and vY < linear, "one Newton edge")
    vy = min(vY,vD,vd)
    rates = [1+vy-vd, 2+vd+vy-vP, min(vP,2+vt+vd,1+vY)-vY]
    require(rates == [Q(5,8),Q(11,8),Q(9,16)], "three log rates")
    require(len({v % vt for v in [0,vd,vY,vd+vY]}) == 4, "four valuation classes")
    require(min(rates)+vt == (Q(3,4) if mut == "quartic" else Q(13,16)), "quartic original obstruction")
    return {"v_d_Y_y": list(map(str,[vd,vY,vy])), "rates": list(map(str,rates)), "shift": str(vt)}


def quartic(mut=""):
    row = quartic_kernel(mut)
    t, x, y, r, l = sp.symbols("t x y r l")
    pull = (t**3*y)**2-(t**2*x)**3+2*t**2*x
    require(sp.rem(pull-t**6*(y**2-x**3+x), t**4-2, t) == 0, "quartic isomorphism")
    require(sp.rem(8-4*t**4, t**4-2, t) == 0, "differential rescaling")
    psi = 3*r**4-6*r**2-1
    require(sp.expand(3*(r**2-1)**2-4) == psi, "3-torsion obstruction")
    require(sp.rem((3*r**2-1)**2-12*r*(r**3-r), psi, r) == 0, "flex tangent identity")
    s, U, X, Z = sp.symbols("s U X Z")
    change = (l+s*U**2*X+U**3*Z)**2-(r+U**2*X)**3+(r+U**2*X)
    model = U**6*(Z**2-X**3)+2*s*U**5*X*Z+2*l*U**3*Z
    discarded = (l**2-r**3+r)+(2*l*s-3*r**2+1)*U**2*X+(s**2-3*r)*U**4*X**2
    require(sp.expand(change-model-discarded) == 0 and sp.rem(64-U**12,U**2-2,U) == 0, "larger good model")
    return row


def atlas(mut=""):
    base = dict(claim_type="exploration", scope="unconditional", prime_additive="none",
                jet_symbol="m", gain_expr=None, cost_expr=None, certified_symbols={},
                invariants=None, wild_slopes=None, trap_gains=None, offset_11a1_X1583=None,
                assumed_lower_bounds=[])
    examples = [
        ("stable-only", {"wild_slopes": {"x3-x_p2":"1/2","x3-2x_p2":"3/4","x3+1_p3":"1/4"}},
         "WILD_SLOPE_MISMATCH"),
        ("marked-weights", {"wild_slopes": {"x3-x_p2":"7/8","x3-2x_p2":"5/4","x3+1_p3":"1/4"}}, None),
        ("bare-local-degree", {"claim_type":"positivity","prime_additive":"valuation_linear",
                               "gain_expr":"m","cost_expr":"0"}, "CONSERVATION_COLLAPSE"),
        ("quartic-scope", {"trap_gains": {"8w4_Q":"0"}}, None),
    ]
    out = {}
    with tempfile.TemporaryDirectory() as directory:
        for name, fields, code in examples:
            spec = dict(base, id="w16-astra-bk-"+name)
            spec.update(fields)
            file = Path(directory)/(name+".json")
            file.write_bytes(packed(spec))
            proc = subprocess.run([sys.executable, "-B", SCREEN, "--screen", str(file)], cwd=ROOT,
                                  text=True, capture_output=True, timeout=10)
            response = json.loads(proc.stdout.strip().splitlines()[-1])
            verdict = "KILLED" if code else "NOT_YET_REFUTED"
            if mut == "screen" and name == "stable-only":
                verdict = "NOT_YET_REFUTED"
            require(response["id"] == spec["id"] and response["verdict"] == verdict
                    and response["codes"] == ([code] if code else []) and proc.returncode == int(bool(code)),
                    "live screen receipt")
            out[name] = [response["verdict"], response["codes"], proc.returncode]
    return out


STAGES = {"custody": custody, "integers": integers, "first-jet": first_jet, "rings": rings,
          "galois": galois, "convex": convex, "blindness": blindness, "tropical-weil": tropical_weil,
          "lifts": lifts, "weights": weights, "quartic": quartic, "atlas": atlas}


def bounded(fn, *args):
    def alarm(_signum, _frame):
        raise TimeoutError("15-second stage limit")
    old = signal.signal(signal.SIGALRM, alarm)
    start = time.monotonic()
    signal.setitimer(signal.ITIMER_REAL, 15)
    try:
        data = fn(*args)
        elapsed = time.monotonic()-start
        if elapsed > 15:
            raise TimeoutError("15-second stage limit")
        return data, elapsed
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)


def identity():
    # Custody always rechecks the live archive, extracted members and source pins.
    return sha(packed([sha(Path(__file__).read_bytes()), sp.__version__, list(sys.version_info[:3]),
                       PINS, EXCERPT, PIN, QPIN, [sha((ROOT/p).read_bytes()) for p in (ATLAS, SCREEN)]]))


def save(path, receipts):
    payload = {"identity": identity(), "receipts": receipts}
    envelope = {"payload": payload, "sha256": sha(packed(payload))}
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=path.name+".", delete=False) as f:
        f.write(packed(envelope))
        f.flush()
        os.fsync(f.fileno())
    os.replace(f.name, path)


def restore(path):
    envelope = json.loads(path.read_bytes())
    payload = envelope["payload"]
    require(sha(packed(payload)) == envelope["sha256"], "checkpoint checksum")
    require(payload["identity"] == identity(), "checkpoint identity")
    return payload["receipts"]


def run_stages(stages, path=None, resume=False, verbose=True):
    rows = restore(path) if resume else {}
    # Even a single-stage resume revalidates the inputs that justified any cached facts.
    schedule = list(dict.fromkeys(["custody", *stages]))
    for stage in schedule:
        if resume and stage in rows and stage not in ("custody", "atlas"):
            if verbose:
                print(f"RESUMED {stage}", flush=True)
            continue
        data, seconds = bounded(STAGES[stage])
        rows[stage] = {"facts": data, "seconds": round(seconds, 6)}
        if path:
            save(path, rows)
        if verbose:
            print(f"PASS {stage} {seconds:.4f}s {json.dumps(data, sort_keys=True)}", flush=True)
    return rows


def selftest():
    mutations = [
        ("custody", "members", "41 archive members"),
        ("integers", "odd", "three odd KS orders"), ("integers", "constant", "dyadic anomaly"),
        ("first-jet", "jet", "Hensel correction"), ("first-jet", "orientation", "orientation"),
        ("rings", "fibre", "C equals one fibre"), ("rings", "frobenius", "mod four obstruction"),
        ("galois", "aut", "F12 automorphisms"),
        ("galois", "swap", "relative exponent pair"), ("convex", "intersect", "restrict before hull"),
        ("blindness", "lte", "LTE"), ("blindness", "exactarch", "pointed transport"),
        ("tropical-weil", "window", "Weil open window"), ("lifts", "carry", "carry in both pairs"),
        ("lifts", "ultrametric", "ultrametric obstruction"), ("weights", "weight", "marked lattice contraction"),
        ("quartic", "gauss", "one Newton edge"), ("quartic", "quartic", "quartic original obstruction"),
        ("atlas", "screen", "live screen receipt"),
    ]
    for stage, mutant, expected in mutations:
        try:
            bounded(STAGES[stage], mutant)
        except Mismatch as error:
            require(str(error) == expected, "wrong detector for "+mutant)
        else:
            raise Mismatch("undetected mutation "+mutant)
    with tempfile.TemporaryDirectory() as folder:
        file = Path(folder)/"state.json"
        a = run_stages(["quartic"], file, verbose=False)
        b = run_stages(["quartic", "convex"], file, resume=True, verbose=False)
        require(a["quartic"] == b["quartic"] and "convex" in b, "partial resume")
        envelope = json.loads(file.read_bytes())
        envelope["payload"]["receipts"]["quartic"]["facts"]["shift"] = "1/2"
        file.write_bytes(packed(envelope))
        try:
            restore(file)
        except Mismatch as err:
            require(str(err) == "checkpoint checksum", "corrupt receipt detector")
        else:
            raise Mismatch("accepted corrupt receipt")
        envelope["payload"]["identity"] = "another script"
        envelope["sha256"] = sha(packed(envelope["payload"]))
        file.write_bytes(packed(envelope))
        try:
            restore(file)
        except Mismatch as err:
            require(str(err) == "checkpoint identity", "stale identity detector")
        else:
            raise Mismatch("accepted stale receipt")
    print(f"PASS {len(mutations)} targeted mutations and 3 checkpoint controls")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--stage", choices=STAGES, action="append")
    ap.add_argument("--checkpoint", type=Path)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.resume and not args.checkpoint:
        ap.error("--resume requires --checkpoint")
    start = time.monotonic()
    if args.selftest:
        selftest()
    else:
        rows = run_stages(args.stage or STAGES, args.checkpoint, args.resume)
        facts = {k: v["facts"] for k, v in rows.items()}
        print(f"{len(rows)} receipts | facts SHA-256 {sha(packed(facts))}")
    print(f"elapsed {time.monotonic()-start:.4f}s")


if __name__ == "__main__":
    main()
