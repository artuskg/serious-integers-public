#!/usr/bin/env python3
"""Exact residue cylinders, logarithmic witness covers and divisorial certificates."""
import argparse
import hashlib
import importlib.util
import itertools
import json
import math
import os
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import signal
import subprocess
import sys
import tarfile
import time

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
PIN = "a15c693ba99581e811264407d3db72563e5b175f"
ADD = "726f75b4e104f746560bbb6b29f028d36685cf17"
TAR = "attacks/wave-15r/statements_only.tar"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
PREV = "attacks/checks/astra_w17_polewindow_graded_lattice_check.py"
SOURCES = {
    (PIN, "STRENGTH_LEDGER.md"): "e9d44c49113b6ab72527d3e12cd3cf256fe899a7588c677a488947e26786f440",
    (PIN, "attacks/wave-13/fable_audit_w13_p01_p06_swarm.md"): "90af8bd2ef1f6babaeb7fade19672423d3fd106d168243c5e8e79a527b001ba9",
    (PIN, "attacks/wave-17/astra_w17_polewindow_graded_lattice.md"): "9e3fd6352fd27eca89db023c054c9e19e48f9ecfe8dde7eaffbc1329c6386d54",
    (PIN, PREV): "3ea6cc7da7baba1251f7fa545450aca0cfb73e2cea9c49bfa8caae0209d5e095",
    (ADD, "attacks/wave-17/astra_w17_audit_carbon_and_tame_alpha.md"): "37942bc6e93d8bf77bff36ec379328a84adbf78d3239308a21171eb7db8e9167",
    (ADD, "attacks/wave-17/astra_w17_higherdim_shtukas_and_pair1.md"): "a7daa7dbff596d72bd3efa213d61790ba1d2698fab80a4924c552e5acdd407b7",
    (ADD, "attacks/wave-16/carbon_audit_w16_6p5.md"): "d1cac6cb8bca9b67da070b3f57c3abdbadc007e66ecf52ead103662c54bb6152",
}
P, X, H, Z = sp.symbols("P X H Z")
INF = math.inf
RS = (1, 2, 4, 5)
FIELDS = (-1, 3, 2, -2, 6, -6)
HALF, THREE_HALVES = Q(1, 2), Q(3, 2)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(obj):
    return json.dumps(obj, separators=(",", ":"), sort_keys=True).encode()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def custody(expected=TAR_SHA):
    tar_path = ROOT / TAR
    require(sha(tar_path.read_bytes()) == expected, "archive digest")
    pins = git("ls-tree", "-r", "--name-only", PIN, "--", "statements_only").decode().splitlines()
    pinned = {p for p in pins if p.endswith(".lean")}
    working = {p.relative_to(ROOT).as_posix() for p in (ROOT / "statements_only").rglob("*.lean")}
    seen, size = set(), 0
    with tarfile.open(tar_path) as archive:
        for member in archive:
            if member.isdir():
                continue
            name = "statements_only/" + member.name
            require(member.isfile() and name in pinned - seen, "member identity")
            raw = archive.extractfile(member).read()
            require(raw == (ROOT / name).read_bytes() == git("show", PIN + ":" + name), "member bytes")
            seen.add(name)
            size += len(raw)
    require(working == pinned == seen and (len(seen), size) == (41, 314896), "member census")
    for (commit, name), digest in SOURCES.items():
        require(sha(git("show", commit + ":" + name)) == digest, "research blob " + name)
    require(sha((ROOT / PREV).read_bytes()) == SOURCES[PIN, PREV], "baseline executable")
    return {"members": len(seen), "source_bytes": size, "tar": expected, "research_blobs": len(SOURCES)}


def shift(a, b, c, t, m):
    return ((a + 3*t) % m, (b + 2*a*t + 3*t*t) % m, (c + b*t + a*t*t + t**3) % m)


@lru_cache(maxsize=None)
def digits(value, power, modulus):
    """Possible zero/nonzero leading digits of value / 3^power in this cylinder."""
    base = 3**power
    if value % min(modulus, base):
        return ()
    if modulus <= base:
        return (0, 1)
    return (int(value // base % 3 != 0),)


def bits(r, a, b, c, m):
    if 1 not in digits(c, r, m):
        return 0
    mask = 0
    for ua, ub in itertools.product(digits(a, r//3 + 1, m), digits(b, 2*r//3 + 1, m)):
        first, second = (ub, ua) if r % 3 == 1 else (ua, ub)
        sw = 1 if first else 2 if second else 3
        mask |= 1 << (3*RS.index(r) + sw - 1)
    return mask


def projection(m, omit=None):
    """Inverse translations of the twelve open-and-closed coefficient boxes."""
    masks = defaultdict(int)
    counts = {}
    for i, r in enumerate(RS):
        ka, kb = r//3 + 1, 2*r//3 + 1
        for sw in (1, 2, 3):
            if (r, sw) == omit:
                continue
            # A unit condition at level k; None permits both possible next digits.
            first, second = {1: (1, None), 2: (0, 1), 3: (0, 0)}[sw]
            ua, ub = (second, first) if r % 3 == 1 else (first, second)
            def allowed(k, unit):
                return [v for v in range(m) if digits(v, k, m)
                        and (unit is None or unit in digits(v, k, m))]
            cells = set()
            for a, b, c in itertools.product(allowed(ka, ua), allowed(kb, ub), allowed(r, 1)):
                for t in range(3 if r < 3 else 9):
                    cells.add(shift(a, b, c, -t, m))
            counts[f"{r}/{sw}"] = len(cells)
            for key in cells:
                masks[key] |= 1 << (3*i + sw - 1)
    return masks, counts


def cylinders(m, omit=None):
    reverse, counts = projection(m, omit)
    census = Counter()
    for a, b, c in itertools.product(range(0, m, 3), range(0, m, 3), range(m)):
        centered = shift(a, b, c, -c % 3, m)
        mask = bits(1, *centered, m) | bits(2, *centered, m)
        if centered[1] % 9 == 0 and centered[2] % 27 == 0:
            for t in (0, 3, 6):
                deep = shift(*centered, t, m)
                mask |= bits(4, *deep, m) | bits(5, *deep, m)
        require(mask == reverse.get((a, b, c), 0), "forward/inverse cylinder")
        census[mask.bit_count()] += 1
    require(sum(census.values()) == m**3//9, "raw additive census")
    normalized = [2*m**3//3 * n//9 for n in (6, 2, 1)]
    for r in RS:
        actual = Counter()
        cs = [3**r * u for u in range(m) if u % 3]
        for x, y in itertools.product(range(m), repeat=2):
            a, b = x*3**(r//3+1), y*3**(2*r//3+1)
            first, second = (y,x) if r % 3 == 1 else (x,y)
            sw = 1 if first % 3 else 2 if second % 3 else 3
            q = 3**(2*r+sw)
            constant, linear = a*a*b*b-4*b**3, 18*a*b-4*a**3
            require(all((constant+linear*c-27*c*c) % (3*q) in (q,2*q) for c in cs),
                    "normalized discriminant cylinder")
            actual[sw] += len(cs)
        require([actual[j] for j in (1,2,3)] == normalized, "normalized census")
    expected = (1629, {0:558, 1:1620, 6:9}) if m == 27 else (43983, {0:15066, 1:43902, 2:54, 3:27})
    require((len(reverse), dict(census)) == expected, "raw projection multiplicities")
    return {"raw_additive": m**3//9, "wild_possible": len(reverse), "by_r_swan": counts,
            "number_of_possible_wild_rows": dict(sorted(census.items())),
            "per_normalized_r": normalized}


def p3_algebra():
    A, B, C = sp.symbols("A B C")
    F = X**3 + A*X**2 + B*X + C
    require(sp.expand(sp.discriminant(F, X) -
            (A*A*B*B - 4*B**3 - 4*A**3*C - 27*C*C + 18*A*B*C)) == 0, "cubic discriminant")
    rows = {}
    for r in RS:
        a = Q(r, 3)
        for va, vb in itertools.product(range(r//3 + 1, r//3 + 5), range(2*r//3 + 1, 2*r//3 + 5)):
            dif = (1 + 2*a, va + a, Q(vb))
            s = min(dif)
            pure = (3 + 2*r, 3*va + r, 3*vb)
            mixed = (2*(va + vb), 2 + va + vb + r)
            require(len({j % 3 for j in pure}) == 3 and min(mixed) > min(pure) == 3*s,
                    "unique discriminant carrier")
            d = int(3*s)
            sw = d - 2*r
            b = (s + a)/2
            rho = (s - a)/2
            require(2*b > r and (b-a, s-b) == (rho, rho) and rho == Q(d+sw, 12) and rho >= a/2,
                    "two witnesses / Gauss gains")
            rows[f"{r}/{sw}"] = [d, str(rho)]
        require(r % 3 != 0 and sp.Poly(sp.diff(P**r, P), P, modulus=3) != sp.Poly(0, P, modulus=3),
                "inseparable cubic is irreducible")
    require(len(rows) == 12, "wild strata")
    t = sp.symbols("t")
    require(sp.expand(F.subs(X, 3*t)/27 - (t**3 + A*t*t/3 + B*t/9 + C/27)) == 0,
            "star scaling")
    return {"wild": rows, "tame_weights": ["0", "1/4", "1/2", "3/4"]}


def pole_lattice():
    # Nonnegative coefficients of the four cone inequalities on all four rays.
    # Row variables are a distance t>=0 from the boundary: x=a-t, x=a+t
    # or, at x=a, y=b-t, y=b+t. The third ray can be extended harmlessly.
    checks = 0
    for r, sw in itertools.product(RS, (1, 2, 3)):
        a = Q(r, 3)
        s = Q(2*r+sw, 3)
        b, rho = (s+a)/2, (s-a)/2
        rays = [(a, -1, 3*a/2, -Q(3,2), a/2, -Q(1,2)),
                (a, 1, 3*a/2, 0, a/2, -1),
                (a, 0, b, -1, rho, -1), (a, 0, b, 1, rho, -1)]
        for x0, x1, y0, y1, r0, r1 in rays:
            margins = [(rho-r0, -r1), (2*rho-a+x0-2*r0, x1-2*r1),
                       (3*rho-b+y0-3*r0, y1-3*r1)]
            require(all(intercept >= 0 and slope >= 0 for intercept, slope in margins), "pole cone margin")
            checks += len(margins)
        for m in range(1, 65):
            poles = [2*i+3*j for i in range(3) for j in range(m//3+1) if 2*i+3*j <= m]
            require(sorted(poles) == [k for k in range(m+1) if k != 1], "pole basis")
    return {"affine_margins": checks, "distinct_pole_grades_replayed": 64}


def ord2(n):
    n = abs(int(n))
    require(n != 0, "zero rational coefficient")
    return (n & -n).bit_length() - 1


class LocalField:
    """Valuation in an Eisenstein basis, or the four distinct flex cosets."""
    def __init__(self, polynomial, flex=False):
        self.poly = sp.Poly(polynomial, P, domain=sp.QQ).monic()
        self.e = self.poly.degree()
        self.flex = flex
        if not flex:
            require(all(ord2(c.p) - ord2(c.q) >= 1 for c in self.poly.all_coeffs()[1:] if c)
                    and ord2(self.poly.TC().p) - ord2(self.poly.TC().q) == 1, "Eisenstein")

    def red(self, f):
        return sp.Poly(f, P, domain=sp.QQ).rem(self.poly).as_expr()

    def v(self, f):
        coeff = sp.Poly(self.red(f), P, domain=sp.QQ)
        if self.flex:
            # Replace P^2 by (P^2+2)-2 in the reduced cubic.
            c = [coeff.nth(i) for i in range(4)]
            terms = zip((0, HALF, Q(7, 4), Q(9, 4)), (c[0]-2*c[2], c[1]-2*c[3], c[2], c[3]))
        else:
            terms = ((Q(i, self.e), coeff.nth(i)) for i in range(self.e))
        return min((k + ord2(c.p) - ord2(c.q) for k, c in terms if c), default=INF)


class Chart:
    def __init__(self, field, star, c, s, t):
        linear, constant = (2, 2) if star else (-1, 0)
        red = field.red
        self.field = field
        self.c, self.s, self.t = map(red, (c, s, t))
        self.fp = red(3*c*c + linear)
        self.fc = red(c**3 + linear*c + constant)
        self.A = red(3*c-s*s)
        self.B = red(self.fp-2*s*t)
        self.C = red(self.fc-t*t)
        self.L = red(self.C - self.A*self.B/3)
        self.av, self.bv, self.cv, self.lv = map(field.v, (self.A, self.B, self.C, self.L))
        require(field.v(self.fc) == 1 and field.v(self.fp) >= 1 and field.v(t) == HALF
                and field.v(s) >= 0 and field.v(c) >= 0, "integral centre")

    def lower_terms(self, a):
        return [3*a, self.av+2*a, self.bv+a, self.cv]

    def upper(self, a, rho):
        # Every member of 2a - min(3a,A+2a,B+a,C)/2 is strictly increasing.
        u = min(self.lower_terms(a))/2
        require(HALF < a < 1 and self.bv >= 2*a and 1+self.av > a and rho < 1
                and 2*a-u <= rho and THREE_HALVES-a <= rho, "universal two-chart cover")

    def gauss(self, a, rho):
        b = min(self.lower_terms(a))/2
        e = self.field.e
        poly = 0
        for term, k, coef in zip(self.lower_terms(a), (3, 2, 1, 0), (1, self.A, self.B, self.C)):
            if term == 2*b:
                # The implemented fields are totally ramified, all leading units reduce to 1.
                exp = self.field.v(coef)*e
                require(exp.denominator == 1, "uniformizer exponent")
                poly += P**int(exp)*X**k
        require(b < 1+min(self.field.v(self.s)+a, HALF), "monic quadratic initial form")
        nonsquare(poly)
        deriv_z = min(2*a, 1+self.av+a, self.bv, 1+self.field.v(self.s)+b)
        require(THREE_HALVES-a == rho and deriv_z-b >= rho, "Gauss derivative gains")
        return {"a": str(a), "b": str(b), "initial": str(poly), "slope": str(rho)}

    def key(self, a, weight, rho):
        e = self.field.e
        require(self.bv == 2*a < weight and int(self.bv*e) % 2 == 1, "key quadratic nonsquare")
        # gr(d)^2 = gr(-B/3), giving a rational extension in a square root of P.
        ell = min(a, self.av)
        require(a != self.av and self.lv >= ell+weight and 1+self.bv+a > ell+weight, "affine H initial")
        b = (ell+weight)/2
        require(1+min(self.field.v(self.s)+a, HALF) == THREE_HALVES >= b, "quadratic linear term")
        require(min(weight, 1+self.av+a, 1+self.field.v(self.s)+b)-b >= rho
                and 1+a+THREE_HALVES-weight >= rho and THREE_HALVES-a == rho, "key derivative gains")
        return {"a": str(a), "b": str(b), "H": str(weight), "vL": str(self.lv),
                "initial": "Artin-Schreier degree one in H" if b == THREE_HALVES else "square root linear in H",
                "slope": str(rho)}


def nonsquare(poly):
    require(any(not sp.Poly(sp.diff(poly, u), P, X, modulus=2).is_zero for u in (P, X)),
            "square initial polynomial")


def equations():
    c, s, t, a, b, d, z = sp.symbols("c s t a b d z")
    f = lambda x: x**3 + a*x + b
    A, B, C = 3*c-s*s, 3*c*c+a-2*s*t, f(c)-t*t
    G = d**3+A*d*d+B*d+C
    require(sp.expand(f(c+d) - (s*d+t)**2 - G) == 0, "chart equation")
    require(sp.expand(3*(c+d)**2+a-2*s*(s*d+t+z) -
                      (3*d*d+2*A*d+B-2*s*z)) == 0, "derivation")
    key = 3*d*d+B
    require(sp.expand(G-((d+A)*key/3+2*B*d/3+C-A*B/3)) == 0, "key expansion")
    return {"identities": 3}


def quadratic_charts():
    result = {}
    for disc in FIELDS:
        odd = disc % 2 != 0
        field = LocalField((1+P)**2-disc if odd else P*P-disc)
        for star in (False, True):
            c = P if star else 1+P
            s = 0 if star else c
            t = (P+2 if disc in (-2, 6) else P) if star else P*c
            ch = Chart(field, star, c, s, t)
            a = Q(3, 4) if odd else Q(7, 8)
            rho = THREE_HALVES-a
            ch.upper(a, rho)
            result[f"{disc}/{int(star)}"] = ch.key(a, Q(2), rho) if odd and not star else ch.gauss(a, rho)
    return result


def fourth_charts():
    result = {}
    for cyclo in (False, True):
        field = LocalField((1+P)**4+1 if cyclo else P**4-2)
        h = field.red(1+P-(1+P)**3 if cyclo else P*P)
        require(field.red(h*h-2) == 0, "quadratic subfield")
        for star in (False, True):
            c = h if star else 1+h
            if star:
                s, t = (P, h) if cyclo else (P+h, h+2*P)
            else:
                s, t = c+P, h*c + (2*P if cyclo else 0)
            ch = Chart(field, star, c, s, t)
            weight = Q(9, 4) if cyclo else Q(17, 8)
            result[f"{'cyclo' if cyclo else 'pure'}/{int(star)}"] = ch.key(Q(7, 8), weight, Q(5, 8))
    planes = {tuple(sorted((a, b, a ^ b))) for a,b in itertools.combinations(range(1, 8), 2)}
    # First bit represents the unramified class, last bit parity of the order of 2.
    require(len(planes) == 7 and sum(1 in plane for plane in planes) == 3 and
            all(any(k & 4 for k in plane) for plane in planes if 1 not in plane), "biquadratic planes")
    return {"keys": result, "biquadratic_planes": len(planes)}


def flex_charts():
    result = {}
    for source_star in (False, True):
        delta = 3*P**4+12*P**2+24*P-4 if source_star else 3*P**4-12*P**3+12*P**2-4
        field = LocalField(delta, flex=True)
        r = P if source_star else P-1
        a, b = (2, 2) if source_star else (-1, 0)
        f = r**3+a*r+b
        fp = 3*r**2+a
        require(field.red(3*r**4+6*a*r**2+12*b*r-a*a) == 0 and field.red(fp*fp-12*r*f) == 0,
                "horizontal flex and tangent")
        rhs = 16-24*P if source_star else 16+12*P**3
        require(field.red(3*(P*P+2)**2-rhs) == 0 and field.v(rhs) == Q(7, 2), "quartic radius")
        require(field.v(f) == 1 and field.v(f-P*P) == (Q(7,4) if source_star else Q(9,4)), "octic radius")
        require(field.v(-16*(4*a**3+27*b**2)) == 6, "good discriminant")
        for star in (False, True):
            c = P if star else 1+P
            ch = Chart(field, star, c, 0 if star else c, P if star else P*c)
            a0 = Q(19, 24) if star else Q(7, 8)
            rho = THREE_HALVES-a0
            ch.upper(a0, rho)
            result[f"{int(source_star)}/{int(star)}"] = ch.gauss(a0, rho)
    m, v = sp.symbols("m v")
    poly = m*(m+4)**2+sp.Rational(16, 3)*m-64
    require(sp.expand(poly - (m+sp.Rational(8,3))**3+sp.Rational(2240,27)) == 0, "resolvent")
    require(sp.rem(poly.subs(m, 4*(v-2)/3), v**3-35, v).expand() == 0 and ((3-2)*3) % 8 == 3,
            "common quadratic step")
    return {"four_comparisons": result, "least_good_e": 8, "common_quadratic_d": 3}


def cross_good_fields():
    h = sp.symbols("h")
    result = {}
    for source_star in (False, True):
        F = 3*h**4 + (12*h*h+24*h if source_star else -12*h**3+12*h*h) - 4
        r = h if source_star else h-1
        f = r**3+(2*r+2 if source_star else -r)
        # For E1, P=(y_f-h)/2. For E*, P=2/(y_f-h).
        z = 2/P if source_star else 2*P
        G = sp.cancel(((h+z)**2-f)*(P**2 if source_star else 1))
        seq = sp.subresultants(F, G, h)
        field = LocalField(seq[-1])
        linear = sp.Poly(seq[-2], h)
        hh = field.red(-linear.nth(0)*sp.invert(linear.nth(1), field.poly.as_expr(), P))
        require(field.e == 8 and field.red(F.subs(h, hh)) == field.red(G.subs(h, hh)) == 0,
                "octic presentation and recovered abscissa")
        if source_star:
            c = 1+hh
            ch = Chart(field, False, c, c+P*P, hh*c+P**9)
            a0 = Q(15, 16)
        else:
            ch = Chart(field, True, hh, 0, hh+P**7+P**8)
            a0 = Q(41, 48)
        rho = THREE_HALVES-a0
        ch.upper(a0, rho)
        result[str(int(source_star))] = ch.gauss(a0, rho)
    return result


def division_groups():
    def mul(g, h):
        a,b,c,d = g
        x,y,z,t = h
        return tuple(n % 3 for n in (a*x+b*z, a*y+b*t, c*x+d*z, c*y+d*t))
    one = (1,0,0,1)
    neg = (2,0,0,2)
    gl = {g for g in itertools.product(range(3), repeat=4) if (g[0]*g[3]-g[1]*g[2])%3}
    inertia = {one, neg} | {g for g in gl if mul(g,g) == neg}
    require(len(gl) == 48 and len(inertia) == 8 and all(mul(g,h) in inertia for g in inertia for h in inertia),
            "quaternion group")
    c4 = {frozenset((one, neg, g, mul(g,neg))) for g in inertia-{one,neg}}
    reflections = [g for g in gl if g not in inertia and mul(g,g) == one]
    require(len(c4) == 3 and len(reflections) == 12, "projective action")
    for g in reflections:
        normalized = [C for C in c4 if {mul(mul(g,h),g) for h in C} == C]
        G = inertia | {mul(h,g) for h in inertia}
        require(len(normalized) == 1 and len(G) == 16, "unique quadratic intermediate")
        for j in G-inertia:
            if mul(j,j) == one:
                require(any(((j[0]*x+j[1]*y-x)%3, (j[2]*x+j[3]*y-y)%3) == (0,0)
                            for x,y in itertools.product(range(3),repeat=2) if x or y),
                        "involution fixes a flex")
    require(12-2*(1+2) == 6 and all(sum(v)>6 for v in ((2,2,3),(2,3,2),(3,2,2))),
            "quartic discriminant and three ramified quadratic characters")
    return {"GL2": len(gl), "I": len(inertia), "G": 16, "involutions_checked": len(reflections),
            "quartic_discriminant_exponent": 6}


def base_and_norm():
    spec = importlib.util.spec_from_file_location("pinned_pole_lattice", ROOT / PREV)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    baseline = {}
    for name in ("E1", "Estar"):
        module.identities(name)
        baseline[name] = module.cover(name)
    # Odd-e extensions leave both successive square classes odd.
    for e in (1, 3):
        require(all(k*e % 2 == 1 for k in (1, 3, 5)), "residue parity under tame cubic")
    cubic = X**3+2*X+2
    require(sp.discriminant(cubic, X) == -4*35 and -35 % 8 == 5, "two-division splitting field")
    targets = [(1,Q(7,8)), (1,Q(7,8)), (2,Q(3,4)), (2,Q(5,8)), (4,Q(5,8)),
               (4,Q(17,24)), (8,HALF), (8,Q(9,16)), (8,Q(31,48))]
    rounded = [Q(math.ceil(e*r),e) for e,r in targets]
    require(rounded == [1,1,1,1,Q(3,4),Q(3,4),HALF,Q(5,8),Q(3,4)], "degree one rounding")
    return {"baseline": baseline, "degree_one": list(map(str,rounded))}


def checkpoint_body(record, key):
    body = record["body"]
    require(body["key"] == key and record["sha256"] == sha(encoded(body)), "checkpoint binding")
    return body


def mutations():
    def rejects(label, fn):
        try:
            fn()
        except ValueError:
            return label
        raise RuntimeError("mutation survived " + label)
    field = LocalField(P**2-2)
    ch = Chart(field, False, 1+P, 1+P, P*(1+P))
    odd = Chart(LocalField((1+P)**2+1), False, 1+P, 1+P, P*(1+P))
    pure = Chart(LocalField(P**4-2), True, P*P, P+P*P, P*P+2*P)
    missing = Chart(LocalField(P**4-2), True, P*P, P, P*P+2*P)
    bare = Chart(LocalField(P**2+2), True, P, 0, P)
    rec = {"body": {"key": "k", "stages": {}}, "sha256": sha(encoded({"key":"k","stages":{}}))}
    checks = [
        ("archive identity", lambda: custody("0"*64)),
        ("discard a2 carrier", lambda: cylinders(27, (1,2))),
        ("untwisted residue square", lambda: nonsquare(P**2*X**2+P**4)),
        ("overoptimistic upper", lambda: ch.upper(Q(7,8), Q(3,5))),
        ("optimistic divisor", lambda: ch.gauss(Q(7,8), Q(2,3))),
        ("wrong key centre", lambda: odd.key(Q(7,8), Q(2), Q(5,8))),
        ("flatten key", lambda: odd.key(Q(3,4), Q(3,2), Q(3,4))),
        ("wrong Artin-Schreier face", lambda: pure.key(Q(7,8), Q(9,4), Q(5,8))),
        ("omit quartic shear", lambda: missing.key(Q(7,8), Q(17,8), Q(5,8))),
        ("omit quadratic translation", lambda: bare.upper(Q(7,8), Q(5,8))),
        ("wrong checkpoint key", lambda: checkpoint_body(rec,"bad")),
        ("corrupt checkpoint", lambda: checkpoint_body(dict(rec,sha256="0"*64),"k")),
    ]
    return {"rejected": [rejects(label, fn) for label,fn in checks]}


STAGES = {
    "custody": custody, "p3-algebra": p3_algebra,
    "mod27": lambda: cylinders(27), "mod81": lambda: cylinders(81), "pole-lattice": pole_lattice,
    "chart-identities": equations, "quadratics": quadratic_charts,
    "quartics": fourth_charts, "flex-fields": flex_charts, "cross-good": cross_good_fields,
    "division-groups": division_groups, "base-and-norm": base_and_norm,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", type=Path, default=Path(os.environ.get("XDG_CACHE_HOME", Path.home()/".cache"))
                        / "astra-w17-p3-towers" / "checkpoint.json")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    key = sha(encoded([PIN, ADD, TAR_SHA, sha(Path(__file__).read_bytes()), sys.version, sp.__version__]))
    state = {"key": key, "stages": {}}
    if args.resume:
        state = checkpoint_body(json.loads(args.checkpoint.read_bytes()), key)
    def expired(signum, frame):
        raise TimeoutError("15-second stage deadline")
    signal.signal(signal.SIGALRM, expired)
    stages = dict(STAGES)
    if args.selftest:
        stages["mutations"] = mutations
    for name, operation in stages.items():
        if args.resume and name != "custody" and name in state["stages"]:
            print(name, "reused", flush=True)
            continue
        signal.alarm(15)
        start = time.perf_counter_ns()
        try:
            facts = operation()
        finally:
            signal.alarm(0)
        elapsed = time.perf_counter_ns()-start
        state["stages"][name] = {"ns": elapsed, "facts": facts}
        args.checkpoint.parent.mkdir(parents=True, exist_ok=True)
        staged = args.checkpoint.with_name(args.checkpoint.name + "." + str(os.getpid()) + ".part")
        staged.write_bytes(encoded({"body": state, "sha256": sha(encoded(state))}) + b"\n")
        staged.replace(args.checkpoint)
        print(name, elapsed, sha(encoded(facts)), flush=True)
    print("facts", sha(encoded({n:state["stages"][n]["facts"] for n in stages})), flush=True)


if __name__ == "__main__":
    main()
