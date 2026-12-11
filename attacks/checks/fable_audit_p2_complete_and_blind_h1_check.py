#!/usr/bin/env python3
"""Independent cross-family audit of the complete dyadic (p = 2) classification of alpha_2 for elliptic
curves over Q_2 (Astra commit 7d4212c, solver astra_w17_complete_dyadic_p2_check.py), followed by the
blind out-of-sample scoring of the two pre-registered H1 holdout curves.

Stage 1 (classification audit) uses none of the holdout data.  Its engines, prover and stages form the
region between the FROZEN-CORE markers; the SHA-256 of that region was recorded before the holdout rows
of the strength ledger were read, and the script re-checks that digest on every run.

Stage 2 loads the two holdout equations from the strength ledger at run time (they are never written
here), replays the unmodified frozen solver on them, proves their invariants from first principles with
the Stage-1 prover, and prints the scorecard.

Run:   uv run --offline --with sympy python3 -B attacks/checks/fable_audit_p2_complete_and_blind_h1_check.py
       ... --selftest     adds mutation controls        ... --deep     heavier exhaustive settings
"""
import argparse
import ast
import collections
import hashlib
import importlib.util
import itertools
import json
import math
import os
import random
import re
import subprocess
import sys
import time
from fractions import Fraction as Fr
from functools import cmp_to_key
from itertools import combinations
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve()
ROOT = Path(os.environ.get("W18_AUDIT_ROOT") or HERE.parents[2])
SOLVER_REL = "attacks/checks/astra_w17_complete_dyadic_p2_check.py"
REPORT_REL = "attacks/wave-17/astra_w17_complete_dyadic_p2_classification.md"
TAR_REL = "attacks/wave-15r/statements_only.tar"
STAMP_REL = "timestamps/20261211T180456Z_9687d0e"
LEDGER_REL = "STRENGTH_LEDGER.md"
SOLVER_PATH = ROOT/SOLVER_REL
SOLVER_SHA256 = "bf1a7c18d6a9492e5eb099c76c445a8b415f655f606926f8e5b063554d71510e"
REPORT_SHA256 = "fd06b2745f0be90179d489d5c657b430c3fc0272c4ec3e573c5d91e3efe8792e"
TAR_SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
MANIFEST_SHA256 = "5e50c92483e4e9e0170e4658e74ca6d7ecdac17d0c6335a65287562673389fa2"
SOLVER_GIT_BLOB = "15b03b25e2aa63e251f9f11d7e1e96605d633de2"
AUDITED_COMMIT = "7d4212c"
PINNED_HEAD = "225ece7"
SPECTRUM = ("-1/3", "-1/4", "-1/6", "-1/12", "0", "1/24", "1/12", "1/8")

# >>> FROZEN-CORE (prover, engines and Stage-1 audit; fixed before the holdout rows were read)
INF = math.inf


class AuditError(Exception):
    pass


def need(ok, why):
    if not ok:
        raise AuditError(why)


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load_frozen_solver():
    need(sha256_file(SOLVER_PATH) == SOLVER_SHA256, "frozen solver digest")
    spec = importlib.util.spec_from_file_location("astra_frozen_p2_solver", SOLVER_PATH)
    mod = importlib.util.module_from_spec(spec)
    sys.modules["astra_frozen_p2_solver"] = mod
    spec.loader.exec_module(mod)
    return mod


# ---------------------------------------------------------------------------------------------
# 1. Weierstrass arithmetic and an independent Tate algorithm (textbook formulation, any prime)
# ---------------------------------------------------------------------------------------------
def vp(x, p=2):
    x = Fr(x)
    if x == 0:
        return INF
    n, d, k = abs(x.numerator), x.denominator, 0
    while n % p == 0:
        n //= p
        k += 1
    while d % p == 0:
        d //= p
        k -= 1
    return k


def bvals(a):
    a1, a2, a3, a4, a6 = a
    return (a1*a1+4*a2, a1*a3+2*a4, a3*a3+4*a6,
            a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4)


def cinv(a):
    b2, b4, b6, b8 = bvals(a)
    return (b2*b2-24*b4, -b2**3+36*b2*b4-216*b6, -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6)


def trans(a, r=0, s=0, t=0, u=1):
    """x = u^2 x' + r, y = u^3 y' + u^2 s x' + t."""
    a1, a2, a3, a4, a6 = a
    out = (a1+2*s, a2-s*a1+3*r-s*s, a3+r*a1+2*t,
           a4-s*a3+2*r*a2-(t+r*s)*a1+3*r*r-2*s*t,
           a6+r*a4+r*r*a2+r**3-t*a3-t*t-r*t*a1)
    if u != 1:
        out = tuple(Fr(c, u**k) for c, k in zip(out, (1, 2, 3, 4, 6)))
        if all(c.denominator == 1 for c in out):
            out = tuple(int(c) for c in out)
    return out


def integral_model(coeffs, p=2):
    a = tuple(Fr(c) for c in coeffs)
    den = math.lcm(*(c.denominator for c in a))
    need(den % p != 0, "coefficient not integral at the prime")
    if den != 1:      # homothety by a unit of Z_p
        a = tuple(c*den**k for c, k in zip(a, (1, 2, 3, 4, 6)))
    return tuple(int(c) for c in a)


def _inv(x, p):
    return pow(int(x) % p, -1, p)


COMPONENTS = {"II": 1, "III": 2, "IV": 3, "I0*": 5, "IV*": 7, "III*": 8, "II*": 9}


def components(kind):
    return COMPONENTS[kind] if kind in COMPONENTS else 5+int(kind[1:-1])


def tate(coeffs, p=2):
    """Kodaira symbol, minimal discriminant order, conductor exponent (Ogg-Saito) and a minimal model."""
    a = integral_model(coeffs, p)
    scalings = 0
    while True:
        c4, c6, disc = cinv(a)
        need(disc != 0, "singular equation")
        n = vp(disc, p)

        def out(kod, f):
            return dict(kodaira=kod, nu=n, f=f, scalings=scalings, model=a, c4=c4, c6=c6, disc=disc)
        if n == 0:
            return out("I0", 0)
        a1, a2, a3, a4, a6 = a
        b2, b4, b6, b8 = bvals(a)
        if p == 2:
            if b2 % 2 == 0:
                r = a4 % 2
                t = (r*(1+a2+a4)+a6) % 2
            else:
                r = a3 % 2
                t = (r+a4) % 2
        elif p == 3:
            r = (-b6) % 3 if b2 % 3 == 0 else (-b2*b4) % 3
            t = (a1*r+a3) % 3
        else:
            r = (-_inv(12, p)*b2) % p if c4 % p == 0 else (-_inv(12*c4, p)*(c6+b2*c4)) % p
            t = (-_inv(2, p)*(a1*r+a3)) % p
        a = trans(a, r, 0, t)
        a1, a2, a3, a4, a6 = a
        b2, b4, b6, b8 = bvals(a)
        need(a3 % p == 0 and a4 % p == 0 and a6 % p == 0, "Tate step 1")
        if c4 % p != 0:
            return out(f"I{n}", 1)
        if a6 % p**2 != 0:
            return out("II", n)
        if b8 % p**3 != 0:
            return out("III", n-1)
        if b6 % p**3 != 0:
            return out("IV", n-2)
        if p == 2:
            s, t = a2 % 2, 2*((a6//4) % 2)
        else:
            s, t = -a1*((p+1)//2), -a3*((p+1)//2)
        a = trans(a, 0, s, t)
        a1, a2, a3, a4, a6 = a
        need(a1 % p == 0 and a2 % p == 0 and a3 % p**2 == 0 and a4 % p**2 == 0 and a6 % p**3 == 0, "Tate step 6")
        b, c, d = a2//p, a4//p**2, a6//p**3
        w = 27*d*d-b*b*c*c+4*b**3*d-18*b*c*d+4*c**3
        x = 3*c-b*b
        if w % p != 0:
            return out("I0*", n-4)
        if x % p != 0:
            r = c % 2 if p == 2 else (b*c) % 3 if p == 3 else ((b*c-9*d)*_inv(2*x, p)) % p
            a = trans(a, p*r, 0, 0)
            m, mx, my = 1, p*p, p*p
            while True:
                a1, a2, a3, a4, a6 = a
                need(a3 % my == 0 and a6 % (mx*my) == 0, "Tate step 7 (y)")
                xa3, xa6 = a3//my, a6//(mx*my)
                if (xa3*xa3+4*xa6) % p != 0:
                    break
                t = my*(xa6 % 2) if p == 2 else my*((-xa3*_inv(2, p)) % p)
                a = trans(a, 0, 0, t)
                my *= p
                m += 1
                a1, a2, a3, a4, a6 = a
                need(a4 % (p*mx) == 0 and a6 % (mx*my) == 0, "Tate step 7 (x)")
                xa2, xa4, xa6 = a2//p, a4//(p*mx), a6//(mx*my)
                if (xa4*xa4-4*xa2*xa6) % p != 0:
                    break
                r = mx*((xa6*xa2) % 2) if p == 2 else mx*((-xa4*_inv(2*xa2, p)) % p)
                a = trans(a, r, 0, 0)
                mx *= p
                m += 1
            return out(f"I{m}*", n-m-4)
        rp = (-d) % 3 if p == 3 else (-b*_inv(3, p)) % p
        a = trans(a, p*rp, 0, 0)
        a1, a2, a3, a4, a6 = a
        need(a3 % p**2 == 0 and a6 % p**4 == 0, "Tate step 8")
        x3, x6 = a3//p**2, a6//p**4
        if (x3*x3+4*x6) % p != 0:
            return out("IV*", n-6)
        t = x6 % 2 if p == 2 else (x3*_inv(2, p)) % p
        a = trans(a, 0, 0, -p*p*t)
        a1, a2, a3, a4, a6 = a
        if a4 % p**4 != 0:
            return out("III*", n-7)
        if a6 % p**6 != 0:
            return out("II*", n-8)
        a = trans(a, 0, 0, 0, p)
        scalings += 1


def conductor(coeffs):
    disc = abs(cinv(tuple(int(c) for c in coeffs))[2])
    N, d, primes = 1, 2, []
    while d*d <= disc:
        if disc % d == 0:
            primes.append(d)
            while disc % d == 0:
                disc //= d
        d += 1
    if disc > 1:
        primes.append(disc)
    for p in primes:
        N *= p**tate(coeffs, p)["f"]
    return N


KNOWN_CONDUCTORS = (   # standard models from the published tables of small conductor
    ((0, -1, 1, -10, -20), 11), ((1, 0, 1, 4, -6), 14), ((1, 1, 1, -10, -10), 15), ((1, -1, 1, -1, -14), 17),
    ((0, 1, 1, -9, -15), 19), ((0, 1, 0, 4, 4), 20), ((0, -1, 0, -4, 4), 24), ((0, 0, 1, 0, -7), 27),
    ((0, 0, 0, 4, 0), 32), ((0, 0, 0, 0, 1), 36), ((0, 0, 1, -1, 0), 37), ((0, 0, 0, -7, -6), 40),
    ((0, 1, 0, -4, -4), 48), ((0, 0, 0, 1, 2), 56), ((0, 0, 0, -4, 0), 64), ((0, 0, 0, 6, -7), 72),
    ((0, 0, 0, 0, 4), 108), ((0, 1, 0, 1, 1), 128), ((0, 0, 0, 0, -1), 144), ((0, 1, 0, -3, 1), 256),
    ((0, 0, 0, -2, 0), 256),
)


# ---------------------------------------------------------------------------------------------
# 2. Exact decision of a CNF of rational half-planes in two variables by sampling every cell
#    (vertex, edge, face) of the line arrangement.  No Fourier-Motzkin elimination is used.
# ---------------------------------------------------------------------------------------------
def norm_atom(c0, cx, cy, strict):
    """c0 + cx*x + cy*y (> or >=) 0 as primitive integers (a, b, c, strict) with a*x + b*y + c."""
    c0, cx, cy = Fr(c0), Fr(cx), Fr(cy)
    den = math.lcm(c0.denominator, cx.denominator, cy.denominator)
    a, b, c = int(cx*den), int(cy*den), int(c0*den)
    g = math.gcd(math.gcd(abs(a), abs(b)), abs(c)) or 1
    return (a//g, b//g, c//g, bool(strict))


def _line_key(a, b, c):
    g = math.gcd(math.gcd(abs(a), abs(b)), abs(c)) or 1
    a, b, c = a//g, b//g, c//g
    if a < 0 or (a == 0 and b < 0):
        a, b, c = -a, -b, -c
    return (a, b, c)


def simplify_cnf(clauses):
    """Evaluate constant atoms.  None means some clause is identically false."""
    out = []
    for cl in clauses:
        kept, sat = [], False
        for (a, b, c, s) in cl:
            if a == 0 and b == 0:
                if c > 0 or (c == 0 and not s):
                    sat = True
                    break
            else:
                kept.append((a, b, c, s))
        if sat:
            continue
        if not kept:
            return None
        out.append(tuple(dict.fromkeys(kept)))
    out.sort(key=len)
    return out


def cnf_holds(clauses, X, Y, W):
    for cl in clauses:
        for (a, b, c, s) in cl:
            val = a*X+b*Y+c*W
            if val > 0 or (val == 0 and not s):
                break
        else:
            return False
    return True


def _ray_half(d):
    return 0 if (d[1] > 0 or (d[1] == 0 and d[0] > 0)) else 1


def _ray_cmp(d1, d2):
    h1, h2 = _ray_half(d1), _ray_half(d2)
    if h1 != h2:
        return h1-h2
    cr = d1[0]*d2[1]-d1[1]*d2[0]
    return -1 if cr > 0 else (1 if cr < 0 else 0)


def find_point(raw_clauses, stats=None):
    """A rational point satisfying every clause, or None when no point of Q^2 does."""
    clauses = simplify_cnf(raw_clauses)
    if clauses is None:
        return None
    if not clauses:
        return (Fr(0), Fr(0))
    keys = {(1, 0, 0): None, (0, 1, 0): None}      # the two axes guarantee that every face has a vertex
    for cl in clauses:
        for (a, b, c, s) in cl:
            keys[_line_key(a, b, c)] = None
    L = list(keys)
    n = len(L)
    verts = {}
    for i in range(n):
        a1, b1, c1 = L[i]
        for j in range(i+1, n):
            a2, b2, c2 = L[j]
            W = a1*b2-a2*b1
            if W == 0:
                continue
            X, Y = b1*c2-b2*c1, c1*a2-c2*a1
            if W < 0:
                X, Y, W = -X, -Y, -W
            g = math.gcd(math.gcd(abs(X), abs(Y)), W)
            verts[(X//g, Y//g, W//g)] = None
    nsamples = 0
    on_line = [[] for _ in range(n)]
    for (X, Y, W) in verts:
        nsamples += 1
        if cnf_holds(clauses, X, Y, W):
            return (Fr(X, W), Fr(Y, W))
        inc, rays = [], []
        for k in range(n):
            a, b, c = L[k]
            if a*X+b*Y+c*W == 0:
                inc.append(k)
                on_line[k].append((X, Y, W))
                rays.append((b, -a))
                rays.append((-b, a))
        rays.sort(key=cmp_to_key(_ray_cmp))
        others = [L[k] for k in range(n) if k not in inc]
        m = len(rays)
        for q in range(m):          # one sample in each open sector between consecutive rays
            d1, d2 = rays[q], rays[(q+1) % m]
            dx, dy = d1[0]+d2[0], d1[1]+d2[1]
            best = None
            for (a, b, c) in others:
                g0 = a*X+b*Y+c*W
                hh = a*dx+b*dy
                if hh == 0 or (g0 > 0) == (hh > 0):
                    continue
                t = Fr(-g0, W*hh)
                if best is None or t < best:
                    best = t
            t = best/2 if best is not None else Fr(1)
            px, py = Fr(X, W)+t*dx, Fr(Y, W)+t*dy
            den = math.lcm(px.denominator, py.denominator)
            nsamples += 1
            if cnf_holds(clauses, int(px*den), int(py*den), den):
                return (px, py)
    for k in range(n):                # open edges and the two unbounded ends of every line
        a, b, c = L[k]
        pts = sorted(set(on_line[k]), key=lambda v: Fr(b*v[0]-a*v[1], v[2]))
        if not pts:
            continue
        X, Y, W = pts[0]
        cand = [(X-b*W, Y+a*W, W)]
        X, Y, W = pts[-1]
        cand.append((X+b*W, Y-a*W, W))
        for (X1, Y1, W1), (X2, Y2, W2) in zip(pts, pts[1:]):
            cand.append((X1*W2+X2*W1, Y1*W2+Y2*W1, 2*W1*W2))
        for (X, Y, W) in cand:
            nsamples += 1
            if cnf_holds(clauses, X, Y, W):
                return (Fr(X, W), Fr(Y, W))
    if stats is not None:
        stats["lines"] = max(stats.get("lines", 0), n)
        stats["samples"] = stats.get("samples", 0)+nsamples
        stats["systems"] = stats.get("systems", 0)+1
    return None


# ---------------------------------------------------------------------------------------------
# 3. Tropical necessary conditions for a violation of the logarithmic upper bounds.
#    Unknowns in units of w(2)=1: a=w(d), b=w(z), c=w(H).  A coefficient is (lo, exact) or None
#    (identically zero); exact=False means "order at least lo, possibly zero".
# ---------------------------------------------------------------------------------------------
def F4(k=0, a=0, b=0, c=0):
    return (Fr(k), Fr(a), Fr(b), Fr(c))


def add4(f, g):
    return tuple(x+y for x, y in zip(f, g))


def sub4(f, g):
    return tuple(x-y for x, y in zip(f, g))


def term(coef, a=0, b=0, c=0, shift=0):
    if coef is None:
        return None
    return (F4(coef[0]+shift, a, b, c), coef[1])


UNIT = (0, True)


def prod_term(t1, t2):
    if t1 is None or t2 is None:
        return None
    return (add4(t1[0], t2[0]), t1[1] and t2[1])


def identity_clauses(terms):
    """A sum of terms vanishes: no term of exactly known value can be strictly least."""
    terms = [t for t in terms if t is not None]
    return [[(sub4(val, w), False) for j, (w, _) in enumerate(terms) if j != i]
            for i, (val, exact) in enumerate(terms) if exact]


def bound_clauses(terms, thresholds, strict=True):
    """value(sum) exceeds the least threshold: an exact term exceeds some threshold or is not strictly least."""
    terms = [t for t in terms if t is not None]
    out = []
    for i, (val, exact) in enumerate(terms):
        if exact:
            alts = [(sub4(val, w), False) for j, (w, _) in enumerate(terms) if j != i]
            alts += [(sub4(val, t), strict) for t in thresholds]
            out.append(alts)
    return out


def face_map(face, crit):
    """Substitution of (a, b, c) by forms in the two face variables (x, y), and the face domain."""
    if face == "plane":      # a=x, b=y
        return ((0, 1, 0), (0, 0, 1), (0, 0, 0)), []
    if face == "outside":    # a=x<crit, c=2a
        return ((0, 1, 0), (0, 0, 1), (0, 2, 0)), [((crit, -1, 0), True)]
    if face == "inside":     # a=x>crit, c=2 crit
        return ((0, 1, 0), (0, 0, 1), (2*crit, 0, 0)), [((-crit, 1, 0), True)]
    if face == "key":        # a=crit, c=x>=2 crit
        return ((crit, 0, 0), (0, 0, 1), (0, 1, 0)), [((-2*crit, 1, 0), False)]
    if face == "boundary":   # a=crit, c=2 crit
        return ((crit, 0, 0), (0, 0, 1), (2*crit, 0, 0)), []
    raise AuditError(face)


def violation_system(co, quad, objective, face, alpha, u, v, h=None, strict=True, omit=()):
    """CNF satisfied by (w(d), w(z), w(H)) of every valuation at which all rates exceed the objective's
    threshold r.  objective: 'scalar' (r=alpha), 'd' (2R-w(d) > 2alpha-u), 'z', 'H'."""
    l, n, m, p, q = (co[k] for k in "lnmpq")
    alpha, u, v = Fr(alpha), Fr(u), Fr(v)
    eq = [term(UNIT, b=2), term(l, a=1, b=1), term(m, b=1), term(UNIT, a=3), term(n, a=2), term(p, a=1), term(q)]
    clauses = identity_clauses(eq)
    if quad:    # the cubic side rewritten as (d+n/3)H + K d + J
        clauses += identity_clauses(eq[:3]+[term(UNIT, a=1, c=1), term(n, c=1), term(co["K"], a=1), term(co["J"])])
    r = {"scalar": F4(alpha), "d": F4(alpha-u/2, a=Fr(1, 2)), "z": F4(alpha-v/3, b=Fr(1, 3)),
         "H": None if h is None else F4(alpha-Fr(h)/4, c=Fr(1, 4))}[objective]
    uterms = [term(UNIT, b=1, shift=1), term(l, a=1), term(m)]                       # U = Dd = 2z + l d + m
    if quad:
        vterms = [term(UNIT, c=1), term(l, b=1)]                                     # V = Dz = 3H - l z
    else:
        vterms = [term(UNIT, a=2), term(n, a=1, shift=1), term(p), term(l, b=1)]     # V = 3d^2+2nd+p - l z
    if "d" not in omit:
        clauses += bound_clauses(uterms, [add4(F4(a=1), r)], strict)
    if "z" not in omit:
        clauses += bound_clauses(vterms, [add4(F4(b=1), r)], strict)
    if quad and "H" not in omit:                                                     # DH = 2(d+n/3) U
        hterms = [prod_term(f, t) for f in (term(UNIT, a=1, shift=1), term(n, shift=1)) for t in uterms]
        clauses += bound_clauses(hterms, [add4(F4(c=1), r)], strict)
    if "matrix" not in omit:        # l^2+4n+12d = xi*eta + l(xi-eta), xi=DU/U, eta=DV/V
        det = [None if l is None else (F4(2*l[0]), l[1]), term(n, shift=2), term(UNIT, a=1, shift=2)]
        thr = [tuple(2*x for x in r)]+([add4(F4(l[0]), r)] if l is not None else [])
        clauses += bound_clauses(det, thr, strict)
    crit = None
    if quad:
        need(p is not None and p[1] and (n is None or 1+n[0] > Fr(p[0], 2)), "bad critical radius")
        crit = Fr(p[0], 2)
    sub, domain = face_map(face, crit)

    def to_xy(f):
        return tuple(Fr(f[0])*(i == 0)+f[1]*sub[0][i]+f[2]*sub[1][i]+f[3]*sub[2][i] for i in range(3))
    out = [(norm_atom(f[0], f[1], f[2], s),) for f, s in domain]
    for cl in clauses:
        out.append(tuple(norm_atom(*to_xy(f), s) for f, s in cl))
    return out


def upper_closed(co, quad, alpha, u, v, h=None, stats=None, omit=()):
    """Every strict violation of R<=alpha, 2R-w(d)<=2alpha-u, 3R-w(z)<=3alpha-v (and the H analogue)
    is infeasible on every face.  Returns the number of exclusions or raises with a witness."""
    count = 0
    for face in (("outside", "inside", "key") if quad else ("plane",)):
        for obj in ["scalar", "d", "z"]+(["H"] if quad else []):
            pt = find_point(violation_system(co, quad, obj, face, alpha, u, v, h, True, omit), stats)
            if pt is not None:
                raise AuditError(f"upper bound open: face={face} objective={obj} witness={pt}")
            count += 1
    return count


def maximizers_need_key(co, alpha, u, v, h, stats=None):
    """With R>=alpha (non-strict) no valuation has w(d)<k/2, w(d)>k/2, or (w(d)=k/2 and w(H)=k)."""
    for face in ("outside", "inside", "boundary"):
        pt = find_point(violation_system(co, True, "scalar", face, alpha, u, v, h, False), stats)
        if pt is not None:
            raise AuditError(f"maximizer on excluded face {face}: {pt}")
    return 3


# ---------------------------------------------------------------------------------------------
# 4. Explicit divisorial valuations on K(E): weighted Gauss on d, or augmented on the quadratic
#    key H = d^2 + (2nd+p)/3; forced ordinate value; graded irreducibility; exact gains.
# ---------------------------------------------------------------------------------------------
def ptrim(f):
    f = list(f)
    while f and f[-1] == 0:
        f.pop()
    return f


def padd(f, g):
    n = max(len(f), len(g))
    return ptrim([(f[i] if i < len(f) else 0)+(g[i] if i < len(g) else 0) for i in range(n)])


def pscale(k, f):
    return ptrim([k*c for c in f])


def psub(f, g):
    return padd(f, pscale(-1, g))


def pmul(f, g):
    if not f or not g:
        return []
    out = [Fr(0)]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                out[i+j] += a*b
    return ptrim(out)


def pderiv(f):
    return ptrim([i*c for i, c in enumerate(f)][1:])


def pdivmod_monic(f, g):
    f = [Fr(c) for c in f]
    q = [Fr(0)]*max(0, len(f)-len(g)+1)
    dg = len(g)-1
    for i in range(len(f)-1, dg-1, -1):
        c = f[i]
        if c:
            q[i-dg] = c
            for j, b in enumerate(g):
                f[i-dg+j] -= c*b
    return ptrim(q), ptrim(f[:dg])


class Frame:
    """z^2 + (l d + m) z = d^3 + n d^2 + p d + q with 2-integral rational coefficients (l, n, m, p, q)."""

    def __init__(self, co):
        self.co = tuple(Fr(c) for c in co)
        l, n, m, p, q = self.co
        self.lin = ptrim([m, l])
        self.rhs = [q, p, n, Fr(1)]
        self.H = [p/3, 2*n/3, Fr(1)]
        self.K = 2*(3*p-n*n)/9
        self.J = q-n*p/9
        self.U = (self.lin, [Fr(2)])                        # Dd = 2z + l d + m
        self.V = (ptrim([p, 2*n, Fr(3)]), ptrim([-l]))      # Dz = 3d^2 + 2nd + p - l z
        self.DH = self.emul((ptrim([2*n/3, Fr(2)]), []), self.U)   # DH = 2(d + n/3) U

    def emul(self, f, g):
        """Product of f0 + f1 z and g0 + g1 z in K[d][z]/(equation)."""
        f0, f1 = f
        g0, g1 = g
        t = pmul(f1, g1)
        return (padd(pmul(f0, g0), pmul(t, self.rhs)),
                psub(padd(pmul(f0, g1), pmul(f1, g0)), pmul(t, self.lin)))

    def hexpand(self, f):
        """f = sum_k (alpha_k + beta_k d) H^k."""
        out, f = [], ptrim(f)
        while f:
            f, r = pdivmod_monic(f, self.H)
            r = r+[Fr(0)]*(2-len(r))
            out.append((r[0], r[1]))
        return out


def xor_add(mons, mon):
    if mon in mons:
        mons.discard(mon)
    else:
        mons.add(mon)


class LinearVal:
    """Gauss valuation with w(d)=u on K(d).  Graded base F_2[P, X], P=in(2) of degree 1, X=in(d)."""

    def __init__(self, fr, u):
        self.fr, self.u, self.h = fr, Fr(u), None
        r2, self.F0 = self.base(fr.rhs)
        self.v = r2/2
        la, l0 = self.base(fr.lin)
        self.ok = la is None or la >= self.v           # then every extension has w(z) = v
        self.L0 = l0 if (la is not None and self.ok and la == self.v) else set()

    def base(self, f):
        """Value and initial form (monomials (i, j) = P^i X^j) of f in K[d]."""
        best, mons = None, set()
        for j, c in enumerate(f):
            if c:
                w = vp(c)+j*self.u
                if best is None or w < best:
                    best, mons = w, {(vp(c), j)}
                elif w == best:
                    xor_add(mons, (vp(c), j))
        return best, mons

    def root_monomials(self):
        out = []
        for j in range(0, 4):                     # a root has X-degree at most deg(F0)/2 <= 3/2
            i = self.v-j*self.u
            if i >= 0 and i.denominator == 1:
                out.append((int(i), j))
        return out

    def group_denominators(self):
        return [self.u.denominator, self.v.denominator]


class QuadVal:
    """Augmented valuation: weight h on the key H, with w(d)=k/2 forced, k=v(p) odd, 1+v(n)>k/2, h>k.
    Graded base F_2[S, X], S^2=P, in(d)=S^k, X=in(H) of degree h."""

    def __init__(self, fr, h):
        l, n, m, p, q = fr.co
        self.fr, self.h = fr, Fr(h)
        self.ok = False
        if p == 0:
            return
        k = vp(p)
        self.k, self.u = k, Fr(k, 2)
        if k % 2 == 0 or not (self.h > k) or not (n == 0 or 1+vp(n) > self.u):
            return
        r2, self.F0 = self.base(fr.rhs)
        self.v = r2/2
        la, l0 = self.base(fr.lin)
        self.ok = la is None or la >= self.v
        self.L0 = l0 if (la is not None and self.ok and la == self.v) else set()

    def base(self, f):
        """Value and initial form (monomials (i, j) = S^i X^j) of f in K[d] via its H-adic expansion.
        The values of the digits alpha + beta d never tie: v(alpha) is an integer, v(beta)+k/2 is not."""
        best, mons = None, set()
        for j, (al, be) in enumerate(self.fr.hexpand(f)):
            for c, extra, se in ((al, 0, 0), (be, self.u, self.k)):
                if c:
                    w = vp(c)+extra+j*self.h
                    if best is None or w < best:
                        best, mons = w, {(2*vp(c)+se, j)}
                    elif w == best:
                        xor_add(mons, (2*vp(c)+se, j))
        return best, mons

    def root_monomials(self):
        out = []
        for j in range(0, 3):                     # a root has X-degree at most deg_X(F0)/2 <= 1/2
            i = 2*(self.v-j*self.h)
            if i >= 0 and i.denominator == 1:
                out.append((int(i), j))
        return out

    def group_denominators(self):
        return [self.u.denominator, self.v.denominator, self.h.denominator]


def gmul(a, b):
    out = set()
    for (i, j) in a:
        for (k, l) in b:
            xor_add(out, (i+k, j+l))
    return out


def graded_root(L0, F0, mons):
    """A homogeneous root of Z^2 + L0 Z + F0 among sums of the listed monomials, or None.
    A root in the graded fraction field is integral over the polynomial ring (a UFD), hence a polynomial,
    and it is homogeneous of degree v because L0, F0 are homogeneous of degrees v, 2v."""
    for size in range(0, len(mons)+1):
        for sub in combinations(mons, size):
            g = set(sub)
            if (gmul(g, g) ^ gmul(L0, g) ^ F0) == set():
                return g
    return None


def split_root(val):
    return graded_root(val.L0, val.F0, val.root_monomials())


def evalue(val, f):
    """Value of f0 + f1 z by the valuation basis (valid once the initial quadratic is irreducible)."""
    w0 = val.base(f[0])[0]
    w1 = val.base(f[1])[0]
    cands = ([w0] if w0 is not None else [])+([w1+val.v] if w1 is not None else [])
    return min(cands) if cands else INF


def gains(val):
    """Exact logarithmic gains w(Dg)-w(g) of the generators.  rho(w) is their minimum: on the valuation
    basis every monomial c d^i z^j (or c H^k d^i z^j) is differentiated by Leibniz, so w(Dg) >= w(g) + min."""
    fr = val.fr
    out = {"d": evalue(val, fr.U)-val.u, "z": evalue(val, fr.V)-val.v}
    if val.h is not None:
        out["H"] = evalue(val, fr.DH)-val.h
    return out


def co_exact(fr, quad):
    co = {k: (None if c == 0 else (vp(c), True)) for k, c in zip("lnmpq", fr.co)}
    if quad:
        co["K"] = None if fr.K == 0 else (vp(fr.K), True)
        co["J"] = None if fr.J == 0 else (vp(fr.J), True)
    return co


def base_frame(coeffs):
    """Move the singular point of the reduction to the origin and make its tangent z=0: all coefficients even."""
    a = integral_model(coeffs)
    a1, a2, a3, a4, a6 = a
    need(a1 % 2 == 0 and a3 % 2 == 0, "not additive")
    r = a4 % 2
    t = (r*(1+a2+a4)+a6) % 2
    a = trans(a, r, 0, t)
    s = a[1] % 2
    a = trans(a, 0, s, 0)
    need(all(c % 2 == 0 for c in a), "base frame")
    return a


def lnmpq(a):
    a1, a2, a3, a4, a6 = a
    return (a1, a2, a3, a4, a6)        # the frame order (l, n, m, p, q) is (a1, a2, a3, a4, a6)


GRID = 24


def frame_candidates(base, rs=(0, 2), ss=(0, 1, 2, 3), ts=(0, 2, 4, 6), umax=3, hspan=3):
    """Every valuation of the two shapes on a finite grid of integral frames and weights whose ordinate
    value is forced, with its exact gains.  Graded irreducibility is tested later, on demand."""
    out = []
    for r in rs:
        for s in ss:
            for t in ts:
                fr = Frame(trans(base, r, s, t))
                for j in range(1, umax*GRID+1):
                    val = LinearVal(fr, Fr(j, GRID))
                    if val.ok:
                        g = gains(val)
                        out.append((min(g.values()), val, (r, s, t), g))
                p = fr.co[3]
                if p != 0 and vp(p) % 2 == 1:
                    k = vp(p)
                    for j in range(1, hspan*GRID+1):
                        val = QuadVal(fr, k+Fr(j, GRID))
                        if val.ok:
                            g = gains(val)
                            out.append((min(g.values()), val, (r, s, t), g))
    return out


def certify(val, alpha=None, stats=None):
    """Complete certificate at one valuation: unique extension, rho(w) exactly, and every other valuation
    (of any rank) excluded from exceeding rho or any of the pole-weight bounds.  Raises on any failure."""
    need(val.ok, "ordinate value not forced")
    need(split_root(val) is None, "initial quadratic splits")
    g = gains(val)
    rho = min(g.values())
    if alpha is not None:
        need(rho == Fr(alpha), "the valuation does not attain the claimed alpha")
    quad = val.h is not None
    n = upper_closed(co_exact(val.fr, quad), quad, rho, val.u, val.v, val.h, stats)
    e = math.lcm(*val.group_denominators())
    aV = rho*e
    need(aV.denominator == 1, "non-integral vertical coefficient")
    return dict(alpha=rho, u=val.u, v=val.v, h=val.h, e=e, a_V=int(aV), gains=g, exclusions=n, quad=quad)


def is_additive_symbol(kod):
    return kod.endswith("*") or kod in ("II", "III", "IV")


def star_index(kod):
    """n for the Kodaira symbol I_n^*, otherwise None."""
    m = re.fullmatch(r"I(\d+)\*", kod)
    return int(m.group(1)) if m else None


def prove(coeffs, stats=None, wide=False, claim=None):
    """Independent certificate for one minimal equation over Z_2, with no hint from any other solver.
    claim: optional dict of values (alpha, u, v, h) that the certificate is required to reproduce."""
    tt = tate(coeffs, 2)
    need(tt["scalings"] == 0, "nonminimal equation")
    kod, nu, f = tt["kodaira"], tt["nu"], tt["f"]
    c4 = tt["c4"]
    stable = Fr(min(nu, 3*vp(c4)) if c4 else nu, 12)
    info = dict(kodaira=kod, nu=nu, f=f, stable=stable, c4_order=(vp(c4) if c4 else None))
    if not is_additive_symbol(kod):
        val = LinearVal(Frame(lnmpq(integral_model(coeffs))), 0)
        cert = certify(val, stats=stats)
        out = dict(info, **cert, swan=0, excess=cert["alpha"]-stable, frame=(0, 0, 0), frame_coeffs=val.fr.co,
                   candidates_tried=1, additive=False)
    else:
        base = base_frame(coeffs)
        kw = dict(rs=tuple(range(0, 16, 2)), ss=tuple(range(8)), ts=tuple(range(0, 16, 2)), umax=4, hspan=4) if wide else {}
        cands = frame_candidates(base, **kw)
        cands.sort(key=lambda c: (-c[0], c[1].h is not None, c[1].u, c[1].v))
        tried, last, top, out = 0, None, None, None
        for rho, val, frame, g in cands:
            if top is not None and rho != top:
                break                               # a smaller rho cannot be an upper bound
            if split_root(val) is not None:
                continue                            # not shown to be a valuation of this shape
            top = rho
            tried += 1
            try:
                cert = certify(val, stats=stats)
            except AuditError as e:
                last = e
                continue
            sw = f-2
            out = dict(info, **cert, swan=sw, excess=cert["alpha"]-stable-Fr(sw, 12), frame=frame,
                       frame_coeffs=val.fr.co, candidates_tried=tried, additive=True)
            break
        need(out is not None, f"no closing certificate (best rho {top}; last {last})")
    if claim is not None:
        for k, want in claim.items():
            have = out[k]
            need((have is None and want is None) or (have is not None and want is not None and Fr(have) == Fr(want)),
                 f"claimed {k}={want} refuted: proved {k}={have}")
    return out


# ---------------------------------------------------------------------------------------------
# 5. Class-level lower bound on a coefficient-order mask (every member at once).
# ---------------------------------------------------------------------------------------------
def _lo(c):
    return INF if c is None else c[0]


def initial_patterns(items, target):
    """All initial forms compatible with a mask.  items: (coefficient mask, extra value, monomial)."""
    fixed, optional = set(), []
    pinned = False
    for c, extra, mon in items:
        if c is None:
            continue
        w = c[0]+extra
        need(w >= target, "a term can lie below the proposed face")
        if w == target:
            if c[1]:
                xor_add(fixed, mon)
                pinned = True
            else:
                optional.append(mon)
    out = []
    for k in range(len(optional)+1):
        for sub in combinations(optional, k):
            s = set(fixed)
            for mon in sub:
                xor_add(s, mon)
            out.append(s)
    return out, pinned


def class_lower(co, quad, alpha, u, v, h=None):
    """For every equation with coefficient orders in the mask: the valuation exists with w(z)=v forced,
    its initial quadratic is irreducible, and each generator gain is at least alpha."""
    alpha, u, v = Fr(alpha), Fr(u), Fr(v)
    l, n, m, p, q = (co[k] for k in "lnmpq")
    one = (0, True)
    if not quad:
        lin = [(l, u, (_lo(l), 1)), (m, 0, (_lo(m), 0))]
        rhs = [(one, 3*u, (0, 3)), (n, 2*u, (_lo(n), 2)), (p, u, (_lo(p), 1)), (q, 0, (_lo(q), 0))]
        mons = [(int(v-j*u), j) for j in range(4) if v-j*u >= 0 and (v-j*u).denominator == 1]
        gz = min(2*u, 1+_lo(n)+u, _lo(p), _lo(l)+v)-v                    # V = 3d^2 + 2nd + p - l z
    else:
        h = Fr(h)
        need(p is not None and p[1] and p[0] % 2 == 1 and 2*u == p[0], "key: v(p) must be odd and equal 2u")
        need(h > p[0] and 1+_lo(n) > u, "key: h > v(p) and 1+v(n) > v(p)/2")
        k = p[0]
        K, J = co["K"], co["J"]
        lin = [(l, u, (2*_lo(l)+k, 0)), (m, 0, (2*_lo(m), 0))]
        rhs = [(one, u+h, (k, 1)), (n, h, (2*_lo(n), 1)), (K, u, (2*_lo(K)+k, 0)), (J, 0, (2*_lo(J), 0))]
        mons = [(int(2*(v-j*h)), j) for j in range(3) if v-j*h >= 0 and (2*(v-j*h)).denominator == 1]
        gz = min(h, _lo(l)+v)-v                                          # V = 3H - l z
    lins, _ = initial_patterns(lin, v)
    rhss, pinned = initial_patterns(rhs, 2*v)
    need(pinned, "the value of the cubic side is not pinned by an exact term")
    count = 0
    for L0 in lins:
        for F0 in rhss:
            need(graded_root(L0, F0, mons) is None, "initial quadratic splits for some member")
            count += 1
    wU = min(1+v, _lo(l)+u, _lo(m))                                      # U = 2z + l d + m
    gbound = {"d": wU-u, "z": gz}
    if quad:
        gbound["H"] = 1+min(u, _lo(n))+wU-h                              # DH = 2(d + n/3) U
    need(min(gbound.values()) >= alpha, "a generator gain can fall below alpha")
    e = math.lcm(u.denominator, v.denominator, (h.denominator if quad else 1))
    need((e*alpha).denominator == 1, "non-integral vertical coefficient")
    return dict(patterns=count, gains={k: str(x) for k, x in gbound.items()}, e=e, a_V=int(e*alpha))


# ---------------------------------------------------------------------------------------------
# 6. Binary boxes with free 2-adic tails: the frozen Tate routine and the masks run on integer
#    polynomials in five tails; a residue may be read only where it is constant on the box.
# ---------------------------------------------------------------------------------------------
ZERO5 = (0, 0, 0, 0, 0)


def v2int(n):
    if n == 0:
        return INF
    n = abs(n)
    return (n & -n).bit_length()-1


class NeedSplit(Exception):
    def __init__(self, var):
        self.var = var


class TPoly:
    """Integer polynomial in five tail variables.  Only +, -, * and ** are defined, so any code run on
    these objects can branch on them solely through the residue oracle."""
    __slots__ = ("c",)

    def __init__(self, c):
        self.c = c

    @staticmethod
    def const(k):
        return TPoly({ZERO5: int(k)} if k else {})

    @staticmethod
    def lift(x):
        return x if isinstance(x, TPoly) else TPoly.const(x)

    def __add__(self, other):
        other = TPoly.lift(other)
        out = dict(self.c)
        for k, v in other.c.items():
            w = out.get(k, 0)+v
            if w:
                out[k] = w
            else:
                out.pop(k, None)
        return TPoly(out)

    __radd__ = __add__

    def __neg__(self):
        return TPoly({k: -v for k, v in self.c.items()})

    def __sub__(self, other):
        return self+(-TPoly.lift(other))

    def __rsub__(self, other):
        return TPoly.lift(other)+(-self)

    def __mul__(self, other):
        if isinstance(other, int):
            return TPoly({k: v*other for k, v in self.c.items()} if other else {})
        out = {}
        for k1, v1 in self.c.items():
            for k2, v2 in other.c.items():
                k = tuple(a+b for a, b in zip(k1, k2))
                w = out.get(k, 0)+v1*v2
                if w:
                    out[k] = w
                else:
                    out.pop(k, None)
        return TPoly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = TPoly.const(1)
        for _ in range(n):
            out = out*self
        return out

    def status(self):
        """(order of the constant term, least order of a non-constant coefficient, a variable there)."""
        vc = v2int(self.c.get(ZERO5, 0))
        mv, var = INF, None
        for k, v in self.c.items():
            if k != ZERO5:
                w = v2int(v)
                if w < mv:
                    mv, var = w, max(range(5), key=lambda i: k[i])
        return vc, mv, var

    def exact_order(self):
        vc, mv, var = self.status()
        if vc < mv:
            return vc
        raise NeedSplit(var)


def box_oracle(value, modulus):
    if isinstance(value, int):
        return value % modulus
    bits = v2int(modulus)
    vc, mv, var = value.status()
    if mv >= bits:
        return value.c.get(ZERO5, 0) % modulus
    raise NeedSplit(var)


def mask_holds(value, lo, exact):
    value = TPoly.lift(value)
    vc, mv, var = value.status()
    if vc < mv:
        return vc == lo if exact else vc >= lo
    if exact:
        if mv > lo:
            return False
        raise NeedSplit(var)
    if mv >= lo:
        return True
    raise NeedSplit(var)


def box_coeffs(res, bits):
    out = []
    for j in range(5):
        mon = tuple(int(i == j) for i in range(5))
        c = {mon: 1 << bits[j]}
        if res[j]:
            c[ZERO5] = res[j]
        out.append(TPoly(c))
    return tuple(out)


def loop_level(exc):
    """The counter j of the frozen double-root loop at the moment an undecided residue was requested."""
    tb, level = exc.__traceback__, None
    while tb is not None:
        fr = tb.tb_frame
        if fr.f_code.co_name == "reduction" and "j" in fr.f_locals and "h" in fr.f_locals:
            level = fr.f_locals["j"]
        tb = tb.tb_next
    return level


def box_invariants(res, bits):
    """Discriminant order and 12*alpha_st = min(nu, 3 v(c4)), valid on the whole box."""
    l, n, m, p, q = box_coeffs(res, bits)
    b2, b4, b6 = l*l+4*n, l*m+2*p, m*m+4*q
    b8 = b2*q-l*m*p+n*m*m-p*p
    c4 = b2*b2-24*b4
    disc = -(b2*b2*b8)-8*(b4*b4*b4)-27*(b6*b6)+9*(b2*b4*b6)
    nu = disc.exact_order()
    vc, mv, var = c4.status()
    if vc < mv:
        return nu, min(nu, 3*vc)
    if 3*mv >= nu:
        return nu, nu
    raise NeedSplit(var)


def classify_box(A, res, bits, cells=None, with_invariants=True):
    """('nonminimal',) or (label, kind, nu, 12 s) for the whole box; raises NeedSplit when undecided."""
    coeffs = box_coeffs(res, bits)
    try:
        kind, a, frame = A.reduction(coeffs, 10**6, box_oracle)
    except ValueError as e:
        if "nonminimal" in str(e):
            return ("nonminimal",)
        raise
    l, n, m, p, q = a
    matched = []
    for c in (A.candidates(kind) if cells is None else cells(kind)):
        if not all(mask_holds(v, o.lo, o.exact) for v, o in zip(a, c.coeff)):
            continue
        if c.rem:
            aux = (2*(3*p-n*n), 9*q-n*p)
            if not all(mask_holds(v, o.lo, o.exact) for v, o in zip(aux, c.rem)):
                continue
        matched.append(c.label)
    need(len(matched) == 1, f"box {res} {bits} of kind {kind} matched {matched}")
    if not with_invariants:
        return (matched[0], kind)
    nu, s12 = box_invariants(res, bits)
    return (matched[0], kind, nu, s12)


def enumerate_boxes(A, loop_stop, start=(1, 1, 1, 1, 1), on_leaf=None, max_depth=80, cells=None):
    """Depth-first bisection of a coefficient cylinder.  A box inside the frozen double-root loop at
    level j >= loop_stop is closed by the induction of section 7 and is not bisected further.  Every
    other box is bisected until the frozen routine and the masks decide it on the whole box."""
    table, tail = {}, {}
    stack = [((0, 0, 0, 0, 0), tuple(start))]
    base = sum(start)
    nodes = 0
    while stack:
        res, bits = stack.pop()
        nodes += 1
        try:
            out = classify_box(A, res, bits, cells)
        except NeedSplit as e:
            level = loop_level(e)
            meas = Fr(1, 1 << (sum(bits)-base))
            if level is not None and level >= loop_stop:
                ent = tail.setdefault(level, [0, Fr(0)])
                ent[0] += 1
                ent[1] += meas
                continue
            need(sum(bits)-base < max_depth, f"undecided box outside the double-root loop: {res} {bits}")
            j = e.var
            nb = tuple(b+(i == j) for i, b in enumerate(bits))
            stack.append((res, nb))
            stack.append((tuple(r+((1 << bits[j]) if i == j else 0) for i, r in enumerate(res)), nb))
            continue
        ent = table.setdefault(out, [0, Fr(0)])
        ent[0] += 1
        ent[1] += Fr(1, 1 << (sum(bits)-base))
        if on_leaf is not None:
            on_leaf(res, bits, out)
    return table, tail, nodes


def sample_point(res, bits, rng, extra=40):
    return tuple(r+(rng.getrandbits(extra) << b) for r, b in zip(res, bits))


# ---------------------------------------------------------------------------------------------
# 7. The unbounded double-root loop, by induction on the level k (h = v = X = 2^k at the loop top).
#    State I_k:  a1 = 2 A1, a2 = 2 A2 (A2 odd), a3 = X A3, a4 = 2 X A4, a6 = X^2 A6.
#    Orders of expressions polynomial in X are bounded below monomial by monomial: c X^i mon has
#    order >= v2(c) + i k, and a bound that holds at k = kmin with slope i >= target slope holds for k >= kmin.
# ---------------------------------------------------------------------------------------------
def _xterms(expr, X, others):
    poly = sp.Poly(sp.expand(expr), X, *others)
    return [(mon[0], mon[1:], int(c)) for mon, c in poly.terms()]


def order_at_least(expr, X, others, slope, const, kmin):
    """order(expr) >= const + slope*k for every k >= kmin (X = 2^k), monomial by monomial."""
    for i, _, c in _xterms(expr, X, others):
        if i < slope or v2int(c)+(i-slope)*kmin < const:
            return False
    return True


def order_exactly(expr, X, others, slope, const, kmin):
    """order(expr) = const + slope*k for every k >= kmin and all integer values of the other symbols:
    the X^slope coefficient is 2^const times an odd-valued polynomial, every other monomial is higher."""
    lead = {}
    for i, mon, c in _xterms(expr, X, others):
        if i < slope:
            return False
        if i == slope:
            if v2int(c) < const:
                return False
            lead[mon] = c >> const
        elif not (v2int(c)+(i-slope)*kmin > const):
            return False
    nvar = len(others)
    for point in itertools.product((0, 1), repeat=nvar):       # an integer polynomial mod 2 is a function of residues
        total = 0
        for mon, c in lead.items():
            if c % 2 and all(not (e and not x) for e, x in zip(mon, point)):
                total ^= 1
        if total != 1:
            return False
    return True


def sym_invariants(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1*a1+4*a2, a1*a3+2*a4, a3*a3+4*a6
    b8 = a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
    return b2*b2-24*b4, -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6


def tail_induction(change):
    """Induction step and exit invariants of the double-root loop, for the given translation law.
    Returns the proved facts as a list of strings; raises on any failed comparison."""
    X, A1, B2, A3, A4, A6 = sp.symbols("X A1 B2 A3 A4 A6")
    others = (A1, B2, A3, A4, A6)
    A2 = 1+2*B2
    facts = []
    state = (2*A1, 2*A2, X*A3, 2*X*A4, X*X*A6)

    def ok(cond, what):
        need(cond, "tail induction: "+what)
        facts.append(what)
    # y-step: A3 even, t = X eps with eps = A6 mod 2
    step_y = {}
    for eps in (0, 1):
        st = tuple(sp.expand(c.subs({A3: 2*A3, A6: eps+2*A6}, simultaneous=True)) if hasattr(c, "subs") else c for c in state)
        after = tuple(sp.expand(c) for c in change(st, 0, 0, X*eps))
        ok(sp.expand(after[0]-st[0]) == 0 and sp.expand(after[1]-st[1]) == 0, f"y-step eps={eps}: a1, a2 unchanged")
        ok(order_at_least(after[2], X, others, 1, 1, 2), f"y-step eps={eps}: a3 = 0 mod 2X")
        ok(order_at_least(after[3], X, others, 1, 1, 2), f"y-step eps={eps}: a4 = 0 mod 2X")
        ok(order_at_least(after[4], X, others, 2, 1, 2), f"y-step eps={eps}: a6 = 0 mod 2X^2")
        step_y[eps] = after
    # x-step from the generic state after the y-step: a3 = 2X A3, a4 = 4X A4, a6 = 2X^2 A6, r = X eps
    mid = (2*A1, 2*A2, 2*X*A3, 4*X*A4, 2*X*X*A6)
    for eps in (0, 1):
        st = tuple(sp.expand(sp.sympify(c).subs({A6: eps+2*A6}, simultaneous=True)) for c in mid)
        after = tuple(sp.expand(c) for c in change(st, X*eps, 0, 0))
        ok(sp.expand(after[0]-st[0]) == 0, f"x-step eps={eps}: a1 unchanged")
        ok(order_at_least(after[1]-2, X, others, 0, 2, 2), f"x-step eps={eps}: a2 = 2 mod 4")
        ok(order_at_least(after[2], X, others, 1, 1, 2), f"x-step eps={eps}: a3 = 0 mod 2X")
        ok(order_at_least(after[3], X, others, 1, 2, 2), f"x-step eps={eps}: a4 = 0 mod 4X")
        ok(order_at_least(after[4], X, others, 2, 2, 2), f"x-step eps={eps}: a6 = 0 mod 4X^2")
    # exits.  First exit (j = 2k-3): A3 odd.  Second exit (j = 2k-2): a3 = 2X A3, a4 = 2X A4 with A4 odd, a6 = 2X^2 A6.
    exits = []
    for name, st, joff in (("first", (2*A1, 2*A2, X*(1+2*A3), 2*X*A4, X*X*A6), -3),
                           ("second", (2*A1, 2*A2, 2*X*A3, 2*X*(1+2*A4), 2*X*X*A6), -2)):
        for lname, sub, c4ord, offset in (("l=1", {A1: 1+2*A1}, 4, 8), ("l>=2", {A1: 2*A1}, 6, 10)):
            a = tuple(sp.expand(sp.sympify(c).subs(sub, simultaneous=True)) for c in st)
            c4, disc = sym_invariants(a)
            # nu = j + offset with j = 2k + joff: order(disc) = (offset + joff) + 2k
            kmin = None
            for k0 in range(2, 8):
                if order_exactly(disc, X, others, 2, offset+joff, k0):
                    kmin = k0
                    break
            ok(kmin is not None, f"{name} exit, {lname}: nu = j+{offset}")
            ok(order_exactly(c4, X, others, 0, c4ord, 2), f"{name} exit, {lname}: v(c4) = {c4ord} for every k >= 2")
            exits.append(dict(exit=name, l=lname, offset=offset, c4_order=c4ord, kmin=kmin, jmin=2*kmin+joff))
    return facts, exits


# ---------------------------------------------------------------------------------------------
# 8. Wild inertia of a potentially good curve from the three-division quartic.
#    For y^2 = x^3+Ax+B the quartic x^4+2Ax^2+4Bx-A^2/3 has resolvent t^3+4At^2+(16A^2/3)t-16B^2 with roots
#    (-4A + zeta^i D')/3, D'^3 = -Delta'; up to squares these are beta_i = c4 + 12 zeta^i D, D^3 = -Delta,
#    for any integral model.  F = Q_2(zeta_3, 2^(1/3)) is tame and contains them; the image of wild inertia in
#    PSL_2(F_3) is the group of square classes of the nonzero beta_i over the maximal tame extension.
# ---------------------------------------------------------------------------------------------
class El:
    """Element sum c[j][i] zeta^i pi^j of Q(zeta, pi), zeta^2+zeta+1=0, pi^3=2."""
    __slots__ = ("c",)

    def __init__(self, c):
        self.c = tuple((Fr(a), Fr(b)) for a, b in c)

    @staticmethod
    def rat(x):
        return El(((x, 0), (0, 0), (0, 0)))

    def __add__(self, o):
        return El(tuple((a+c, b+d) for (a, b), (c, d) in zip(self.c, o.c)))

    def __sub__(self, o):
        return El(tuple((a-c, b-d) for (a, b), (c, d) in zip(self.c, o.c)))

    def __mul__(self, o):
        out = [[Fr(0), Fr(0)] for _ in range(3)]
        for j, (a, b) in enumerate(self.c):
            if not (a or b):
                continue
            for k, (c, d) in enumerate(o.c):
                if not (c or d):
                    continue
                x, y = a*c-b*d, a*d+b*c-b*d            # (a+b z)(c+d z) with z^2 = -1-z
                jj, sc = (j+k) % 3, 2 if j+k >= 3 else 1
                out[jj][0] += sc*x
                out[jj][1] += sc*y
        return El(out)

    def is_zero(self):
        return all(a == 0 and b == 0 for a, b in self.c)

    def val(self):
        """pi-adic order (the order of 2 is 3); a + b zeta has the order min(v(a), v(b)) since 1, zeta
        reduce to an F_2-basis of F_4."""
        best = INF
        for j, (a, b) in enumerate(self.c):
            m = min(vp(a), vp(b))
            if m != INF:
                best = min(best, 3*m+j)
        return best

    def shift(self, k):
        q, r = divmod(k, 3)
        sc = Fr(2)**q
        rows = [(a*sc, b*sc) for a, b in self.c]
        out = [None]*3
        for j in range(3):
            jj = j+r
            if jj >= 3:
                out[jj-3] = (rows[j][0]*2, rows[j][1]*2)
            else:
                out[jj] = rows[j]
        return El(out)

    def residue(self):
        a, b = self.c[0]
        need(self.val() >= 0, "residue of a non-integral element")
        return (int(a.numerator*pow(a.denominator, -1, 2)) % 2, int(b.numerator*pow(b.denominator, -1, 2)) % 2)


EL_ONE = El.rat(1)
EL_ZETA = El(((0, 1), (0, 0), (0, 0)))


def f4_sq(x):
    a, b = x                # (a + b w)^2 = (a+b) + b w
    return ((a+b) % 2, b)


def f4_lift(x):
    return El(((x[0], x[1]), (0, 0), (0, 0)))


def square_over_tame(beta):
    """Is the nonzero element beta of F a square in the maximal tamely ramified extension of Q_2?
    Odd order: never (tame ramification indices are odd).  Unit 1+x: order of x odd and below 6 = v(4)
    means non-square in every tame extension; order >= 6 means a square after an unramified extension."""
    v = beta.val()
    if v % 2:
        return False
    u = beta.shift(-v)
    r = u.residue()
    need(r != (0, 0), "unit expected")
    s = f4_lift(r)                       # r * r^2 = 1 in F_4
    u = u*s*s
    for _ in range(12):
        w = u-EL_ONE
        if w.is_zero():
            return True
        j = w.val()
        need(j >= 1, "principal unit expected")
        if j >= 6:
            return True
        if j % 2:
            return False
        c = w.shift(-j).residue()
        y = f4_lift(f4_sq(c))            # y^2 = c in F_4
        corr = EL_ONE+y.shift(j//2)
        u = u*corr*corr
    raise AuditError("square class undecided")


def wild_inertia(coeffs, prec=None):
    """Wild inertia group ('Q8', 'C4', 'C2' or '1') of a curve over Q_2 with potentially good reduction;
    group None for potentially multiplicative reduction."""
    tt = tate(coeffs, 2)
    model = tt["model"]
    c4, c6, disc = cinv(model)
    nu = vp(disc)
    sw = max(tt["f"]-2, 0)
    if c4 != 0 and 3*vp(c4) < nu:
        return dict(group=None, reason="potentially multiplicative", nu=nu, swan=sw, kodaira=tt["kodaira"])
    if nu == 0:
        return dict(group="1", rank=0, nu=0, swan=0, kodaira=tt["kodaira"])
    N = prec or (96+4*nu)
    delta = Fr(-disc, 2**nu)
    need(delta.denominator == 1, "unit part")
    delta = int(delta) % 2**N
    eps = pow(delta, pow(3, -1, 2**(N-1)), 2**N)       # the cube root of the unit part of -Delta in Z_2
    need((eps**3-delta) % 2**N == 0, "cube root")
    D = El.rat(eps).shift(nu)
    betas, z = [], EL_ONE
    for _ in range(3):
        betas.append(El.rat(c4)+El.rat(12)*z*D)
        z = z*EL_ZETA
    limit = 3*N-12
    nz = [b for b in betas if b.val() < limit]
    if c6 == 0:
        need(len(nz) == 2, "exactly one resolvent root vanishes when c6 = 0")
    else:
        need(len(nz) == 3 and all(b.val() < limit-12 for b in betas), "resolvent precision")
        need(square_over_tame(betas[0]*betas[1]*betas[2]), "the product of the resolvent roots is c6^2")
        nz = nz[:2]
    s0, s1, s01 = square_over_tame(nz[0]), square_over_tame(nz[1]), square_over_tame(nz[0]*nz[1])
    rank = 0 if (s0 and s1) else (1 if (s0 or s1 or s01) else 2)
    group = "Q8" if rank == 2 else "C4" if rank == 1 else ("1" if sw == 0 else "C2")
    return dict(group=group, rank=rank, nu=nu, swan=sw, vals=[b.val() for b in betas], kodaira=tt["kodaira"])


# ---------------------------------------------------------------------------------------------
# 9. Stage 1: audit of the frozen classification (no holdout data is used anywhere below).
# ---------------------------------------------------------------------------------------------
API_FIELDS = ("kodaira", "delta_order", "conductor", "swan", "stable", "alpha_2", "b_2", "b_3", "e", "a_V",
              "excess", "cell", "T", "T_weight", "D_log")

# Astra 635b263 census: classes in which the stabilization dimension six (quaternion wild inertia) holds
# for all members, for none, or for some.
CENSUS_ALL = {"II-qL", "III-m1", "III-l1", "III-m2", "IIIs-l1", "IIIs-m3", "IIIs-l2", "I2-m3", "II-qH", "I0-l1",
              "I1", "I2-deep", "I3", "IIs-l1"}
CENSUS_MIXED = {"II-m1", "II-p2", "III-deep", "I0-m2", "I0-deep", "IIIs-deep", "IIs-deep"}
CENSUS_NONE = {"IV", "IV*", "IIs-m3"}
CENSUS_PAIRS = {"II-m1": ((4, 0, 2, 2, 2), (0, 0, 2, 0, 2)), "II-p2": ((0, 0, 0, -3, 4), (0, 0, 0, 0, 2)),
                "III-deep": ((8, 0, 8, 6, 0), (8, 0, 8, 6, 8)), "I0-m2": ((4, 2, 4, 8, 8), (0, 0, 4, 0, 8)),
                "I0-deep": ((4, 0, 8, 8, 8), (0, 0, 0, 0, 8)), "IIIs-deep": ((8, 0, 16, 24, 64), (8, 0, 16, 24, 0)),
                "IIs-deep": ((4, 0, 16, 32, 32), (0, 0, 0, 0, 32)), "star-deep": ((0, 2, 0, 16, 0), (0, 2, 16, 16, 0))}


class Ctx:
    def __init__(self, deep=False, seed=20261212):
        self.deep = deep
        self.seed = seed
        self.A = load_frozen_solver()
        self.expect = {}
        self.cells = {c.label: c for c in self.A.CELLS}
        self.results = {}

    def api(self, co):
        return self.A.maclane_alpha2_complete(*co)


def cell_masks(c):
    co = {k: (o.lo, o.exact) for k, o in zip("lnmpq", c.coeff)}
    if c.key is not None:
        co["K"], co["J"] = [(o.lo, o.exact) for o in c.rem]
    return co


def class_certificate(c, alpha=None, u=None, v=None, h=None, stats=None):
    """Upper exclusion, key necessity and lower divisor for one coefficient class (optionally with altered claims)."""
    alpha = c.alpha if alpha is None else alpha
    u = c.u if u is None else u
    v = c.v if v is None else v
    h = c.key if h is None else h
    quad = c.key is not None
    co = cell_masks(c)
    out = dict(lower=class_lower(co, quad, alpha, u, v, h))
    out["upper"] = upper_closed(co, quad, alpha, u, v, h, stats)
    out["maximizer_exclusions"] = maximizers_need_key(co, alpha, u, v, h, stats) if quad else 0
    return out


def random_curve(rng, translate=True):
    mode = rng.random()
    if mode < 0.2:
        R = 2**rng.choice([3, 6, 12, 30])
        return tuple(rng.randint(-R, R) for _ in range(5))
    co = []
    for _ in range(5):
        if rng.random() < 0.12:
            co.append(0)
        else:
            co.append((2*rng.randint(-2**20, 2**20)+1) << rng.choice([0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]))
    if not translate or mode < 0.3:
        return tuple(co)
    r, s, t = (rng.randint(-2**12, 2**12) for _ in range(3))
    return trans(tuple(co), r, s, t)


def random_additive(ctx, rng):
    """A random minimal additive equation together with the frozen solver's answer."""
    while True:
        co = random_curve(rng)
        if cinv(co)[2] == 0:
            continue
        try:
            res = ctx.api(co)
        except ValueError:
            continue
        if res["cell"] != "semistable":
            return co, res


def git_out(*args):
    try:
        r = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, timeout=30)
    except (OSError, subprocess.SubprocessError):
        return None
    return r.stdout if r.returncode == 0 else None


def stage_custody(ctx):
    files = {"solver": (SOLVER_REL, SOLVER_SHA256, 36358), "report": (REPORT_REL, REPORT_SHA256, 32094),
             "archive": (TAR_REL, TAR_SHA256, 346624), "manifest": (STAMP_REL+"/manifest.txt", MANIFEST_SHA256, None)}
    out = {}
    for name, (rel, digest, size) in files.items():
        raw = (ROOT/rel).read_bytes()
        got = hashlib.sha256(raw).hexdigest()
        need(got == ctx.expect.get(name, digest), f"custody: {name} digest {got[:16]}")
        need(size is None or len(raw) == size, f"custody: {name} size")
        out[name] = dict(sha256=got, bytes=len(raw))
    solver_lines = (ROOT/SOLVER_REL).read_text().count("\n")
    need(solver_lines == 929, "custody: solver line count")
    manifest = (ROOT/STAMP_REL/"manifest.txt").read_text().splitlines()
    for rel, digest in ((SOLVER_REL, SOLVER_SHA256), (REPORT_REL, REPORT_SHA256)):
        need(any(digest in line and line.rstrip().endswith(rel) for line in manifest), f"custody: manifest row for {rel}")
    need(MANIFEST_SHA256 in (ROOT/STAMP_REL/"summary.json").read_text(), "custody: timestamp summary binds the manifest")
    out["manifest_rows"] = len(manifest)
    blobs = {}
    for rev in (AUDITED_COMMIT, PINNED_HEAD):
        b = git_out("rev-parse", f"{rev}:{SOLVER_REL}")
        blobs[rev] = b.decode().strip() if b else None
    if all(blobs.values()):
        need(all(b == SOLVER_GIT_BLOB for b in blobs.values()), "custody: git blob of the solver")
        raw = git_out("cat-file", "blob", SOLVER_GIT_BLOB)
        need(raw is not None and hashlib.sha256(raw).hexdigest() == SOLVER_SHA256, "custody: git blob content")
        head = git_out("rev-parse", "--short", "HEAD")
        ahead = git_out("rev-list", "--count", f"{PINNED_HEAD}..HEAD")
        out["git"] = dict(solver_blob=SOLVER_GIT_BLOB, same_at=[AUDITED_COMMIT, PINNED_HEAD],
                          head=head.decode().strip() if head else None,
                          commits_after_pin=int(ahead.decode()) if ahead else None)
    else:
        out["git"] = "not available: working-tree digests only"
    return out


FROZEN_CERTIFICATE_SHA256 = "4e7fee4d8178e51d3f29fdcd5a5ce8378eb974ef8dc9f9f1c2a96e152c664138"


def stage_replay(ctx):
    """The frozen self-test, run in process, against the receipts published with it."""
    A = ctx.A
    seal = A.custody()
    algebra, entry = A.identities(), A.entry_proof()
    boxes, volume = A.mask_scan()
    facts = {c.label: A.geometric_certificate(c) for c in A.CELLS}
    tail = A.tail_lemma()
    rows, blocks = A.classification()
    controls = A.mutations()
    digest = hashlib.sha256(json.dumps([facts, boxes, volume, rows], sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    got = dict(identities=algebra, entry_checks=entry, cells=len(facts), selector_boxes=sum(boxes.values()),
               chart_presentations=volume, discriminant_boxes=blocks,
               rank_objectives=sum(c["all_rank_objectives"] for c in facts.values()),
               linear_exclusions=sum(c.get("outside_quadratic_faces_excluded", 0) for c in facts.values()),
               tail_comparisons=tail, rows=len(rows), controls=controls, archive_members=seal["regular_members"])
    want = dict(identities=7, entry_checks=24, cells=26, selector_boxes=69, chart_presentations=6242659802808320,
                discriminant_boxes=38, rank_objectives=186, linear_exclusions=36, tail_comparisons=28, rows=38,
                controls={"rejected_mutations_and_negative_controls": 14, "interface_controls": 11}, archive_members=41)
    need(got == want, f"frozen self-test receipts differ: {got}")
    need(digest == FROZEN_CERTIFICATE_SHA256, "frozen certificate digest")
    need(sorted({Fr(r[-1]) for r in rows}) == sorted(Fr(x) for x in SPECTRUM), "frozen spectrum")
    return dict(got, certificate_sha256=digest)


def solver_ast_inventory(src):
    tree = ast.parse(src)
    funcs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    imports = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imports |= {a.name.split(".")[0] for a in node.names}
        elif isinstance(node, ast.ImportFrom):
            imports.add(node.module.split(".")[0])

    def names_in(node):
        out = set()
        for x in ast.walk(node):
            if isinstance(x, ast.Name):
                out.add(x.id)
            elif isinstance(x, ast.Attribute):
                out.add(x.attr)
        return out
    refs = {name: names_in(node) for name, node in funcs.items()}
    module_level = set()
    for n in tree.body:
        if not isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.Import, ast.ImportFrom)):
            module_level |= names_in(n)

    def numeric(x):
        if isinstance(x, ast.UnaryOp) and isinstance(x.op, ast.USub):
            x = x.operand
        return isinstance(x, ast.Constant) and isinstance(x.value, (int, float)) and not isinstance(x.value, bool)
    literals = []

    def walk(node, owner):
        for child in ast.iter_child_nodes(node):
            o = child.name if isinstance(child, ast.FunctionDef) and owner == "<module>" else owner
            if isinstance(child, (ast.Tuple, ast.List)) and len(child.elts) >= 5 and all(numeric(e) for e in child.elts):
                literals.append((o, ast.unparse(child)))
            if isinstance(child, ast.Constant) and isinstance(child.value, str):
                strings.append((child.value, o))
            walk(child, o)
    strings = []
    walk(tree, "<module>")
    dict_tables = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Dict) and len(n.keys) >= 5
                      and all(isinstance(k, (ast.Tuple, ast.Constant)) and not (isinstance(k, ast.Constant) and isinstance(k.value, str))
                              for k in n.keys if k is not None))
    return dict(funcs=funcs, imports=imports, refs=refs, literals=literals, strings=strings, dict_tables=dict_tables,
                module_level=module_level)


IO_NAMES = {"open", "read_bytes", "read_text", "write_text", "write_bytes", "tarfile", "stdin", "stdout", "urlopen",
            "socket", "system", "popen", "environ", "getenv", "input", "eval", "exec", "compile", "__import__",
            "globals", "locals", "getattr", "setattr", "vars", "importlib", "subprocess", "pickle", "marshal",
            "random", "time", "perf_counter_ns", "datetime", "os", "hashlib", "argparse", "ROOT", "SEAL", "PIN",
            "custody", "mutations", "main", "print"}


class NoFileAccess:
    """Deny file, archive and network access for the duration of a call."""

    def __enter__(self):
        import builtins
        import socket
        import tarfile

        def deny(*a, **k):
            raise AuditError("the solver touched a file, archive or socket during an API call")
        self.saved = [(builtins, "open", builtins.open), (Path, "read_bytes", Path.read_bytes),
                      (Path, "read_text", Path.read_text), (Path, "open", Path.open), (tarfile, "open", tarfile.open),
                      (os, "open", os.open), (os, "listdir", os.listdir), (os, "scandir", os.scandir),
                      (socket, "socket", socket.socket), (subprocess, "Popen", subprocess.Popen)]
        for obj, name, _ in self.saved:
            setattr(obj, name, deny)
        return self

    def __exit__(self, *exc):
        for obj, name, old in self.saved:
            setattr(obj, name, old)
        return False


def static_solver_checks(src, ncells=26):
    """Source-level inventory of the frozen solver: imports, API call graph, literal tables, holdout markers."""
    inv = solver_ast_inventory(src)
    out = {}
    allowed = {"__future__", "argparse", "hashlib", "itertools", "json", "math", "sys", "tarfile", "time", "dataclasses",
               "fractions", "functools", "pathlib", "sympy"}
    need(inv["imports"] <= allowed, f"unexpected imports {sorted(inv['imports']-allowed)}")
    out["imports"] = sorted(inv["imports"])
    # call graph of the public API: nothing reachable may read files, the clock, the environment or the archive
    reach, todo = set(), ["maclane_alpha2_complete"]
    while todo:
        f = todo.pop()
        if f in reach or f not in inv["funcs"]:
            continue
        reach.add(f)
        todo += [g for g in inv["refs"][f] if g in inv["funcs"]]
    bad = {f: sorted(inv["refs"][f] & IO_NAMES) for f in reach if inv["refs"][f] & IO_NAMES}
    need(not bad, f"API-reachable functions use I/O or control names: {bad}")
    out["api_reachable_functions"] = sorted(reach)
    # every literal sequence of five or more numbers: possible hard-coded equations or answer rows.
    # known: three control equations in the self-test (mutations) and six rows of selector bit depths keyed
    # by Kodaira symbol in the frozen exhaustion scan (mask_scan); neither is reachable from the API
    owners = collections.Counter(o for o, _ in inv["literals"])
    need(dict(owners) == {"mutations": 3, "mask_scan": 6}, f"numeric literal rows in unexpected places: {dict(owners)}")
    need(not ({"mutations", "mask_scan"} & reach), "self-test tables are reachable from the API")
    out["numeric_literal_rows"] = dict(owners)
    need(inv["dict_tables"] == 0, "a dictionary keyed by numbers or tuples is present")
    masks = collections.Counter(o for s, o in inv["strings"] if re.fullmatch(r"~?\d+( ~?\d+){4}", s))
    out["order_mask_strings"] = dict(masks)
    need(dict(masks) == {"<module>": ncells, "coefficients_for": 7, "entry_proof": 4, "mutations": 1},
         f"order-mask strings: 26 classes, 7 terminal Tate cylinders, 4 entry boxes, 1 mutation; found {dict(masks)}")
    markers = ["h"+"1", "hold"+"out", "sea"+"led", "strength"+"_ledger", "led"+"ger", "blind"]
    hits = {m: len(re.findall(r"(?<![a-z0-9])"+re.escape(m)+r"(?![a-z0-9])", src.lower())) for m in markers}
    need(not any(hits.values()), f"holdout markers in the solver source: {hits}")
    out["holdout_marker_hits"] = 0
    long_numbers = sorted({int(x) for x in re.findall(r"(?<![\w.])\d{6,}(?![\w.])", src)})
    need(long_numbers == [314896, 346624], f"unexpected long integer literals {long_numbers}")
    return out


def stage_anticheat(ctx):
    A = ctx.A
    out = static_solver_checks(SOLVER_PATH.read_text())
    need(len(A.CELLS) == 26 and len({c.label for c in A.CELLS}) == 26, "26 distinct classes")
    # dynamic: identical answers with file, archive and network access denied; deterministic
    rng = random.Random(ctx.seed+1)
    probes = [random_additive(ctx, rng)[0] for _ in range(6)]+[(0, 0, 1, 0, 0), (1, 0, 0, 0, 32)]
    plain = [json.dumps(ctx.api(co), sort_keys=True) for co in probes]
    with NoFileAccess():
        boxed = [json.dumps(A.maclane_alpha2_complete(*co), sort_keys=True) for co in probes]
    need(plain == boxed, "API output changes when file access is denied")
    try:
        with NoFileAccess():
            A.custody()
        need(False, "isolation control: the archive read was not intercepted")
    except AuditError as e:
        need("touched" in str(e), "isolation control")
    out["calls_without_file_access"] = len(probes)
    # metamorphic: the answer depends on the 2-adic isomorphism class and on finitely many digits only
    n = 1000 if ctx.deep else 200
    counts = collections.Counter()
    for _ in range(n):
        co, res = random_additive(ctx, rng)
        ref = tuple(res[k] for k in API_FIELDS)
        r, s, t = (rng.randint(-2**12, 2**12) for _ in range(3))
        need(tuple(ctx.api(trans(co, r, s, t))[k] for k in API_FIELDS) == ref, f"translation changes the answer: {co}")
        w = 2*rng.randint(1, 2**8)+1
        scaled = tuple(c*w**k for c, k in zip(co, (1, 2, 3, 4, 6)))
        need(tuple(ctx.api(scaled)[k] for k in API_FIELDS) == ref, f"odd unit scaling changes the answer: {co}")
        far = tuple(c+(rng.randint(-2**20, 2**20) << (res["precision_bits"]+8)) for c in co)
        need(json.dumps(ctx.api(far), sort_keys=True) == json.dumps(res, sort_keys=True), f"distant digits change the answer: {co}")
        rr, ss, tt = Fr(rng.randint(-50, 50), 2*rng.randint(0, 20)+1), Fr(rng.randint(-50, 50), 2*rng.randint(0, 20)+1), Fr(rng.randint(-50, 50), 2*rng.randint(0, 20)+1)
        need(tuple(ctx.api(trans(tuple(Fr(c) for c in co), rr, ss, tt))[k] for k in API_FIELDS) == ref,
             f"odd-denominator translation changes the answer: {co}")
        counts[res["cell"]] += 1
    out["metamorphic_curves"] = n
    out["metamorphic_classes_hit"] = len(counts)
    return out


def stage_engines(ctx):
    A = ctx.A
    out = {}
    for co, N in KNOWN_CONDUCTORS:
        need(conductor(co) == N, f"conductor of {co}")
    out["known_conductors"] = len(KNOWN_CONDUCTORS)
    # arrangement sampler against the frozen Fourier-Motzkin search and against a rational grid
    rng = random.Random(ctx.seed+2)
    grid = [Fr(i, 2) for i in range(-8, 9)]
    agree = feas = 0
    for _ in range(400 if ctx.deep else 150):
        clauses = []
        for _ in range(rng.randint(2, 6)):
            cl = []
            for _ in range(rng.randint(1, 3)):
                cl.append(norm_atom(Fr(rng.randint(-6, 6), rng.choice([1, 2, 3])), rng.randint(-3, 3), rng.randint(-3, 3), rng.random() < 0.5))
            clauses.append(tuple(cl))
        pt = find_point(clauses)
        theirs = A.survives((), tuple(tuple((c, a, b, int(s)) for (a, b, c, s) in cl) for cl in clauses))
        need((pt is not None) == theirs, f"decision engines disagree on {clauses}")
        if pt is not None:
            den = math.lcm(pt[0].denominator, pt[1].denominator)
            need(cnf_holds(simplify_cnf(clauses) or [], int(pt[0]*den), int(pt[1]*den), den), "returned point fails the system")
            feas += 1
        else:
            for x in grid:
                for y in grid:
                    need(not all(any((a*x+b*y+c > 0) or (a*x+b*y+c == 0 and not s) for (a, b, c, s) in cl) for cl in clauses),
                         "grid point satisfies a system declared infeasible")
        agree += 1
    out["random_systems"] = agree
    out["feasible_systems"] = feas
    # the algebra behind the tropical conditions
    l, n, m, p, q, d, z = sp.symbols("l n m p q d z")
    Fpol = z**2+(l*d+m)*z-(d**3+n*d**2+p*d+q)
    U, V = sp.diff(Fpol, z), -sp.diff(Fpol, d)
    H = d**2+(2*n*d+p)/3

    def D(f):
        return sp.expand(sp.diff(f, d)*U+sp.diff(f, z)*V)
    checks = [
        sp.expand(U-(2*z+l*d+m)), sp.expand(V-(3*d**2+2*n*d+p-l*z)),
        sp.expand(D(Fpol)),                                             # D kills the equation: it is a derivation of K(E)
        sp.expand(D(U)-(l*U+2*V)), sp.expand(D(V)-((6*d+2*n)*U-l*V)),
        sp.expand(D(U)*D(V)+l*(D(U)*V-D(V)*U)-(l**2+4*n+12*d)*U*V),      # (1), cleared of denominators
        sp.expand((d+n/3)*H+sp.Rational(2, 9)*(3*p-n**2)*d+(q-n*p/9)-(d**3+n*d**2+p*d+q)),   # (2)
        sp.expand(D(H)-2*(d+n/3)*U), sp.expand(3*H-(3*d**2+2*n*d+p)),
    ]
    need(all(c == 0 for c in checks), "a symbolic identity fails")
    out["symbolic_identities"] = len(checks)
    need(all(sp.expand(a-b) == 0 for a, b in zip(A.change((l, n, m, p, q), d, z, l), trans((l, n, m, p, q), d, z, l))),
         "the frozen translation law differs from the textbook one")
    cc, dd = A.inv((l, n, m, p, q))
    c4, c6, disc = cinv((l, n, m, p, q))
    need(sp.expand(cc-c4) == 0 and sp.expand(dd-disc) == 0 and sp.expand(c4**3-c6**2-1728*disc) == 0, "invariants")
    # resolvent of the three-division quartic of y^2 = x^3 + A x + B
    Aa, Bb, x, t, s = sp.symbols("A B x t s")
    quartic = sp.expand(sp.Rational(1, 3)*(3*x**4+6*Aa*x**2+12*Bb*x-Aa**2))        # psi_3 / 3
    pp, qq, rr = 2*Aa, 4*Bb, -Aa**2/3
    need(sp.expand(quartic-(x**4+pp*x**2+qq*x+rr)) == 0, "three-division quartic")
    resolvent = t**3+2*pp*t**2+(pp**2-4*rr)*t-qq**2
    need(sp.expand(27*resolvent.subs(t, (s-4*Aa)/3)-(s**3-16*(4*Aa**3+27*Bb**2))) == 0, "resolvent roots")
    out["resolvent_identity"] = True
    return out


def stage_differential(ctx):
    """Own Tate algorithm against the frozen routine on random equations (all 26 classes, semistable, nonminimal)."""
    rng = random.Random(ctx.seed+3)
    n = 100000 if ctx.deep else 20000
    seen, nonmin, semi, top = collections.Counter(), 0, 0, 0
    for _ in range(n):
        co = random_curve(rng)
        if cinv(co)[2] == 0:
            continue
        mine = tate(co, 2)
        try:
            res = ctx.api(co)
        except ValueError as e:
            need("nonminimal" in str(e) and mine["scalings"] > 0, f"rejection mismatch on {co}: {e}")
            nonmin += 1
            continue
        need(mine["scalings"] == 0, f"minimality mismatch on {co}")
        c4 = mine["c4"]
        stable = Fr(min(mine["nu"], 3*vp(c4)) if c4 else mine["nu"], 12)
        f = mine["f"]
        need((res["kodaira"], res["delta_order"], res["conductor"], res["swan"], res["stable"]) ==
             (mine["kodaira"], mine["nu"], f, max(f-2, 0), str(stable)), f"Tate data mismatch on {co}")
        if res["cell"] == "semistable":
            semi += 1
        else:
            seen[res["cell"]] += 1
            top = max(top, star_index(mine["kodaira"]) or 0)
    need(len(seen) == 26, f"only {len(seen)} classes sampled")
    return dict(curves=n, additive=sum(seen.values()), semistable=semi, nonminimal_rejected_by_both=nonmin,
                classes_hit=len(seen), largest_star_index=top, mismatches=0)


def quadratic_conductor(x):
    """Conductor exponent of the character of Q_2(sqrt x)."""
    x = Fr(x)
    e = vp(x)
    if e % 2:
        return 3
    u = x/Fr(2)**e
    r = (u.numerator*pow(u.denominator, -1, 8)) % 8
    return 0 if r in (1, 5) else 2


def stage_exhaustion(ctx):
    A = ctx.A
    out = {}
    # (a) every additive equation is a translate of an all-even one, by the first two frozen moves
    images = set()
    for a2, a4, a6 in itertools.product((0, 1), repeat=3):
        for a1, a3 in itertools.product((0, 2), repeat=2):
            a = (a1, a2, a3, a4, a6)
            r = a4 % 2
            t = (r*(1+a2+a4)+a6) % 2
            b = trans(a, r, 0, t)
            s = b[1] % 2
            b = trans(b, 0, s, 0)
            need(all(c % 2 == 0 for c in b), "entry normalization")
            images.add(((a2, a4, a6), (r, s, t)))
    need(len({k for k, _ in images}) == 8 and len({v for _, v in images}) == 8, "entry parity bijection")
    out["entry_parity_patterns"] = 8
    # (b) bisection of the all-even cylinder with the frozen Tate routine and the frozen masks
    stop = 5 if ctx.deep else 4
    rng = random.Random(ctx.seed+4)
    sample = [0, 0]
    frac = 1.0 if ctx.deep else 0.25

    def on_leaf(res, bits, leaf):
        if rng.random() > frac:
            return
        co = sample_point(res, bits, rng)
        if cinv(co)[2] == 0:
            return
        mine = tate(co, 2)
        sample[0] += 1
        if leaf[0] == "nonminimal":
            need(mine["scalings"] > 0, f"leaf {res} {bits}: member is minimal")
            return
        ans = ctx.api(co)
        need(mine["scalings"] == 0 and (mine["kodaira"], mine["nu"]) == (leaf[1], leaf[2]) and
             (ans["cell"], ans["kodaira"], ans["delta_order"], ans["conductor"]) == (leaf[0], leaf[1], leaf[2], mine["f"]),
             f"leaf {res} {bits}: sampled member disagrees")
        sample[1] += 1
    table, tail, nodes = enumerate_boxes(A, stop, on_leaf=on_leaf)
    classified = sum(v[1] for v in table.values())
    tailm = sum(v[1] for v in tail.values())
    need(classified+tailm == 1, "the boxes do not partition the cylinder")
    need(table.get(("nonminimal",), [0, 0])[1] == Fr(1, 256), "measure of the nonminimal cylinder")
    labels = {k[0] for k in table if k[0] != "nonminimal"}
    need(labels == set(ctx.cells), f"classes missing from the partition: {set(ctx.cells)-labels}")
    rows = {}
    for key, (count, meas) in table.items():
        if key[0] == "nonminimal":
            continue
        label, kind, nu, s12 = key
        need((label, kind) not in rows, f"two invariant rows for {label} {kind}")
        rows[(label, kind)] = (nu, s12, count, meas)
    kinds = collections.defaultdict(Fr)
    for key, (count, meas) in table.items():
        kinds["nonminimal" if key[0] == "nonminimal" else key[1] if (star_index(key[1]) or 0) < 4 else "I>=4*"] += meas
    kinds["I>=4*"] += tailm
    need(dict(kinds) == {"II": Fr(1, 2), "III": Fr(1, 4), "IV": Fr(1, 8), "I0*": Fr(1, 16), "I1*": Fr(1, 64), "I2*": Fr(1, 128),
                         "I3*": Fr(1, 256), "I>=4*": Fr(1, 256), "IV*": Fr(1, 64), "III*": Fr(1, 128), "II*": Fr(1, 256),
                         "nonminimal": Fr(1, 256)}, "Kodaira densities of the all-even cylinder")
    out["kodaira_densities"] = {k: str(v) for k, v in kinds.items()}
    out.update(loop_stop=stop, nodes=nodes, leaves=sum(v[0] for v in table.values()), classified_measure=str(classified),
               loop_tail_measure=str(tailm), tail_boxes=sum(v[0] for v in tail.values()), sampled_members=sample[0],
               sampled_members_through_api=sample[1])
    # (c) the unbounded loop by induction, with the frozen translation law and with the textbook one
    facts, exits = tail_induction(A.change)
    facts2, exits2 = tail_induction(lambda a, r, s, t: trans(a, r, s, t))
    need(facts == facts2 and exits == exits2, "the two translation laws give different inductions")
    need({(e["exit"], e["l"]): e["jmin"] for e in exits} ==
         {("first", "l=1"): 3, ("first", "l>=2"): 5, ("second", "l=1"): 2, ("second", "l>=2"): 4}, "exit thresholds")
    need(stop >= 4, "the induction closes star indices from four on only")
    # exit masks at level k: first exit (j=2k-3): m = k, p >= k+1, q >= 2k; second (j=2k-2): m >= k+1, p = k+1, q >= 2k+1
    for k in range(3, 400):
        for j, m, p, q in ((2*k-3, (k, True), (k+1, False), (2*k, False)), (2*k-2, (k+1, False), (k+1, True), (2*k+1, False))):
            if j < 4:
                continue
            for label, lmask in (("star-l1", (1, True)), ("star-deep", (2, False))):
                c = ctx.cells[label]
                have = (lmask, (1, True), m, p, q)
                for (lo, exact), o in zip(have, c.coeff):
                    need((lo == o.lo and exact) if o.exact else lo >= o.lo, f"exit mask {label} at index {j}")
                need(c.key is None and [x.label for x in A.candidates(f"I{j}*")] == ["star-l1", "star-deep"], "tail candidates")
    out["induction_facts"] = len(facts)
    out["exit_families"] = exits
    # (d) explicit members of the exit states, scrambled by a translation, through both Tate implementations
    checked = 0
    for k in range(2, 26 if ctx.deep else 16):
        X = 1 << k
        for which in ("first", "second"):
            for lodd in (True, False):
                A1 = 2*rng.randint(-9, 9)+(1 if lodd else 0)
                A2 = 2*rng.randint(-9, 9)+1
                odd, anyv = 2*rng.randint(-9, 9)+1, rng.randint(-9, 9)
                if which == "first":
                    a, j = (2*A1, 2*A2, X*odd, 2*X*anyv, X*X*rng.randint(-9, 9)), 2*k-3
                else:
                    a, j = (2*A1, 2*A2, 2*X*anyv, 2*X*odd, 2*X*X*rng.randint(-9, 9)), 2*k-2
                co = trans(a, rng.randint(-99, 99), rng.randint(-99, 99), rng.randint(-99, 99))
                mine, ans = tate(co, 2), ctx.api(co)
                need(mine["kodaira"] == ans["kodaira"] == f"I{j}*" and mine["nu"] == ans["delta_order"], f"exit sample {a}")
                if j >= 4:
                    off, alpha, f = (8, "1", 4) if lodd else (10, "3/2", 6)
                    need((ans["delta_order"], ans["alpha_2"], ans["conductor"], mine["f"]) == (j+off, alpha, f, f),
                         f"tail sample {a}")
                    need(ans["cell"] == ("star-l1" if lodd else "star-deep"), "tail class")
                    c4, c6, disc = cinv(co)
                    if 3*vp(c4) < vp(disc):          # potentially multiplicative: f = 2 a(chi), chi the twisting character
                        need(2*quadratic_conductor(Fr(-c4, c6)) == f, f"twist conductor of {a}")
                checked += 1
    out["exit_samples"] = checked
    ctx.rows = rows
    return out


def stage_classes(ctx):
    stats, up, mx, pat = {}, 0, 0, 0
    per = {}
    for c in ctx.A.CELLS:
        r = class_certificate(c, stats=stats)
        up += r["upper"]
        mx += r["maximizer_exclusions"]
        pat += r["lower"]["patterns"]
        per[c.label] = dict(alpha=str(c.alpha), b_2=str(c.u), b_3=str(c.v), key=(str(c.key) if c.key else None),
                            e=r["lower"]["e"], a_V=r["lower"]["a_V"], gains=r["lower"]["gains"])
    need((up, mx, pat) == (186, 36, 30), f"certificate counts {(up, mx, pat)}")
    # the two semistable masks (a1 a unit; a1 even and a3 a unit) cover every non-additive integral equation
    semi = 0
    free = (0, False)
    for co in (dict(l=(0, True), n=free, m=free, p=free, q=free), dict(l=(1, False), n=free, m=(0, True), p=free, q=free)):
        semi += upper_closed(co, False, 0, 0, 0, None, stats)+class_lower(co, False, 0, 0, 0)["patterns"]
    need(semi == 3+16+3+8, "semistable certificates")
    # the key is odd in each quadratic class, so no Gauss valuation with a rational centre reaches w(H) > v(p):
    # H(c) = c^2 + (2nc+p)/3 has order min(2 v(c), v(p)) <= v(p)
    rng = random.Random(ctx.seed+5)
    quad = [c for c in ctx.A.CELLS if c.key is not None]
    for c in quad:
        k = c.coeff[3].lo
        need(c.coeff[3].exact and k % 2 == 1 and 1+c.coeff[1].lo > Fr(k, 2), "odd critical order")
        for _ in range(200):
            n = rng.randint(-99, 99) << c.coeff[1].lo
            p = (2*rng.randint(-99, 99)+1) << k
            cc = Fr(rng.randint(-999, 999), 2*rng.randint(0, 30)+1)*Fr(2)**rng.randint(-2, 8)
            need(vp(cc*cc+(2*n*cc+p)/3) == min(2*vp(cc), k), "order of the key at a rational centre")
    return dict(classes=len(per), upper_exclusions=up, maximizer_exclusions=mx, lower_patterns=pat,
                quadratic_classes=len(quad), semistable_masks=2, arrangement=stats, per_class=per)


def excess_of(alpha, kind, nu, s12):
    f = nu+1-components(kind)
    return f, f-2, Fr(alpha)-Fr(s12, 12)-Fr(f-2, 12)


def stage_spectrum(ctx, claimed=SPECTRUM):
    A = ctx.A
    rows = []
    for (label, kind), (nu, s12, _, _) in sorted(ctx.rows.items()):
        f, sw, ex = excess_of(ctx.cells[label].alpha, kind, nu, s12)
        rows.append((label, kind, nu, f, sw, str(ctx.cells[label].alpha), str(ex)))
    have = {(r[0], r[1]) for r in rows}
    # tail rows from the induction: nu = j+8, v(c4) = 4 (l = 1);  nu = j+10, v(c4) = 6 (l >= 2)
    tail_values = set()
    for label, off, c4o in (("star-l1", 8, 4), ("star-deep", 10, 6)):
        for j in range(4, 400):
            nu = j+off
            f, sw, ex = excess_of(ctx.cells[label].alpha, f"I{j}*", nu, min(nu, 3*c4o))
            tail_values.add(ex)
            if j <= 9 and (label, f"I{j}*") not in have:
                rows.append((label, f"I{j}*", nu, f, sw, str(ctx.cells[label].alpha), str(ex)))
            if (label, f"I{j}*") in ctx.rows:
                need(ctx.rows[(label, f"I{j}*")][:2] == (nu, min(nu, 3*c4o)), "bisection and induction disagree")
            if nu >= 3*c4o:                      # saturated: constant for every larger index
                need(ex == (Fr(-1, 6) if label == "star-l1" else Fr(-1, 3)) and f == (4 if label == "star-l1" else 6),
                     "limit value of the unbounded family")
    theirs, blocks = A.classification()
    need(sorted(map(tuple, theirs)) == sorted(rows), "invariant rows differ from the frozen table")
    spectrum = sorted({Fr(r[-1]) for r in rows} | tail_values)
    need(spectrum == sorted(Fr(x) for x in claimed), f"spectrum {list(map(str, spectrum))}")
    positive = sorted({r[0] for r in rows if Fr(r[-1]) > 0})
    need(len(positive) == 8 and all(ctx.cells[x].key is not None for x in positive), "positive excess classes carry a quadratic key")
    for r in rows:
        if r[1] == "III*":
            need((Fr(r[-1]) == Fr(1, 12)) == (r[2] == 10), "III* criterion")
    sets = {k: sorted({r[2] for r in rows if r[1] == k}) for k in ("II", "III", "III*", "II*")}
    need(sets == {"II": [4, 6, 7], "III": [4, 6, 8, 9], "III*": [10, 12, 14, 15], "II*": [11, 12, 14]}, "discriminant sets")
    negative = sorted({(r[0], r[1], r[-1]) for r in rows if Fr(r[-1]) < 0})
    return dict(rows=len(rows), rows_equal_frozen_table=True, spectrum=[str(x) for x in spectrum],
                positive_excess_classes=positive, negative_rows_through_I9=negative,
                by_value={str(x): sorted({r[0]+"@"+r[1] for r in rows if Fr(r[-1]) == x}) for x in spectrum},
                table=rows)


# One concrete minimal equation (a1, a2, a3, a4, a6) for every row of the invariant table through I9*,
# and for I10*..I12* of the two unbounded families.  They were chosen by smallest height; each is proved
# below from first principles, with no input from the frozen solver.
WITNESSES = (
    (0, 0, 0, 0, -1), (0, 0, 0, 1, 0), (0, 0, 0, 2, 2), (0, 0, 0, -1, 2),                    # II
    (0, 0, 0, 1, -1), (0, 0, 0, -1, 0), (0, 2, 0, 2, 0), (0, 0, 0, 2, 0),                    # III
    (0, 0, 0, 0, 1),                                                                         # IV
    (0, 0, 0, 1, -2), (0, -1, 0, 0, 4), (0, 0, 0, 0, 8),                                     # I0*
    (0, 0, 0, 1, 2), (0, 0, 0, 12, 0), (0, 4, 0, 12, 0), (0, 0, 0, 4, 0),                    # I1*, I2*, I3*
    (0, 1, 0, 0, 4), (0, -1, 0, 0, 32), (0, -1, 0, 16, 0), (0, -1, 0, 0, 128),               # star-l1, I2*..I5*
    (0, -1, 0, 32, 0), (2, 2, 32, 0, 0), (0, -1, 0, 64, 0), (2, 2, 16, 128, 128), (0, -1, 0, 128, 0),
    (0, 0, 8, 4, 0), (0, 2, 16, 0, 0), (0, 2, 0, 0, 32), (0, 2, 32, 0, 0), (0, 2, 0, 64, 0),  # star-deep, I4*..I8*
    (0, 2, 0, 32, 128), (0, 2, 0, 128, 0), (4, 2, 32, 32, 128), (4, -2, 16, 128, 64),
    (0, 0, 0, 0, 4),                                                                         # IV*
    (0, 1, 0, 8, 0), (0, 0, 8, 8, 0), (0, 4, 0, 8, 0), (0, 0, 0, 8, 0),                      # III*
    (0, 1, 0, 0, 32), (0, 0, 8, 0, 32), (0, 0, 0, 0, 32),                                    # II*
)
# Named benchmarks of the stabilization census (right sides of y^2 = ...): s, alpha_1 as published there.
BENCHMARKS = (((0, 0, 0, -2, 0), "3/4", "5/4"), ((0, 0, 0, -3, 4), "1/2", "5/6"), ((0, 0, 0, 2, 2), "1/2", "7/8"),
              ((0, 0, 0, 4, 0), "1", "5/4"), ((0, -7, 0, -8, 0), "5/6", "1"), ((0, 0, 0, -1, 0), "1/2", "7/8"))


# The sixteen rows published before the classification (Astra MacLane solver report):
# equation, Kodaira symbol, (nu, f, Sw), (alpha_2, b_2, b_3), (e, a_V).
PUBLISHED_ROWS = (
    ((0, 0, 0, -1, 0), "III", (6, 5, 3), ("7/8", "1/2", "5/4"), (8, 7)),
    ((0, 0, 0, -2, 0), "III", (9, 8, 6), ("5/4", "1/2", "5/4"), (4, 5)),
    ((0, 0, 0, 1, 0), "II", (6, 6, 4), ("5/6", "2/3", "1/2"), (6, 5)),
    ((0, 0, 0, -1, 2), "II", (7, 7, 5), ("1", "1/2", "3/4"), (4, 4)),
    ((0, 0, 0, -3, 4), "II", (6, 6, 4), ("5/6", "2/3", "1/2"), (6, 5)),
    ((0, 0, 0, 4, 0), "I3*", (12, 5, 3), ("5/4", "7/4", "9/4"), (4, 5)),
    ((0, 0, 0, 2, 2), "II", (6, 6, 4), ("7/8", "1/2", "3/4"), (8, 7)),
    ((0, 2, 0, -3, 0), "I1*", (8, 3, 1), ("3/4", "5/4", "7/4"), (4, 3)),
    ((0, -7, 0, -8, 0), "III*", (10, 3, 1), ("1", "3/2", "5/2"), (2, 2)),
    ((0, 7, 0, -8, 0), "I2*", (10, 4, 2), ("1", "3/2", "2"), (2, 2)),
    ((0, 0, 0, 16, 19), "II", (4, 4, 2), ("1/2", "1/2", "1/2"), (2, 1)),
    ((0, 0, 0, 16, 9), "IV", (4, 2, 0), ("1/3", "2/3", "1"), (3, 1)),
    ((0, 0, 0, 64, 36), "IV*", (8, 2, 0), ("2/3", "4/3", "2"), (3, 2)),
    ((2, 0, 0, 0, 32), "II*", (11, 3, 1), ("1", "7/4", "5/2"), (4, 4)),
    ((2, 0, 0, 16, 96), "II*", (11, 3, 1), ("1", "7/4", "5/2"), (4, 4)),
    ((0, -23, 0, -24, 0), "III*", (10, 3, 1), ("1", "3/2", "5/2"), (2, 2)),
)


def same_as_api(proof, ans):
    """Field-by-field comparison of an independent certificate with a frozen-solver answer."""
    pairs = [("kodaira", proof["kodaira"], ans["kodaira"]), ("v2_delta_min", proof["nu"], ans["delta_order"]),
             ("f_2", proof["f"], ans["conductor"]), ("Sw_2", proof["swan"], ans["swan"]),
             ("alpha_st", str(proof["stable"]), ans["stable"]), ("alpha_2", str(proof["alpha"]), ans["alpha_2"]),
             ("b_2", str(proof["u"]), ans["b_2"]), ("b_3", str(proof["v"]), ans["b_3"]),
             ("Delta_wild", str(proof["excess"]), ans["excess"]), ("e", proof["e"], ans["e"]), ("a_V", proof["a_V"], ans["a_V"]),
             ("D_log", "O_bar" if proof["a_V"] == 0 else f"O_bar - {proof['a_V']} V_vert", ans["D_log"])]
    if ans.get("cell") != "semistable":
        weight = proof["h"] if proof["h"] is not None else proof["u"]
        pairs += [("key", "H" if proof["h"] is not None else "d", ans["T"]), ("key_weight", str(weight), ans["T_weight"]),
                  ("model", f"normalize P^1 over Z_2 in K(E) using T^{weight.denominator}/2^{weight.numerator}", ans["model"]),
                  ("basis", ["1", "d", "z", "d*z"] if proof["h"] is not None else ["1", "z"], ans["basis"])]
    return [(name, mine, theirs, mine == theirs) for name, mine, theirs in pairs]


def stage_witnesses(ctx):
    A = ctx.A
    stats, rows, values, cells = {}, set(), collections.Counter(), set()
    proofs = []
    extra = []
    rng = random.Random(ctx.seed+7)
    for j in ((40, 41, 400, 401) if ctx.deep else (40, 41)):         # far members of the two unbounded families
        k = (j+3)//2 if j % 2 else (j+2)//2
        X = 1 << k
        for l in (2, 4):
            a = (l, 2, X*3, 2*X*5, 0) if j % 2 else (l, 2, 0, 2*X*3, 0)
            extra.append(trans(a, rng.randint(-99, 99), rng.randint(-99, 99), rng.randint(-99, 99)))
    randoms = [random_additive(ctx, rng)[0] for _ in range(150 if ctx.deep else 10)]
    for co in WITNESSES+tuple(extra)+tuple(randoms):
        proof = prove(co, stats)
        ans = ctx.api(co)
        cmp = same_as_api(proof, ans)
        need(all(ok for *_, ok in cmp), f"witness {co}: {[c for c in cmp if not c[3]]}")
        rows.add((ans["cell"], proof["kodaira"]))
        cells.add(ans["cell"])
        values[str(proof["excess"])] += 1
        proofs.append([list(map(int, co)), ans["cell"], proof["kodaira"], proof["nu"], proof["f"], str(proof["alpha"]),
                       str(proof["u"]), str(proof["v"]), None if proof["h"] is None else str(proof["h"]),
                       str(proof["excess"]), proof["exclusions"]])
    published = 0
    for co, kod, (nu, f, sw), (al, u, v), (e, aV) in PUBLISHED_ROWS:
        proof = prove(co, stats)
        need((proof["kodaira"], proof["nu"], proof["f"], proof["swan"], str(proof["alpha"]), str(proof["u"]), str(proof["v"]),
              proof["e"], proof["a_V"]) == (kod, nu, f, sw, al, u, v, e, aV), f"published row {co}")
        need(all(ok for *_, ok in same_as_api(proof, ctx.api(co))), f"published row {co} against the frozen solver")
        published += 1
    need(set(values) == set(SPECTRUM), f"spectrum values without a proved witness: {set(SPECTRUM)-set(values)}")
    need(cells == set(ctx.cells), "classes without a proved witness")
    table_rows = {(r[0], r[1]) for r in ctx.results["spectrum"]["table"]} if "spectrum" in ctx.results else set()
    need(table_rows <= rows, f"table rows without a proved witness: {sorted(table_rows-rows)}")
    # negative controls: a wrong claim is refuted by the prover
    refuted = 0
    for co, field, delta in (((0, 0, 0, -1, 0), "alpha", Fr(1, 24)), ((0, 0, 0, -1, 0), "alpha", Fr(-1, 24)),
                             ((0, 2, 0, 64, 0), "alpha", Fr(-1, 3)), ((0, 2, 0, 64, 0), "u", Fr(1, 2)),
                             ((0, 1, 0, 8, 0), "v", Fr(1, 4)), ((0, 0, 8, 8, 0), "h", Fr(1, 8))):
        good = prove(co)
        try:
            prove(co, claim={field: good[field]+delta})
        except AuditError:
            refuted += 1
    need(refuted == 6, "a corrupted claim survived the prover")
    return dict(witnesses=len(proofs), listed=len(WITNESSES), far_tail=len(extra), random=len(randoms),
                published_rows_reproduced=published,
                rows_covered=len(rows), classes_covered=len(cells),
                by_value=dict(sorted(values.items(), key=lambda kv: Fr(kv[0]))), corrupted_claims_refuted=refuted,
                arrangement=stats, proofs=proofs)


def census_claim(label, kod):
    j = star_index(kod)
    if label == "star-l1":
        return "all" if j in (2, 3) else "none"
    if label == "star-deep":
        return "mixed" if j == 4 else "all" if j in (5, 6, 7) else "none"
    return "all" if label in CENSUS_ALL else "none" if label in CENSUS_NONE else "mixed"


def d0_from_inertia(group, alpha, stable):
    """Stabilization dimension d_0 by the published law (six exactly for quaternion wild inertia; at most four for C2,
    at most five for C4; one for tame, ordinary or potentially multiplicative reduction).  d_0 = 1 means alpha = alpha_st."""
    flat = Fr(alpha) == Fr(stable)
    if group == "Q8":
        return dict(d0="6", exact=True)
    if group in (None, "1"):
        need(flat, "tame or potentially multiplicative curve with alpha above alpha_st")
        return dict(d0="1", exact=True)
    cap = 4 if group == "C2" else 5
    return dict(d0="1" if flat else f"2..{cap}", exact=flat)


def stage_inertia(ctx):
    rng = random.Random(ctx.seed+6)
    n = 6000 if ctx.deep else 1200
    tab = collections.defaultdict(collections.Counter)
    for _ in range(n):
        co, res = random_additive(ctx, rng)
        w = wild_inertia(co)
        g, label, kod = w["group"], res["cell"], res["kodaira"]
        if g is None:
            need(res["alpha_2"] == res["stable"], f"potentially multiplicative with alpha above alpha_st: {co}")
        else:
            need(not (res["swan"] % 2 == 1 and g != "Q8"), f"odd Swan conductor with abelian wild inertia: {co}")
            need((res["swan"] == 0) == (g == "1"), f"tame conductor and wild group disagree: {co}")
        claim = census_claim(label, kod)
        need(not (claim == "all" and g != "Q8"), f"census 'all' row {label} {kod}: group {g} at {co}")
        need(not (claim == "none" and g == "Q8"), f"census 'none' row {label} {kod}: quaternion at {co}")
        j = star_index(kod)
        key = label if not label.startswith("star") else f"{label}@{j if j < 9 else '>=9'}"
        tab[key][g or "potentially multiplicative"] += 1
    pairs = 0
    for label, (yes, no) in CENSUS_PAIRS.items():
        a, b = wild_inertia(yes), wild_inertia(no)
        need(a["group"] == "Q8" and b["group"] in ("C4", "C2", "1"), f"mixed pair of {label}")
        need(ctx.api(yes)["cell"] == label == ctx.api(no)["cell"], f"mixed pair of {label}: class")
        pairs += 1
    for Acoef in (-1, 1, -2, 2, 3, -3, 4, 6, 12, 20):
        need(wild_inertia((0, 0, 0, Acoef, 0))["group"] == "Q8", "quartic twists at j = 1728")
    for Bcoef in (1, -1, 2, -2, 4, 3, 16, 32):
        need(wild_inertia((0, 0, 0, 0, Bcoef))["rank"] == 0, "sextic twists at j = 0")
    bench = []
    for co, s, a1 in BENCHMARKS:
        proof = prove(co)
        need((str(proof["stable"]), str(proof["alpha"])) == (s, a1) and wild_inertia(co)["group"] == "Q8",
             f"benchmark {co}")
        bench.append([list(co), s, a1, "Q8"])
    return dict(curves=n, violations=0, mixed_pairs=pairs, benchmarks=bench,
                groups_by_class={k: dict(v) for k, v in sorted(tab.items())})


def label_check(ctx, co, ans):
    """The class label of a frozen answer, checked as mask membership in the frame it reports."""
    if ans["cell"] == "semistable":
        return True
    c = ctx.cells.get(ans["cell"])
    if c is None:
        return False
    fr = ans["frame"]
    mod = 1 << ans["precision_bits"]            # the frozen frame refers to the 2-adic residues of the input itself
    a = tuple((Fr(c).numerator*pow(Fr(c).denominator, -1, mod)) % mod for c in co)
    if list(a) != list(ans["coefficient_residues"]):
        return False
    a = trans(a, fr["r"], fr["s"], fr["t"])
    l, n, m, p, q = a
    vals = list(a)+([2*(3*p-n*n), 9*q-n*p] if c.rem else [])
    for x, o in zip(vals, tuple(c.coeff)+tuple(c.rem)):
        if not (vp(x) == o.lo if o.exact else vp(x) >= o.lo):
            return False
    return True


def score_curve(ctx, co, corrupt=None):
    """Frozen prediction against the independent certificate for one equation."""
    ans = ctx.api(co)
    ans = json.loads(json.dumps(ans))
    if corrupt:
        ans.update(corrupt)                       # self-test only
    try:
        proof = prove(co)
    except AuditError:
        proof = prove(co, wide=True)
    cmp = same_as_api(proof, ans)
    cmp.append(("class_label_masks", True, label_check(ctx, co, ans), label_check(ctx, co, ans)))
    w = wild_inertia(co)
    d0 = d0_from_inertia(w["group"], proof["alpha"], proof["stable"])
    cert = ans.get("lower_and_upper") or {}
    return dict(prediction=ans, proof=proof, comparison=cmp, exact_pass=all(ok for *_, ok in cmp),
                wild_inertia=w["group"] or "none (potentially multiplicative)", inertia_data=w, d0=d0,
                predicted_cover=dict(witnesses=ans.get("witnesses"), gain_bounds=ans.get("gain_bounds"),
                                     objectives=cert.get("all_rank_objectives"),
                                     key_exclusions=cert.get("outside_quadratic_faces_excluded")))


STAGE1 = (("custody", stage_custody), ("replay", stage_replay), ("anticheat", stage_anticheat), ("engines", stage_engines),
          ("differential", stage_differential), ("exhaustion", stage_exhaustion), ("classes", stage_classes),
          ("spectrum", stage_spectrum), ("witnesses", stage_witnesses), ("inertia", stage_inertia))
# <<< FROZEN-CORE


# ---------------------------------------------------------------------------------------------
# 10. Stage 2: the two holdout equations, read from the strength ledger at run time.
#     Everything below was completed after the Stage-1 freeze; the proofs it calls are all in the core.
# ---------------------------------------------------------------------------------------------
CORE_SHA256 = "a86ef9b9642cc77bb9d629a83c8ca5f81470a119c0fb6ca7b9eec9fcb0df5f76"
HOLDOUT_SHA256 = "602083fb69234db96a6d4239e48d46089660c265d7398cf07c7185d4131c23e8"
REPORT_OUT_REL = "attacks/wave-18/fable_audit_p2_complete_and_blind_h1.md"
WIKI_GLOB = "*_fable52-w18-audit_p2-complete-and-blind-h1_*.md"


def core_digest(text=None):
    text = HERE.read_text() if text is None else text
    a = text.index("# >>> "+"FROZEN-CORE")
    b = text.index("# <<< "+"FROZEN-CORE")
    return hashlib.sha256(text[a:b].encode()).hexdigest()


HOLDOUT_LEDGER_BLOB = "aa7c098e0358a33185ebb12977d57525e4b7461b"     # the ledger as committed at the audited commit


def holdout_row():
    """The holdout row of the strength ledger at the audited commit.  The working-tree ledger no longer carries
    the equations (its row was replaced by the frozen-solver receipt), so the earlier revision is read from git."""
    blob = git_out("rev-parse", f"{AUDITED_COMMIT}:{LEDGER_REL}")
    need(blob is not None and blob.decode().strip() == HOLDOUT_LEDGER_BLOB, "ledger revision of the audited commit")
    raw = git_out("cat-file", "blob", HOLDOUT_LEDGER_BLOB)
    need(raw is not None, "the ledger revision holding the holdout row is not available from git")
    rows = [ln for ln in raw.decode().splitlines() if ln.startswith("| **`H"+"1`")]
    need(len(rows) == 1, "exactly one holdout row")
    return rows[0]


def load_holdout(with_annotations=False):
    """Parse the two short Weierstrass equations (and the ledger's own annotations) from the holdout row."""
    row = holdout_row()
    found = re.findall(r"`y\^2 = x\^3([^`]*)`\s*\(`\(([^`]*)\)`\)", row)
    need(len(found) == 2, "two equations with annotations in the holdout row")
    curves, notes = [], []
    for i, (tail, note) in enumerate(found):
        a = {"x^2": 0, "x": 0, "": 0}
        for sign, digits, mon in re.findall(r"([+-])\s*(\d+)?\s*(x\^2|x)?", tail):
            need(digits or mon, "empty term")
            a[mon] += (1 if sign == "+" else -1)*int(digits or 1)
        curves.append(("H1-"+"AB"[i], (0, a["x^2"], 0, a["x"], a[""])))
        kod, nu, f, sw = [t.strip() for t in note.split(",")]
        notes.append(dict(kodaira=kod, nu=int(nu), f=int(f), swan=int(sw)))
    full = "both `Phi = SL_2(F_3)`" in row
    return (curves, notes, full) if with_annotations else curves


def holdout_digest(curves):
    return hashlib.sha256(json.dumps([[n, [str(c) for c in co]] for n, co in curves]).encode()).hexdigest()


SCORED = ("kodaira", "v2_delta_min", "f_2", "Sw_2", "alpha_st", "Delta_wild", "alpha_2", "b_2", "b_3", "e", "a_V",
          "key", "key_weight", "D_log", "model", "basis", "class_label_masks")


def stage_holdout(ctx, corrupt=None, curves=None):
    need(sha256_file(SOLVER_PATH) == ctx.expect.get("solver", SOLVER_SHA256), "solver digest before the holdout replay")
    if curves is None:
        curves = load_holdout()
        need(len(curves) == 2 and holdout_digest(curves) == HOLDOUT_SHA256, "holdout rows differ from those scored")
    cards = []
    for name, co in curves:
        res = score_curve(ctx, co, (corrupt or {}).get(name))
        pred, proof = res["prediction"], res["proof"]
        if corrupt is None:
            # the command line of the unmodified file and its own replay check give the same certificate
            cli = subprocess.run([sys.executable, "-B", str(SOLVER_PATH), *[str(c) for c in co]],
                                 capture_output=True, text=True, timeout=300)
            need(cli.returncode == 0, f"frozen command line failed on {name}")
            need(json.dumps(json.loads(cli.stdout), sort_keys=True) == json.dumps(ctx.api(co), sort_keys=True),
                 f"command line and API disagree on {name}")
            need(ctx.A.verify_certificate(ctx.api(co)), f"frozen replay of {name}")
        names = [c[0] for c in res["comparison"]]
        need(all(k in names for k in SCORED if not (k in ("key", "key_weight", "model", "basis") and pred["cell"] == "semistable")),
             "a scored field is missing")
        cards.append(dict(
            name=name, exact_pass=res["exact_pass"],
            fields=[dict(field=f, predicted=p, proved=m, match=ok) for f, m, p, ok in res["comparison"]],
            predicted=dict(cell=pred["cell"], kodaira=pred["kodaira"], v2_delta_min=pred["delta_order"], f_2=pred["conductor"],
                           Sw_2=pred["swan"], alpha_st=pred["stable"], Delta_wild=pred["excess"], alpha_2=pred["alpha_2"],
                           b_2=pred["b_2"], b_3=pred["b_3"], e=pred["e"], a_V=pred["a_V"], D_log=pred["D_log"],
                           T=pred.get("T"), T_weight=pred.get("T_weight"), model=pred.get("model"), basis=pred.get("basis"),
                           witnesses=pred.get("witnesses"), gain_bounds=pred.get("gain_bounds"), frame=pred.get("frame"),
                           valuation=pred.get("valuation"), upper_proof=pred.get("upper_proof"),
                           precision_bits=pred.get("precision_bits"), cover=res["predicted_cover"],
                           lower=(pred.get("lower_and_upper") or {}).get("initial_quadratics"),
                           lower_gains=(pred.get("lower_and_upper") or {}).get("generator_gain_bounds")),
            prediction_sha256=hashlib.sha256(json.dumps(ctx.api(co), sort_keys=True).encode()).hexdigest(),
            proved=dict(kodaira=proof["kodaira"], v2_delta_min=proof["nu"], f_2=proof["f"], Sw_2=proof["swan"],
                        alpha_st=str(proof["stable"]), Delta_wild=str(proof["excess"]), alpha_2=str(proof["alpha"]),
                        b_2=str(proof["u"]), b_3=str(proof["v"]), key_weight=(None if proof["h"] is None else str(proof["h"])),
                        e=proof["e"], a_V=proof["a_V"], gains={k: str(x) for k, x in proof["gains"].items()},
                        upper_exclusions=proof["exclusions"], frame=list(proof["frame"]),
                        frame_orders=[None if c == 0 else vp(c) for c in proof["frame_coeffs"]],
                        v2_c4=proof["c4_order"], candidates_tried=proof["candidates_tried"]),
            wild_inertia=res["wild_inertia"], inertia_rank=res["inertia_data"].get("rank"),
            resolvent_orders=res["inertia_data"].get("vals"), d0=res["d0"]))
    score = sum(c["exact_pass"] for c in cards)
    need(sha256_file(SOLVER_PATH) == SOLVER_SHA256, "solver digest after the holdout replay")
    out = dict(score=score, headline=(f"{score}/2 EXACT PASS" if score == 2 else f"{score}/2"), cards=cards)
    if corrupt is None and [n for n, _ in curves] == ["H1-A", "H1-B"]:
        # the ledger's own annotations: (Kodaira, nu, f, Sw) per curve and the full inertia image SL_2(F_3),
        # i.e. quaternion wild inertia together with tame inertia of order three (3 does not divide nu)
        _, notes, full = load_holdout(with_annotations=True)
        checks = []
        for card, note in zip(cards, notes):
            p = card["proved"]
            ok = (p["kodaira"], p["v2_delta_min"], p["f_2"], p["Sw_2"]) == (note["kodaira"], note["nu"], note["f"], note["swan"])
            sl2 = card["wild_inertia"] == "Q8" and p["v2_delta_min"] % 3 != 0
            checks.append(dict(name=card["name"], tate_annotation_confirmed=ok, inertia_image_SL2F3=sl2,
                               odd_swan_conductor=p["Sw_2"] % 2 == 1, tame_order_three=p["v2_delta_min"] % 3 != 0,
                               alpha_above_stable=Fr(p["alpha_2"]) > Fr(p["alpha_st"])))
        out["ledger_annotations"] = dict(claims_full_image=full, checks=checks)
        out["ledger_row_revisions_identical"] = holdout_row_stability()
        out["solver_holdout_scan"] = solver_holdout_scan(curves)
    return out


def same_curve_over_q(a, b):
    """Isomorphic over Q: equal j-invariant and c6/c4 ratios differing by a rational square (conservative when c4 c6 = 0)."""
    (c4a, c6a, da), (c4b, c6b, db) = cinv(a), cinv(b)
    if da == 0 or db == 0 or c4a**3*db != c4b**3*da:
        return False
    if c4a*c6a == 0 or c4b*c6b == 0:
        return True
    q = Fr(c6a*c4b, c6b*c4a)
    return q > 0 and math.isqrt(q.numerator)**2 == q.numerator and math.isqrt(q.denominator)**2 == q.denominator


def integer_rows(obj, acc):
    if isinstance(obj, (tuple, list)):
        if len(obj) == 5 and all(isinstance(x, int) and not isinstance(x, bool) for x in obj):
            acc.append(tuple(obj))
        for x in obj:
            integer_rows(x, acc)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            integer_rows(k, acc)
            integer_rows(v, acc)
    return acc


def solver_holdout_scan(curves):
    """Possible only after unsealing: neither holdout curve, in any printed form or up to isomorphism over Q, occurs
    in the frozen solver or its companion report; the same test is recorded for the fixtures of this audit."""
    out = {}
    for rel in (SOLVER_REL, REPORT_REL):
        squeezed = re.sub(r"\s+", "", (ROOT/rel).read_text())
        out["printed_forms_in_"+Path(rel).name] = sum(squeezed.count(f) for _, co in curves for f in holdout_text_forms(co))
    rows = []
    for node in ast.walk(ast.parse(SOLVER_PATH.read_text())):
        if isinstance(node, (ast.Tuple, ast.List)) and len(node.elts) == 5:
            try:
                vals = [ast.literal_eval(e) for e in node.elts]
            except (ValueError, SyntaxError):
                continue
            if all(isinstance(v, int) and not isinstance(v, bool) for v in vals):
                rows.append(tuple(vals))
    out["solver_integer_rows"] = len(rows)
    out["solver_rows_isomorphic_to_a_holdout_curve"] = sum(same_curve_over_q(r, co) for r in rows for _, co in curves)
    need(same_curve_over_q((0, 0, 0, 1, 1), (0, 0, 0, 16, 64)) and not same_curve_over_q((0, 0, 0, 1, 1), (0, 0, 0, 4, 8))
         and same_curve_over_q(curves[0][1], trans(curves[0][1], 5, 3, 7)), "isomorphism test control")
    need(out["printed_forms_in_"+Path(SOLVER_REL).name] == 0 and out["printed_forms_in_"+Path(REPORT_REL).name] == 0
         and out["solver_rows_isomorphic_to_a_holdout_curve"] == 0, "a holdout curve occurs in the frozen solver or its report")
    own = integer_rows([WITNESSES, PUBLISHED_ROWS, BENCHMARKS, CENSUS_PAIRS, KNOWN_CONDUCTORS], [])
    out["audit_fixture_rows"] = len(own)
    out["audit_fixtures_isomorphic_to_a_holdout_curve"] = sum(same_curve_over_q(r, co) for r in own for _, co in curves)
    return out


def holdout_row_stability():
    """The two equations in every committed ledger revision that carries them (fixed before the solver was written)."""
    log = git_out("log", "--format=%H %cI", "--", LEDGER_REL)
    need(log is not None, "ledger history")
    want = sorted(re.findall(r"`y\^2 = x\^3[^`]*`", holdout_row()))
    seen = []
    for line in log.decode().splitlines():
        commit, when = line.split()
        raw = git_out("show", f"{commit}:{LEDGER_REL}")
        rows = [ln for ln in raw.decode().splitlines() if ln.startswith("| **`H"+"1`")] if raw else []
        eqs = sorted(re.findall(r"`y\^2 = x\^3[^`]*`", rows[0])) if rows else []
        seen.append(dict(commit=commit[:7], committed=when, carries_equations=bool(eqs), same=(eqs == want) if eqs else None))
    need(all(s["same"] for s in seen if s["carries_equations"]), "the holdout equations changed between ledger revisions")
    return seen


def d0_law_algebra(drop=False):
    """Spot-check of the algebra in the quaternion theorem for the stabilization dimension (commit 635b263).
    Over F_4 the substitutions X -> X+c^2, Y -> Y+cX+b with b^2+b = c^6 preserve Y^2+Y = X^3 and form Q_8.
    On the line Y = kX+b0 through two points they act by k -> k+c, b0 -> b0+b+k c^2+c^3; with h = b0+k^3 the
    functions U = k^4+k and V = k^6+h^2+h are invariant and h k^3 has trace 1.  Added after the Stage-1 freeze;
    it uses no holdout data and does not change a Stage-1 verdict."""
    def fm(a, b):                                   # F_4 = {0, 1, w, w+1} coded 0..3, addition is XOR
        return 0 if a == 0 or b == 0 else (1, 2, 3)[(a+b-2) % 3]

    def padd(*ps):
        r = {}
        for q in ps:
            for m, c in q.items():
                r[m] = r.get(m, 0) ^ c
        return {m: c for m, c in r.items() if c}

    def pmul(p, q):
        r = {}
        for a, c in p.items():
            for b, e in q.items():
                m = tuple(i+j for i, j in zip(a, b))
                r[m] = r.get(m, 0) ^ fm(c, e)
        return {m: c for m, c in r.items() if c}

    def ppow(p, n):
        r = {(0, 0, 0): 1}
        for _ in range(n):
            r = pmul(r, p)
        return r

    def const(c):
        return {(0, 0, 0): c} if c else {}
    v0, v1, v2 = {(1, 0, 0): 1}, {(0, 1, 0): 1}, {(0, 0, 1): 1}
    group = [(c, b) for c in range(4) for b in range(4) if fm(b, b) ^ b == (1 if c else 0)]      # c^6 = 1 for c != 0
    need(len(group) == 8, "eight substitutions")

    def compose(g1, g2):
        return (g1[0] ^ g2[0], g1[1] ^ g2[1] ^ fm(g1[0], fm(g2[0], g2[0])))

    def order(g):
        n, x = 1, g
        while x != (0, 0):
            x, n = compose(x, g), n+1
        return n
    need(all(compose(a, b) in group for a in group for b in group), "closure")
    orders = sorted(order(g) for g in group)
    need(orders == [1, 2, 4, 4, 4, 4, 4, 4] and any(compose(a, b) != compose(b, a) for a in group for b in group),
         "the group is not quaternion")
    for c, b in group:
        c2, c3 = fm(c, c), fm(c, fm(c, c))
        # (1) the curve: variables (X, Y, -)
        X, Y = padd(v0, const(c2)), padd(v1, pmul(const(c), v0), const(b))
        need(padd(ppow(Y, 2), Y, ppow(X, 3)) == padd(ppow(v1, 2), v1, ppow(v0, 3)), "substitution does not preserve the curve")
        # (2) the line: variables (X, k, b0); the image of (X, kX+b0) lies on Y' = k'X'+b0' and composition agrees
        k1, b1 = padd(v1, const(c)), padd(v2, const(b), pmul(const(c2), v1), const(c3))
        need(padd(pmul(v1, v0), v2, pmul(const(c), v0), const(b)) == padd(pmul(k1, padd(v0, const(c2))), b1), "line image")
    tr = {}
    for c, b in group:
        # (3) invariants and trace: variables (k, h, -), b0 = h+k^3
        c2, c3 = fm(c, c), fm(c, fm(c, c))
        k, h = v0, v1
        k1 = padd(k, const(c))
        b01 = padd(h, ppow(k, 3), const(b), pmul(const(c2), k), const(c3))
        h1 = padd(b01, ppow(k1, 3))
        U, U1 = padd(ppow(k, 4), k), padd(ppow(k1, 4), k1)
        V = padd(ppow(k, 6), ppow(h, 2), {} if drop else h)
        V1 = padd(ppow(k1, 6), ppow(h1, 2), {} if drop else h1)
        need(U == U1 and V == V1, "an invariant parameter is moved by the group")
        tr = padd(tr, pmul(h1, ppow(k1, 3)))
    need(tr == {(0, 0, 0): 1}, "trace of h k^3 is not one")
    need(all((4+6+3*(d-2))-(6+4*(d-2)) == 6-d for d in range(2, 9)), "pole-weight count")
    return dict(group_order=8, element_orders=orders, nonabelian=True, invariants=["k^4+k", "k^6+h^2+h"], trace_of_h_k3=1,
                jacobian_pole_weight="6-d")


def forbidden_patterns():
    return ["/Us"+"ers/", "/Vol"+"umes/", "/t"+"mp/", "/.v"+"ol/", "sand"+"box:", "art"+"us@", "lyt"+"iq", "perc"+"ivio",
            "oper"+"ator@"]


def privacy_hits(text):
    low = text.lower()
    return {p: low.count(p.lower()) for p in forbidden_patterns() if p.lower() in low}


def holdout_text_forms(co):
    body = ",".join(str(c) for c in co)
    forms = {"("+body+")", "["+body+"]"}
    if co[0] == 0 and co[2] == 0:
        def term(c, mon):
            if c == 0:
                return ""
            mag = "" if abs(c) == 1 and mon else str(abs(c))
            return ("+" if c > 0 else "-")+mag+mon
        for cube in ("x^3", "x^{3}", "x**3", "x\u00b3"):
            for star in ("", "*"):
                sq = {"x^3": "x^2", "x^{3}": "x^{2}", "x**3": "x**2", "x\u00b3": "x\u00b2"}[cube]
                tail = term(co[1], (star if abs(co[1]) != 1 else "")+sq)+term(co[3], (star if abs(co[3]) != 1 else "")+"x")+term(co[4], "")
                if len(tail) >= 3:
                    forms.add(cube+tail)
    return forms


def stage_privacy(ctx, curves=None):
    files = [HERE, ROOT/REPORT_OUT_REL]+sorted((ROOT/"wiki/inbox").glob(WIKI_GLOB))
    out = {}
    for path in files:
        if not path.exists():
            out[path.name] = "absent"
            continue
        text = path.read_text()
        hits = privacy_hits(text)
        need(not hits, f"privacy pattern in {path.name}: {hits}")
        leaks = 0
        if curves:
            squeezed = re.sub(r"\s+", "", text)
            if path == HERE:                         # the frozen core predates the unsealing and is exempt
                a, b = text.index("# >>> "+"FROZEN-CORE"), text.index("# <<< "+"FROZEN-CORE")
                squeezed = re.sub(r"\s+", "", text[:a]+text[b:])
            for _, co in curves:
                leaks += sum(squeezed.count(form) for form in holdout_text_forms(co))
            need(leaks == 0, f"a holdout equation is written out in {path.name}")
        out[path.name] = dict(bytes=len(text.encode()), privacy_hits=0, holdout_equations_written=leaks)
    need(privacy_hits("see "+forbidden_patterns()[0]+"x and "+forbidden_patterns()[7]), "privacy scanner control")
    return out


def selftest(ctx, with_holdout=True):
    """Mutation controls: every corrupted input, claim or prediction must be rejected."""
    A = ctx.A
    rejected = collections.Counter()

    def must_fail(tag, fn):
        try:
            fn()
        except AuditError:
            rejected[tag] += 1
            return
        raise AuditError(f"mutation survived: {tag}")
    # custody
    for name in ("solver", "report", "archive", "manifest"):
        ctx.expect = {name: "0"*64}
        must_fail("custody digest", lambda: stage_custody(ctx))
    ctx.expect = {}
    # anti-cheat: planted lookup tables and markers in a copy of the solver source
    src = SOLVER_PATH.read_text()
    must_fail("planted answer table", lambda: static_solver_checks(
        src+"\nTABLE = {(0,0,0,-1,0):'7/8', (0,0,0,2,2):'7/8', (0,0,2,6,0):'1/2', (0,0,8,24,0):'11/8', (1,1,1,1,1):'0'}\n"))
    must_fail("planted equation row", lambda: static_solver_checks(src+"\nEXTRA = [(0, 0, 1, -1, 0)]\n"))
    must_fail("planted file read", lambda: static_solver_checks(
        src.replace("def choose(kind, a):", "def choose(kind, a):\n    Path('x').read_text()", 1)))
    must_fail("planted marker", lambda: static_solver_checks(src+"\n# hold"+"out rows\n"))
    # spectrum
    must_fail("spectrum value removed", lambda: stage_spectrum(ctx, claimed=tuple(x for x in SPECTRUM if x != "-1/4")))
    must_fail("spectrum value added", lambda: stage_spectrum(ctx, claimed=SPECTRUM+("1/6",)))
    must_fail("spectrum value altered", lambda: stage_spectrum(ctx, claimed=tuple("1/9" if x == "1/8" else x for x in SPECTRUM)))
    # class claims: every scalar of every class moved by 1/24 in both directions
    step = Fr(1, 24)
    for c in A.CELLS:
        for field in ("alpha", "u", "v")+(("h",) if c.key is not None else ()):
            base = c.key if field == "h" else getattr(c, field)
            for sign in (1, -1):
                must_fail("class claim", lambda: class_certificate(c, **{field: base+sign*step}))
    # a class removed from the frozen table, a mask relaxed, a wrong translation law in the induction
    must_fail("class removed", lambda: enumerate_boxes(A, 4, cells=lambda kind: [c for c in A.candidates(kind) if c.label != "II-qH"]))
    relaxed = dict(cell_masks(ctx.cells["I0-deep"]), q=(3, False))
    must_fail("mask relaxed", lambda: class_lower(relaxed, False, Fr(7, 6), Fr(4, 3), Fr(3, 2)))
    must_fail("translation law", lambda: tail_induction(lambda a, r, s, t: trans(a, r, s, t+1)))
    must_fail("key omitted", lambda: upper_closed({k: v for k, v in cell_masks(ctx.cells["III-l1"]).items()}, True,
                                                  ctx.cells["III-l1"].alpha, ctx.cells["III-l1"].u, ctx.cells["III-l1"].v,
                                                  ctx.cells["III-l1"].key, None, omit=("H",)))
    # prover: corrupted claims on witnesses of the extreme spectrum values
    for co, field in (((0, 0, 0, -1, 0), "alpha"), ((0, 2, 0, 64, 0), "alpha"), ((0, 0, 8, 8, 0), "v"), ((0, 2, 32, 0, 0), "u")):
        good = prove(co)
        for sign in (1, -1):
            must_fail("witness claim", lambda: prove(co, claim={field: good[field]+sign*step}))
    # privacy scanner and core digest
    need(privacy_hits("x"+forbidden_patterns()[1]+"y") and not privacy_hits("attacks/checks and wiki/inbox"), "privacy scanner")
    rejected["privacy token"] += 1
    text = HERE.read_text()
    need(core_digest(text.replace("def vp(x, p=2):", "def vp(x, p=3):", 1)) != core_digest(text), "core digest control")
    rejected["core digest"] += 1
    must_fail("stabilization algebra", lambda: d0_law_algebra(drop=True))
    if with_holdout:
        curves = load_holdout()
        base = stage_holdout(ctx, corrupt={}, curves=curves)
        need(base["score"] == ctx.results["holdout"]["score"], "holdout replay")
        tweak = {"kodaira": lambda x: "IV" if x != "IV" else "II", "delta_order": lambda x: x+1, "conductor": lambda x: x+1,
                 "swan": lambda x: x+1, "stable": lambda x: str(Fr(x)+step), "excess": lambda x: str(Fr(x)+step),
                 "alpha_2": lambda x: str(Fr(x)+step), "b_2": lambda x: str(Fr(x)+step), "b_3": lambda x: str(Fr(x)-step),
                 "e": lambda x: 2*x, "a_V": lambda x: x+1, "D_log": lambda x: x+"x", "cell": lambda x: "IV" if x != "IV" else "IV*"}
        for name, co in curves:
            pred = ctx.api(co)
            for field, f in tweak.items():
                out = stage_holdout(ctx, corrupt={name: {field: f(pred[field])}}, curves=[(name, co)])
                need(out["score"] == 0 and not out["cards"][0]["exact_pass"],
                     f"corrupted prediction {field} of {name} was not detected")
                rejected["holdout prediction"] += 1
            good = prove(co)
            for field in ("alpha", "u", "v")+(("h",) if good["h"] is not None else ()):
                for sign in (1, -1):
                    must_fail("holdout proved value", lambda: prove(co, claim={field: good[field]+sign*step}))
    return dict(rejected=dict(rejected), total=sum(rejected.values()))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--selftest", action="store_true", help="add the mutation controls")
    ap.add_argument("--deep", action="store_true", help="heavier exhaustive settings")
    ap.add_argument("--stage1-only", action="store_true", help="classification audit only; the ledger is not opened")
    ap.add_argument("--json", metavar="FILE", help="write the complete result record to FILE")
    args = ap.parse_args()
    t_all = time.perf_counter()
    ctx = Ctx(deep=args.deep)
    timings, status = {}, {}
    digest = core_digest()
    core_ok = CORE_SHA256.startswith("@") or digest == CORE_SHA256
    status["frozen_core"] = dict(sha256=digest, matches_recorded=(None if CORE_SHA256.startswith("@") else core_ok))
    failures = [] if core_ok else ["frozen core digest"]

    def run(name, fn):
        t0 = time.perf_counter()
        try:
            ctx.results[name] = fn()
            status[name] = "PASS"
        except AuditError as e:
            status[name] = f"FAIL: {e}"
            failures.append(name)
        timings[name] = round(time.perf_counter()-t0, 3)
    for name, fn in STAGE1:
        run(name, lambda fn=fn: fn(ctx))
    run("d0_law_algebra", d0_law_algebra)
    curves = None
    if not args.stage1_only:
        run("holdout", lambda: stage_holdout(ctx))
        if "holdout" in ctx.results:
            curves = load_holdout()
    run("privacy", lambda: stage_privacy(ctx, curves))
    if args.selftest:
        run("selftest", lambda: selftest(ctx, with_holdout=not args.stage1_only))
    record = dict(status=status, timings_seconds=timings, results=ctx.results)
    summary = dict(status=status, timings_seconds=timings)
    for name in ("exhaustion", "classes", "spectrum", "witnesses", "inertia", "differential"):
        if name in ctx.results:
            r = ctx.results[name]
            summary[name] = {k: v for k, v in r.items() if k not in ("per_class", "table", "proofs", "groups_by_class", "arrangement", "by_value")}
    if "selftest" in ctx.results:
        summary["selftest"] = ctx.results["selftest"]
    if "holdout" in ctx.results:
        h = ctx.results["holdout"]
        summary["holdout"] = dict(headline=h["headline"], cards=[dict(
            name=c["name"], exact_pass=c["exact_pass"], predicted={k: c["predicted"][k] for k in (
                "cell", "kodaira", "v2_delta_min", "f_2", "Sw_2", "alpha_st", "Delta_wild", "alpha_2", "b_2", "b_3", "e", "a_V",
                "D_log", "T", "T_weight")}, proved=c["proved"], mismatches=[f for f in c["fields"] if not f["match"]],
            wild_inertia=c["wild_inertia"], d0=c["d0"], prediction_sha256=c["prediction_sha256"]) for c in h["cards"]],
            ledger_annotations=h.get("ledger_annotations"), ledger_row_revisions=h.get("ledger_row_revisions_identical"),
            solver_holdout_scan=h.get("solver_holdout_scan"))
    # the digest covers the mathematical record only: custody (moving head), file sizes and the ledger history are left out
    hashed = {k: v for k, v in ctx.results.items() if k not in ("custody", "privacy")}
    if "holdout" in hashed:
        hashed["holdout"] = {k: v for k, v in hashed["holdout"].items() if k != "ledger_row_revisions_identical"}
    stable = json.dumps(hashed, sort_keys=True, default=str)
    summary["result_sha256"] = hashlib.sha256(stable.encode()).hexdigest()
    summary["total_seconds"] = round(time.perf_counter()-t_all, 2)
    summary["verdict"] = "ALL STAGES PASS" if not failures else "FAILED: "+", ".join(failures)
    if args.json:
        Path(args.json).write_text(json.dumps(record, indent=1, default=str))
    print(json.dumps(summary, indent=1, default=str))
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
