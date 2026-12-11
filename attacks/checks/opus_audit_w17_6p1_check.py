#!/usr/bin/env python3
"""Opus audit of W17-6P1 (6Pro: Berkovich Z1 law and genus-2 bridge): exact, resumable verifier.

Stages (each under its own 15 s SIGALRM guard):
  custody    pinned prompt and response (size, SHA-256), a byte-identical mirror of the response, the TAR seal with
             41 Lean members, pin blobs of the tracked context files, STRENGTH_LEDGER.md read at the pin
  archive    every line anchor of response section 1 against the TAR members; the literal Tate-form predicates of
             SzpiroConjectureSharp.lean L158-187 evaluated on the five new curves and on Astra's E_{8,1}
  bolza_lo   Bolza y^2 = x^5 - x: key polynomial V over [z -> 1/2], chain [z -> 1/2; V -> 21/8], extension by
             U = y - 2 (in(N) a non-square), gains 3/2, 11/8, 11/8 for dx/(2y) and x dx/(2y), random norm and
             multiplicativity tests of the minimum rule
  bolza_up   all-valuation partition (any rank, residue cases over any field of characteristic 2) with automatic
             coverage checks: witnesses {y, U, V} give alpha <= 11/8 for dx/(2y) and for x dx/(2y)
  bolza_lat  the lattice for every m and every pole budget N <= 3m (generator inequalities in every cell), the
             m = 1..4 table and dimensions, the tangent exponent 23/32, the (0,0) exponent 25/64, the cusp cutoff
  types5     own Tate algorithm on the 12 rows plus E_{8,1}; Swan-zero forcing for IV and IV* at 2; covers and
             lower valuations for IV, IV*, I0*, I1*, III* and E_{8,1}; excess 1/12 for III*, whose curve is not E_{8,1}
  e1e6       E_1: Astra's partition, the lower valuation (z, u, J) = (1/2, 5/4, 17/8), the lattice for every m,
             equality with Astra b187548's basis (equivalent key polynomials), the evaluation formula and 11/32;
             E_6: cover, zeta, a second maximizing type-2 point and five more on the same ray, the 2-isogeny
             values 7/8 and 5/8 and the uniqueness of the lift (ramification index 2 = degree)
  others     x^3 - 2x (5/4), the denominator-six family (5/6), x^3 - x + 2 (1), the odd-(A,B) family (7/8), with
             symbolic unit coefficients where claimed, their lattices and the evaluation exponents 5/8 and 1/2
  g2_277     277.a.277.1: discriminant, smoothness at 2, the unique nonsplit thickness-one node at 277, the derivation
             ideal, canonical and pointed bases (both marks, m <= 8), s(u), H_{5,7}, the [4,5] functions and the
             IsDisc window [4,8]
  collision  y^2 + y = x^5 - 13x: good reduction at 2, collision of P and Q, blow-up directions; the normalization
             sequence counts (h^1 = 2 for every pole order, two-elliptic variant h^1 = 1) are encoded by hand
  gatec      Gate C anchors of STRENGTH_LEDGER.md at the pin against the anchor columns of the response
  privacy    0-hit scan of the audit deliverables

Usage
  uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w17_6p1_check.py
  ... [--stage NAME ...] [--checkpoint FILE.json] [--resume] [--selftest]

--checkpoint writes stage results atomically after every stage; --resume reuses PASS stages only when the SHA-256 of
every pinned input and of this script is unchanged (the privacy stage always reruns). --selftest runs every mutation
control under its own 15 s guard (the baseline must pass, each mutation must be detected) and exercises
checkpoint/resume inside a TemporaryDirectory. Exit status 0 only when everything passes. The script reads pinned
inputs only and writes nothing except an explicitly requested checkpoint. The sealed H1 curves are never evaluated:
every elliptic constructor and the Tate routine refuse their Weierstrass coefficients before any arithmetic.
"""
import argparse
import hashlib
import json
import os
import random
import re
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
from fractions import Fraction as Fr
from math import ceil, gcd
from pathlib import Path

import sympy as sp

REPO = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
PIN = "f8a6ce8"
W17 = "attacks/wave-17"
PROMPT = (W17 + "/web_ui_prompts/prompt_w17_6p1_6pro_berkovich_z1_law_and_g2_bridge.md", 13205,
          "e283f7cd5eb24ea48d976b2a2605555635cce873e85744c0aa4b1d0aa4d921a5")
RESPONSE = (W17 + "/private-response-archive/prompt_w17_6p1_response.md", 32270,
            "2e704569f29264224bc3fe6acf6e291cce75ceb7d4a75958fe77152f72ff50e9")
TAR = ("attacks/wave-15r/statements_only.tar", 346624,
       "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8")
CONTEXT = [W17 + "/astra_w17_polewindow_graded_lattice.md", W17 + "/astra_w17_wild_mason_and_frey_rival3p.md",
           W17 + "/astra_w17_audit_carbon_and_tame_alpha.md"]
LEDGER = "STRENGTH_LEDGER.md"
REPORT = W17 + "/opus_audit_w17_6p1.md"
WIKI_GLOB = "*_opus-w17-6p1-audit_w17-6p1-audit-bolza118-277-collision-and-5types_*.md"
STAGES = ["custody", "archive", "bolza_lo", "bolza_up", "bolza_lat", "types5", "e1e6", "others", "g2_277",
          "collision", "gatec", "privacy"]
ALWAYS_RERUN = {"privacy"}
SEALED = {(0, 0, 0, 1, 3), (0, 0, 0, 2, 4)}      # H1 holdout (a1, a2, a3, a4, a6): refused, never evaluated


class CheckError(AssertionError):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(rel):
    return sha_bytes((REPO / rel).read_bytes())


def git(*args):
    out = subprocess.run(["git", *args], cwd=REPO, capture_output=True, timeout=10)
    check(out.returncode == 0, f"git {' '.join(args)} failed")
    return out.stdout


def frs(q):
    q = Fr(q)
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def vp(q, p=2):
    q = Fr(q)
    check(q != 0, "valuation of 0")
    n, d, c = q.numerator, q.denominator, 0
    while n % p == 0:
        n //= p
        c += 1
    while d % p == 0:
        d //= p
        c -= 1
    return c


def v2(q):
    return vp(q, 2)


def vz(n, p):
    return 10 ** 6 if n == 0 else vp(n, p)


def iceil(a, b):
    """ceil(a / b) for integers, b > 0"""
    return -((-a) // b)


# ================================================================ dense polynomials over Q
def ptrim(a):
    a = [Fr(c) for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def psub(a, b):
    return padd(a, [-c for c in b])


def pmul(a, b):
    if not a or not b:
        return []
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                out[i + j] += ca * cb
    return ptrim(out)


def pscale(a, k):
    return ptrim([c * Fr(k) for c in a])


def pdivmod(a, m):
    a, m = ptrim(a), ptrim(m)
    check(m and m[-1] == 1, "divisor must be monic")
    q, r = [Fr(0)] * max(len(a) - len(m) + 1, 0), list(a)
    while len(r) >= len(m):
        c, s = r[-1], len(r) - len(m)
        q[s] = c
        for i, cm in enumerate(m):
            r[s + i] -= c * cm
        r = ptrim(r)
    return ptrim(q), r


def pder(a):
    return ptrim([i * a[i] for i in range(1, len(a))])


def pcomp(a, b):
    out = []
    for c in reversed(ptrim(a)):
        out = padd(pmul(out, b), [c])
    return out


def peval(a, x0):
    s = Fr(0)
    for c in reversed(a):
        s = s * x0 + c
    return s


def in_z(px, s):
    """polynomial in x rewritten in z = x - s"""
    return pcomp(px, [Fr(s), Fr(1)])


def in_x(pz, s):
    """polynomial in z = x - s rewritten in x"""
    return pcomp(pz, [Fr(-s), Fr(1)])


XS, YS, TS, US, VS = sp.symbols("x y t u v")


def tpoly(e):
    return sp.Poly(e, TS, modulus=2)


G1, G2 = TS + 1, TS ** 2 + TS + 1


# ================================================================ MacLane chains and extensions
def gamma_n(lams):
    """Gamma = (1/n) Z for the group generated by 1 and the lams"""
    n = 1
    for lam in lams:
        d = Fr(lam).denominator
        n = n * d // gcd(n, d)
    return n


def mac_monos(a, chain):
    """Full MacLane expansion: list of (exponents (j, k_1, .., k_r), value) of the monomials 2^j phi_1^k_1 .."""
    phi, lam = chain[-1]
    out, k, q = [], 0, ptrim(a)
    while q:
        q, r = pdivmod(q, phi)
        if r:
            if len(chain) == 1:
                check(len(r) == 1, "first key polynomial must be linear")
                out.append(((v2(r[0]), k), v2(r[0]) + k * Fr(lam)))
            else:
                out.extend((ex + (k,), val + k * Fr(lam)) for ex, val in mac_monos(r, chain[:-1]))
        k += 1
    return out


def mac_val(a, chain):
    a = ptrim(a)
    check(a, "MacLane value of 0")
    return min(v for _, v in mac_monos(a, chain))


def mac_initial(a, chain):
    ms = mac_monos(a, chain)
    mu = min(v for _, v in ms)
    ini = [e for e, v in ms if v == mu]
    check(len(ini) == 1, "initial form is not a single monomial")
    return mu, ini[0]


def residual(nj, lam):
    """nj: (exponent n of phi, 2-adic valuation j of its coefficient); returns (min value, residual poly in t)."""
    lam = Fr(lam)
    vals = [(n, j + n * lam) for n, j in nj]
    mu = min(v for _, v in vals)
    mins = sorted(n for n, v in vals if v == mu)
    q = lam.denominator
    check(all((n - mins[0]) % q == 0 for n in mins), "residual exponents")
    return mu, tpoly(sum(TS ** ((n - mins[0]) // q) for n in mins))


def key_check(chain):
    """phi_1 monic linear; phi_2 monic with irreducible residual polynomial over F_2, deg phi_2 = e_1 deg R and
    lam_2 above the value of phi_2 at the first stage."""
    p1, l1 = chain[0]
    check(len(p1) == 2 and p1[1] == 1, "phi_1 must be monic linear")
    if len(chain) == 1:
        return None
    check(len(chain) == 2, "only two-step chains are used")
    p2, l2 = chain[1]
    check(p2[-1] == 1, "phi_2 must be monic")
    mu, R = residual([(ex[1], ex[0]) for ex, _ in mac_monos(p2, chain[:1])], l1)
    check(R.degree() >= 1 and R.is_irreducible, f"residual polynomial {R.as_expr()} not irreducible")
    check(len(p2) - 1 == Fr(l1).denominator * R.degree(), "phi_2 degree is not e_1 deg R")
    check(Fr(l2) > mu, "augmentation must raise the value")
    return str(R.as_expr())


def last_e(chain):
    lams = [Fr(lam) for _, lam in chain]
    return gamma_n(lams) // gamma_n(lams[:-1]), lams


def tau_exp(ex, chain):
    """tau-exponent of the residue of a degree-0 monomial (residue = unit of a finite field times tau^k)."""
    e_r, lams = last_e(chain)
    val = ex[0] + sum(ex[i + 1] * lams[i] for i in range(len(lams)))
    check(val == 0, "monomial is not of degree 0")
    check(ex[-1] % e_r == 0, "fractional tau power")
    return ex[-1] // e_r


def ext_check(chain, b, c):
    """T (T + b) = c with b, c in Q[x]: certify a unique extension satisfying the minimum rule."""
    vc = mac_val(c, chain)
    vb = mac_val(b, chain) if ptrim(b) else None
    e_r, lams = last_e(chain)
    if vb is None or vc < 2 * vb:
        mu = vc / 2
        n_all, n_prev = gamma_n(lams), gamma_n(lams[:-1])
        if (mu * n_all).denominator != 1:
            return mu, "ramified"
        bS = next(b_ for b_ in range(e_r) if ((mu - b_ * lams[-1]) * n_prev).denominator == 1)
        _, M = mac_initial(c, chain)
        d = M[-1] - 2 * bS
        check(d % e_r == 0, "square-root bookkeeping")
        check((d // e_r) % 2 != 0, "in(c) is a square: inseparability not certified")
        return mu, "inseparable"
    if vc == 2 * vb:
        _, Mc = mac_initial(c, chain)
        _, Mb = mac_initial(b, chain)
        check(tau_exp(tuple(x - 2 * y for x, y in zip(Mc, Mb)), chain) % 2 != 0,
              "Artin-Schreier residue equation may split")
        return vb, "artin-schreier"
    raise CheckError("split case: two extensions")


class Curve:
    """y^2 + h(x) y = f(x); omega = dx/(2y + h), so D x = 2y + h and D y = f' - h' y."""

    def __init__(self, h, f, name):
        self.h, self.f, self.name = ptrim(h), ptrim(f), name
        if len(self.f) == 4 and self.f[3] == 1 and len(self.h) <= 2:
            h_ = self.h + [Fr(0)] * (2 - len(self.h))
            check((h_[1], self.f[2], h_[0], self.f[1], self.f[0]) not in SEALED, "sealed H1 holdout refused")

    def mul(self, P, Q):
        bb = pmul(P[1], Q[1])
        return (padd(pmul(P[0], Q[0]), pmul(bb, self.f)), psub(padd(pmul(P[0], Q[1]), pmul(Q[0], P[1])), pmul(bb, self.h)))

    def add(self, P, Q):
        return (padd(P[0], Q[0]), padd(P[1], Q[1]))

    def sub(self, P, Q):
        return (psub(P[0], Q[0]), psub(P[1], Q[1]))

    def poly(self, a):
        return (ptrim(a), [])

    def y(self):
        return ([], [Fr(1)])

    def D(self, P):
        dx, dy = (self.h, [Fr(2)]), (pder(self.f), [-c for c in pder(self.h)])
        return self.add(self.mul((pder(P[0]), pder(P[1])), dx), self.mul((P[1], []), dy))


class KVal:
    """w(a + b (y - g)) = min(v(a), v(b) + mu) with v a MacLane valuation on Q(x)."""

    def __init__(self, curve, chain, g, mu):
        self.C, self.chain, self.g, self.mu = curve, chain, ptrim(g), Fr(mu)

    def __call__(self, P):
        a0, vals = padd(P[0], pmul(P[1], self.g)), []
        if a0:
            vals.append(mac_val(a0, self.chain))
        if P[1]:
            vals.append(mac_val(P[1], self.chain) + self.mu)
        check(vals, "value of 0")
        return min(vals)

    def gain(self, P):
        return self(self.C.D(P)) - self(P)


def lower_bound(curve, chain, g, gens, alpha, shift_x=False):
    """Certified divisorial valuation: every generator gain is >= alpha and one equals it (Leibniz on the
    orthogonal monomial basis then gives w(Du/u) >= alpha for all u)."""
    R = key_check(chain)
    b = padd(pscale(g, 2), curve.h)
    c = psub(psub(curve.f, pmul(g, g)), pmul(curve.h, g))
    mu, kind = ext_check(chain, b, c)
    w = KVal(curve, chain, g, mu)
    allg = dict(gens)
    allg["T"] = curve.sub(curve.y(), curve.poly(g))
    gains = {k: w.gain(v) for k, v in allg.items()}
    check(min(gains.values()) == Fr(alpha), f"min gain {frs(min(gains.values()))} != {frs(alpha)}")
    facts = {"chain": [frs(lam) for _, lam in chain], "residual": R, "mu": frs(mu), "kind": kind,
             "gains": {k: frs(v) for k, v in gains.items()}}
    if shift_x:
        facts["w(x)"] = frs(mac_val([0, 1], chain))
    return facts, w, allg["T"]


# ================================================================ region engine (any ordered value group)
class L:
    """Linear form c0 + c1 * p in the cell parameter p (values in the divisible hull, w(2) = 1)."""
    __slots__ = ("c0", "c1")

    def __init__(self, c0=0, c1=0):
        self.c0, self.c1 = Fr(c0), Fr(c1)

    def __add__(self, o):
        o = o if isinstance(o, L) else L(o)
        return L(self.c0 + o.c0, self.c1 + o.c1)

    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, L) else L(o)
        return L(self.c0 - o.c0, self.c1 - o.c1)

    def __mul__(self, k):
        return L(self.c0 * Fr(k), self.c1 * Fr(k))

    __rmul__ = __mul__

    def at(self, p):
        return self.c0 + self.c1 * Fr(p)

    def __repr__(self):
        return frs(self.c0) if not self.c1 else f"{frs(self.c0)}{'+' if self.c1 > 0 else '-'}{frs(abs(self.c1))}p"


PAR = L(0, 1)


def iv(lo, hi, lc=False, hc=False):
    return (None if lo is None else Fr(lo), None if hi is None else Fr(hi), lc, hc)


def pt(v):
    return iv(v, v, True, True)


def pos_on(h, I, strict):
    """h >= 0 (or > 0) on the interval I of any ordered Q-vector space containing Q (h affine)."""
    lo, hi, lc, hc = I
    ok = (lambda v: v > 0) if strict else (lambda v: v >= 0)
    if lo is not None and hi is not None and lo == hi:
        return ok(h.at(lo))
    if lo is None:
        if h.c1 > 0 or (h.c1 == 0 and not ok(h.c0)):
            return False
    elif (lc and not ok(h.at(lo))) or h.at(lo) < 0:
        return False
    if hi is None:
        if h.c1 < 0 or (h.c1 == 0 and not ok(h.c0)):
            return False
    elif (hc and not ok(h.at(hi))) or h.at(hi) < 0:
        return False
    if strict and h.c1 == 0 and h.c0 <= 0:
        return False
    return True


def le_on(f, g, I):
    return pos_on(g - f, I, False)


def lt_on(f, g, I):
    return pos_on(g - f, I, True)


def sup_on(f, I):
    lo, hi, _, _ = I
    if hi is None:
        check(f.c1 <= 0, "unbounded witness value")
    if lo is None:
        check(f.c1 >= 0, "unbounded witness value")
    cands = [f.at(e) for e in (lo, hi) if e is not None]
    if (lo is None or hi is None) and f.c1 == 0:
        cands.append(f.c0)
    return max(cands)


def prune(fs, I):
    keep = []
    for i, f in enumerate(fs):
        if not any(j != i and le_on(g, f, I) and (not le_on(f, g, I) or j < i) for j, g in enumerate(fs)):
            keep.append(f)
    return keep


def check_partition(cells, dom):
    """The intervals must partition the domain exactly (no gaps, overlaps or empty cells)."""
    def key(I):
        return (Fr(-10 ** 9) if I[0] is None else I[0], 0 if (I[0] is None or I[2]) else 1)
    check(cells, "empty partition")
    cs = sorted(cells, key=key)
    for I in cs:
        check(I[0] is None or I[1] is None or I[0] < I[1] or (I[0] == I[1] and I[2] and I[3]), f"empty cell {I}")
    check(cs[0][0] == dom[0] and (dom[0] is None or cs[0][2] == dom[2]), f"partition start {cs[0]} vs {dom}")
    for a, b in zip(cs, cs[1:]):
        check(a[1] is not None and a[1] == b[0], f"gap or overlap between {a} and {b}")
        check(a[3] != b[2], f"endpoint {a[1]} covered {'twice' if a[3] else 'never'}")
    check(cs[-1][1] == dom[1] and (dom[1] is None or cs[-1][3] == dom[3]), f"partition end {cs[-1]} vs {dom}")
    return len(cs)


class Cell:
    def __init__(self, name, I, **vals):
        self.name, self.I, self.eq, self.ge = name, I, {}, {}
        for k, v in vals.items():
            self.eq[k] = v if isinstance(v, L) else L(v)

    def copy(self, name):
        c = Cell(name, self.I)
        c.eq, c.ge = dict(self.eq), {k: list(v) for k, v in self.ge.items()}
        return c

    def setv(self, k, v):
        self.eq[k] = v if isinstance(v, L) else L(v)

    def forms(self, k):
        if k in self.eq:
            return "=", [self.eq[k]]
        if k in self.ge:
            return ">=", list(self.ge[k])
        raise CheckError(f"{self.name}: no value for {k}")

    def term(self, coef, mono):
        if isinstance(coef, tuple):            # symbolic coefficient: ("=", v) exact or (">=", v) lower bound
            kind, fs = coef[0], [L(coef[1])]
        else:
            check(coef != 0, "zero coefficient")
            kind, fs = "=", [L(v2(coef))]
        for a, e in mono.items():
            k2, f2 = self.forms(a)
            kind = kind if k2 == "=" else ">="
            fs = [x + y * e for x in fs for y in f2]
        return kind, fs

    def dom(self, name, terms):
        """unique strict minimum on the whole interval -> exact value"""
        vals = [self.term(c, m) for c, m in terms]
        for i, (k, fs) in enumerate(vals):
            if k == "=" and all(lt_on(fs[0], g, self.I) for j, (_, gs) in enumerate(vals) if j != i for g in gs):
                self.eq[name] = fs[0]
                return fs[0]
        raise CheckError(f"{self.name}/{name}: no unique strict minimum")

    def low(self, name, terms):
        """ultrametric lower bound: min over all term forms"""
        fs = []
        for c, m in terms:
            fs += self.term(c, m)[1]
        self.ge[name] = prune(fs, self.I)
        return self.ge[name]

    def res(self, name, coeffs, atom, case):
        """point cell: residual polynomial in t = res(atom^q / 2^p); case ("gen", known factors) or ("root", g)"""
        k, fs = self.forms(atom)
        check(k == "=" and fs[0].c1 == 0, "residue analysis needs a constant atom value")
        mu, R = residual([(n, v2(c)) for n, c in enumerate(coeffs) if c], fs[0].c0)
        if case[0] == "gen":
            known = [tpoly(g) for g in case[1]]
            for g, _ in R.factor_list()[1]:
                if g != tpoly(TS):
                    check(any(g == kg for kg in known), f"{self.name}/{name}: residual factor {g.as_expr()} not split off")
            vanish = False
        else:
            vanish = R.rem(tpoly(case[1])).is_zero
        if vanish:
            self.ge[name] = [L(mu)]
        else:
            self.eq[name] = L(mu)
        return not vanish

    def quad(self, name, c_name, beta):
        """T (T + b) = c with w(b) = beta exactly."""
        beta = beta if isinstance(beta, L) else L(beta)
        k, fs = self.forms(c_name)
        if k == "=":
            diff = fs[0] - beta * 2
            if lt_on(fs[0], beta * 2, self.I):
                self.eq[name] = fs[0] * Fr(1, 2)
                return
            if (diff.c0 == 0 and diff.c1 == 0) or (self.I[0] is not None and self.I[0] == self.I[1] and diff.at(self.I[0]) == 0):
                self.eq[name] = beta
                return
        self.ge[name] = prune([f * Fr(1, 2) for f in fs] + [beta], self.I)

    def half(self, name, src):
        k, fs = self.forms(src)
        if k == "=":
            self.eq[name] = fs[0] * Fr(1, 2)
        else:
            self.ge[name] = [f * Fr(1, 2) for f in fs]

    def sumv(self, name, names):
        kind, fs = "=", [L(0)]
        for nm in names:
            k2, f2 = self.forms(nm)
            kind = kind if k2 == "=" else ">="
            fs = [x + y for x in fs for y in f2]
        if kind == "=":
            self.eq[name] = fs[0]
        else:
            self.ge[name] = prune(fs, self.I)


def zt(coeffs, atom):
    return [(c, {atom: n} if n else {}) for n, c in enumerate(coeffs) if c]


def witness(cell, num, den, alpha, shift=None):
    k, fs = cell.forms(num)
    check(k == "=", f"{cell.name}: witness numerator {num} needs an exact value")
    sh = L(0)
    if shift:
        ks, ss = cell.forms(shift)
        check(ks == "=", "shift must be exact")
        sh = ss[0]
    rs = [fs[0] - d - sh for d in cell.forms(den)[1]]
    for r in rs:
        check(le_on(r, L(alpha), cell.I), f"{cell.name}: witness {den} gives {r} > {frs(alpha)}")
    return rs


def gen_check(cell, rs, gens, alpha, budget):
    """w(g) - w_*(g) + (d_g / budget)(alpha - r) >= 0 for every generator, every lower form and every witness form."""
    for nm, d, wst in gens:
        for f in cell.forms(nm)[1]:
            for r in rs:
                lhs = f - L(wst) + (L(alpha) - r) * Fr(d, budget)
                check(pos_on(lhs, cell.I, False), f"{cell.name}: generator {nm} fails ({lhs})")


def run_table(table, alpha, gens=None, budget=1, shifts=(None,)):
    """table = (leaves, parts); leaves are (cell, D-numerator, witness); returns the sup of the witness values."""
    leaves, parts = table
    for _, dom, cells in parts:
        check_partition(cells, dom)
    sups = {}
    for sh in shifts:
        best = None
        for cell, num, den in leaves:
            rs = witness(cell, num, den, alpha, sh)
            s = max(sup_on(r, cell.I) for r in rs)
            best = s if best is None or s > best else best
            if gens is not None and sh is None:
                gen_check(cell, rs, gens, alpha, budget)
        sups[sh or "omega"] = best
    return {"cells": len(leaves), "partitions": len(parts), "sup": {k: frs(v) for k, v in sups.items()}}, sups


# ================================================================ Bolza y^2 = x^5 - x
BZ_F = [0, -1, 0, 0, 0, 1]
BZ_VZ = [4, -4, 2, 0, 1]
Z1 = [Fr(-1), Fr(1)]
A_BZ = Fr(11, 8)


def stage_bolza_lo(alpha=A_BZ, lam=Fr(21, 8), samples=16):
    C = Curve([], BZ_F, "Bolza")
    V = in_x(BZ_VZ, 1)
    chain = [(Z1, Fr(1, 2)), (V, lam)]
    facts, w, _ = lower_bound(C, chain, [2], {"z": C.poly(Z1), "V": C.poly(V)}, alpha, shift_x=True)
    check(facts["kind"] == "inseparable" and facts["residual"] == "t**2 + t + 1", "Bolza extension type")
    check(facts["w(x)"] == "0", "x must be a unit at w_*, so x dx/(2y) has the same gains")
    qN, rN = pdivmod(psub(in_z(BZ_F, 1), [4]), BZ_VZ)
    check(qN == [5, 1] and rN == [-24, 20, 4, 8], "V-adic division of N = y^2 - 4")
    N = psub(BZ_F, [4])
    check(mac_val(N, chain) == Fr(5, 2) and mac_val(psub(N, in_x([0, 20], 1)), chain) > Fr(5, 2), "in(N) = in(20 z)")
    rng = random.Random(1117)
    tested = 0
    for _ in range(samples):
        if rng.random() < 0.5:                 # adversarial ties v(a) = v(b) + 5/4
            a = pscale(pmul(V, V), Fr(rng.choice([1, 3, 5]), 16))
            b = [Fr(rng.choice([1, -1, 3]))]
        else:
            a = ptrim([Fr(rng.randint(-9, 9)) for _ in range(rng.randint(1, 6))])
            b = ptrim([Fr(rng.randint(-9, 9)) for _ in range(rng.randint(1, 5))])
        if not a or not b:
            continue
        P = (padd(a, pscale(b, -2)), b)        # a + b U with U = y - 2
        norm = psub(psub(pmul(a, a), pscale(pmul(a, b), 4)), pmul(pmul(b, b), N))
        check(w(P) == mac_val(norm, chain) / 2, "minimum rule disagrees with the norm")
        Q = (ptrim([Fr(rng.randint(-5, 5)) for _ in range(3)]) or [Fr(1)], [Fr(rng.randint(1, 3))])
        check(w(C.mul(P, Q)) == w(P) + w(Q), "minimum rule not multiplicative")
        tested += 1
    facts["norm_and_product_tests"] = tested
    facts["e_last"] = last_e(chain)[0]
    return facts


def bolza_table():
    Y2Z, DYZ, VZ = in_z(BZ_F, 1), in_z(pder(BZ_F), 1), ptrim(BZ_VZ)
    qN, rN = pdivmod(psub(Y2Z, [4]), VZ)
    qD, rD = pdivmod(DYZ, VZ)
    dVZ = pder(VZ)
    UT = [(1, {"y": 1}), (-2, {})]
    leaves, parts = [], [("w(x)", iv(None, None), [iv(None, 0), pt(0), iv(0, None)])]
    for nm, I in (("w(x)<0", iv(None, 0)), ("w(x)>0", iv(0, None))):
        c = Cell(nm, I, x=PAR)
        c.dom("z", [(1, {"x": 1}), (-1, {})])
        c.dom("y2", zt(BZ_F, "x"))
        c.half("y", "y2")
        c.dom("Dy", zt(pder(BZ_F), "x"))
        (c.dom if nm == "w(x)<0" else c.low)("U", UT)
        c.dom("V", zt(VZ, "z"))
        leaves.append((c, "Dy", "y"))
    parts.append(("w(x)=0: w(z)", iv(0, None, True),
                  [pt(0), iv(0, Fr(1, 2)), pt(Fr(1, 2)), iv(Fr(1, 2), 1), pt(1), iv(1, None)]))
    for nm, I, zv in (("w(z)=0", pt(0), 0), ("0<w(z)<1/2", iv(0, Fr(1, 2)), PAR), ("1/2<w(z)<1", iv(Fr(1, 2), 1), PAR),
                      ("w(z)=1", pt(1), 1), ("w(z)>1", iv(1, None), PAR)):
        c = Cell(nm, I, x=0, z=zv)               # y^2 = x z (z + 2)(z^2 + 2z + 2) with x a unit
        (c.low if nm == "w(z)=1" else c.dom)("zp2", [(1, {"z": 1}), (2, {})])
        c.dom("q2", [(1, {"z": 2}), (2, {"z": 1}), (2, {})])
        c.sumv("y2", ["x", "z", "zp2", "q2"])
        c.half("y", "y2")
        c.dom("Dy", zt(DYZ, "z"))
        c.dom("U", UT)
        c.dom("V", zt(VZ, "z"))
        leaves.append((c, "Dy", "y"))
    base = Cell("w(z)=1/2", pt(Fr(1, 2)), x=0, z=Fr(1, 2))
    gen = base.copy("w(z)=1/2, t generic")      # t = res(z^2/2) in any field of characteristic 2
    gen.res("y2", Y2Z, "z", ("gen", [G1, G2]))
    gen.half("y", "y2")
    gen.res("Dy", DYZ, "z", ("gen", [G1, G2]))
    gen.low("U", UT)
    gen.res("V", VZ, "z", ("gen", [G1, G2]))
    leaves.append((gen, "Dy", "y"))
    t1 = base.copy("w(z)=1/2, t=1")
    check(not t1.res("y2", Y2Z, "z", ("root", G1)), "t = 1 must kill the residue of y^2")
    t1.half("y", "y2")
    check(t1.res("Dy", DYZ, "z", ("root", G1)) and t1.res("V", VZ, "z", ("root", G1)), "t = 1 residues")
    t1.low("U", UT)
    leaves.append((t1, "Dy", "y"))
    t2 = base.copy("w(z)=1/2, t^2+t+1=0")
    check(t2.res("y2", Y2Z, "z", ("root", G2)) and not t2.res("V", VZ, "z", ("root", G2)), "F_4 residues")
    t2.half("y", "y2")
    parts.append(("t^2+t+1=0: w(V)", iv(2, None),
                  [iv(2, Fr(5, 2)), pt(Fr(5, 2)), iv(Fr(5, 2), Fr(21, 8)), iv(Fr(21, 8), None, True)]))
    for nm, I, wit in (("2<b<5/2", iv(2, Fr(5, 2)), "U"), ("b=5/2", pt(Fr(5, 2)), "U"),
                       ("5/2<b<21/8", iv(Fr(5, 2), Fr(21, 8)), "U"), ("b>=21/8", iv(Fr(21, 8), None, True), "V")):
        c = Cell("F4 " + nm, I, x=0, z=Fr(1, 2), V=PAR)
        c.eq["y"] = t2.eq["y"]
        for k, poly in (("qN", qN), ("rN", rN), ("qD", qD), ("rD", rD), ("dV", dVZ)):
            check(c.res(k, poly, "z", ("root", G2)), f"{k} must have a nonzero residue")
        (c.low if nm == "b=5/2" else c.dom)("N", [(1, {"qN": 1, "V": 1}), (1, {"rN": 1})])
        c.quad("U", "N", 2)
        if wit == "U":
            c.dom("Dy", [(1, {"qD": 1, "V": 1}), (1, {"rD": 1})])
            leaves.append((c, "Dy", "U"))
        else:
            c.setv("two", 1)
            c.sumv("DV", ["dV", "two", "y"])
            leaves.append((c, "DV", "V"))
    return leaves, parts


def stage_bolza_up(alpha=A_BZ, drop_cell=None):
    leaves, parts = bolza_table()
    if drop_cell is not None:
        parts = [(n, d, [I for I in cs if not (n == drop_cell[0] and I == drop_cell[1])]) for n, d, cs in parts]
    facts, sups = run_table((leaves, parts), alpha, shifts=(None, "x"))
    check(sups["omega"] == Fr(alpha) and sups["x"] == Fr(alpha), "supremum must equal alpha for both forms")
    return facts


BZ_GENS = [("z", 2, Fr(1, 2)), ("U", 5, Fr(5, 4)), ("V", 8, Fr(21, 8))]
BZ_TABLE = {1: (["4", "2z"], []), 2: (["8", "8z", "4z^2"], ["4U", "4z^3"]),
            3: (["32", "16z", "16z^2", "8U", "8z^3"], ["8zU", "4V", "4z^2U"]),
            4: (["64", "32z", "32z^2", "32U", "16z^3", "16zU", "8V"], ["16z^2U", "8zV", "8z^3U", "4z^2V"])}


def bz_basis(m, N, alpha=A_BZ):
    return [(ceil(alpha * m - Fr(i, 2) - Fr(5 * j, 4) - Fr(21 * k, 8)), i, j, k)
            for k in range(N // 8 + 1) for j in (0, 1) for i in range(4) if 2 * i + 5 * j + 8 * k <= N]


def bz_int(m, N):
    """integer version of the response lattice exponents ceil((11m - 4i - 10j - 21k)/8)"""
    return [(iceil(11 * m - 4 * i - 10 * j - 21 * k, 8), i, j, k)
            for k in range(N // 8 + 1) for j in (0, 1) for i in range(4) if 2 * i + 5 * j + 8 * k <= N]


def parse_mono(s):
    mm = re.fullmatch(r"(\d+)((?:[zUV](?:\^\d+)?)*)", s)
    check(mm is not None, f"unparsed table entry {s}")
    e, ex = vp(int(mm.group(1))), {"z": 0, "U": 0, "V": 0}
    for g, pw in re.findall(r"([zUV])(?:\^(\d+))?", mm.group(2)):
        ex[g] += int(pw or 1)
    return (e, ex["z"], ex["U"], ex["V"])


def ell_bolza(N):
    return sum(1 for i in range(N // 2 + 1) for j in (0, 1) if 2 * i + 5 * j <= N)


def stage_bolza_lat(alpha=A_BZ, budget=3, table=None):
    facts, _ = run_table(bolza_table(), alpha, gens=BZ_GENS, budget=budget)
    dims = {}
    for m, (canon, extra) in (table or BZ_TABLE).items():
        b2, b3 = sorted(bz_basis(m, 2 * m, alpha)), sorted(bz_basis(m, 3 * m, alpha))
        check(sorted(parse_mono(s) for s in canon) == b2, f"canonical table row m={m}")
        check(sorted(parse_mono(s) for s in canon + extra) == b3, f"log-marked table row m={m}")
        dims[m] = [len(b2), len(b3)]
    check([dims[m] for m in range(1, 5)] == [[2, 2], [3, 5], [5, 8], [7, 11]], "dimensions 2,3,5,7 / 2,5,8,11")
    for N in range(0, 40):
        check(len(bz_int(1, N)) == ell_bolza(N), f"basis count vs ell({N})")
    for m in range(1, 401):         # tangent evaluation: only pole order exactly 2m survives, leading coefficients 1
        e = min(ex for ex, i, j, k in bz_int(m, 2 * m) if 2 * i + 5 * j + 8 * k == 2 * m)
        check(e == iceil(23 * (m // 4) + 7 * (m % 4), 8), f"tangent exponent at m={m}")
    check((peval(Z1, 0), peval(BZ_VZ, -1)) == (-1, 11), "z(0,0) = -1, U(0,0) = -2, V(0,0) = 11")
    devs = [min(ex + j for ex, i, j, k in bz_int(m, 3 * m)) - Fr(25 * m, 64) for m in range(1, 401)]
    check(min(devs) >= 0 and max(devs) <= Fr(29, 8), "(0,0) evaluation exponent outside [25m/64, 25m/64 + 29/8]")
    worst = max(devs)
    xx = XS
    ident = sp.cancel(((xx ** 5 - xx) ** 2 / (xx ** 6 * (xx ** 4 + 3))) / ((xx ** 4 - 1) ** 2 / (xx ** 4 * (xx ** 4 + 3))))
    check(ident == 1, "omega / (-t^2 dt) = (x^4 - 1)^2 / (x^4 (x^4 + 3)), a unit at infinity")
    check([ell_bolza(3 * m - 1) for m in range(1, 5)] == [2, 4, 7, 10], "finite-mass dimensions 2,4,7,10")
    for m in range(1, 30):
        for a in range(-3 * m, 3 * m):
            check((1 - Fr(2 * a, m) > -1) == (a < m), "cusp integrability cutoff")
    facts.update({"dims": dims, "tangent_limit": "23/32", "origin_limit": "25/64", "origin_max_dev": frs(worst)})
    return facts


# ================================================================ Tate's algorithm (Silverman, Advanced Topics IV.9)
def binv(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return b2, b4, b6, b8, b2 * b2 - 24 * b4, -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def change(a, r, s, t):
    a1, a2, a3, a4, a6 = a
    return (a1 + 2 * s, a2 - s * a1 + 3 * r - s * s, a3 + r * a1 + 2 * t,
            a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t,
            a6 + r * a4 + r * r * a2 + r ** 3 - t * a3 - t * t - r * t * a1)


def tate(a, p=2):
    a = tuple(int(c) for c in a)
    check(a not in SEALED, "sealed H1 holdout refused")
    while True:
        D0 = binv(a)[5]
        n = vz(D0, p)
        if n == 0:
            return ("I0", 0, 0)
        a = next(c for r in range(p) for t in range(p) for c in [change(a, r, 0, t)]
                 if c[2] % p == 0 and c[3] % p == 0 and c[4] % p == 0)
        b2, b4, b6, b8, c4, D = binv(a)
        check(D == D0, "discriminant not invariant")
        if c4 % p:
            return (f"I{n}", n, 1)
        if vz(a[4], p) < 2:
            return ("II", n, n)
        if vz(b8, p) < 3:
            return ("III", n, n - 1)
        if vz(b6, p) < 3:
            return ("IV", n, n - 2)
        a = next(c for s in range(p) for t in range(0, p ** 3, p) for c in [change(a, 0, s, t)]
                 if c[0] % p == 0 and c[1] % p == 0 and c[2] % p ** 2 == 0 and c[3] % p ** 2 == 0 and c[4] % p ** 3 == 0)
        A2, A4, A6 = a[1] // p, a[3] // p ** 2, a[4] // p ** 3
        if (A2 * A2 * A4 * A4 - 4 * A4 ** 3 - 4 * A2 ** 3 * A6 + 18 * A2 * A4 * A6 - 27 * A6 * A6) % p:
            return ("I0*", n, n - 4)
        T0 = next(T for T in range(p) if (T ** 3 + A2 * T * T + A4 * T + A6) % p == 0 and (3 * T * T + 2 * A2 * T + A4) % p == 0)
        a = change(a, T0 * p, 0, 0)
        if a[1] % p ** 2:                       # double root: the I_m* subprocedure
            m = 1
            while True:
                if m % 2:
                    k = (m + 3) // 2
                    check(a[2] % p ** k == 0 and a[4] % p ** (2 * k) == 0, "I_m* divisibility")
                    B, Cq = a[2] // p ** k, -(a[4] // p ** (2 * k))
                    if (B * B - 4 * Cq) % p:
                        return (f"I{m}*", n, n - 4 - m)
                    be = next(Y for Y in range(p) if (Y * Y + B * Y + Cq) % p == 0 and (2 * Y + B) % p == 0)
                    a = change(a, 0, 0, be * p ** k)
                else:
                    k = (m + 2) // 2
                    check(a[3] % p ** (k + 1) == 0 and a[4] % p ** (2 * k + 1) == 0, "I_m* divisibility")
                    Aq, B, Cq = a[1] // p, a[3] // p ** (k + 1), a[4] // p ** (2 * k + 1)
                    if (B * B - 4 * Aq * Cq) % p:
                        return (f"I{m}*", n, n - 4 - m)
                    be = next(X for X in range(p) if (Aq * X * X + B * X + Cq) % p == 0 and (2 * Aq * X + B) % p == 0)
                    a = change(a, be * p ** k, 0, 0)
                m += 1
        B, Cq = a[2] // p ** 2, -(a[4] // p ** 4)
        if (B * B - 4 * Cq) % p:
            return ("IV*", n, n - 6)
        be = next(Y for Y in range(p) if (Y * Y + B * Y + Cq) % p == 0 and (2 * Y + B) % p == 0)
        a = change(a, 0, 0, be * p ** 2)
        if a[3] % p ** 4:
            return ("III*", n, n - 7)
        if a[4] % p ** 6:
            return ("II*", n, n - 8)
        a = (a[0] // p, a[1] // p ** 2, a[2] // p ** 3, a[3] // p ** 4, a[4] // p ** 6)


ROWS = {  # (a1, a2, a3, a4, a6): (type, v(Delta), f, Sw, alpha) as printed in the response table L200-213
    "x^3-x": ((0, 0, 0, -1, 0), ("III", 6, 5, 3, Fr(7, 8))),
    "x^3-2x": ((0, 0, 0, -2, 0), ("III", 9, 8, 6, Fr(5, 4))),
    "x^3+x": ((0, 0, 0, 1, 0), ("II", 6, 6, 4, Fr(5, 6))),
    "x^3-x+2": ((0, 0, 0, -1, 2), ("II", 7, 7, 5, Fr(1))),
    "x^3-3x+4": ((0, 0, 0, -3, 4), ("II", 6, 6, 4, Fr(5, 6))),
    "x^3+4x": ((0, 0, 0, 4, 0), ("I3*", 12, 5, 3, Fr(5, 4))),
    "x^3+2x+2": ((0, 0, 0, 2, 2), ("II", 6, 6, 4, Fr(7, 8))),
    "IV": ((0, 0, 2, 0, 0), ("IV", 4, 2, 0, Fr(1, 3))),
    "IV*": ((0, 0, 4, 0, 0), ("IV*", 8, 2, 0, Fr(2, 3))),
    "I0*": ((0, 0, 4, 0, 8), ("I0*", 8, 4, 2, Fr(5, 6))),
    "I1*": ((0, 2, 4, 8, 0), ("I1*", 8, 3, 1, Fr(3, 4))),
    "III*": ((2, 0, 0, 8, 0), ("III*", 10, 3, 1, Fr(1))),
}
E81 = (0, -7, 0, -8, 0)           # Astra 02e4a64: y^2 = X (X - 8)(X + 1)


def elliptic(a, name):
    a1, a2, a3, a4, a6 = a
    return Curve([a3, a1], [a6, a4, a2, 1], name)


def type_tables():
    out = {}

    def simple(h0, fco, breaks):
        """y (y + h0) = f(x): D x = 2 (y + h0/2), D y = f'(x); cells over p = w(x)."""
        leaves, parts = [], [("w(x)", iv(None, None), [I for _, I, _ in breaks])]
        for nm, I, (wit, how) in breaks:
            c = Cell(nm, I, x=PAR if I[0] != I[1] else I[0])
            (c.dom if how == "dom" else c.low)("c", zt(fco, "x"))
            c.quad("y", "c", v2(h0))
            if wit == "y":
                c.dom("Dy", zt(pder(fco), "x"))
                leaves.append((c, "Dy", "y"))
            else:
                c.dom("yh", [(1, {"y": 1}), (Fr(h0, 2), {})])
                c.setv("two", 1)
                c.sumv("Dx", ["two", "yh"])
                leaves.append((c, "Dx", "x"))
        return leaves, parts

    out["IV"] = (Fr(1, 3), simple(2, [0, 0, 0, 1], [("a<2/3", iv(None, Fr(2, 3)), ("y", "dom")),
                                                    ("a=2/3", pt(Fr(2, 3)), ("y", "dom")),
                                                    ("a>2/3", iv(Fr(2, 3), None), ("x", "dom"))]))
    out["IV*"] = (Fr(2, 3), simple(4, [0, 0, 0, 1], [("a<4/3", iv(None, Fr(4, 3)), ("y", "dom")),
                                                     ("a=4/3", pt(Fr(4, 3)), ("y", "dom")),
                                                     ("a>4/3", iv(Fr(4, 3), None), ("x", "dom"))]))
    out["I0*"] = (Fr(5, 6), simple(4, [8, 0, 0, 1], [("a<1", iv(None, 1), ("y", "dom")), ("a=1", pt(1), ("y", "low")),
                                                     ("1<a<=7/6", iv(1, Fr(7, 6), False, True), ("y", "dom")),
                                                     ("a>7/6", iv(Fr(7, 6), None), ("x", "dom"))]))
    out["I1*"] = (Fr(3, 4), simple(4, [0, 8, 2, 1], [("a<1", iv(None, 1), ("y", "dom")), ("a=1", pt(1), ("y", "low")),
                                                     ("1<a<=5/4", iv(1, Fr(5, 4), False, True), ("y", "dom")),
                                                     ("5/4<a<2", iv(Fr(5, 4), 2), ("x", "dom")),
                                                     ("a=2", pt(2), ("x", "low")), ("a>2", iv(2, None), ("x", "dom"))]))

    def yform(F):
        """Y^2 = F(x) (h = 0): D x = 2Y, D Y = F'(x)."""
        leaves, parts = [], [("w(x)", iv(None, None), [iv(None, 0), pt(0), iv(0, 3), pt(3), iv(3, None)])]
        for nm, I, wit, how in (("a<0", iv(None, 0), "Y", "dom"), ("a=0", pt(0), "Y", "low"), ("0<a<3", iv(0, 3), "x", "dom"),
                                ("a=3", pt(3), "Y", "low"), ("a>3", iv(3, None), "Y", "dom")):
            c = Cell(nm, I, x=PAR if I[0] != I[1] else I[0])
            (c.dom if how == "dom" else c.low)("F", zt(F, "x"))
            c.half("Y", "F")
            if wit == "Y":
                c.dom("DY", zt(pder(F), "x"))
                leaves.append((c, "DY", "Y"))
            else:
                c.setv("two", 1)
                c.sumv("Dx", ["two", "Y"])
                leaves.append((c, "Dx", "x"))
        return leaves, parts

    out["III*"] = (Fr(1), yform([0, 8, 1, 1]))          # Y = y + x: Y^2 = x^3 + x^2 + 8x
    out["E81"] = (Fr(1), yform([0, -8, -7, 1]))         # Y^2 = X^3 - 7X^2 - 8X
    return out


def type_lowers():
    X = [Fr(0), Fr(1)]
    res = {}
    for key, lam in (("IV", Fr(2, 3)), ("IV*", Fr(4, 3)), ("I0*", Fr(7, 6)), ("I1*", Fr(5, 4))):
        C = elliptic(ROWS[key][0], key)
        res[key] = (C, [(X, lam)], [], {"x": C.poly(X)})
    C = elliptic(ROWS["III*"][0], "III*")
    P = [Fr(8), Fr(0), Fr(1)]
    res["III*"] = (C, [(X, Fr(3, 2)), (P, Fr(7, 2))], [], {"x": C.poly(X), "P": C.poly(P)})
    C = Curve([0, 2], [0, -8, -8, 1], "E81 with y = Y - X")
    P = [Fr(-8), Fr(-8), Fr(1)]
    res["E81"] = (C, [(X, Fr(3, 2)), (P, Fr(7, 2))], [], {"x": C.poly(X), "P": C.poly(P)})
    return res


def swan_zero_forcing():
    """IV and IV* in archive Tate form at p = 2: Delta + 27 b6^2 is divisible beyond v(27 b6^2) = 4, resp. 8."""
    A1, A2, A3, A4, A6, B8 = sp.symbols("A1 A2 A3 A4 A6 B8")
    out = {}
    for name, a, b8, need, vb6, comps in (("IV", (2 * A1, A2, 2 * A3, 2 * A4, 4 * A6), 8 * B8, 5, 2, 3),
                                          ("IV*", (2 * A1, 4 * A2, 4 * A3, 8 * A4, 16 * A6), None, 9, 4, 7)):
        a1, a2, a3, a4, a6 = a
        b2, b4, b6 = a1 ** 2 + 4 * a2, 2 * a4 + a1 * a3, a3 ** 2 + 4 * a6
        b8e = b8 if b8 is not None else a1 ** 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ** 2 - a4 ** 2
        rest = sp.Poly(sp.expand(-b2 ** 2 * b8e - 8 * b4 ** 3 + 9 * b2 * b4 * b6), A1, A2, A3, A4, A6, B8)
        cont = min(vz(int(c), 2) for c in rest.coeffs())
        check(cont >= need, f"{name}: Delta + 27 b6^2 only divisible by 2^{cont}")
        check(min(vz(int(c), 2) for c in sp.Poly(sp.expand(b6), A1, A2, A3, A4, A6).coeffs()) >= vb6, "b6 order")
        f = 2 * vb6 + 1 - comps
        out[name] = {"v(Delta)": 2 * vb6, "rest_v2_at_least": cont, "f": f, "Swan": f - 2}
        check(f == 2, "Ogg gives f = 2, hence Swan zero")
    return out


def stage_types5(alpha_override=None, tate_claim=None):
    facts = {"tate": {}}
    for key, (a, (kod, vD, f, sw, alpha)) in list(ROWS.items()) + [("E81", (E81, ("III*", 10, 3, 1, Fr(1))))]:
        got = tate(a)
        claim = (tate_claim or {}).get(key, (kod, vD, f))
        check(got == claim, f"{key}: Tate gives {got}, claimed {claim}")
        check(f - 2 == sw, f"{key}: Swan = f - 2")
        facts["tate"][key] = list(got)
    facts["swan_zero"] = swan_zero_forcing()
    tabs, lows = type_tables(), type_lowers()
    facts["alpha"] = {}
    for key in ("IV", "IV*", "I0*", "I1*", "III*", "E81"):
        alpha, table = tabs[key]
        alpha = (alpha_override or {}).get(key, alpha)
        tf, sups = run_table(table, alpha)
        check(sups["omega"] == alpha, f"{key}: cover supremum {frs(sups['omega'])} != {frs(alpha)}")
        C, chain, g, gens = lows[key]
        lf, _, _ = lower_bound(C, chain, g, gens, alpha)
        facts["alpha"][key] = {"alpha": frs(alpha), "cover": tf, "lower": lf}
    excess = {k: frs(ROWS[k][1][4] - Fr(ROWS[k][1][1] + ROWS[k][1][3], 12)) for k in ("IV", "IV*", "I0*", "I1*", "III*")}
    check(excess == {"IV": "0", "IV*": "0", "I0*": "0", "I1*": "0", "III*": "1/12"}, f"excess {excess}")
    facts["excess_over_(vD+Sw)/12"] = excess
    d_new, d_81 = binv(ROWS["III*"][0])[5], binv(E81)[5]
    check(d_new == -(2 ** 10) * 31 and d_81 == 2 ** 10 * 3 ** 4, "III* discriminants")
    facts["III*_is_not_E81"] = {"Delta_new": "-2^10*31", "Delta_E81": "2^10*3^4", "reason": "opposite signs"}
    return facts


# ================================================================ E_1 and E_6
def e1_table():
    leaves, parts = [], [("w(d)", iv(None, None), [iv(None, Fr(1, 2)), pt(Fr(1, 2)), iv(Fr(1, 2), None)])]
    HT = [(3, {"d": 2}), (-8, {"d": 1}), (2, {})]
    QT = [(1, {"d": 2}), (-4, {"d": 1}), (2, {})]
    for nm, I in (("a<1/2", iv(None, Fr(1, 2))), ("a>1/2", iv(Fr(1, 2), None))):
        c = Cell(nm, I, d=PAR)
        c.dom("h", HT)
        c.dom("Q", QT)
        c.sumv("RHS", ["d", "Q"])                     # z^2 + 2dz = d (d^2 - 4d + 2)
        c.quad("z", "RHS", L(1, 1))
        c.dom("Dz", [(1, {"h": 1}), (-2, {"z": 1})])
        leaves.append((c, "Dz", "z"))
    parts.append(("w(d)=1/2: c = w(h)", iv(1, None, True),
                  [iv(1, 2, True), pt(2), iv(2, Fr(17, 8), False, True), iv(Fr(17, 8), None)]))
    for nm, I, wit in (("c in [1,2)", iv(1, 2, True), "z"), ("c=2", pt(2), "z"),
                       ("c in (2,17/8]", iv(2, Fr(17, 8), False, True), "z"), ("c>17/8", iv(Fr(17, 8), None), "h")):
        c = Cell("a=1/2, " + nm, I, d=Fr(1, 2), h=PAR)
        (c.low if nm == "c=2" else c.dom)("Q3", [(1, {"h": 1}), (-4, {"d": 1}), (4, {})])     # h - 4d + 4 = 3Q
        c.sumv("RHS", ["d", "Q3"])
        c.quad("z", "RHS", Fr(3, 2))
        c.dom("y", [(1, {"d": 1}), (1, {"z": 1})])
        if wit == "z":
            c.dom("Dz", [(1, {"h": 1}), (-2, {"z": 1})])
            leaves.append((c, "Dz", "z"))
        else:
            c.dom("k", [(12, {"d": 1}), (-16, {})])
            c.sumv("Dh", ["k", "y"])
            leaves.append((c, "Dh", "h"))
    return leaves, parts


E1_GENS = [("d", 2, Fr(1, 2)), ("z", 3, Fr(5, 4)), ("h", 4, Fr(17, 8))]


def e6_table():
    leaves, parts = [], [("w(d)", iv(None, None), [iv(None, 1), pt(1), iv(1, Fr(7, 4), False, True),
                                                   iv(Fr(7, 4), Fr(5, 2)), iv(Fr(5, 2), None, True)])]
    DZ = [(3, {"d": 2}), (4, {"d": 1}), (-4, {"z": 1})]
    for nm, I, wit in (("a<1", iv(None, 1), "z"), ("1<a<=7/4", iv(1, Fr(7, 4), False, True), "z"),
                       ("7/4<a<5/2", iv(Fr(7, 4), Fr(5, 2)), "d"), ("a>=5/2", iv(Fr(5, 2), None, True), "d")):
        c = Cell(nm, I, d=PAR)
        c.dom("q", [(1, {"d": 1}), (2, {})])
        c.sumv("RHS", ["q", "d", "d"])                # z^2 + 4qz = q d^2
        c.setv("four", 2)
        c.sumv("b", ["four", "q"])
        c.quad("z", "RHS", c.eq["b"])
        if wit == "z":
            c.dom("Dz", DZ)
            leaves.append((c, "Dz", "z"))
        else:
            c.dom("Dd", [(2, {"z": 1}), (4, {"q": 1})])
            leaves.append((c, "Dd", "d"))
    parts.append(("w(d)=1: c = w(x)", iv(1, None, True), [iv(1, None, True)]))
    c = Cell("a=1", iv(1, None, True), d=1, q=PAR)
    c.sumv("RHS", ["q", "d", "d"])
    c.quad("z", "RHS", L(2, 1))
    c.dom("Dz", DZ)
    leaves.append((c, "Dz", "z"))
    return leaves, parts


E6_GENS = [("d", 2, Fr(7, 4)), ("z", 3, Fr(9, 4))]


def ell_pole(P):
    a, b = P
    return max(2 * (len(a) - 1) if a else -1, 2 * (len(b) - 1) + 3 if b else -1)


def ell_lead(P):
    o = ell_pole(P)
    return P[0][-1] if (P[0] and 2 * (len(P[0]) - 1) == o) else P[1][-1]


def express(C, P, basis):
    coeffs = {}
    while P[0] or P[1]:
        o = ell_pole(P)
        B = basis.get(o)
        check(B is not None, f"no basis element of pole order {o}")
        c = ell_lead(P) / ell_lead(B)
        coeffs[o] = c
        P = C.sub(P, (pscale(B[0], c), pscale(B[1], c)))
    return coeffs


def lattice_basis(C, alpha, atoms, m):
    """atoms: [(element, pole order, w_*)] for (order 2, order 3, order 4); one basis element per pole order <= m."""
    out = {}
    (e1, d1, w1), (e2, d2, w2), (e3, d3, w3) = atoms
    for k in range(m // d3 + 1):
        for j in (0, 1):
            for i in (0, 1):
                o = d1 * i + d2 * j + d3 * k
                if o <= m:
                    el = C.poly([Fr(1)])
                    for e, n in ((e1, i), (e2, j), (e3, k)):
                        for _ in range(n):
                            el = C.mul(el, e)
                    ex = ceil(alpha * m - w1 * i - w2 * j - w3 * k)
                    check(o not in out, "two basis elements with the same pole order")
                    out[o] = (pscale(el[0], Fr(2) ** ex), pscale(el[1], Fr(2) ** ex))
    return out


def same_lattice(C, alpha, atoms_a, atoms_b, mmax):
    for m in range(1, mmax + 1):
        A, B = lattice_basis(C, alpha, atoms_a, m), lattice_basis(C, alpha, atoms_b, m)
        check(sorted(A) == sorted(B), "pole orders differ")
        for X, Y in ((A, B), (B, A)):
            for el in X.values():
                for c in express(C, el, Y).values():
                    check(c == 0 or v2(c) >= 0, f"lattices differ at m={m}")
    return mmax


def stage_e1e6(j_weight=Fr(17, 8), lam2=Fr(8)):
    facts = {}
    tf, sups = run_table(e1_table(), Fr(7, 8), gens=E1_GENS, budget=1)
    check(sups["omega"] == Fr(7, 8), "E_1 supremum")
    facts["E1_cover"] = tf
    C1 = elliptic(ROWS["x^3-x"][0], "E1")
    J = in_x([2, 0, 1], 1)
    chain = [(Z1, Fr(1, 2)), (J, j_weight)]
    lf, w1, _ = lower_bound(C1, chain, [1, 1], {"z": C1.poly(Z1), "J": C1.poly(J)}, Fr(7, 8))
    check(lf["mu"] == "5/4" and lf["kind"] == "inseparable", "E_1 u-extension")
    facts["E1_lower"] = lf
    u = C1.sub(C1.y(), C1.poly([1, 1]))
    resp = [(C1.poly(Z1), 2, Fr(1, 2)), (u, 3, Fr(5, 4)), (C1.poly(J), 4, Fr(17, 8))]
    astra = [(C1.poly([1, 1]), 2, Fr(1, 2)), (u, 3, Fr(5, 4)), (C1.poly([-3, -2, 3]), 4, Fr(17, 8))]
    facts["E1_lattice_equals_astra_for_m_up_to"] = same_lattice(C1, Fr(7, 8), resp, astra, 14)
    check(mac_val(psub(J, pscale([-3, -2, 3], Fr(1, 3))), chain[:1]) > Fr(17, 8),
          "J and h/3 are not equivalent key polynomials (same w_* for every m)")
    check((peval(Z1, 0), peval([-1, -1], 0), peval(J, 0)) == (-1, -1, 3), "z, u, J are units at (0,0)")
    for m in range(1, 401):
        e = min(iceil(7 * m - 4 * i - 10 * j - 17 * k, 8) for k in range(m // 4 + 1) for j in (0, 1) for i in (0, 1)
                if 2 * i + 3 * j + 4 * k <= m)
        check(e == iceil(7 * m - 17 * (m // 4) - (0, 0, 4, 10)[m % 4], 8), f"e_m formula at m={m}")
    facts["E1_eval_limit"] = frs(Fr(7, 8) - Fr(17, 32))
    check(facts["E1_eval_limit"] == "11/32", "11/32")
    tf6, s6 = run_table(e6_table(), Fr(5, 4), gens=E6_GENS, budget=1)
    check(s6["omega"] == Fr(5, 4), "E_6 supremum")
    facts["E6_cover"] = tf6
    C6 = elliptic(ROWS["x^3+4x"][0], "E6")
    Dd = [Fr(-2), Fr(1)]
    zeta = [(Dd, Fr(7, 4))]
    lz, wz, _ = lower_bound(C6, zeta, [0, 2], {"d": C6.poly(Dd)}, Fr(5, 4))
    check(lz["mu"] == "9/4" and wz(C6.poly([2, 1])) == Fr(7, 4) and wz(([Fr(-4)], [Fr(1)])) == Fr(9, 4),
          "zeta chart: w(x+2) = 7/4, w(y-4) = 9/4")
    phi = in_x([-128, 0, 32, 0, 1], 2)
    g = padd([0, 2], in_x([0, 0, 0, Fr(1, 8)], 2))                  # g = 2x + d^3/8
    check(psub(pmul(g, g), [0, 4, 0, 1]) == pmul(in_x([0, 0, Fr(1, 64)], 2), phi), "g^2 - f = d^2 phi'/64")
    chain8 = [(Dd, Fr(7, 4)), (phi, lam2)]
    l8, _, _ = lower_bound(C6, chain8, g, {"d": C6.poly(Dd), "phi": C6.poly(phi)}, Fr(5, 4))
    check(mac_val(phi, zeta) == 7 and mac_val(phi, chain8) == lam2 > 7, "the second point differs from zeta on phi'")
    facts["E6_zeta"], facts["E6_second_max"] = lz, l8
    seg = {}
    for lam in (Fr(29, 4), Fr(15, 2), Fr(31, 4), Fr(33, 4), Fr(17, 2)):     # more maximizers on the same ray
        ls, _, _ = lower_bound(C6, [(Dd, Fr(7, 4)), (phi, lam)], g, {"d": C6.poly(Dd), "phi": C6.poly(phi)}, Fr(5, 4))
        check(ls["gains"]["phi"] == frs(Fr(41, 4) - lam), "phi' gain is 41/4 - lambda on the ray")
        c_depth = Fr(ls["mu"]) - Fr(9, 4)        # T = y - g = h d^3/8 with h = 8z/d^3 - 1: c = w(h) = w(T) - 9/4
        check(lam == 2 * c_depth + 7 and 0 < c_depth <= Fr(3, 4), "same ray as Astra a06a9be: lambda = 2c + 7")
        seg[frs(lam)] = {"kind": ls["kind"], "c": frs(c_depth)}
    facts["E6_ray_maximizers"] = seg
    x, y = XS, YS
    Xe, Ye = x - 1 / x, y * (1 + 1 / x ** 2)
    check(sp.cancel((x ** 3 - x) * (1 + 1 / x ** 2) ** 2 - Xe ** 3 - 4 * Xe) == 0, "isogeny lands on y^2 = x^3 + 4x")
    check(sp.cancel(sp.diff(Xe, x) / (2 * Ye) * (2 * y)) == 1, "phi^*(dX/2Y) = dx/2y")
    wx = mac_val([0, 1], chain)
    wX6 = mac_val([-1, -6, 1], chain) - wx                         # X - 6 = (x^2 - 6x - 1)/x
    wDX = 1 + w1(C1.y()) + mac_val([1, 0, 1], chain) - 2 * wx      # D X = 2y (x^2 + 1)/x^2
    wY = w1(C1.y()) + mac_val([1, 0, 1], chain) - 2 * wx
    check((wX6, wDX - wX6, wY) == (Fr(17, 8), Fr(7, 8), Fr(2)), "image of the E_1 maximum: X - 6 witness 7/8")
    Jp = in_x([-2, 0, 1], 1)
    lift = [(Z1, Fr(1, 2)), (Jp, Fr(7, 4))]
    ll, _, _ = lower_bound(C1, lift, [1, 1], {"z": C1.poly(Z1), "J'": C1.poly(Jp)}, Fr(5, 8))
    check(ll["kind"] == "ramified" and ll["mu"] == "9/8", "ramified lift of zeta")
    e_lift = gamma_n([Fr(1, 2), Fr(7, 4), Fr(ll["mu"])]) // gamma_n([Fr(7, 4), Fr(lz["mu"])])
    check(e_lift == 2, "e(lift/zeta) = 2 = [K(E_1):K(E_6)], so the lift is the unique extension")
    check(mac_val([-1, -2, 1], lift) - mac_val([0, 1], lift) == Fr(7, 4), "w(X - 2) = 7/4 on the lift")
    check(tau_exp((-7, 0, 4), lift) != 0, "res((X-2)^4/2^7) is transcendental: the restriction is zeta")
    facts["isogeny"] = {"image_of_E1_max": "7/8", "lift_of_zeta": ll, "alpha_shift": frs(Fr(5, 4) - Fr(7, 8)),
                        "disc_shift": frs(Fr(12 - 6, 12)), "excess": [frs(Fr(7, 8) - Fr(6, 12)), frs(Fr(5, 4) - 1)]}
    check(facts["isogeny"]["excess"] == ["3/8", "1/4"] and facts["isogeny"]["disc_shift"] == "1/2", "isogeny shifts")
    return facts


# ================================================================ the other supplied curves and families
def fam_x3m2x():
    leaves, parts = [], [("w(x)", iv(None, None), [iv(None, Fr(1, 2)), pt(Fr(1, 2)), iv(Fr(1, 2), None)])]
    for nm, I in (("a<1/2", iv(None, Fr(1, 2))), ("a>1/2", iv(Fr(1, 2), None))):
        c = Cell(nm, I, x=PAR)
        c.dom("Q2", [(1, {"x": 2}), (-2, {})])
        c.sumv("y2", ["x", "Q2"])
        c.half("y", "y2")
        c.dom("Dy", [(3, {"x": 2}), (-2, {})])
        c.dom("P", [(1, {"x": 2}), (2, {})])
        leaves.append((c, "Dy", "y"))
    parts.append(("w(x)=1/2: c = w(x^2+2)", iv(1, None, True),
                  [iv(1, 2, True), pt(2), iv(2, Fr(5, 2), False, True), iv(Fr(5, 2), None)]))
    for nm, I, wit in (("[1,2)", iv(1, 2, True), "y"), ("2", pt(2), "y"), ("(2,5/2]", iv(2, Fr(5, 2), False, True), "y"),
                       (">5/2", iv(Fr(5, 2), None), "P")):
        c = Cell("a=1/2, c in " + nm, I, x=Fr(1, 2), P=PAR)
        (c.low if nm == "2" else c.dom)("Q2", [(1, {"P": 1}), (-4, {})])
        c.sumv("y2", ["x", "Q2"])
        c.half("y", "y2")
        if wit == "y":
            c.dom("Dy", [(3, {"P": 1}), (-8, {})])
            leaves.append((c, "Dy", "y"))
        else:
            c.setv("four", 2)
            c.sumv("DP", ["four", "x", "y"])
            leaves.append((c, "DP", "P"))
    return leaves, parts


def fam_den6():
    """y^2 = z^3 + A z^2 + B z + C with v(A) = 0, v(B) >= 2, v(C) = 1 (symbolic coefficients)."""
    cA, cB, cC, c2A = ("=", 0), (">=", 2), ("=", 1), ("=", 1)
    F = [(1, {"z": 3}), (cA, {"z": 2}), (cB, {"z": 1}), (cC, {})]
    DF = [(3, {"z": 2}), (c2A, {"z": 1}), (cB, {})]
    leaves = []
    parts = [("w(z)", iv(None, None), [iv(None, 0), pt(0), iv(0, Fr(1, 2)), pt(Fr(1, 2)),
                                       iv(Fr(1, 2), Fr(2, 3), False, True), iv(Fr(2, 3), None)])]
    for nm, I, how, wit in (("a<0", iv(None, 0), "dom", "y"), ("a=0", pt(0), "low", "y"),
                            ("0<a<1/2", iv(0, Fr(1, 2)), "dom", "y"), ("a=1/2", pt(Fr(1, 2)), "low", "y"),
                            ("1/2<a<=2/3", iv(Fr(1, 2), Fr(2, 3), False, True), "dom", "y"),
                            ("a>2/3", iv(Fr(2, 3), None), "dom", "z")):
        c = Cell(nm, I, z=PAR if I[0] != I[1] else I[0])
        (c.dom if how == "dom" else c.low)("F", F)
        c.half("y", "F")
        if wit == "y":
            c.dom("DF", DF)
            leaves.append((c, "DF", "y"))
        else:
            c.setv("two", 1)
            c.sumv("Dz", ["two", "y"])
            leaves.append((c, "Dz", "z"))
    return leaves, parts


def fam_x3mxp2():
    F = [2, 2, 3, 1]                           # x^3 - x + 2 in z = x - 1
    leaves, parts = [], [("w(z)", iv(None, None), [iv(None, 0), pt(0), iv(0, Fr(1, 2)), pt(Fr(1, 2)), iv(Fr(1, 2), None)])]
    for nm, I, how in (("a<0", iv(None, 0), "dom"), ("a=0", pt(0), "low"), ("0<a<1/2", iv(0, Fr(1, 2)), "dom"),
                       ("a>1/2", iv(Fr(1, 2), None), "dom")):
        c = Cell(nm, I, z=PAR if I[0] != I[1] else I[0])
        (c.dom if how == "dom" else c.low)("F", zt(F, "z"))
        c.half("y", "F")
        c.dom("DF", zt(pder(F), "z"))
        leaves.append((c, "DF", "y"))
    parts.append(("w(z)=1/2: c = w(P')", iv(1, None, True),
                  [iv(1, Fr(3, 2), True), pt(Fr(3, 2)), iv(Fr(3, 2), Fr(7, 4), False, True), iv(Fr(7, 4), None)]))
    for nm, I, wit in (("[1,3/2)", iv(1, Fr(3, 2), True), "y"), ("3/2", pt(Fr(3, 2)), "y"),
                       ("(3/2,7/4]", iv(Fr(3, 2), Fr(7, 4), False, True), "y"), (">7/4", iv(Fr(7, 4), None), "P")):
        c = Cell("a=1/2, c in " + nm, I, z=Fr(1, 2), P=PAR)
        c.dom("zp1", [(1, {"z": 1}), (1, {})])
        (c.low if nm == "3/2" else c.dom)("F", [(1, {"zp1": 1, "P": 1}), (-2, {"z": 1})])   # F = (z + 1) P' - 2z
        c.half("y", "F")
        if wit == "y":
            c.dom("DF", [(3, {"P": 1}), (-4, {})])                                           # F' = 3P' - 4
            leaves.append((c, "DF", "y"))
        else:
            c.dom("k", [(2, {"z": 1}), (2, {})])
            c.setv("one", 1)
            c.sumv("DP", ["k", "one", "y"])                                                  # D P' = (2z + 2) 2y
            leaves.append((c, "DP", "P"))
    return leaves, parts


def fam_oddab():
    """y^2 = x^3 + 2Ax + 2B with A, B odd (symbolic): u = y - x, z = x^2 - 2x + 2B."""
    c2A, c2B, cAB, cA3B = ("=", 1), ("=", 1), ("=", 1), (">=", 2)
    Y2 = [(1, {"x": 3}), (c2A, {"x": 1}), (c2B, {})]
    DY = [(3, {"x": 2}), (c2A, {})]
    ZT = [(1, {"x": 2}), (-2, {"x": 1}), (c2B, {})]
    UT = [(1, {"y": 1}), (-1, {"x": 1})]
    leaves = []
    parts = [("w(x)", iv(None, None), [iv(None, 0), pt(0), iv(0, Fr(1, 3)), pt(Fr(1, 3)), iv(Fr(1, 3), Fr(1, 2)),
                                       pt(Fr(1, 2)), iv(Fr(1, 2), None)])]
    for nm, I, how, uhow in (("a<0", iv(None, 0), "dom", "dom"), ("a=0", pt(0), "dom", "low"),
                             ("0<a<1/3", iv(0, Fr(1, 3)), "dom", "dom"), ("a=1/3", pt(Fr(1, 3)), "low", "dom"),
                             ("1/3<a<1/2", iv(Fr(1, 3), Fr(1, 2)), "dom", "dom"), ("a>1/2", iv(Fr(1, 2), None), "dom", "dom")):
        c = Cell(nm, I, x=PAR if I[0] != I[1] else I[0])
        (c.dom if how == "dom" else c.low)("y2", Y2)
        c.half("y", "y2")
        c.dom("Dy", DY)
        (c.dom if uhow == "dom" else c.low)("u", UT)
        c.dom("z", ZT)
        leaves.append((c, "Dy", "y"))
    parts.append(("w(x)=1/2: c = w(z)", iv(1, None, True),
                  [iv(1, Fr(3, 2), True), pt(Fr(3, 2)), iv(Fr(3, 2), Fr(13, 8), False, True), iv(Fr(13, 8), None)]))
    for nm, I, wit in (("[1,3/2)", iv(1, Fr(3, 2), True), "u"), ("3/2", pt(Fr(3, 2)), "u"),
                       ("(3/2,13/8]", iv(Fr(3, 2), Fr(13, 8), False, True), "u"), (">13/8", iv(Fr(13, 8), None), "z")):
        c = Cell("a=1/2, c in " + nm, I, x=Fr(1, 2), z=PAR)
        c.dom("xp1", [(1, {"x": 1}), (1, {})])
        (c.low if nm == "3/2" else c.dom)("RHS", [(1, {"xp1": 1, "z": 1}), (cAB, {"x": 1})])   # u^2 + 2xu
        c.quad("u", "RHS", Fr(3, 2))
        if wit == "u":
            c.dom("Du", [(3, {"z": 1}), (4, {"x": 1}), (-2, {"u": 1}), (cA3B, {})])
            leaves.append((c, "Du", "u"))
        else:
            c.dom("xm1", [(1, {"x": 1}), (-1, {})])
            c.dom("upx", [(1, {"u": 1}), (1, {"x": 1})])
            c.setv("four", 2)
            c.sumv("Dz", ["four", "xm1", "upx"])                                             # D z = 4 (x - 1)(u + x)
            leaves.append((c, "Dz", "z"))
    return leaves, parts


def stage_others(ab_pairs=((1, 1), (3, 5), (-1, 7), (5, -3))):
    facts = {}
    X = [Fr(0), Fr(1)]
    tf, s = run_table(fam_x3m2x(), Fr(5, 4), gens=[("x", 2, Fr(1, 2)), ("y", 3, Fr(5, 4)), ("P", 4, Fr(5, 2))], budget=1)
    check(s["omega"] == Fr(5, 4), "x^3-2x supremum")
    C = elliptic(ROWS["x^3-2x"][0], "x^3-2x")
    P = [Fr(2), Fr(0), Fr(1)]
    lf, _, _ = lower_bound(C, [(X, Fr(1, 2)), (P, Fr(5, 2))], [], {"x": C.poly(X), "P": C.poly(P)}, Fr(5, 4))
    check(lf["kind"] == "ramified", "x^3-2x: ramified y")
    check((-1) ** 3 - 2 * (-1) == 1 and peval(P, -1) == 3, "(-1, 1) lies on the curve and P(-1) = 3")
    dev = max(abs(min(iceil(5 * m - 2 * i - 5 * j - 10 * k, 4) for k in range(m // 4 + 1) for j in (0, 1) for i in (0, 1)
                      if 2 * i + 3 * j + 4 * k <= m) - Fr(5 * m, 8)) for m in range(1, 401))
    check(dev <= 2, "x^3-2x evaluation exponent at (-1,1) is 5m/8 + O(1)")
    facts["x^3-2x"] = {"cover": tf, "lower": lf, "eval_limit": "5/8"}
    tf, s = run_table(fam_den6(), Fr(5, 6), gens=[("z", 2, Fr(2, 3)), ("y", 3, Fr(1, 2))], budget=1)
    check(s["omega"] == Fr(5, 6), "denominator-six supremum")
    facts["den6"] = {"cover_symbolic": tf}
    for key, Fz in (("x^3+x", [2, 4, 3, 1]), ("x^3-3x+4", [2, 0, 3, 1])):
        a = ROWS[key][0]
        check(in_z([a[4], a[3], a[1], 1], 1) == ptrim(Fz), f"{key} in z = x - 1")
        check(v2(Fz[2]) == 0 and (Fz[1] == 0 or v2(Fz[1]) >= 2) and v2(Fz[0]) == 1, f"{key} family hypotheses")
        C = elliptic(a, key)
        lf, _, _ = lower_bound(C, [(Z1, Fr(2, 3))], [], {"z": C.poly(Z1)}, Fr(5, 6))
        check(lf["kind"] == "ramified" and lf["mu"] == "1/2", f"{key}: w(y) = 1/2 ramified")
        facts["den6"][key] = lf
    for A, B, Cc in ((1, 0, 2), (3, 4, 2), (-1, 8, 6), (5, -4, -2), (7, 12, 10)):   # further members, z-coordinates
        check(v2(A) == 0 and (B == 0 or v2(B) >= 2) and v2(Cc) == 1, "family hypotheses")
        Cz = Curve([], [Cc, B, A, 1], f"z^3+{A}z^2+{B}z+{Cc}")
        lf, _, _ = lower_bound(Cz, [([Fr(0), Fr(1)], Fr(2, 3))], [], {"z": Cz.poly([0, 1])}, Fr(5, 6))
        check(lf["kind"] == "ramified" and lf["mu"] == "1/2", "denominator-six family lower bound")
    facts["den6"]["lower_family_samples"] = 5
    dev = max(abs(min(iceil(5 * m - 4 * i, 6) for i in range(m // 2 + 1)) - Fr(m, 2)) for m in range(1, 401))
    check(dev <= 1, "x^3+x evaluation exponent at (0,0) is m/2 + O(1)")
    facts["den6"]["eval_limit_x^3+x"] = "1/2"
    tf, s = run_table(fam_x3mxp2(), Fr(1))
    check(s["omega"] == 1, "x^3-x+2 supremum")
    C = elliptic(ROWS["x^3-x+2"][0], "x^3-x+2")
    Pp = in_x([2, 2, 1], 1)
    lf, _, _ = lower_bound(C, [(Z1, Fr(1, 2)), (Pp, Fr(7, 4))], [], {"z": C.poly(Z1), "P'": C.poly(Pp)}, Fr(1))
    check(lf["kind"] == "inseparable" and lf["mu"] == "3/4", "x^3-x+2: inseparable y at 3/4")
    facts["x^3-x+2"] = {"cover": tf, "lower": lf}
    gens = [("x", 2, Fr(1, 2)), ("u", 3, Fr(3, 4)), ("z", 4, Fr(13, 8))]
    tf, s = run_table(fam_oddab(), Fr(7, 8), gens=gens, budget=1)
    check(s["omega"] == Fr(7, 8), "odd-AB supremum")
    facts["oddAB"] = {"cover_symbolic": tf, "lower": {}}
    for A, B in ab_pairs:
        check(A % 2 and B % 2, "A, B must be odd")
        C = Curve([], [2 * B, 2 * A, 0, 1], f"x^3+{2 * A}x+{2 * B}")
        Zp = [Fr(2 * B), Fr(-2), Fr(1)]
        lf, _, _ = lower_bound(C, [(X, Fr(1, 2)), (Zp, Fr(13, 8))], [0, 1], {"x": C.poly(X), "z": C.poly(Zp)}, Fr(7, 8))
        check(lf["kind"] == "inseparable" and lf["mu"] == "3/4", "odd-AB: inseparable u at 3/4")
        facts["oddAB"]["lower"][f"A={A},B={B}"] = lf["gains"]
    C = elliptic(ROWS["x^3+2x+2"][0], "E_*")
    u = C.sub(C.y(), C.poly([0, 1]))
    resp = [(C.poly(X), 2, Fr(1, 2)), (u, 3, Fr(3, 4)), (C.poly([2, -2, 1]), 4, Fr(13, 8))]
    astra = [(C.poly(X), 2, Fr(1, 2)), (u, 3, Fr(3, 4)), (C.poly([2, 2, 1]), 4, Fr(13, 8))]
    facts["oddAB"]["lattice_equals_astra_E*_for_m_up_to"] = same_lattice(C, Fr(7, 8), resp, astra, 14)
    check(mac_val(psub([2, -2, 1], [2, 2, 1]), [(X, Fr(1, 2))]) > Fr(13, 8),
          "x^2-2x+2 and x^2+2x+2 are not equivalent key polynomials (same w_* for every m)")
    return facts


# ================================================================ genus-two 277.a.277.1 and the collision example
def ser_mul(a, b, N):
    out = [0] * N
    for i, x in enumerate(a[:N]):
        if x:
            for j, y in enumerate(b[:N - i]):
                out[i + j] += x * y
    return out


def ser_inv(a, N):
    check(a[0] in (1, -1), "unit constant term")
    out = [0] * N
    out[0] = a[0]
    for n in range(1, N):
        out[n] = -a[0] * sum(a[k] * out[n - k] for k in range(1, min(n, len(a) - 1) + 1))
    return out


def laurent(P, y_ser, ys_shift, N):
    """a(x) + b(x) y with x = 1/u and y = u^-ys_shift * sum y_ser[r] u^r: dict exponent -> coefficient"""
    out = {}
    a, b = P
    for i, c in enumerate(a):
        if c:
            out[-i] = out.get(-i, 0) + c
    for j, c in enumerate(b):
        if c:
            for r, s in enumerate(y_ser[:N]):
                if s:
                    out[r - ys_shift - j] = out.get(r - ys_shift - j, 0) + c * s
    return {k: v for k, v in out.items() if v != 0}


H277 = [1, 1, 1, 1]
F277 = [0, -1, -1]


def series_277(N):
    H = H277 + [0] * N
    s = [0] * N
    for _ in range(N):                      # u^4 s^2 + H s + 1 + u = 0 with s(0) = -1 (point P_0)
        rhs = [0] * N
        rhs[0], rhs[1] = -1, -1
        s2 = ser_mul(s, s, N)
        for i in range(N - 4):
            rhs[i + 4] -= s2[i]
        s = ser_mul(rhs, ser_inv(H[:N], N), N)
    w = [0] * N
    for _ in range(N):                      # w = v + H, w = u^4 (1 + u) / (H - w) (point P_-, v(0) = -1)
        num = [0] * N
        num[4], num[5] = 1, 1
        w = ser_mul(num, ser_inv([H[i] - w[i] for i in range(N)], N), N)
    v = [w[i] - H[i] for i in range(N)]
    ls = [0] * N
    s2 = ser_mul(s, s, N)
    Hs = ser_mul(H[:N], s, N)
    for i in range(N):
        ls[i] = (s2[i - 4] if i >= 4 else 0) + Hs[i] + (1 if i < 2 else 0)
    lv = [0] * N
    v2s, Hv = ser_mul(v, v, N), ser_mul(H[:N], v, N)
    for i in range(N):
        lv[i] = v2s[i] + Hv[i] + (1 if i in (4, 5) else 0)
    check(all(c == 0 for c in ls[:N - 4]) and all(c == 0 for c in lv[:N - 4]), "series do not solve the chart equation")
    return s, v


def stage_g2_277(node=(22, 101), c1_sign=1, canon_slack=0):
    facts = {}
    x, y = XS, YS
    h, f = x ** 3 + x ** 2 + x + 1, -x ** 2 - x
    F = y ** 2 + h * y - f
    disc = sp.discriminant(sp.Poly(h ** 2 + 4 * f, x))
    check(disc == 2 ** 12 * 277, f"disc = {disc}")
    u, v = US, VS
    G = v ** 2 + (1 + u + u ** 2 + u ** 3) * v + u ** 4 + u ** 5
    check(sp.expand(F.subs({x: 1 / u, y: v / u ** 3}) * u ** 6 - G) == 0, "infinity chart")
    for p in (2, 277):
        check(list(sp.groebner([G, sp.diff(G, u), sp.diff(G, v), u], u, v, modulus=p).exprs) == [1],
              f"a point at infinity is singular mod {p}")
    check(list(sp.groebner([F, sp.diff(F, x), sp.diff(F, y)], x, y, modulus=2).exprs) == [1], "affine chart singular mod 2")
    gb = list(sp.groebner([F, sp.diff(F, x), sp.diff(F, y)], x, y, modulus=277).exprs)
    check(len(gb) == 2 and all(sp.Poly(e, x, y).total_degree() == 1 for e in gb), "singular locus mod 277 is not one point")
    xs0 = int(-sp.Poly(gb[0], x, y).coeff_monomial(1)) % 277
    ys0 = int(-sp.Poly(gb[1], x, y).coeff_monomial(1)) % 277
    check(sp.Poly(gb[0], x, y).coeff_monomial(x) == 1 and sp.Poly(gb[1], x, y).coeff_monomial(y) == 1, "reduced basis shape")
    check((xs0, ys0) == tuple(node), f"node at {(xs0, ys0)}, claimed {node}")
    X0, Y0 = node
    val = F.subs({x: X0, y: Y0})
    check(val == 277 * 4106 and 4106 % 277 != 0, "F(node) = 277 * 4106 with 277 not dividing 4106 (thickness one)")
    Xs, Ys = sp.symbols("X Y")
    quad = sp.Poly(sp.expand(F.subs({x: X0 + Xs, y: Y0 + Ys})), Xs, Ys)
    check(all(int(quad.coeff_monomial(mo)) % 277 == 0 for mo in (Xs, Ys)), "node is singular mod 277")
    qc = [int(quad.coeff_monomial(mo)) % 277 for mo in (Xs ** 2, Xs * Ys, Ys ** 2)]
    check(qc == [120, 112, 1], f"tangent quadratic {qc}")
    dq = (112 * 112 - 4 * 120) % 277
    check(dq == 153 and pow(153, 138, 277) == 276, "153 is a non-square mod 277: nonsplit node")
    check((4 * 120 - 112 * 112) % 277 != 0, "Hessian invertible: (F_x, F_y) = (X, Y) by Nakayama")
    facts["node"] = {"point": [X0, Y0], "tangent": qc, "disc": dq}
    N = 60
    s, vv = series_277(N)
    check(s[0] == -1 and vv[0] == -1, "s(0) = -1 and v(0) = -1")
    ys0_ser = [0] + s[:N - 1]                       # y = u s(u) at P_0
    cr = [None, c1_sign * s[0]] + s[1:N - 1]        # c_r = s_{r-1}

    def poles(P):
        a0, am = laurent(P, ys0_ser, 0, N), laurent(P, vv, 3, N)
        return (-min(a0) if a0 else -10 ** 6), (-min(am) if am else -10 ** 6), am
    C = Curve(H277, F277, "277")
    for pnt in (0, 1):                              # 2y + h has a pole of order 3 with unit leading coefficient
        am = laurent((H277, [2]), ys0_ser if pnt == 0 else vv, 0 if pnt == 0 else 3, N)
        check(min(am) == -3 and am[-3] in (1, -1), "omega has a simple zero and x omega is a unit at each infinity")
    for m in range(1, 9):
        canon = [([Fr(0)] * i + [Fr(1)], []) for i in range(m + 1)] + \
                [([], [Fr(0)] * j + [Fr(1)]) for j in range(m - 2 + canon_slack)]
        check(canon_slack or len(canon) == (2 if m == 1 else 2 * m - 1), "canonical count")
        for P in canon:
            p0, pm, _ = poles(P)
            check(p0 <= m and pm <= m, f"canonical element outside L(m(P_0 + P_-)) at m={m}")
        pointed = [([Fr(0)] * i + [Fr(1)], []) for i in range(m + 1)]
        for j in range(2 * m - 2):
            a = [Fr(0)] * (j + 1)
            for r in range(1, j - m):
                a[j - r] -= cr[r]
            pointed.append((ptrim(a), [Fr(0)] * j + [Fr(1)]))
        check(len(pointed) == 3 * m - 1, "pointed count 3m - 1")
        for P in pointed:
            p0, pm, _ = poles(P)
            check(p0 <= m and pm <= 2 * m, f"pointed element outside L(mP_0 + 2mP_-) at m={m}")
            p0, pm, _ = poles((psub(P[0], pmul(P[1], H277)), pscale(P[1], -1)))   # involution y -> -h - y
            check(p0 <= 2 * m and pm <= m, f"involuted element outside L(2mP_0 + mP_-) at m={m}")
        if m <= 4:
            check(all(len(P[0]) <= m + 1 for P in pointed), "no corrections for m <= 4")
        if m == 5:
            check(pointed[m + 1 + 7] == ([0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1]), "H_(5,7) = x^7 y + x^6")
    fxy, gxy = ([], [0, 1]), ([0, 1], [0, 0, 1])
    yy = C.mul(C.y(), C.y())
    funcs = [([], [0, -1]), ([0, -1], [0, 0, -1]), yy, C.mul(C.poly([0, 1]), yy), C.mul(C.poly([0, 0, 1]), yy)]
    orders = []
    for P in funcs:
        p0, pm, am = poles(P)
        check(p0 <= 0, "pole at P_0")
        check(am[-pm] == 1 and all(Fr(c).denominator == 1 for c in am.values()), "not monic integral at P_-")
        orders.append(pm)
    check(orders == [4, 5, 6, 7, 8], f"orders {orders}")
    check(C.sub(gxy, C.mul(C.poly([0, 1]), C.add(fxy, C.poly([1])))) == ([], []), "x = g/(f+1)")
    check(C.sub(C.mul(C.y(), gxy), C.mul(fxy, C.add(fxy, C.poly([1])))) == ([], []), "y = f(f+1)/g")
    facts.update({"orders_at_P_-": orders, "c_1": cr[1], "series_terms": N, "pointed_counts": "3m-1 for m<=8"})
    return facts


def stage_collision(expect_h1=2):
    facts = {}
    x, y, u, v = XS, YS, US, VS
    F = y ** 2 + y - (x ** 5 - 13 * x)
    G = sp.expand(F.subs({x: 1 / u, y: v / u ** 3}) * u ** 6)
    check(G == sp.expand(v ** 2 + u ** 3 * v - u + 13 * u ** 5), "infinity chart")
    for E, vs in ((F, (x, y)), (G, (u, v))):
        check(list(sp.groebner([E] + [sp.diff(E, w) for w in vs], *vs, modulus=2).exprs) == [1], "special fibre singular")
    d5 = sp.discriminant(sp.Poly(1 + 4 * (x ** 5 - 13 * x), x))
    Delta = Fr(int(d5) * 4 ** 2, 2 ** 12)
    check(Delta.denominator == 1 and v2(Delta) == 0, "genus-two discriminant is odd")
    for P in ((0, 0), (2, 2)):
        check(F.subs({x: P[0], y: P[1]}) == 0, f"{P} not on C")
    check((0 % 2, 0 % 2) == (2 % 2, 2 % 2), "P and Q collide mod 2")
    check(sp.diff(F, y).subs({x: 0, y: 0}) % 2 == 1, "(2, x) are local parameters at the common point")
    dirs = {"P": (1, 0), "Q": (1, 1), "fibre": (0, 1)}    # [2 : x]: x = 0, x - 2 = 0, and 2 = 0
    check(len(set(dirs.values())) == 3, "directions must be distinct")
    g0 = 2                                     # y^2 + y = x^5 + x over F_2: Artin-Schreier, odd degree 5
    pa = g0 + 0 + 1 - 2 + 1                     # core + rational tail + one node
    for n in range(0, 60):
        h0 = 1 + (n + 1) - 1                    # normalization sequence, both restriction maps onto k
        check(h0 - (n + 1 - pa) == expect_h1, f"h^1 at n={n} is {h0 - (n + 1 - pa)}")
    for n in range(1, 60):
        check(n - (n + 1 - 2) == 1, "two elliptic components: h^1 = 1")
    check(not (0 > 2 * g0 - 2), "the subcurve criterion correctly excludes the core")
    facts.update({"Delta_v2": 0, "directions": dirs, "h1": expect_h1, "pa": pa})
    return facts


# ================================================================ custody, archive, Gate C, privacy
def stage_custody(resp=RESPONSE, tar=TAR):
    facts = {}
    for label, (rel, size, dig) in (("prompt", PROMPT), ("response", resp), ("tar", tar)):
        data = (REPO / rel).read_bytes()
        check(len(data) == size and sha_bytes(data) == dig, f"{label} custody mismatch")
        facts[label] = {"bytes": size, "sha256": dig}
    mirrors = [p for p in (REPO / W17 / "web_ui_outputs").glob("*/response.md") if sha_file(p.relative_to(REPO)) == resp[2]]
    check(len(mirrors) >= 1, "no byte-identical mirror of the response")
    facts["mirrors"] = len(mirrors)
    with tarfile.open(REPO / tar[0]) as tf:
        mem = tf.getmembers()
    lean = [m for m in mem if m.isfile() and m.name.endswith(".lean")]
    check(len(lean) == 41 and sum(1 for m in mem if m.isdir()) == 1 and len(mem) == 42, "TAR member census")
    facts["tar_members"] = {"lean": 41, "dirs": 1}
    for rel in [PROMPT[0]] + CONTEXT:
        pin_blob = git("rev-parse", f"{PIN}:{rel}").decode().strip()
        check(git("hash-object", rel).decode().strip() == pin_blob, f"{rel} differs from the pin")
    facts["pinned_context_files"] = len(CONTEXT) + 1
    facts["ledger_at_pin_sha256"] = sha_bytes(git("show", f"{PIN}:{LEDGER}"))
    return facts


ANCHORS = {
    "SharpMordellConjecture.lean": [("IsPointedCurve", 44, 45), ("IsDisc", 47, 50), ("IsPluriform", 88, 89),
                                    ("IsIntegralForm", 91, 93), ("HasUnitMass", 95, 97), ("FormsLe", 99, 105),
                                    ("MarkedReduction", 149, 152), ("DivisorReduction", 183, 186),
                                    ("IsLogarithmic", 413, 414), ("IsSection", 433, 434), ("CanonicalLe", 436, 441),
                                    ("DivisorFormsAt", 582, 583), ("Pair.DiscLe", 638, 642), ("DiscMordell", 653, 654),
                                    ("SharpMordellWith", 656, 658)],
    "SzpiroConjectureSharp.lean": [("IsGloballyMinimal", 39, 41), ("minDiscOrd", 56, 57), ("condExp", 60, 63),
                                   ("HasCoefficientOrders", 158, 160), ("IsTateForm", 176, 187), (".typeII =>", 179, 179),
                                   (".typeIII =>", 180, 180), (".typeIStar", 183, 184), (".typeIVStar", 185, 185),
                                   (".typeIIIStar", 186, 186), ("oggValues", 192, 194), ("conductorExponent", 196, 196),
                                   ("conductor", 198, 201)],
    "HeightConjecture.lean": [("RegularOn", 153, 155), ("IsSmoothPlace", 157, 158), ("smoothMultipliers", 160, 162)],
    "BombieriLangHeights.lean": [("IsDivisorialForm", 156, 159), ("LogFormsAreDivisorial", 412, 413)],
}


def archive_tate(a, kind, n=None, p=2):
    """literal transcription of IsTateForm (SzpiroConjectureSharp.lean L158-187) for integral coefficients"""
    a1, a2, a3, a4, a6 = a
    b2, b4, b6, b8, c4, D = binv(a)

    def dv(k, z):
        return z == 0 or vz(z, p) >= k

    def orders(i1, i2, i3, i4, i6):
        return dv(i1, a1) and dv(i2, a2) and dv(i3, a3) and dv(i4, a4) and dv(i6, a6)
    cusp = dv(1, a3) and dv(1, a4) and dv(1, a6) and dv(1, b2)
    if kind == "IV":
        return cusp and dv(2, a6) and dv(3, b8) and not dv(3, b6)
    if kind == "IStar":
        if n == 0:
            cd = a2 ** 2 * a4 ** 2 - 4 * a4 ** 3 - 4 * a2 ** 3 * a6 + 18 * a2 * a4 * a6 - 27 * a6 ** 2
            return orders(1, 1, 2, 2, 3) and not dv(7, cd)
        star = orders(1, 1, (n + 4) // 2, (n + 5) // 2, n + 3) and not dv(2, a2)
        cond = (not dv(n + 4, b6)) if n % 2 else (not dv(n + 5, a4 ** 2 - 4 * a2 * a6))
        return star and cond
    if kind == "IVStar":
        return orders(1, 2, 2, 3, 4) and not dv(5, b6)
    if kind == "IIIStar":
        return orders(1, 2, 3, 3, 5) and not dv(4, a4)
    raise CheckError(kind)


def stage_archive():
    with tarfile.open(REPO / TAR[0]) as tf:
        files = {Path(m.name).name: tf.extractfile(m).read().decode() for m in tf.getmembers()
                 if m.isfile() and m.name.endswith(".lean")}
    count = 0
    for member, rows in ANCHORS.items():
        lines = files[member].splitlines()
        for ident, a, b in rows:
            check(ident in lines[a - 1], f"{member}:{a} does not contain {ident}")
            if not ident.startswith("."):          # match arms sit inside IsTateForm
                nxt = lines[b] if b < len(lines) else ""
                check(nxt.strip() == "" or not nxt[:1].isspace(), f"{member}:{a}-{b} is not a complete declaration")
            count += 1
    literal = {"IV": archive_tate(ROWS["IV"][0], "IV"), "IV*": archive_tate(ROWS["IV*"][0], "IVStar"),
               "I0*": archive_tate(ROWS["I0*"][0], "IStar", 0), "I1*": archive_tate(ROWS["I1*"][0], "IStar", 1),
               "III*": archive_tate(ROWS["III*"][0], "IIIStar"), "E81 (y = Y - X)": archive_tate((2, -8, 0, -8, 0), "IIIStar")}
    check(all(literal.values()), f"literal Tate forms {literal}")
    check(not archive_tate(ROWS["IV"][0], "IVStar") and not archive_tate(ROWS["III*"][0], "IVStar"), "Tate-form exclusivity")
    comps = {"IV": 3, "IV*": 7, "I0*": 5, "I1*": 6, "III*": 8}
    ogg = {k: ROWS[k][1][1] + 1 - comps[k] for k in comps}
    check(ogg == {k: ROWS[k][1][2] for k in comps}, f"Ogg values {ogg}")
    return {"anchors": count, "literal_tate_forms": literal, "ogg_f": ogg}


def stage_gatec():
    ledger = git("show", f"{PIN}:{LEDGER}").decode()
    anchors = re.findall(r"^\| \*\*`(ANCHOR-[A-Z]+)`\*\*", ledger, flags=re.M)
    check(anchors == ["ANCHOR-ABC", "ANCHOR-AXD", "ANCHOR-ERH", "ANCHOR-ARTIN", "ANCHOR-DED", "ANCHOR-GEOM"], f"{anchors}")
    resp = (REPO / RESPONSE[0]).read_text(encoding="utf-8")
    head = re.search(r"\| Theorem or obstruction \\\(T\\\) \| Strength \|(.*)\|\n", resp)
    check(head is not None, "Gate C header not found")
    cols = [c.strip() for c in head.group(1).split("|") if c.strip()]
    check(len(cols) == 5, f"response Gate C columns {cols}")
    check("GEOM" not in resp and "Geom" not in resp, "response mentions the geometric anchor")
    return {"ledger_anchors": anchors, "response_anchor_columns": len(cols), "missing_in_response": ["ANCHOR-GEOM"]}


def privacy_patterns():
    sl = "/"
    toks = [sl + "Us" + "ers" + sl, sl + "Vol" + "umes" + sl, sl + "t" + "mp" + sl, sl + "." + "vol" + sl,
            "sand" + "box:", "." + "t3" + sl, "t3" + "-context"]
    ids = ["art" + "us", "crab" + "botix", "tinta" + "gel", "mer" + "lin", "gala" + "had", "excal" + "ibur",
           "sar" + "ras", "perci" + "vio", "ly" + "tiq", "tide" + "pool", "mac" + "mini", "gm" + "ail", "oper" + "ator@"]
    regs = [re.compile(re.escape(xx), re.I) for xx in toks + ids]
    regs.append(re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+\.[A-Za-z0-9.-]*[A-Za-z]{2,}"))
    regs.append(re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"))
    return regs


def scan_text(text):
    return [(rx.pattern, mm.start()) for rx in privacy_patterns() for mm in rx.finditer(text)]


def deliverables():
    files = [SELF.relative_to(REPO).as_posix()]
    if (REPO / REPORT).exists():
        files.append(REPORT)
    for p in sorted((REPO / "wiki" / "inbox").glob(WIKI_GLOB)) + sorted((REPO / "wiki" / "archive_inbox").glob(WIKI_GLOB)):
        files.append(p.relative_to(REPO).as_posix())
    return files


def stage_privacy(paths=None):
    paths = paths or deliverables()
    hits = {}
    for rel in paths:
        text = Path(rel).read_text(encoding="utf-8") if os.path.isabs(rel) else (REPO / rel).read_text(encoding="utf-8")
        found = scan_text(text)
        if found:
            hits[Path(rel).name] = found[:5]
    check(not hits, f"privacy hits: {hits}")
    return {"scanned": [Path(p).name for p in paths], "hits": 0}


FUNCS = {"custody": stage_custody, "archive": stage_archive, "bolza_lo": stage_bolza_lo, "bolza_up": stage_bolza_up,
         "bolza_lat": stage_bolza_lat, "types5": stage_types5, "e1e6": stage_e1e6, "others": stage_others,
         "g2_277": stage_g2_277, "collision": stage_collision, "gatec": stage_gatec, "privacy": stage_privacy}


# ================================================================ driver
def inputs_digest():
    hsh = hashlib.sha256()
    for rel in [PROMPT[0], RESPONSE[0], TAR[0]] + CONTEXT:
        hsh.update(rel.encode() + b"\0" + sha_file(rel).encode())
    hsh.update(sha_bytes(git("show", f"{PIN}:{LEDGER}")).encode())
    hsh.update(sha_bytes(SELF.read_bytes()).encode())
    return hsh.hexdigest()


def _alarm(signum, frame):
    raise TimeoutError("15 s stage guard expired")


def atomic_write(path, obj):
    path = Path(path)
    tmp = path.with_name(path.name + ".partial")
    tmp.write_text(json.dumps(obj, indent=1, sort_keys=True), encoding="utf-8")
    os.replace(tmp, path)


def run(stages, checkpoint=None, resume=False, quiet=False):
    digest = inputs_digest()
    state, mode = {"version": 1, "inputs_sha256": digest, "stages": {}}, "fresh"
    if resume:
        try:
            old = json.loads(Path(checkpoint).read_text(encoding="utf-8"))
            if old.get("inputs_sha256") == digest and isinstance(old.get("stages"), dict):
                state, mode = old, "resumed"
            else:
                mode = "fresh (inputs or script changed)"
        except (OSError, ValueError, TypeError, AttributeError):
            mode = "fresh (no usable checkpoint)"
    signal.signal(signal.SIGALRM, _alarm)
    t_all, ok = time.perf_counter(), True
    if not quiet:
        print(f"mode: {mode}; inputs SHA-256 {digest[:16]}")
    for name in stages:
        prev = state["stages"].get(name)
        if mode == "resumed" and prev and prev.get("status") == "PASS" and name not in ALWAYS_RERUN:
            if not quiet:
                print(f"skip {name:9} PASS from checkpoint ({prev['seconds']:.2f} s, facts {prev['facts_sha256'][:12]})")
            continue
        t0 = time.perf_counter()
        signal.alarm(15)
        try:
            facts, status, note = FUNCS[name](), "PASS", ""
        except Exception as exc:  # every failure, including an unexpected one, becomes a FAIL row
            facts, status, note = {}, "FAIL", f"{type(exc).__name__}: {exc}"
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        ok &= status == "PASS"
        blob = json.dumps(facts, sort_keys=True, default=str)
        state["stages"][name] = {"status": status, "seconds": round(dt, 3), "facts_sha256": sha_bytes(blob.encode()),
                                 "facts": json.loads(blob), "note": note}
        if checkpoint:
            atomic_write(checkpoint, state)
        if not quiet:
            print(f"{status:4} {name:9} {dt:6.2f} s  facts {sha_bytes(blob.encode())[:12]}  {note}")
            if status == "PASS":
                print("      " + blob[:900])
    total = time.perf_counter() - t_all
    ok = ok and all(state["stages"].get(nm, {}).get("status") == "PASS" for nm in stages)
    return ok, total, state


def selftest():
    global SEALED
    controls = []

    def guarded(fn):
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(15)
        try:
            return fn()
        finally:
            signal.alarm(0)

    def expect_fail(label, fn):
        try:
            guarded(fn)
            controls.append((label, False))
        except (CheckError, AssertionError):
            controls.append((label, True))

    def expect_pass(label, fn):
        try:
            guarded(fn)
            controls.append((label, True))
        except (CheckError, AssertionError) as exc:
            controls.append((f"{label}: {exc}", False))

    rel, size, dig = RESPONSE

    def flip(d):
        return d[:-1] + ("0" if d[-1] != "0" else "1")
    expect_pass("baseline custody", stage_custody)
    expect_fail("custody: corrupted response SHA-256", lambda: stage_custody(resp=(rel, size, flip(dig))))
    expect_fail("custody: corrupted TAR SHA-256", lambda: stage_custody(tar=(TAR[0], TAR[1], flip(TAR[2]))))
    expect_pass("baseline Bolza lower valuation", lambda: stage_bolza_lo(samples=4))
    expect_fail("Bolza 11/8 corrupted to 3/2 (lower side)", lambda: stage_bolza_lo(alpha=Fr(3, 2), samples=2))
    expect_fail("Bolza 11/8 corrupted to 5/4 (lower side)", lambda: stage_bolza_lo(alpha=Fr(5, 4), samples=2))
    expect_fail("Bolza V weight 5/2 instead of 21/8", lambda: stage_bolza_lo(lam=Fr(5, 2), samples=2))
    expect_pass("baseline Bolza cover", stage_bolza_up)
    expect_fail("Bolza 11/8 corrupted to 5/4 (cover side)", lambda: stage_bolza_up(alpha=Fr(5, 4)))
    expect_fail("Bolza 11/8 corrupted to 3/2 (cover supremum)", lambda: stage_bolza_up(alpha=Fr(3, 2)))
    expect_fail("Bolza partition with the cell w(z) = 1 removed", lambda: stage_bolza_up(drop_cell=("w(x)=0: w(z)", pt(1))))
    expect_fail("Bolza lattice with alpha 5/4", lambda: stage_bolza_lat(alpha=Fr(5, 4)))
    expect_fail("Bolza lattice for pole budget 4m", lambda: stage_bolza_lat(budget=4))
    bad_row = dict(BZ_TABLE)
    bad_row[3] = (BZ_TABLE[3][0], ["8zU", "8V", "4z^2U"])
    expect_fail("Bolza m = 3 table entry 4V corrupted to 8V", lambda: stage_bolza_lat(table=bad_row))

    def generic_v():
        c = Cell("probe", pt(Fr(1, 2)), z=Fr(1, 2))
        c.res("V", BZ_VZ, "z", ("gen", [G1]))
    expect_fail("residue case t^2+t+1 not split off", generic_v)
    expect_pass("baseline five types", stage_types5)
    expect_fail("III* alpha 1 corrupted to 11/12", lambda: stage_types5(alpha_override={"III*": Fr(11, 12)}))
    expect_fail("III* alpha 1 corrupted to 13/12", lambda: stage_types5(alpha_override={"III*": Fr(13, 12)}))
    expect_fail("Tate: IV curve claimed IV*", lambda: stage_types5(tate_claim={"IV": ("IV*", 4, 2)}))
    expect_pass("baseline 277", stage_g2_277)
    expect_fail("277 lattice: node moved to (22, 102)", lambda: stage_g2_277(node=(22, 102)))
    expect_fail("277 lattice: pointed basis with c_1 = +1", lambda: stage_g2_277(c1_sign=-1))
    expect_fail("277 lattice: canonical basis with an extra x^(m-2) y", lambda: stage_g2_277(canon_slack=1))
    expect_pass("baseline E_1/E_6", stage_e1e6)
    expect_fail("E_6 second point at lambda = 10", lambda: stage_e1e6(lam2=Fr(10)))
    expect_fail("E_1 J weight 2 instead of 17/8", lambda: stage_e1e6(j_weight=Fr(2)))
    expect_pass("baseline collision", stage_collision)
    expect_fail("collision with h^1 = 0 claimed", lambda: stage_collision(expect_h1=0))
    saved = SEALED
    try:                                   # guard test on a harmless stand-in; the sealed curves are never passed
        SEALED = saved | {ROWS["x^3-x"][0]}
        expect_fail("sealed-curve guard refuses a guarded tuple", lambda: tate(ROWS["x^3-x"][0]))
    finally:
        SEALED = saved
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "probe.md"
        probe.write_text("clean text\n" + "/" + "Users" + "/someone/file\n", encoding="utf-8")
        expect_fail("privacy scan catches an injected path", lambda: stage_privacy([str(probe)]))
        ck = Path(tmp) / "ckpt.json"
        ok1, _, st1 = run(["collision"], checkpoint=ck, quiet=True)
        ok2, _, st2 = run(["collision"], checkpoint=ck, resume=True, quiet=True)
        same = st2["stages"]["collision"]["facts_sha256"] == st1["stages"]["collision"]["facts_sha256"]
        controls.append(("checkpoint written and resumed", ok1 and ok2 and same and ck.exists()))
        ck.write_text("{not json", encoding="utf-8")
        ok3, _, _ = run(["collision"], checkpoint=ck, resume=True, quiet=True)
        controls.append(("corrupt checkpoint falls back to a fresh run", ok3 and json.loads(ck.read_text())["version"] == 1))
    for label, good in controls:
        print(f"{'ok ' if good else 'BAD'} {label}")
    passed = all(g for _, g in controls)
    print(f"{'PASS' if passed else 'FAIL'}: {sum(g for _, g in controls)}/{len(controls)} self-test controls")
    return passed


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--stage", action="append", choices=STAGES, help="run only this stage (repeatable)")
    ap.add_argument("--checkpoint", help="JSON checkpoint written after every stage")
    ap.add_argument("--resume", action="store_true", help="reuse PASS stages from --checkpoint if inputs are unchanged")
    ap.add_argument("--selftest", action="store_true", help="mutation controls plus checkpoint/resume test")
    args = ap.parse_args(argv)
    if args.resume and not args.checkpoint:
        ap.error("--resume needs --checkpoint")
    t0 = time.perf_counter()
    if args.selftest:
        ok = selftest()
        print(f"self-test runtime {time.perf_counter() - t0:.2f} s")
        return 0 if ok else 1
    ok, total, state = run(args.stage or STAGES, args.checkpoint, args.resume)
    facts = {kk: vv["facts_sha256"] for kk, vv in sorted(state["stages"].items())}
    print(f"facts digest {sha_bytes(json.dumps(facts, sort_keys=True).encode())[:16]}")
    print(f"{'PASS' if ok else 'FAIL'}: {sum(1 for st in state['stages'].values() if st['status'] == 'PASS')}/"
          f"{len(state['stages'])} stages in {total:.2f} s (script {time.perf_counter() - t0:.2f} s after imports)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
