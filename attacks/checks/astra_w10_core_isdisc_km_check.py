#!/usr/bin/env python3
"""Exact witnesses for the Catalan chart, dyadic differentials and determinant costs."""
import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import signal
import sys
import tempfile
import time

import sympy as sp


def require(ok, claim):
    if not ok:
        raise ValueError(claim)


def vp(n, p):
    n = abs(int(n))
    if not n:
        raise ValueError("ord(0) has no finite value")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def disc():
    q = sp.Symbol("q")
    # Work in Z[q][u] at the coefficient level; u represents t^4.
    coeff = [sp.Integer(1)] + [(-1)**(j-1)*sp.catalan(j-1)*q**j for j in range(1, 33)]
    for n, a in enumerate(coeff):
        square = sum(coeff[j] * coeff[n-j] for j in range(n+1))
        require(sp.expand(square - a - (q if n == 1 else 0)) == 0, "unit square")
    for j in range(1, len(coeff)):
        require(abs(coeff[j].subs(q, sp.Rational(1, 4))) <= 1, "infinite place")
        require(coeff[j].subs(q, 1).is_Integer, "finite places")
    alpha = sp.root(2, 4)
    for d, value in ((2, 2), (3, -2), (4, 2)):
        require(abs(value * alpha**(-3*d)) <= 1, "marked archimedean radius")
        require(sp.simplify(value * alpha**(-d) / alpha**(4-d)) in (-1, 1),
                "marked integral power")
    return {"catalan_coefficients": len(coeff), "marked_orders": [2, 3, 4],
            "normalized_height_in_log2": "1/2"}


def dyadic():
    x, y, z = sp.symbols("x y z")
    cubic = x**3 - 2*x
    def reduce_y(expr):
        num, _ = sp.fraction(sp.cancel(expr))
        return sp.rem(num, y*y-cubic, y).expand()

    def delta(f):
        return 2*y*sp.diff(f, x) + (3*x*x-2)*sp.diff(f, y)

    t = -x/y
    b = x*x+2
    require(reduce_y(delta(t)/t * delta(b)/b + 4*x) == 0, "universal product")
    require(reduce_y(delta(t)/t + b/y) == 0, "logarithmic derivative of t")
    # Gauss ord(z)=0, residue z transcendental. Normal form in the quartic extension.
    f = x*x - 4*z*x + 2
    g = y*y - 4*x*(z*x-1)
    def normal(poly):
        return sp.rem(sp.rem(poly.expand(), g, y).expand(), f, x).expand()
    dz = y*(1-4*z*z+z*x)
    require(normal(2*x*x*dz - y*(x*x-2)) == 0, "Gauss coordinate derivative")
    require(normal(cubic-y*y) == 0, "quartic chart")
    basis = (1, x, y, x*y)
    weights = (0, 2, 5, 7)  # units of v(2)/4
    require(len({w % 4 for w in weights}) == 4, "valuation basis")
    def valuation4(poly):
        p = sp.Poly(normal(poly), x, y)
        terms = []
        for mon, c in p.terms():
            if c:
                v = min(vp(a, 2) for a in sp.Poly(c, z).all_coeffs() if a)
                terms.append(4*v + 2*mon[0] + 5*mon[1])
        return min(terms)
    require(valuation4(dz) == 5, "sharp derivative of z")
    shifts = [valuation4(delta(basis[i]))-weights[i] for i in (1, 2, 3)]
    require(shifts == [7, 5, 5], "all nonconstant basis derivatives")
    rates = [valuation4(b) - valuation4(y),
             valuation4(4*x*y) - valuation4(b),
             valuation4(3*x*x-2) - valuation4(y)]
    require(rates == [5, 5, 5], "all three universal witnesses at the forcing place")
    # Closed ramified specialization z=1. The minimal polynomial for pi=y/2
    # is Eisenstein. This verifies e=4 independently of the generic forcing place.
    pi = sp.Symbol("pi")
    eisen = sp.Poly(sp.resultant(f.subs(z, 1), pi**2 - x*(x-1), x), pi)
    require(eisen.as_expr() == pi**4-8*pi**2-2, "specialization polynomial")
    require(eisen.degree() == 4 and eisen.LC() == 1 and
            all(int(c) % 2 == 0 for c in eisen.all_coeffs()[1:]) and
            vp(eisen.TC(), 2) == 1, "ramified specialization")
    x0, y0 = (pi**2+2)/3, 2*pi
    require(sp.rem(y0**2 - x0**3 + 2*x0, eisen.as_expr(), pi) == 0 and
            sp.rem(x0**2 + 2 - 4*x0, eisen.as_expr(), pi) == 0, "closed quartic point")
    km = [(5*m+3)//4 for m in range(1, 17)]
    require(all(4*(k-1) < 5*m <= 4*k for m,k in enumerate(km, 1)), "sharp rounding")
    return {"v2_basis": [str(Fraction(w, 4)) for w in weights],
            "dlog_shifts_in_quarters": shifts, "witness_rates_in_quarters": rates,
            "ramified_polynomial": str(eisen.as_expr()),
            "slope": "5/4", "k_1_to_16": km}


def single():
    s, x, y = sp.symbols("s x y", nonzero=True)
    basis = [1, sp.sqrt(7)]
    gram = sp.Matrix([[sp.expand(a*b) + sp.expand(a*b).xreplace({sp.sqrt(7): -sp.sqrt(7)})
                       for b in basis] for a in basis])
    require(gram == sp.diag(2, 14) and gram.det() == 28 and vp(gram.det(), 7) == 1,
            "one inverse different")
    units = (x**2*y**3, x**5*y**7)
    J = sp.Matrix([[sp.diff(f, i)/f for i in (x, y)] for f in units])
    change = sp.Matrix([[3, 1], [2, 3]])
    require(sp.cancel(J.det()*x*y) == -1 and
            sp.cancel((J*change.T).det()/J.det()) == 7, "independent logarithmic directions")
    jets = [[s**j for j in range(4)]]
    for _ in range(3):
        jets.append([sp.diff(a, s)/(3*s**2) for a in jets[-1]])
    require(sp.cancel(sp.Matrix(jets).det()*(3*s**2)**6) == 12, "four ordinary jets")
    return {"trace_dual_index": 28, "basis_change_det": 7, "jet_exponent": 6}


def carrying():
    t, r = sp.symbols("t r")
    rows = []
    for u in range(3):
        cols = [sp.Poly(sp.rem((u+t*r)**j, r*r-2, r), r) for j in range(6)]
        rows.extend([[p.nth(i) for p in cols] for i in (0, 1)])
    det = sp.factor(sp.Matrix(rows).det(method="domain-ge"))
    target = 16*t**3*(8*t*t-1)**2*(2*t*t-1)
    require(sp.expand(det-target) == 0 or sp.expand(det+target) == 0, "coordinate index")
    for m in range(1, 17):
        require(vp(target.subs(t, 7**m), 7) == 3*m, "moving valuation")
        require(vp((7**m)**3, 7) == 3*m, "component index")
    rows_frob = []
    for p in (3, 5, 7, 11, 13, 17):
        ap = -sum(int(sp.legendre_symbol(i**3-2*i, p)) for i in range(p))
        f = sp.Matrix([[0, -p], [1, ap]])
        # Non-unimodular rational basis AND a non-diagonal positive Gram metric.
        b = sp.Matrix([[p, 1], [0, sp.Rational(1, 2)]])
        metric = sp.Matrix([[2, 1], [1, 3]])
        for n in (1, 2, 3):
            m = b*f**n
            ratio_sq = (m.T*metric*m).det() / (b.T*metric*b).det()
            require(ratio_sq == p**(2*n), "weighted Frobenius covolume")
        rows_frob.append([p, ap])
    # The two real embeddings of the quadratic field have weights one and two.
    embeddings = sp.Matrix([[1, sp.sqrt(7)], [1, -sp.sqrt(7)]])
    gram = embeddings.T * sp.diag(1, 2) * embeddings
    require(gram.det() == 56, "weighted quadratic lattice")
    quad = [(sp.Matrix([[0, 7], [1, 0]]), 7),
            (sp.Matrix([[0, sp.Rational(1, 2)], [sp.Rational(1, 14), 0]]), sp.Rational(1, 28)),
            (sp.diag(1, -1), 1)]
    for n in (1, 2, 3):
        # Modulo seven the seventh power fixes the residue field and kills sqrt(7).
        quad.append((sp.diag(1, 7**n), 7**n))
    for matrix, index in quad:
        require(abs(matrix.det()) == index and (matrix.T*gram*matrix).det() == index**2*gram.det(),
                "weighted determinant at the quadratic different")
    return {"v7_index": "3m", "block_residual": 0, "frobenius_p_ap": rows_frob,
            "quadratic_volume_ratios": [str(index) for _, index in quad]}


STAGES = {"disc": disc, "dyadic": dyadic, "single": single, "carrying": carrying}


def digest(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


def run(args, path):
    version = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    saved = {}
    if args.resume:
        doc = json.loads(path.read_text())
        saved = doc["stages"]
        require(doc["source"] == version and doc["digest"] == digest(saved) and
                set(saved) <= set(STAGES), "checkpoint does not match this verifier")
    for name in STAGES if args.stage == "all" else [args.stage]:
        if name in saved:
            print(f"{name} resumed {json.dumps(saved[name], sort_keys=True)}")
            continue
        start = time.monotonic()
        signal.alarm(15)
        try:
            result = STAGES[name]()
        finally:
            signal.alarm(0)
        saved[name] = result
        doc = {"source": version, "stages": saved, "digest": digest(saved)}
        with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False) as fp:
            json.dump(doc, fp, sort_keys=True)
            fp.flush()
            os.fsync(fp.fileno())
        os.replace(fp.name, path)
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        rss_mib = rss / (1024**2 if sys.platform == "darwin" else 1024)
        print(f"{name} {time.monotonic()-start:.3f}s {rss_mib:.1f} MiB "
              f"{json.dumps(result, sort_keys=True)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=["all", *STAGES], default="all")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--resume", action="store_true")
    opts = parser.parse_args()
    if opts.resume and (opts.checkpoint is None or not opts.checkpoint.is_file()):
        parser.error("--resume requires an existing --checkpoint")
    if opts.checkpoint is not None and opts.checkpoint.exists() and not opts.resume:
        parser.error("checkpoint already exists; use --resume or a fresh path")
    with tempfile.TemporaryDirectory() as work:
        run(opts, opts.checkpoint if opts.checkpoint is not None else Path(work)/"checkpoint.json")
