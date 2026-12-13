#!/usr/bin/env python3
"""S01-S12. Python >=3.10, NumPy, SciPy with milp, SymPy >=1.14.

Run with python3 -B and optionally --inputs DIR. Use the private collection
directory with one child directory per response, or put the six receipt
files beside this checker as S06.py, S06.ref, S08.py, S08.ref, S12.py,
S12.ref. Names are conveniences. Each pinned main runs in an isolated
interpreter. Extra S08 helper tests run here on the same pinned code.
No download, installation, repository or scratch writes.
"""
import argparse
import ast
import hashlib
import math
import os
import re
import subprocess
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

import sympy as sp


PINS = {
    "S06": ("421dc96f559fa560305cc784549f470b8c30a5cb8ca45522d7a20c57f2b1cf7e",
            "9593fa8434519f3e412bd192e888705d1fc83c8181a68b2b3669464220d21e4e"),
    "S08": ("cfb014154d053a927fe3b32dd7e9fcac7210dcbfd59be843fc4d16eafecafb3a",
            "669c970a24a6dd323d97693907908793e7a61ec0e537c8d32be25a7bc6534373"),
    "S12": ("6f5fc94479460d0e6b22e2606fbf89d6dff715fb48b5448ee88d03322ee759cb",
            "fd82a94f799b5a230ff68ff33807d4e1b61c9868154f53be3f3b09ecf89ca718"),
}
MUTATIONS = []


def require(ok, what):
    if not ok:
        raise ValueError(what)


def challenge(name, predicate, good, bad):
    """Same predicate on both inputs. Exceptions are never counted as kills."""
    require(predicate(good), f"{name} positive control failed")
    require(not predicate(bad), f"{name} mutation survived")
    require(name not in MUTATIONS, "duplicate control")
    MUTATIONS.append(name)


def inputs(folder):
    here = Path(__file__).resolve().parent
    roots = [folder] if folder else [here, *(here.parent / "wave-20").glob("*/scouts_56pro")]
    data = {}
    for root in roots:
        for pattern in ("S[01][0-9].py", "S[01][0-9].ref", "*/W20*"):
            for path in root.glob(pattern):
                if path.is_file() and path.stat().st_size <= 20000:
                    raw = path.read_bytes()
                    data[hashlib.sha256(raw).hexdigest()] = raw
    for tag, pair in PINS.items():
        require(all(h in data for h in pair), f"{tag} missing or altered receipt pair")
    return {tag: tuple(data[h] for h in pair) for tag, pair in PINS.items()}


def compare_s06(actual, ref):
    # All printed fields, including complex numbers, residuals and tail estimates.
    floats = re.compile(r"[+-]?\d+\.\d+(?:e[+-]?\d+)?")
    require(floats.sub("~", actual) == floats.sub("~", ref), "S06 structure or integers")
    got, want = (list(map(float, floats.findall(s))) for s in (actual, ref))
    for x, y in zip(got, want, strict=True):
        tol = 0 if 0 < abs(y) < 1e-22 else 1e-10
        require(math.isclose(x, y, rel_tol=1e-12, abs_tol=tol), "S06 floating field")
    residues = [float(z) for z in re.findall(r"(?:residual |difference=|error |shuffle )(\S+)", actual)]
    require(len(residues) == 11 and max(map(abs, residues)) < 1e-10, "S06 residuals")
    print("S06 max printed residual", max(map(abs, residues)))


def normalize_s08(s):
    # Keep every exact field. Compare floating LP hints to the predicted optima.
    rows = []
    for line in s.splitlines():
        if line.startswith("{"):
            row = ast.literal_eval(line)
            row.pop("seconds", None)
            if "rank" in row:
                k = row["min_cap"]
                require(abs(row.pop("LP_objective_at_cap_k-1") - (k-1)/k) < 1e-8, "S08 LP")
            rows.append(row)
        elif line.startswith("LP objective "):
            require(abs(float(line.split()[-1]) - 10) < 1e-8, "S08 gap LP")
        else:
            rows.append(line)
    cases = [(row["rank"], row["min_cap"]) for row in rows if isinstance(row, dict) and "rank" in row]
    require(cases == list(product((60, 90, 120), (2, 3))), "S08 incomplete run")
    return rows


def replay(pairs):
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1")
    for tag, (script, reference) in pairs.items():
        args = ["--full"] if tag == "S08" else []
        proc = subprocess.run([sys.executable, "-I", "-B", "-", *args], input=script,
                              stdout=subprocess.PIPE, check=True, env=env, timeout=240)
        out = proc.stdout
        if tag == "S06":
            compare_s06(out.decode(), reference.decode())
        elif tag == "S08":
            require(normalize_s08(out.decode()) == normalize_s08(reference.decode()), "S08 exact fields")
        else:
            require(out == reference, "S12 stdout bytes")
        print(tag, "replayed", *args, "stdout sha256", hashlib.sha256(out).hexdigest(), flush=True)


def vp(a, p):
    a = abs(a)
    require(a > 0 and p >= 2, "valuation domain")
    v = 0
    while a % p == 0:
        v += 1
        a //= p
    return v


def contacts():
    rows = []
    for r, p, sign in [(13, 3, -1), (47, 5, 1), (675, 7, -1), (3675, 13, 1)]:
        require(vp(r**16 + sign*4, p) == 3, "S01 pole")
        rows.append(tuple(vp(r**n-16, p) - vp(r**n+16, p) for n in (16, 32)))
    require(rows == [(1, 3), (1, 3), (0, 3), (0, 3)], "S01 starts")
    challenge("01-start", lambda col: all(row[col] == 3 for row in rows), 1, 0)
    for r in (3, 5, 7, 11, 13):
        hits = [[j for j in (1, 3, 5, 7) if (r**4+2*t**j) % 17 == 0] for t in (2, 8, 9, 15)]
        require(sorted(hits) == [[1], [3], [5], [7]], "S03 residue signatures")
    challenge("03-single-place", lambda count: count == len(hits[0]), 1, 4)
    require((vp(7**8-4, 3), vp(7**8+4, 3)) == (3, 0), "S02 branch")
    print("S01 valuation pairs", rows, "S03 five permutations")


def period():
    # Series division of the two period sums, independent of the Riccati equation.
    b, a, e = [], [0], []
    for n in range(512):
        m = n + 1
        b.append(math.comb(2*n, n)**2)
        top, rem = divmod(b[n]*(2*n+1), m)
        require(rem == 0, "S02 integrality")
        a.append(top - sum(b[j]*a[m-j] for j in range(1, m)))
        if m > 1:
            require(m*a[m] == 16*(m-2)*a[m-1] + 4*sum(a[j]*a[m-j] for j in range(1, m)),
                    "S02 recurrence")
        f = m.bit_length()-1 + 3*m.bit_count()-3
        require(vp(a[m], 2) == f, "S02 carries")
        e.append(4*m-3-f)
        require(F(a[m], 2*16**n).denominator == 2**e[-1], "S02 reduced denominator")
    require(all(x < y for x, y in zip(e, e[1:])), "S02 monotone")
    challenge("02-carry", lambda c: vp(a[7], 2) == 2 + c*((7).bit_count()-1), 3, 2)
    challenge("02-index", lambda j: e[7] == 4*7+1-vp(a[j], 2), 8, 7)
    z = sp.Symbol("z")
    g = [sp.Rational(a[n+1], 2*(-16)**n) for n in range(9)]

    def pade(d):
        system = sp.Matrix(d, d, lambda i, j: g[d+i-j])
        q = [1, *system.LUsolve(-sp.Matrix(g[d+1:2*d+1]))]
        coeffs = [sum(q[j]*g[i-j] for j in range(min(d, i)+1)) for i in range(2*d+1)]
        require(coeffs[d+1:] == [0]*d, "S02 contact")
        return tuple(sum(v*z**i for i, v in enumerate(c)) for c in (coeffs[:d+1], q))

    p3, q3 = pade(3)
    p4, q4 = pade(4)
    det = sp.expand(p3*q4-p4*q3)
    challenge("02-Pade-sign", lambda s: det == s*1225*z**7/2**26, 1, -1)
    for r in (3, 5, 7, 13, 43):
        c = r**16+16
        require(det.subs(z, sp.Rational(16, c)) == sp.Rational(4900, c**7), "S02 reciprocal")
    print("S02 512 coefficients, last exponent", e[-1], "Pade", det)


def phase_family(t, p):
    if p == 3:
        m, n = 2*t**3+2*t*t+2*t+1, t*t
        z = (t+1)*(t*t+1)*(2*t*t+2*t+1)
        return m, n, m*n, m*n*z
    u, v = 2*t*t-2*t+1, 2*t
    m, n = u*u-v*v, 2*u*v
    z = (2*t*t-1)*(u*u+v*v)
    c = (m+n)*(m*m+n*n)
    return m, n, c*m*n, z*m*n*(c*n+m**4)


def mixing():
    # The difference of products is integral on any common stable lattice.
    a, b = sp.symbols("a b")
    u, l = sp.Matrix([[1, a], [0, 1]]), sp.Matrix([[1, 0], [b, 1]])
    diff = u*l-l*u
    require(diff == sp.diag(a*b, -a*b) and diff**2 == (a*b)**2*sp.eye(2), "S04 mixed")
    # Conjugate to the lattice of pairs congruent mod 3. The involution
    # diag(1,-1) need not preserve it, although the difference does.
    s = sp.Matrix([[1, 0], [1, 3]])
    U, L = (s.inv()*g.subs({a: 3, b: 3})*s for g in (u, l))
    require(all(x.is_integer for x in [*U, *L]), "S04 lattice stability")
    delta = U*L-L*U
    require(delta == sp.Matrix([[9, 0], [-6, -9]]), "S04 integral difference")
    ker = [(x, y) for x, y in product(range(27), repeat=2)
           if 9*x % 27 == 0 and (6*x+9*y) % 27 == 0]
    challenge("04-kernel-size", lambda n: n == len(ker) == abs(delta.det()), 81, 9)
    challenge("04-kernel-power", lambda e: all(e*x % 27 == e*y % 27 == 0 for x, y in ker), 81, 9)
    print("S04 sheared lattice, difference kernel mod 27", len(ker))


def phases():
    t = sp.Symbol("t")
    for p in (3, 5):
        m, n, x, y = phase_family(t, p)
        equation = lambda Y: sp.expand(Y**2-x*(x+m**p)*(x+n**p)) == 0
        challenge(f"04-point-{p}", equation, y, y+m*n)
        count = 0
        for s in range(2, 34):
            m, n, x, y = phase_family(s, p)
            require(math.gcd(m, n) == 1 and m > 1 and m % 2 == 1 and m != n, "S04 coprime")
            a, b = m**p, n**p
            x2 = F((x*x-a*b)**2, 4*y*y)
            if p == 3:
                require(0 < x2 < F((m*n)**2, 4), "S04 duplication bound")
            # Independent group law for [p]P on y^2=x^3+(a+b)x^2+abx.
            X, Y = F(x), F(y)
            for i in range(1, p):
                slope = (3*X*X+2*(a+b)*X+a*b)/(2*Y) if i == 1 else (Y-y)/(X-x)
                X = slope**2-a-b-X-x
                Y = slope*(x-X)-y
                if i == 1:
                    require(X == x2, "S04 doubling")
            for q, h in sp.factorint(m*n).items():
                if q == 2:
                    continue
                unit = n if m % q == 0 else m
                require(pow(int(unit), int((q-1)//2), int(q)) == 1, "S04 split")
                require(vp(x, q) == h and vp(X.numerator, q)-vp(X.denominator, q) >= p*h,
                        "S04 half component")
                count += 1
        print("S04 exponent", p, "32 starts, odd support incidences", count)
    challenge("04-multiple", lambda k: (k*2) % 20 == 10, 5, 4)
    challenge("04-annihilator", lambda d: d % 3 == 0, 3*2, 4*2)
    require(48**3 % 37 != 0, "S04 nonintegral j")


def cubic():
    # Multiplication by theta, columns in the power basis.
    t = sp.Matrix([[0, 0, -1], [1, 0, 3], [0, 1, 4]])
    v = [(t**j).trace() for j in range(5)]
    gram = sp.Matrix(3, 3, lambda i, j: v[i+j])
    require(gram.det() == 17*41 and all(sp.isprime(p) for p in [17, 41]), "S05 discriminant")
    w = sp.Matrix(v[:3])
    proj = 3*gram-w*w.T
    challenge("05-cross", lambda k: proj[1:, 1:] == sp.Matrix([[50, k], [k, 866]]), 203, 202)
    shear = sp.Matrix([[1, -4], [0, 1]])
    reduced = shear.T*proj[1:, 1:]*shear
    require(reduced == sp.Matrix([[50, 3], [3, 42]]), "S05 reduced Gram")
    challenge("05-min", lambda k: min((sp.Matrix(u).T*reduced*sp.Matrix(u))[0]
              for u in product(range(-2, 3), repeat=2) if any(u)) == 3*k, 14, 13)
    for m in (2, 3, 10, 100):
        h = 3*m**3*gram + (1-m**3)*w*w.T
        Q = gram.inv()*h/(3*m**2)
        eta = 3*(Q**2).trace()/Q.trace()**2-1
        require(Q.det() == 1 and eta == 2*(m**3-1)**2/sp.Integer(1+2*m**3)**2 < F(1, 2),
                "S05 anisotropy")
    print("S05 traces", v, "three times reduced Gram", reduced.tolist())


def chen():
    # Formal endpoint and shuffle algebra. No period approximations enter here.
    x, y, j, c, d, base = sp.symbols("x y j c d base")
    for u, v in product((-1, 1), repeat=2):
        a, b = (c if u == -1 else 0), (d if v == -1 else 0)
        s = u*v
        h = a*b/2 if s == 1 else base
        L, M = x-a, y-b
        K = j-h-a*M
        other = x*y-j-(a*b-h)-b*L
        dual = s*j-(a*b-h)-b*(-u*x-a)
        require(sp.expand(K+other-L*M) == 0, "S06 shuffle")
        check = lambda sign: sp.expand(K-s*dual-sign*b*L+a*M) == 0
        require(check(1), "S06 reciprocal")
        if (u, v) == (1, -1):
            challenge("06-basepoint", check, 1, 0)
    challenge("06-inverse", lambda k: (37*k+1) % 13 == 0, 7, 6)
    challenge("06-coprime", lambda q: math.gcd(11, q) == 1, 13, 11)
    for p in (2, 3, 5):
        scales = [F(p)] + [F(1, p)]*p
        residual = (p+1-sum(z*z for z in scales))/p
        require(sum(scales) == p+1 and residual == -F((p-1)**2*(p+1), p*p), "S06 tangent")
    challenge("06-lift", lambda degree: sum(z**degree for z in scales) == 5+1, 1, 2)
    print("S06 four sign pairs and three tangent tests")


def smith():
    from sympy.matrices.normalforms import smith_normal_form

    def exponents(matrix):
        d = smith_normal_form(matrix, domain=sp.ZZ)
        return sorted(vp(int(z), 2) for z in d.diagonal() if z)

    c, d = sp.Matrix([[2, 2], [2, 4]]), sp.Matrix([[3, 4], [2, 4]])
    for size in (2, 3, 4):
        a, b = (sp.diag(m, 2*sp.eye(size-2)) for m in (c, d))
        for m in (a, b):
            require(m.det() == 2**size and max(m) == 4 and sum(bool(z) for z in m) == size+2,
                    "S07 scalar screens")
        ea, eb = exponents(a), exponents(b)
        require(ea == [1]*size and eb == [0]+[1]*(size-2)+[2], "S07 elementary divisors")
        require(exponents(sp.kronecker_product(a, b)) == sorted(i+j for i in ea for j in eb),
                "S07 tensor")
        for t in (F(3, 4), F(1, 2), F(1, 4)):
            require(sum(t**i for i in eb)-sum(t**i for i in ea) == (1-t)**2, "S07 gap")
    challenge("07-Smith", lambda m: exponents(m) == [1, 1], c, d)
    print("S07 Smith spectra, tensor products and nine rational gaps")


def boxes(script):
    def feasible(data):
        cap, target = data
        return any(6*x+9*y+20*z == target for x, y, z in product(range(-cap, cap+1), repeat=3))

    challenge("08-cap", feasible, (3, 7), (2, 7))
    challenge("08-target", feasible, (2, 6), (2, 7))
    require(6*F(7, 6) == 7 and 9*3-20 == 7, "S08 gap controls")
    # Use only the already digest-checked S08 code. Independently exercise helpers
    # that its main program skips, including failure cases for missing guards.
    ns = {"__name__": "s08_checked"}
    exec(compile(script, "S08", "exec"), ns)
    np = ns["np"]
    for dim, normal in [(2, (-1, 1)), (3, (-1, -1, 1))]:
        mat, b = ns[f"projection_{dim}d"]()
        row = np.array(normal, dtype=object)
        require(list(row @ mat) == [1]*79 and row @ b == 632 > 553, "S08 support direction")
    basis, index, _ = ns["saturate_columns"](sp.diag(10**18, 1, 1))
    require(index == 10**18 and abs(basis.det()) == 1, "S08 Smith saturation")
    require(ns["verify_cg_cut"]([[2]], [3], [F(1, 2)]) == ([1], 1), "S08 CG floor")
    g = np.array([[1], [0]])
    p = (2, 0)
    require(ns["zonotope_2d_min_slack"](g, p, 1)[0][0] == 0 and p[0] > 1, "S08 span guard")
    require(ns["verify_witness"](np.array([[1]]), np.array([1]), 1, [F(3, 2)]), "S08 coercion")
    challenge("08-integral-input", lambda x: x == int(x) and abs(x) <= 1, 1, F(3, 2))
    print("S08 reproduced rank and truncation pitfalls, gap, projections, small Smith and CG tests")


def analytic():
    # Signed projection on a whole orbit of a cyclic shift, no cut endpoints.
    w = (F(1), F(-1, 8), F(-1, 8))
    a = (1, 2, 2)
    proj = lambda k: sum(w[i]*a[(i+k) % 3] for i in range(3))
    lhs = proj(0)*(4*proj(0)-proj(1)-F(4, 3)*proj(-1))
    rhs = (4-1-F(4, 3))*proj(0)**2
    require(lhs == -F(43, 48) and rhs == F(5, 12), "S09 shift")
    challenge("09-leak", lambda leak: lhs >= rhs-leak, rhs-lhs, 0)
    counts = [sum(min(n, 23-n) == c for n in range(1, 5)) for c in range(1, 12)]
    challenge("09-occupancy", lambda bound: bound == 11*max(counts), 11, 22)
    alpha = F(6770248941436581, 10**16)
    beta = (12-alpha)/14
    require(10*(1-beta)+2*(1-beta)+1-2*beta == 1+alpha, "S09 conditional boundary")
    for p, k in product((3, 5, 7), (2, 3, 4)):
        q = p**k
        phi = q-q//p
        require((phi-phi//p)*q == phi**2, "S10 Gauss row")
    u = sp.Symbol("u")
    # u is log(q), coefficient of t^-1 in exp(2*u*t) times t^-2.
    t = sp.Symbol("t")
    residue = sp.residue(sp.exp(2*u*t)/t**2, t, 0)
    challenge("10-germ", lambda z: z == residue, 2*u, 0)
    require(4-8*F(5, 8) == -1, "S10 summation endpoint")
    print("S09 signed test", lhs, rhs, "conditional boundary", float(beta), "S10 nine rows")


def square_packet():
    nmax = 4096
    a = [0]*(nmax+1)
    for r in range(1, math.isqrt(nmax)+1):
        a[r*r] = (-1)**sum(sp.factorint(r).values()) * r

    def matches(values):
        # Multiply the Dirichlet series by zeta(2s-1).
        coeff = [0]*(nmax+1)
        for k in range(1, math.isqrt(nmax)+1):
            for n in range(1, nmax//(k*k)+1):
                coeff[k*k*n] += k*values[n]
        target = [0]*(nmax+1)
        for k in range(1, math.isqrt(math.isqrt(nmax))+1):
            target[k**4] = k*k
        return coeff == target

    for index in (4, 16):
        bad = a.copy()
        bad[index] *= -1
        challenge(f"11-a{index}", matches, a, bad)
    require(a[1] == 1 and a[4] == -2, "S11 Laurent obstruction")
    print("S11 Dirichlet convolution through", nmax)


def jets():
    # Coefficientwise differentiation of z=1-product, checked independently.
    n = 32
    poly = [1]+[0]*n
    for d in range(1, n+1):
        for i in range(n, d-1, -1):
            poly[i] -= poly[i-d]
    sigma = [sum(d for d in range(1, i+1) if i % d == 0) for i in range(n+1)]

    def compare(use_product):
        return all(-i*poly[i] == sigma[i]+use_product*sum(poly[j]*sigma[i-j] for j in range(1, i))
                   for i in range(1, n+1))

    challenge("12-log-derivative", compare, 1, 0)
    gram = sp.diag(4, sp.Rational(1, 4))
    s, lam = sp.Matrix([1, 0]), sp.Matrix([[0, 1]])
    bound2 = (s.T*gram*s).det()*(lam*gram.inv()*lam.T).det()
    require((lam*s).det() == 0 and bound2 == 16 and 25**2 > bound2*4, "S12 vacuity")
    def valid_implication(test):
        for matrix, local in [(sp.diag(1, 5), 5), (sp.diag(1, 0), 25)]:
            bound = sp.sqrt((matrix.T*matrix).det())
            if test(local, bound) and matrix.det() != 0:
                return False
        return True

    challenge("12-strict", valid_implication, lambda m, b: m > b, lambda m, b: m >= b)
    for a, b, delta, c2 in [(1, 8, 82944, 78), (1, 48, 88510464, 13),
                            (16, 6561, 7627034435501297664, 99)]:
        require(16*(a*b*(a+b))**2 == delta, "S12 Frey")
        require(pow(-a*b, -1, 125) == c2, "S12 jet unit")
    print("S12 log derivative through 32, rank and Frey controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path)
    pairs = inputs(parser.parse_args().inputs)
    contacts()
    period()
    mixing()
    phases()
    cubic()
    chen()
    smith()
    boxes(pairs["S08"][0])
    analytic()
    square_packet()
    jets()
    require(len(MUTATIONS) >= 12, "coverage")
    print("REJECTED", len(MUTATIONS), *MUTATIONS, flush=True)
    replay(pairs)
    print("PASS S01-S12 | 3/3 attachment replays | Gate C: 0/6")


if __name__ == "__main__":
    main()
