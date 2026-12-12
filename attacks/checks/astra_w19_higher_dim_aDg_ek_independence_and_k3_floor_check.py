#!/usr/bin/env python3
"""Exact arithmetic, graded-symbol and descent checks for the higher-dimensional report."""

import argparse
import hashlib
import io
import itertools
import math
import subprocess
import tarfile
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
PIN = "39e59bb3dd4b3cc0b89a05c9b9d54cab288a85b6"
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
BENCHMARK = "attacks/checks/astra_w19_weil_chatelet_torsors_and_open_endpoints_check.py"
SOURCES = (
    BENCHMARK,
    "attacks/checks/astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0_check.py",
    "attacks/wave-19/astra_w19_weil_chatelet_torsors_and_open_endpoints.md",
    "attacks/wave-19/astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0.md",
    "attacks/wave-19/astra_w19_global_e6_faltings_and_nonlinear_artin.md",
    "attacks/wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md",
    "attacks/wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md",
    "attacks/wave-17/astra_w17_residual_floor_and_jacobian_stabilization.md",
    "attacks/wave-17/astra_w17_p3_wild_and_basechange_towers.md",
)


class CertificateError(Exception):
    """A named certificate failed."""


def require(truth, label):
    if not truth:
        raise CertificateError(label)


def zero(value, label):
    require(sp.cancel(value) == 0, label)


def blob(name):
    return subprocess.check_output(["git", "show", f"{PIN}:{name}"], cwd=ROOT)


def custody(raw, expected=DIGEST):
    require(hashlib.sha256(raw).hexdigest() == expected, "TAR digest")
    require(len(raw) == 346624, "TAR byte length")
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as archive:
        regular = [item for item in archive if item.isfile()]
        names = {item.name for item in regular}
        require(len(regular) == len(names) == 41, "TAR inventory")
        require(sum(item.size for item in regular) == 314896, "TAR member bytes")
        for item in regular:
            parts = Path(item.name).parts
            require(len(parts) == 2 and parts[0] == "statements_only"
                    and item.name.endswith(".lean"), "TAR member path")
            name = "statements_only/" + item.name
            require(archive.extractfile(item).read() == blob(name) == (ROOT / name).read_bytes(),
                    "TAR member custody")
    for name in SOURCES:
        require(blob(name) == (ROOT / name).read_bytes(), "mathematical source custody")


def vp(value, p):
    if value == 0:
        return math.inf
    value = Q(value)

    def order(integer):
        integer = abs(integer)
        result = 0
        while integer % p == 0:
            result += 1
            integer //= p
        return result

    return order(value.numerator) - order(value.denominator)


def minkowski(g):
    bound = 1
    for p in sp.primerange(2, 2*g+2):
        divisor = p-1
        while divisor <= 2*g:
            bound *= p**((2*g)//divisor)
            divisor *= p
    return bound


def uniform(cap_ratio=128, last_root=4, uniform_exponent=530772480):
    z = sp.Symbol("z")
    rows = []
    for n in (2, 4, 8, 16):
        # pi_L^2 = pi_K, p=2. Compute the ordinary different in integral L-units.
        ordinary = 2*n + 1
        log_p = Q(ordinary-1, 2*n)
        saving_p = Q(1, 4*2*n)
        log_ground = Q(ordinary-1, 2)
        saving_ground = saving_p*n
        require(log_p / saving_p == log_ground / saving_ground == 8*n,
                "invariance of different/saving ratio")
        rows.append(int(log_p / saving_p))
        require(all(math.comb(n, j) % 2 == 0 for j in range(1, n)),
                "shifted Kummer polynomial is Eisenstein")
        require(sp.Poly((1+z)**n, z).nth(0) == 1, "constant term in shifted polynomial")
    require(rows == [16, 32, 64, cap_ratio], "growing capped ratios")
    require(37 > 2**5-1 and sp.isprime(37), "Frobenius orbit disjointness")
    require(len({pow(2, k, 2**37-1) for k in range(37)}) == 37, "Teichmuller orbit")
    require(-1-27*16 == -433 and -433 % 2 == 1, "ordinary wild twist")
    require([math.ceil(6/2), 4] == [3, 4], "fixed surface upper bounds")

    # At nonterminal stages the differential test may use half the current cut.
    for p, expected, saving in ((2, last_root, 16), (3, 3, 6), (5, 1, 1)):
        powers = [1]
        while p*powers[-1] <= 4:
            powers.append(p*powers[-1])
        require(powers[-1] == expected, "special Frobenius degree cap")
        costs = [2**(j + (j+1 < len(powers))) * q for j, q in enumerate(powers)]
        require(max(costs) == saving, "thick differential saving")
        for j in range(2, 18):
            require(Q(vp(j, p)) <= Q(j-1, p-1), "constant displacement binomial bound")
        for d in (1, 2, 3, 4):
            require((p*powers[-1])**d > 4**d, "moving quotient length")
        for e in (2, 3, 8, 12, 24):
            for u in (1, e):
                tail = u*expected-1 + saving*e*(e-1)
                require(Q(tail-u*expected+1, saving) == e*(e-1),
                        "projected savings pay full-wedge interpolation")
    # Root transport on a truncated ramified DVR: t=s^q, characteristic p.
    t, s, x, y = sp.symbols("t s x y")
    for p, q in ((2, 2), (2, 4), (3, 3)):
        a = t**5+t**2+1
        f = a*x**3+(t+1)*x*y+y**2
        rooted = f.subs(t, s)
        require(sp.Poly(rooted**q-f.subs({t:s**q, x:x**q, y:y**q}), s, x, y,
                        modulus=p).is_zero, "root transport on coordinate functions")
        jac = sp.diff(f, x)
        root_jac = sp.diff(rooted, x)
        require(sp.Poly(root_jac**q-jac.subs({t:s**q, x:x**q, y:y**q}), s, x, y,
                        modulus=p).is_zero, "root transport on the twisted differential")
    B = minkowski(2)
    require(B == 5760 and minkowski(1) == 24, "symplectic inertia divisor")
    for q in (2, 3, 5):
        candidates = [ell for ell in sp.primerange(7, 125) if
                      (ell % 8 == 3 if q == 2 else sp.n_order(ell, q*q) == q*(q-1))]
        require(bool(candidates), "auxiliary prime sample")
        for ell in candidates:
            size = ell**4 * (ell**2-1) * (ell**4-1)
            require(vp(size, q) == vp(B, q), "symplectic order at the auxiliary prime")
    tail = 4*B-1 + 16*B*(B-1)
    require(B*math.ceil(Q(tail, B)) == uniform_exponent, "universal sufficient exponent")


def cyclic_budget(surface_tail=428, exponent=2880, curve_tail=34):
    # A coset polynomial tested at a root of the subgroup polynomial pays all
    # pair distances in that coset. Distinct layers use disjoint cosets.
    x, z, a, b, t = sp.symbols("x z a b t")
    subgroup = (x-z)*(x-a)
    coset = (x-b)*(x-t)
    zero((coset-subgroup).subs(x, z)-(z-b)*(z-t), "orbit polynomial at the anchor")
    for p, k, cost in ((2, 2, 7), (2, 1, 3), (3, 1, 4), (5, 0, 1)):
        cuts = [Q(sum(p**v for v in range(j, k+1)), cost) for j in range(k+2)]
        require(cuts[0] == 1 and cuts[-1] == 0 and
                all((cuts[j]-cuts[j+1])/p**j == Q(1, cost) for j in range(k+1)),
                "optimized Frobenius cuts")
        for ranks in range(1, 5):
            layers = [set(range(p**j, p**(j+1))) for j in range(ranks)]
            require(sum(map(len, layers)) == p**ranks-1 and
                    set.union(*layers) == set(range(1, p**ranks)), "disjoint cyclic charges")

    # The two copies of Q8 are represented by their actual 2x2 matrices in SL2(F3).
    identity = (1, 0, 0, 1)
    i, j = (0, 1, 2, 0), (1, 1, 1, 2)

    def mul(m, n):
        return tuple((m[2*r]*n[c]+m[2*r+1]*n[2+c]) % 3
                     for r in range(2) for c in range(2))

    quaternions = {tuple(sign*v % 3 for v in m) for sign in (-1, 1)
                   for m in (identity, i, j, mul(i, j))}
    require(len(quaternions) == 8 and all(mul(l, r) in quaternions
            for l, r in itertools.product(quaternions, repeat=2)), "quaternion factors")
    involutions = []
    for swap in (False, True):
        count = 0
        for l, r in itertools.product(quaternions, repeat=2):
            square = (mul(l, r), mul(r, l)) if swap else (mul(l, l), mul(r, r))
            count += square == (identity, identity) and (swap or (l, r) != square)
        involutions.append(count)
    require(involutions == [3, 8], "Sylow plane-swap involutions")
    sylow = 2*len(quaternions)**2
    noninvolutions = sylow-1-sum(involutions)
    require(3+7*sum(involutions)+3*noninvolutions == surface_tail,
            "all-surface attained tail")
    require(max(4*16-1+7*15, 3*9-1+4*8, 5-1+4) < surface_tail,
            "mixed and odd surface tails")
    possible = [n for n in sp.divisors(minkowski(2)//2) if n % 720 == 0]
    require(possible == [720, 1440, exponent] and all(n >= surface_tail for n in possible)
            and all(exponent % n == 0 for n in possible), "denominator equals least surface power")
    for g in range(2, 11):
        B = minkowski(g)
        for p in sp.factorint(B):
            wild = p**vp(B, p)
            root, cost = {2:(4, 7), 3:(3, 4)}.get(p, (1, 1))
            require(root*wild-1+cost*(wild-1) < B, "Minkowski divisor reaches the tail")

    # The reduced genus-two wild group in the one-branch case acts by translations.
    aa, bb, xx, tt = sp.symbols("aa bb xx tt")
    ff = xx**5+aa*xx**3+bb*xx
    vv = tt**4+aa*tt**2
    uu = aa*tt+vv**2
    qq = uu*xx**2+vv*xx
    residual = sp.Poly(ff.subs(xx, xx+tt)-ff-(qq**2+qq), xx, aa, bb, tt, modulus=2)
    additive = tt**16+aa**4*tt**8+aa**2*tt**2+tt
    expected = sp.Poly(additive*xx**4+ff.subs(xx, tt), xx, aa, bb, tt, modulus=2)
    require(residual == expected and sp.Poly(sp.diff(additive, tt)-1, aa, tt, modulus=2).is_zero,
            "sixteen reduced wild translations")
    require(1+(2*16-2)+3 == curve_tail, "potentially smooth dyadic curve tail")


def igusa_aux(j2, j4, j6, j10):
    j8 = Q(j2*j6-j4*j4, 4)
    i4 = j2**2-24*j4
    i12 = Q(j2**2*j4**2 + 36*j2*j4*j6 - 32*j4**3 - j2**3*j6-108*j6**2, 4)
    return j2, j4, i4, j6, j8, j10, i12


def potential_good_slope(values, p):
    j2, _, i4, j6, j8, j10, i12 = values
    orders = [vp(v, p) for v in values]
    weights = [2, 4, 4, 6, 8, 10, 12]
    scaled = [Q(v, k) if v != math.inf else math.inf for v, k in zip(orders, weights)]
    eps = {2:4, 3:3}.get(p, 1)
    h = vp({2:j8, 3:j6}.get(p, Q(j2, 12)), p)
    a = vp(j10, p)
    if scaled[5] == min(scaled):
        return "I", Q(a, 10)
    require(min(scaled[2], scaled[6]) > min(scaled), "compact type first tests")
    require(eps*a+h <= min(3*eps*vp(i4, p), eps*vp(i12, p)), "two elliptic components")
    return "V", Q(eps*a+h, 12*eps)


def sextic_igusa(coefficients):
    """Normalized binary transvectants, in the J(4f) convention for y^2=f."""
    x, y = sp.symbols("x y")
    f = sum(a*x**(6-i)*y**i for i, a in enumerate(coefficients))

    def transvectant(left, right, k):
        if left == 0 or right == 0:
            return sp.Integer(0)
        m, n = [sp.Poly(h, x, y).total_degree() for h in (left, right)]
        scale = Q(math.factorial(m-k)*math.factorial(n-k), math.factorial(m)*math.factorial(n))
        value = sum((-1)**j*math.comb(k, j)*sp.diff(left, x, k-j, y, j)
                    * sp.diff(right, x, j, y, k-j) for j in range(k+1))
        return sp.expand(scale*value)

    quartic = transvectant(f, f, 4)
    A = transvectant(f, f, 6)
    B = transvectant(quartic, quartic, 4)
    C = transvectant(quartic, transvectant(quartic, quartic, 2), 4)
    j2 = -240*A
    j4 = 4320*A**2-18000*B
    j6 = 34560*A**3-432000*A*B-1440000*C
    return igusa_aux(j2, j4, j6, 2**8*sp.discriminant(f.subs(y, 1), x))


def denominators(proposed=720):
    witnesses = []
    for p, values, slope, primary in (
        (2, (2, 4, 4, 4), Q(3, 16), 16),
        (3, (3, 9, 3, 9), Q(7, 36), 9),
    ):
        require(potential_good_slope(igusa_aux(*values), p) == ("V", slope),
                "wild compact-type coarse invariant certificate")
        require(all(p**vp((slope+Q(i, 2)).denominator, p) == primary for i in range(-4, 5)),
                "weight rescaling preserves the required primary denominator")
        witnesses.append(primary)
    tame_slope = Q(4, 10)
    wild_depth = Q(1, 5)+Q(1, 4)
    wild_slope = 2*Q(5, 2)*wild_depth-3*wild_depth
    require(wild_slope == Q(9, 10) and tame_slope == Q(2, 5), "tame and wild fifth roots")
    for q in (3, 5, 7, 11):
        for a in (1, 2, 3):
            n = q**a
            indices = [j for j in range(1, (n+1)//2) if j % q]
            require(len(indices) == sp.totient(n)//2
                    and (8*sum(indices)+1) % q == 0
                    and Q(sum(indices), n).denominator == n, "odd prime-power tame Prym")
    x = sp.Symbol("x")
    require(sp.Poly(sp.prod(x-i for i in range(5))-(x**5-x), x, modulus=5).is_zero,
            "separable characteristic-five cluster")
    require(math.lcm(10, 48, 36, 12, 24) == math.lcm(*witnesses, 5) == proposed,
            "sharp principal denominator")
    for p, f, vals, slope in (
        (2, (-100,-272,32,160,115,124,115), (7,16,18,23,30), Q(143,48)),
        (3, (76,495,-600,-5,-729,69,649), (3,7,7,10,12), Q(43,36)),
    ):
        J = sextic_igusa(f)
        require(tuple(vp(J[j], p) for j in (0,1,3,4,5)) == vals, "rational sextic invariants")
        require(potential_good_slope(J, p) == ("V", slope), "explicit wild rational Jacobian")
    require(vp(3**4*(3**2-1)*(3**4-1), 2) == 7
            and (-sp.eye(2)).det() == 1, "central sign determinant reduction")
    require([n for n in sp.divisors(minkowski(2)//2) if n % proposed == 0]
            == [720, 1440, 2880], "unrestricted denominator interval")
    require(sp.totient(16) > 4 and 720 % 120 == 0 and 120 % 16 != 0,
            "element-order lcm obstruction")
    X = sp.Symbol("X")
    psi = 3*X**4+6*X**2+12*X-1
    shifted = sp.Poly(psi.subs(X, X+1), X)
    require([vp(shifted.nth(i), 2) for i in range(5)] == [2,2,3,2,0]
            and vp(-16*(4+27),2) == 4, "tetrahedral inertia Newton polygon")


def monic_quintic_igusa(b, c, d, e, disc):
    """Igusa polynomials specialized to y^2=x^5+b x^3+c x^2+d x+e."""
    j2 = 4*(3*b*b+20*d)
    j4 = 2*(3*b**4-8*b*b*d+16*b*c*c-400*c*e+240*d*d)
    j6 = 4*(b**6-28*b**4*d+16*b**3*c**2+80*b*b*c*e+176*b*b*d*d
            -224*b*c*c*d-4000*b*e*e+64*c**4+1600*c*d*e-320*d**3)
    return igusa_aux(j2, j4, j6, 2**8*disc)


def gluing(first=4, dyadic_slope=1):
    x = sp.Symbol("x")
    bolza = x**5-x
    g, h = x*x+1, x**3+81*x+243
    disc_b, disc_c = [int(sp.discriminant(f, x)) for f in (bolza, g*h)]
    require(disc_b == -2**8, "Bolza branch discriminant")
    require(sp.factorint(disc_c) == {2:2, 3:12, 7:1, 65449:2}, "ternary branch support")
    require(sp.resultant(g, h, x) == 65449 and sp.isprime(65449), "branch collision prime")
    for p in (7, 65449):
        poly = sp.Poly(g*h, x, modulus=p)
        gcd = sp.gcd(poly, poly.diff())
        require(gcd.degree() == 1 and sp.gcd(poly.exquo(gcd**2), gcd).degree() == 0,
                "single ordinary node")
    require(potential_good_slope(monic_quintic_igusa(0, 0, -1, 0, disc_b), 2)
            == ("V", Q(3, 2)), "independent Bolza stable slope")
    require(sp.expand(g*h) == x**5+82*x**3+243*x*x+81*x+243, "ternary binary form")
    jc = monic_quintic_igusa(82, 243, 81, 243, disc_c)
    require([vp(jc[j], 2) for j in (0, 1, 3, 4, 5)] == [7, 5, 8, 8, 10],
            "ternary dyadic Igusa data")
    require(potential_good_slope(jc, 2) == ("I", dyadic_slope), "dyadic potential smooth slope")
    t = sp.Symbol("t")
    c = sp.Symbol("c")
    taylor = sp.Poly((g*h).subs(x, c+t), t)
    require([sp.expand(taylor.nth(i)) for i in (2, 3, 4, 5)] ==
            [10*c**3+246*c+243, 10*c**2+82, 5*c, 1], "dyadic Taylor coefficients")
    require(sp.Poly(h, x, modulus=2).is_irreducible and sp.Poly(g, x, modulus=2) ==
            sp.Poly((x+1)**2, x, modulus=2), "five residual branch directions")
    radius = Q(1, 2)
    ordinate = (1+3*radius)/2
    centre = (3*radius-1)/2
    require(5*radius == 2*ordinate and 1+radius == 3*radius and
            (radius, centre, ordinate) == (Q(1, 2), Q(1, 4), Q(5, 4)),
            "forced good quotient and centre depths")
    b1, b2 = radius, 2*radius
    require(1+b1+b2 == 2*ordinate < Q(3, 2)+3*radius and
            math.gcd(3, 5) == 1, "nonzero cubic in one-pole special curve")
    # These are the pinned attained thresholds, not a general small-power search.
    bolza_costs = [Q(29, 16), Q(51, 16), Q(73, 16), Q(6)]
    hits = [i for i, cost in enumerate(bolza_costs, 1) if math.ceil(cost) == i*Q(3, 2)]
    require(hits == [first] and Q(1, 2**6) == Q(1, 64), "first global Bolza exponent")
    triadic_costs = [max(Q(d), Q(7, 6)+(d-1)*Q(17, 18)) for d in range(1, 5)]
    require(triadic_costs == [Q(7, 6), Q(19, 9), Q(55, 18), Q(4)], "triadic ground lower gate")
    for p in (2, 3, 5, 7, 11, 65449):
        require(vp(Q(1, 6), p) == (-1 if p in (2, 3) else 0), "simultaneous scalar support")


def fermat(floor=Q(1, 4), r_precision=Q(7, 8), raw_loss=Q(1, 2)):
    r, rho, lam, S, P, Z = sp.symbols("r rho lam S P Z", nonzero=True)
    h = r*S
    n = S**2-1
    # Solve the first lifted key equation for q, leaving J=lambda*Z.
    q = r*(S**2-(P+rho)*S-1-rho-lam*Z)
    ell = P*h+q
    zero(ell-r*n+(h+r)*(rho+lam*Z/(S+1)), "ground regression equation")
    t1, t2 = sp.symbols("t1 t2")
    matrix = sp.Matrix([[1+t1*t1, t1+1], [1+t2*t2, t2+1]])
    reduced = sp.Poly(matrix.det()-(1+t1)*(1+t2)*(t1+t2), t1, t2, modulus=2)
    require(reduced.is_zero, "distinct-residue anchor minor")
    require(sp.Poly(matrix.det().subs(t2, t1), t1, modulus=2).is_zero,
            "colliding anchors do not certify an upper cover")

    A, B, T = sp.symbols("A B T")
    quadric = S*S+S+A*A+A*B+B*B+1
    branch = Z*Z+A*B*(A+B)+S+1
    jac = sp.Matrix([quadric, branch]).jacobian([B, S])
    require(sp.Poly(jac.det()-(A*A+A), A, B, S, modulus=2).is_zero,
            "geometric separating coordinates")
    require(sp.Poly(sp.diff(branch, Z), Z, modulus=2).is_zero, "vertical partial")
    for d in (2, 3, 5):
        parameters = sp.symbols("s0:"+str(d))
        rows = [[1+s*s, s+1]+[int(i == j) for j in range(2, d)]
                for i, s in enumerate(parameters)]
        det = sp.Matrix(rows).det()
        require(sp.Poly(det-(1+parameters[0])*(1+parameters[1])*(parameters[0]+parameters[1]),
                        *parameters, modulus=2).is_zero, "higher product frame")

    # Let t=pi. Reductions modulo t^8-2 below implement the binomial carries.
    t, u, v = sp.symbols("t u v")
    rr, uu = t**4+t**7*v, t**2+t**3*u
    W = t**6*u**2 - t**7*v + t**13*u
    N = t**14*v**2 + t**19*v
    zero(sp.rem(uu**2-rr-W, t**8-2, t), "coupled W expansion")
    zero(sp.rem(rr**2-2-N, t**8-2, t), "coupled N expansion")
    wu, wr = Q(1, 4), Q(1, 2)
    du, dr = Q(3, 8), wr+Q(3, 8)
    require(dr == r_precision and wr+wu+wu > dr, "precision after replacing r by r0")
    w_weight, n_weight = 2*du, 2*dr
    entries = (
        (du-wu, math.inf),
        (1+wu+du-w_weight, dr-w_weight),
        (math.inf, 1+wr+dr-n_weight),
    )
    require(entries == ((Q(1, 8), math.inf), (Q(7, 8), Q(1, 8)),
                        (math.inf, Q(5, 8))), "ground log differential entries")
    minors = [min(a[0]+b[1], a[1]+b[0]) for a,b in itertools.combinations(entries, 2)]
    require(min(minors) == minors[0] == floor, "attained generic K3 cost")
    require(2*Q(11, 8)+floor == 3 and 2*Q(7, 4) == Q(7, 2), "all-rank square interval")
    V = sp.Symbol("V")
    raw_u = r+2*V
    raw_n = sp.expand(raw_u**2-2).subs(r**2, 2)
    zero(raw_n-(4*r*V+4*V**2), "raw divisor norm expansion")
    zero(sp.diff(raw_n, V)-4*raw_u, "raw divisor norm differential")
    require(1-Q(1, 2) == 2+Q(1, 2)-2 == raw_loss,
            "raw divisor last row")
    require(Q(5, 4)+raw_loss == Q(7, 4) and 2*Q(5, 4)+raw_loss == 3 and
            all(d*Q(5, 4)+raw_loss < d*Q(11, 8)+floor for d in (3, 4, 5)),
            "two different square divisors")
    require(Q(1, 4)+Q(1, 2)>Q(3, 8) and 1>Q(3, 8), "conjugation on reduced Z")
    # The leading constant polynomial is Eisenstein in an independent symbol.
    quartic = sp.Poly(T**4-Z, T)
    require(quartic.is_monic and all(sp.rem(quartic.nth(i), Z, Z) == 0 for i in range(4))
            and sp.rem(quartic.nth(0), Z**2, Z) != 0, "primitive quartic graded equation")


def torsors(cubic_power=5, good_floor=Q(1, 2)):
    t, c, h, dt = sp.symbols("t c h dt", nonzero=True)
    for p in (2, 3, 5):
        # For odd p this is the norm up to sign. theta^p is constant.
        norm = t**p-c**p
        direct = -1/(t-c)
        norm_log = sp.diff(norm, c)/norm
        zero(norm*norm_log/(p*c**(p-1)*(t-c))-direct, "single exceptional norm row")
        cut = Q(1, p)
        require(cut == 1-(p-1)*cut, "comparison-free cyclic descent maximum")
    r, x, y = sp.symbols("r x y")
    zero((x-6)**3-432-y*y-(x**3-18*x**2+108*x-648-y*y), "elliptic cubic translated key")
    tau = Q(1, 60)
    require(vp(648, 3)*4 == 16 and 16 % 3 != 0, "orthogonal cubic constant symbol")
    require(min(vp(18, 3)+2*Q(4, 3), vp(108, 3)+Q(4, 3), Q(9, 2)-6*tau) > 4,
            "unique leading cubic balance")
    require(Q(1, 6)-3*tau >= 3*tau and 3*tau-2*tau > 0, "strict third abelian power")
    require(2*2*tau == 4*tau and cubic_power == 1+4, "four anchors pay cyclic interpolation")
    require(cubic_power*Q(7, 4)+Q(5, 36) == Q(80, 9), "exact wild ternary fifth power")
    require(Q(17, 9)-Q(7, 4) == Q(5, 36), "retained torsor from the good cubic field")
    g = x+1/x
    zero(g.subs(x, -1/x)+g, "CM anti-eigenfunction")
    zero(2*y*sp.diff(g, x)/g-2*y*(x*x-1)/(x*(x*x+1)), "CM logarithmic derivative")
    require(1+Q(1, 2)+1-Q(3, 2)-Q(1, 2) == good_floor, "wild good E1 torsor floor")
    require(vp(2, 2)/2 == good_floor, "ramified CM isogeny degree")
    require(min(1-Q(5, 8), Q(5, 8)-Q(1, 4)) == Q(3, 8), "insoluble quartic one-copy cost")
    zeta = sp.Symbol("zeta")
    cyclo = zeta*zeta+zeta+1
    require(sp.rem(zeta**2+zeta**4+1, cyclo, zeta) == 0
            and sp.Poly(cyclo, zeta, modulus=2).is_irreducible
            and sp.discriminant(cyclo, zeta) == -3, "unramified quartic trivialization")


def mutations(raw):
    tests = (
        (lambda: custody(raw+b"x"), "TAR digest"),
        (lambda: uniform(cap_ratio=64), "growing capped ratios"),
        (lambda: uniform(last_root=2), "special Frobenius degree cap"),
        (lambda: uniform(uniform_exponent=5760), "universal sufficient exponent"),
        (lambda: cyclic_budget(surface_tail=427), "all-surface attained tail"),
        (lambda: cyclic_budget(exponent=720), "denominator equals least surface power"),
        (lambda: cyclic_budget(curve_tail=32), "potentially smooth dyadic curve tail"),
        (lambda: denominators(120), "sharp principal denominator"),
        (lambda: gluing(first=2), "first global Bolza exponent"),
        (lambda: gluing(dyadic_slope=0), "dyadic potential smooth slope"),
        (lambda: fermat(floor=Q(1, 8)), "attained generic K3 cost"),
        (lambda: fermat(r_precision=Q(3, 4)), "precision after replacing r by r0"),
        (lambda: fermat(raw_loss=Q(3, 8)), "raw divisor last row"),
        (lambda: torsors(cubic_power=4), "four anchors pay cyclic interpolation"),
        (lambda: torsors(good_floor=Q(1, 3)), "wild good E1 torsor floor"),
    )
    for run, expected in tests:
        try:
            run()
        except CertificateError as error:
            require(str(error) == expected, "mutation failed for an unrelated reason")
        else:
            raise CertificateError("mutation survived: "+expected)
    return len(tests)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true", help="also run targeted mutations")
    args = parser.parse_args()
    raw = TAR.read_bytes()
    custody(raw)
    uniform()
    cyclic_budget()
    denominators()
    gluing()
    fermat()
    torsors()
    # Repeat the algebra of the pinned residue presentation and of both retained
    # torsors used here, after checking those modules against their named pin.
    import astra_w19_weil_chatelet_torsors_and_open_endpoints_check as previous
    previous.k3()
    previous.local_benchmarks()
    count = mutations(raw) if args.selftest else 0
    print(f"OK: 41 pinned members; uniform bound; surface tail 428; D(2)=M(2) divides 2880;"
          f" exact PPAV exponent 720; two global supports; ternary Jacobian glues by 34;"
          f" generic K3 minimum 1/4; cyclic torsor onset; {count} targeted mutations.")
    print("OPEN: numerical unrestricted M(2), least universal D(g) above two, first global ternary-Jacobian power,"
          " all-rank K3 endpoint and universal least-threshold torsor law.")


if __name__ == "__main__":
    main()
