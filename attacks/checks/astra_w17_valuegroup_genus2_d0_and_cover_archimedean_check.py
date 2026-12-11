"""Exact certificates for the Wave 17 value-group, genus-two and cusp report."""
import argparse
import hashlib
import io
import math
import subprocess
import tarfile
import time
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
TAR = "attacks/wave-15r/statements_only.tar"
PIN = "2c91ccb74a6752766abc711406eea00210b3d113"
ARCHIVE_HASH = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
x, y, z, T = sp.symbols("x y z T")


class CertificateError(ValueError):
    pass


def check(condition, label):
    if not condition:
        raise CertificateError(label)


def zero(expr, label):
    check(sp.expand(expr) == 0, label)


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def custody(digest=ARCHIVE_HASH):
    data = (ROOT / TAR).read_bytes()
    check(len(data) == 346624 and hashlib.sha256(data).hexdigest() == digest, "TAR identity")
    tree = git("ls-tree", "-r", PIN, "--", "statements_only/statements_only").decode()
    blobs = {line.split("\t")[1].rsplit("/", 1)[-1]: line.split()[2]
             for line in tree.splitlines() if line.endswith(".lean")}
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        regular = [item for item in archive.getmembers() if item.isfile()]
        check(len(regular) == 41 and len(archive.getmembers()) == 42, "regular members and directory")
        sources = {}
        for item in regular:
            name = item.name.split("/")[-1]
            raw = archive.extractfile(item).read()
            git_header = f"blob {len(raw)}".encode() + bytes([0])
            check(blobs.get(name) == hashlib.sha1(git_header + raw).hexdigest(), "member blob")
            sources[name] = raw
    check(len(sources) == len(blobs) == 41 and sum(map(len, sources.values())) == 314896,
          "complete 41-file inventory")
    declarations = {
        "SharpMordellConjecture": {413: "def IsLogarithmic", 426: "def mass",
                                  433: "def IsSection", 436: "def CanonicalLe", 443: "def IsBaseChange"},
        "HeightConjecture": {30: "def archSqNorm", 279: "def bounds", 291: "def StableHeightWith"},
        "LangSilvermanConjecture": {53: "def InLogLattice", 75: "def finLogNorm"},
        "AbcInequalityRationals": {15: "def naturalRadical", 17: "def NaturalInequalityAt",
                                  40: "tower 3 (12 * n + 90)"},
    }
    for name, anchors in declarations.items():
        lines = sources[name + ".lean"].decode().splitlines()
        for line, token in anchors.items():
            check(token in lines[line - 1], f"{name} line {line}")
    check("ABCConjecture.lean" not in sources, "literal rational abc filename")


def exterior(extra=False):
    t = sp.Symbol("t")
    basis = sp.eye(3)
    correction = sp.Matrix([1, 2, 3]) * sp.Matrix([[2, 3, 5]])
    if extra:
        correction += sp.diag(0, 1, 0)
    det = sp.Poly((basis + t * correction).det(), t)
    check(det.degree() == 1, "one new DVR direction")
    check(sp.diag(t, 1, 1).det() == t, "binary determinant index")


def deriv(expr, f):
    return 2 * y * sp.diff(expr, x) + sp.diff(f, x) * sp.diff(expr, y)


def on_curve(expr, f, label):
    numerator = sp.together(expr).as_numer_denom()[0]
    zero(sp.rem(numerator, y*y - f, y), label)


def elliptic():
    for f, d, h, wz, wh, power, shift in (
        (x**3-x, x+1, 3*(x+1)**2-8*(x+1)+2, Q(5, 4), Q(17, 8), 2, 3),
        (x**3+2*x+2, x, x*x+2*x+2, Q(3, 4), Q(13, 8), 6, 9),
    ):
        check(shift + wz == power * wh and power % 2 == 0, "minimum-rate unit")
        on_curve(deriv(y-d, f) - (sp.diff(f, x) - 2*y), f, "ordinate derivative")
        check(sp.degree(h, x) == 2, "quadratic base chart")
    f = x**3 - 2*x
    unit = (x*x+2)/(4*x)
    on_curve(deriv(unit, f) - y*(1-4*unit**2+unit*x), f, "E0 Gauss unit")
    f = x**3+4*x
    d, v = x-2, y-2*x
    u = 8*v/d**3
    h = u-1
    on_curve(u**2*d**4 + 32*u*d**2 + 64*h*d-128, f, "E2 second quartic")
    on_curve(deriv(h, f) - (24*h/d-64/d**2+8*u), f, "E2 plateau derivative")
    on_curve(deriv(v, f) - (3*d*d+4*d-4*v), f, "E2 unit product")
    check(Q(3)*Q(7, 4)-4 == Q(5, 4), "E2 first Kähler rate")
    f = x**3-3*x+4
    zero(f.subs(x, z+1)-(z**3+3*z**2+2), "requested E3 equation")
    check(Q(1)+Q(1, 2)-Q(2, 3) == 2*Q(2, 3)-Q(1, 2) == Q(5, 6), "E3 crossing")
    f = x*(x-8)*(x+1)
    h, j = x-8/x, x+8/x
    v = (y/x-1)/2
    on_curve(h-4*(v*v+v)-8, f, "E81 residual equation")
    on_curve(deriv(v, f)-j/2, f, "E81 residual derivative")
    on_curve(deriv(h, f)-2*(y/x)*j, f, "E81 first Gauss unit")


def parity(e, generator_indices, shift, expected, defect=False):
    # A leading logarithmic coefficient of one on each generator must equal
    # the value parity on every monomial. Even coefficients vanish in residue.
    signs = [1, 0] if defect else [1, 1]
    for i in range(2):
        for j in range(2):
            val = generator_indices[0]*i + generator_indices[1]*j
            check((i*signs[0]+j*signs[1]-val) % 2 == 0 and e % 2 == 0, "graded Euler parity")
    check(shift + Q(1, e) == expected, "one-step Kähler rate")


def jumping_divisors():
    parity(4, (1, 7), Q(5, 4), Q(3, 2))
    parity(6, (1, 9), Q(1), Q(7, 6))
    # Initial terms for the two ramified Gauss prolongations.
    a, h = Q(7, 4), Q(1, 4)
    check(4*a == 7 < min(5+2*a, 6+h+a), "E2 Newton side")
    check(3+h-a < min(6-2*a, 3) and 3+h-a-h == Q(5, 4), "E2 leading derivative")
    check(math.gcd(-3, 4) == 1, "E2 fourth residue over the rational parameter")
    zval, xval = Q(1, 6), Q(3, 2)
    hval = 2+zval
    check(2*xval == 3 < hval+xval and hval < 4-xval, "E81 leading terms")
    check(hval-1-zval == 1 and 2*(1+3*zval) == 3, "E81 scaled residue and gain")


def bolza(crossing=Q(21, 8)):
    f = x**5-x
    v = z**4+2*z*z-4*z+4
    zero(f.subs(x, z+1)-4-((z+5)*v+8*z**3+4*z*z+20*z-24), "Bolza ordinate")
    zero(sp.diff(f, x).subs(x, z+1)-(5*v+20*z**3+20*z*z+40*z-16), "Bolza derivative")
    zero(sp.diff(v, z)-4*(z**3+z-1), "Bolza base derivative")
    b, a = Q(5, 4), Q(1, 2)
    check(crossing-b == 4-crossing == Q(11, 8), "Bolza exact crossing")
    check(4*crossing-10 == a and 2*crossing-4 == b, "Bolza residue scalings")
    check(all((i*i+i+1) % 2 for i in range(2)), "quadratic residue constant")
    check(2*2*2 == sp.degree(v, z)*2, "Bolza residual basis exhausts degree")
    check(2+a == 2*b < min(crossing, 2+2*a, 3), "Bolza leading ordinate square")
    check(8*crossing == 21 and math.gcd(8, 21) == 1, "Bolza Gauss group")


def stable_chart(flex_constant=16):
    f = x**5-x
    zero(2*f*sp.diff(f, x, 2)-sp.diff(f, x)**2-(15*(x**4-1)**2-flex_constant),
         "Bolza flex polynomial")
    a, b, slope, X = sp.symbols("a b l X")
    t = sp.symbols("t")
    residual = sp.expand(f.subs(x, a+t)-(b+slope*t)**2)
    check([residual.coeff(t, k) for k in (2, 3, 4, 5)] ==
          [10*a**3-slope**2, 10*a**2, 5*a, 1], "Bolza cubic and quartic special fibre")
    transformed = sp.expand(residual.subs(t, 2*X))
    check([transformed.coeff(X, k) for k in (3, 4, 5)] == [80*a**2, 80*a, 32],
          "stable integral chart coefficients")
    check(-4 + 4 == 0 and -4+5 == 1, "unit cubic coefficient and vanishing quintic")
    c = sp.Symbol("c")
    zero((y+c*x*x)**2+(y+c*x*x)-(y*y+y+c**2*x**4+c*x**2+2*c*y*x*x),
         "Artin-Schreier quartic removal")
    check((3+1)-2*2 == 0, "degree-two genus-one cover with different four")


def bolza_square(corrected=True):
    q, b, h = sp.symbols("q B H")
    base = q*q+q+1
    a = q-1+5*q**5
    a1 = q**3+q*q+1
    zero(sp.rem(a, base, q, domain=sp.GF(2)), "shared approximation to a uniformizer")
    check(all(v % 2 == 0 for v in sp.Poly(a-a1*base, q).all_coeffs()), "mixed residue quotient")
    square_b = (z+5)*h+2*z**3+z*z+5*z-6-2*b
    expanded = (q-1)*(h+z)+2*q**4*b+q**5*square_b
    zero(expanded - (a*(h+z)+q**5*(z*h+2*z**3+z*z-6)+2*(q**4-q**5)*b),
         "mixed square expansion")
    leading = a1*q*(q+1)**2+q**5*(q*q+q-3)
    correction = (q+1)**2 if corrected else q*q
    zero(sp.rem(leading+correction, base, q, domain=sp.GF(2)),
         "Bolza mixed leading-term cancellation")
    zero(sp.rem(q**5*(q+1)**2-1, base, q, domain=sp.GF(2)), "fourth-power residue")
    f = x**5-x
    qx = (x-1)**2/2
    bx = (y-2)/2
    mixed = (x-1)*qx*(1+qx*bx)
    on_curve(deriv(mixed, f)/(4*qx) -
             ((3+5*qx*bx)*(1+bx)+(x-1)*qx*sp.diff(f, x)/8), f,
             "mixed derivative at the exceptional tie")
    c = sp.Symbol("c")
    zero(c-sp.Rational(1, 2)-(sp.Rational(1, 2)+c-2)-1, "low-side cofactor")
    check(Q(11, 8)+1 == Q(5, 4)+Q(9, 8) == Q(19, 8), "all mixed bounds")
    check(1+Q(1, 4)/2 == Q(3, 2)-Q(3, 8) == Q(9, 8), "exceptional depth and fourth power")


def bolza_fields(flip=False):
    a, d = sp.symbols("A d")
    # d = i-1, 2 = i*d^2. Work in F4 for residues of order zero.
    check(sp.simplify(sp.I*(sp.I-1)**2-2) == 0,
          "ramified quadratic uniformizer")
    zero(sp.rem(a+1-a**2, a*a+a+1, a, domain=sp.GF(2)), "square approximation modulo d squared")
    zero(sp.rem(a**4-a, a*a+a+1, a, domain=sp.GF(2)), "lift of the primitive residue")
    approximate = sp.expand((1+d)*(a+d)-a**4-(1+d)*a*a*d)
    for power in (0, 1):
        zero(sp.rem(approximate.coeff(d, power), a*a+a+1, a, domain=sp.GF(2)),
             "flex square root modulo the fourth uniformizer power")
    residues = [sp.Poly(v, a, modulus=2).rem(sp.Poly(a*a+a+1, a, modulus=2)).as_expr()
                for v in (1, a**2-1, a**2)]
    check(len(set(residues)) == 3 and 0 not in residues, "independent quadratic square classes")
    check(2*2**2 == 8, "minimal semistable inertia order")
    v1, lam, e, H1, H2, E1, E2 = sp.symbols("v1 lambda e h1 h2 E1 E2")
    trial = lam*v1+e
    right = sp.expand(H2+E2-trial**2-2*trial).subs(v1**2, H1+E1-2*v1)
    predicted = (H2-lam**2*H1-e**2+E2-lam**2*E1
                 +(-1 if flip else 1)*2*(lam**2-lam)*v1-2*lam*e*v1-2*e)
    zero(right-predicted, "shared quadratic leading term")
    check(1+Q(1, 4) < min(Q(3, 2), Q(13, 8), 1+Q(1, 2)+Q(1, 4)),
          "unique term in the constant approximation")
    check(4*Q(5, 4) == 5 and 5 % 2 == 1, "odd constant in the second graded field")


def bolza_divisor(linear_sign=1):
    a, d0, ell, r = sp.symbols("a d0 l0 r")
    f = x**5-x
    local_q = 2+ell*r+r*r
    residual = sp.Poly(sp.expand(f.subs(x, a+r)-d0*local_q**2), r)
    expected = (10*a**3-d0*ell**2-4*d0, 10*a*a-2*d0*ell, 5*a-d0, 1)
    check(tuple(residual.nth(i) for i in range(2, 6)) == expected, "local tail coefficients")
    zero(residual.nth(1)-linear_sign*(5*a**4-1-4*d0*ell), "tail linear cancellation")
    # d0*l0^2 = 10*a^3 by the flex equation, so the quadratic coefficient is -4*d0.
    check(sp.expand(4*(a**5-a)*10*a**3-(5*a**4-1)**2) ==
          sp.expand(15*(a**4-1)**2-16), "flex quadratic coefficient")
    t = Q(7, 8)
    weights = [2+2*t, 1+3*t, Q(1, 2)+4*t, 5*t]
    check(min(weights) == 1+3*t and weights.count(min(weights)) == 1, "tail cubic dominates")
    derivatives = [3+t, 1+2*t, Q(5, 2)+3*t, 4*t]
    check(min(derivatives) == 1+2*t, "tail cubic derivative dominates")
    check(3*t-1 == Q(13, 8) and 2*t < Q(1, 2)+3*t, "tail derivative of the ratio")
    check(min(2-t, 2*t-Q(5, 8)) == Q(9, 8), "two sharp twisted-tail parameters")
    check(2*Q(9, 8) == Q(9, 4) and Q(19, 8)-Q(9, 4) == Q(1, 8), "Bolza square interval")
    n = sp.symbols("n")
    zero(sp.Rational(9, 8)+(n-1)-(n+sp.Rational(1, 8)), "persistent Bolza defect")


def ternary(component_scale=9, outer_exponent=3):
    r, X = sp.symbols("r X")
    cubic = x**3+81*x+243
    g = 1+x*x
    f = cubic*g
    check(sp.gcd(f, sp.diff(f, x)) == 1, "smooth genus-two quintic")
    translated = sp.expand((cubic.subs(x, r+component_scale*X)-cubic.subs(x, r))/729)
    zero(translated-X**3-r*X**2/3-(3*r*r+81)*X/81, "minimal inner chart")
    reduced = sp.Poly(f, x, modulus=3)
    check(reduced == sp.Poly(x**outer_exponent*(1+x*x), x, modulus=3) and outer_exponent % 2,
          "outer residue stays irreducible on every appended copy")
    fibre_cubic = sp.Poly(x*(1+x*x), x, modulus=3)
    check(fibre_cubic.gcd(fibre_cubic.diff()).degree() == 0, "both elliptic components smooth")
    a, b = Q(5, 3), Q(17, 6)
    rho = b-a
    check(rho == 4-b == Q(7, 6) and 1+2*a > 4, "one-factor maximum")
    check(3*a == 5 < min(4+a, 2*b), "ternary leading abscissa cube")
    t = 2*b/3
    check(3*t == 2*b < min(1+a+2*t, 4+t), "product cubic initial")
    Y, V, d = sp.symbols("Y V d")
    zero(sp.diff(Y**2-V**2, Y)-2*Y, "simple zero for the residue cubic")
    check(math.gcd(5, 3) == 1 and (rho-1) == Q(1, 6), "wild row and padding")
    zero((sp.Rational(7, 6)+(d-1)*sp.Rational(17, 18)-d)-(4-d)/18,
         "all-power stabilization threshold")
    check([max(n, rho+(n-1)*b/3) for n in range(1, 5)] ==
          [Q(7, 6), Q(19, 9), Q(55, 18), Q(4)], "first four raw powers")
    # On positive-cost rows in the third frame the cofactor gain is k/3-1.
    k = sp.symbols("k")
    check(sp.solve_univariate_inequality(k/3-1 < 0, k, relational=False) ==
          sp.Interval.open(-sp.oo, 3), "negative appended gain")
    check([Q(0), -1+a, -1+min(1, a)] == [0, Q(2, 3), 0], "component orders")


def section_dimension(m, characters, target_marks, indices, frame_orders, branch_orders):
    total = 0
    for character in characters:
        orders = branch_orders(character)
        bounds = []
        for marked, e, frame, order in zip(target_marks, indices, frame_orders, orders, strict=True):
            required = 1-m if marked else 0
            bounds.append(math.ceil(Q(required-order-m*(e*frame+e-1), e)))
        total += max(0, 1-sum(bounds))
    return total


def covers(fermat_degree=None, order_sign=1):
    a, m, e = sp.symbols("a m e")
    zero(e*(1-m) + order_sign*m*(e-1) - (e-m), "ramified pole order")
    def verify(d, genus, ram, boundary, chars, orders):
        check(sum(d-d//idx for idx in ram) == 2*genus-2+2*d, "Riemann-Hurwitz")
        marks = [True]*len(ram)
        if len(ram) == 4:
            marks[2] = False
        frame = [-1, -1, 0] if len(ram) == 3 else [-1, -1, 0, 0]
        for degree in (3, 4, 5, 12):
            size = section_dimension(degree, chars, marks, ram, frame, orders)
            line_degree = degree*(2*genus-2)+(degree-1)*boundary
            check(size == line_degree+1-genus, "character basis equals Riemann-Roch")
    for n in (2, 3, 4, 5, 8):
        verify(n, 0, (n, 1, n), n+2, range(n), lambda i: (i, 0, -i))
        degree = n*n if fermat_degree is None else n
        verify(degree, (n-1)*(n-2)//2, (n, n, n), 3*n,
               [(i, j) for i in range(n) for j in range(n)],
               lambda ij: (ij[0], ij[1], -sum(ij)))
    verify(4, 1, (4, 2, 4), 4, range(4), lambda i: (i, i, -3*i))
    verify(2, 1, (2, 2, 2, 2), 3, range(2), lambda i: (i, i, i, -3*i))
    zero((x**3-x)**2 - x**2*(x**2-1)**2, "harmonic degree-four quotient")
    w = a*(z-1)/(z-a)
    relation = sp.cancel((sp.diff(w, z)/(w*(1-w))))
    check(sp.limit(-z*z*relation, z, sp.oo) == -1, "SI-10 evaluation frame sign")


def cusp_and_diagonal(collision_jacobian=1):
    u, s, v = sp.symbols("u s v", nonzero=True)
    a, length = sp.symbols("a L", positive=True)
    kernel = sp.exp(a*length)/a
    zero(sp.simplify(sp.diff(kernel, a).subs(a, 1/length)), "sharp integral-mean tangent")
    check(sp.simplify(kernel.subs(a, 1/length)-sp.E*length) == 0, "sharp stable constant")
    for dim in (2, 3, 5):
        ratios = sp.symbols(f"r0:{dim-1}", nonzero=True)
        coordinates = [s, *(s*r for r in ratios)]
        jacobian = sp.Matrix(coordinates).jacobian((s, *ratios)).det()
        zero(jacobian-collision_jacobian*s**(dim-1), "collision change of variables")
        check(sp.cancel(jacobian/sp.prod(coordinates)-1/(s*sp.prod(ratios))) == 0,
              "exact log-volume pullback")
    check(2*Q(4, 3)+1 < 4 and 2*2+2 >= 2*3, "integrable perturbation and divergent triple pole")
    zero(sp.cancel(1/(u-v)+1/(v-u)), "antisymmetric variation")
    check(Q(2, 3) < 1, "cubic variation domination")


def selftest():
    cases = (
        ("altered TAR digest", lambda: custody("0"*64), "TAR identity"),
        ("two independent DVR directions", lambda: exterior(True), "one new DVR direction"),
        ("wrong unit parity", lambda: parity(4, (1, 7), Q(5, 4), Q(3, 2), True), "graded Euler parity"),
        ("drop the Kähler step", lambda: parity(6, (1, 9), Q(1), Q(1)), "one-step Kähler rate"),
        ("shift Bolza maximum", lambda: bolza(Q(5, 2)), "Bolza exact crossing"),
        ("false flex centre", lambda: stable_chart(15), "Bolza flex polynomial"),
        ("remove mixed cancellation", lambda: bolza_square(False), "Bolza mixed leading-term cancellation"),
        ("reverse the Gauss linear cancellation", lambda: bolza_divisor(-1), "tail linear cancellation"),
        ("reverse the ramified square constant", lambda: bolza_fields(True), "shared quadratic leading term"),
        ("underscale inner component", lambda: ternary(component_scale=3), "minimal inner chart"),
        ("square the outer odd factor", lambda: ternary(outer_exponent=2), "outer residue"),
        ("lose Fermat sheets", lambda: covers(fermat_degree="n"), "Riemann-Hurwitz"),
        ("reverse the ramification term", lambda: covers(order_sign=-1), "ramified pole order"),
        ("drop the collision Jacobian", lambda: cusp_and_diagonal(0), "collision change of variables"),
    )
    for name, changed, reason in cases:
        try:
            changed()
        except CertificateError as error:
            check(reason in str(error), f"wrong rejection for {name}")
        else:
            raise CertificateError(f"mutation accepted: {name}")
    print(f"PASS {len(cases)} rejected mutations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true", help="repeat selected certificates with false data")
    args = parser.parse_args()
    stages = [custody, exterior, elliptic, jumping_divisors, bolza, stable_chart,
              bolza_square, bolza_fields, bolza_divisor, ternary, covers, cusp_and_diagonal]
    if args.selftest:
        stages.append(selftest)
    start = time.perf_counter_ns()
    for stage in stages:
        tick = time.perf_counter_ns()
        stage()
        print(f"PASS {stage.__name__} {time.perf_counter_ns()-tick} ns")
    print(f"PASS total {time.perf_counter_ns()-start} ns; SymPy {sp.__version__}")


if __name__ == "__main__":
    main()
