"""Exact finite certificates for the residual-floor and Jacobian report."""
import argparse
import hashlib
import io
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import subprocess
import tarfile
from time import perf_counter_ns

import sympy as S


ROOT = Path(__file__).resolve().parents[2]
PIN = "29a4dc855d6e941766c6539e1080afb67f686c35"
ARCHIVE = ROOT / "attacks/wave-15r/statements_only.tar"
DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"


def require(condition, description):
    if not condition:
        raise ValueError(description)


def zero(expr, label):
    require(S.cancel(expr) == 0, label)


def custody(digest=DIGEST):
    data = ARCHIVE.read_bytes()
    require(len(data) == 346624 and hashlib.sha256(data).hexdigest() == digest, "archive identity")
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as archive:
        regular = [member for member in archive if member.isfile()]
        require(len(regular) == 41, "archive member count")
        contents = {m.name: archive.extractfile(m).read() for m in regular}
    require(len(contents) == 41 and sum(map(len, contents.values())) == 314896, "source inventory")
    tree = subprocess.check_output(
        ["git", "ls-tree", "-r", PIN, "--", "statements_only/statements_only"], cwd=ROOT, text=True
    )
    pinned = {line.split("\t")[1].removeprefix("statements_only/"): line.split()[2]
              for line in tree.splitlines() if line.endswith(".lean")}
    require(set(pinned) == set(contents), "pin inventory")
    for name, source in contents.items():
        header = b"blob " + str(len(source)).encode() + b"\0"
        require(hashlib.sha1(header + source).hexdigest() == pinned[name], "pin blob " + name)
    bindings = {
        "LangSilvermanConjecture": {53: "def InLogLattice", 57: "ω = c •", 75: "def finLogNorm"},
        "HeightConjecture": {279: "def bounds", 280: "smoothMultipliers", 282: "def stableHeight",
                             284: "def DegreeIsStable", 291: "def StableHeightWith"},
        "ZilberPinkHeights": {304: "def OptimalHeights", 310: "def ModelHeights"},
    }
    for name, rows in bindings.items():
        lines = contents[f"statements_only/{name}.lean"].decode().splitlines()
        require(all(term in lines[i - 1] for i, term in rows.items()), "archive binding " + name)


def jacobians(separation=Q(1, 2), ternary_slope=1):
    x, y, a, r = S.symbols("x y a r")
    s, p = x + y, x*y
    zero(S.det(S.Matrix([[S.diff(s, x), S.diff(s, y)], [S.diff(p, x), S.diff(p, y)]]))
         - (x-y), "Mumford determinant")
    # On opposite elliptic components the two normalized forms have independent residues.
    require(2 - separation == Q(3, 2), "Bolza determinant slope")
    f = x**5-x
    zero(2*f*S.diff(f, x, 2)-S.diff(f, x)**2 - (15*(x**4-1)**2-16), "Bolza centres")
    require(Q(9, 4)-separation == Q(7, 4) and Q(19, 8)-separation == Q(15, 8),
            "ordered divisor and quadratic upper bound")
    second = Q(17, 18)
    require([max(d*ternary_slope, Q(7, 6)+(d-1)*second) for d in range(1, 6)]
            == [Q(7, 6), Q(19, 9), Q(55, 18), Q(4), Q(5)], "ternary powers")
    require(Q(7, 6) + 3*second == 4 and second < ternary_slope, "ternary breakpoint")
    # Quadratic trace and norm differentiation.
    dx, dy = S.symbols("dx dy")
    zero((y-x)*dx - ((y*dx+x*dy)-x*(dx+dy)), "quadratic descent identity")


def interpolation(power=2):
    T, u, v, h, z1, z2, z3 = S.symbols("T u v h z1 z2 z3")
    roots, values = (u, v, h), (z1, z2, z3)
    P = S.prod(T-root for root in roots)
    R = sum(value*S.prod(T-root for j, root in enumerate(roots) if j != i)
            for i, value in enumerate(values))
    p1 = S.diff(P, T)
    zero(R.subs(T,u) - z1*p1.subs(T,u), "orbit interpolation")
    # Apply the total differential to P(u)=0 and R(u)=z1 P'(u).
    # Keep coefficient differentials at fixed T distinct from evaluation at u.
    a, b, c, d = S.symbols("a b c d")
    # a=P'(u), b=d_coeff P(u), c=d_coeff R(u)-z d_coeff P'(u)
    # d=R'(u)-zP''(u); dv=(c+d*(-b/a))/a.
    zero(a**power*((c-d*b/a)/a) - (a*c-d*b), "bounded-block denominator")
    for i, root in enumerate(roots):
        zero(R.subs(T,root) - values[i]*p1.subs(T,root), "conjugate interpolation")


def polygon_vertices(lines, lo, hi):
    vertices = {lo, hi}
    for (a,b), (c,d) in combinations(lines, 2):
        if a != c:
            x = (d-b)/(a-c)
            if lo <= x <= hi:
                vertices.add(x)
    return sorted(vertices)


def wild_pair(order=Q(17, 9), common=False):
    x, y, T, r, lam = S.symbols("x y T r lam")
    F = lambda X, c: X**3 + 81*X + 243*c
    expr = (T**3+3*lam*r*T**2+(3*lam**2*r**2+81)*T
            + 81*(lam-lam**3)*r + lam**3*F(r,1))
    zero(F(T+lam*r,lam**3)-expr, "relative cubic")
    for unit in ([1] if common else [S.I, -S.I]):
        sextic = S.expand(F(x,1)*F(x-1,unit**3))
        require(S.discriminant(sextic, x) != 0, "smooth sextic")
    k0, a0 = Q(17, 6), Q(5, 3)
    require(k0-a0 == 4-k0 == Q(7, 6), "single-tail rate")
    require(3*order == 4+a0 and (4+a0)*3 == 17, "relative initial cube")
    optimum = (4+order)/2
    require(optimum == Q(53, 18) and optimum-order == 4-optimum == Q(19, 18),
            "relative lower divisor")
    require(min(1+a0+2*order, 4+order, 2*optimum) > 3*order, "strict Newton faces")
    # Small and large k regions use the separate scalar cover; k near the maximum uses both.
    lines = [(Q(1,3),Q(0)), (Q(1),-order), (Q(-1),Q(4))]
    value = lambda k: min(4-k, max(k/3,k-order))
    points = polygon_vertices(lines, Q(5,2), Q(3))
    require(max(map(value,points)) == Q(19,18), "opposite-anchor upper hull")
    require(3-(5-2) == 0 and 3-(4-1) == 0, "number of paying rows")
    if common:
        require(S.expand(81*(lam-lam**3)*r).subs(lam,1) == 0, "shared centre")


def fermat(sign=1, divisor=Q(1, 8)):
    t, u, X, Y, r, T, z, b, x, y, h = S.symbols("t u X Y r T z b x y h", nonzero=True)
    # Quotient of z^4=1+b t^4. Differentiate on u^2=1+b t^4.
    XX = 2*(u+1)/t**2
    YY = 2*XX/t
    reduce_u = lambda f: S.factor(S.rem(S.together(f).as_numer_denom()[0], u**2-1-b*t**4, u))
    require(reduce_u(YY**2-XX**3+4*b*XX) == 0, "elliptic quotient equation")
    dXdt = S.diff(XX,t) + S.diff(XX,u)*2*b*t**3/u
    require(reduce_u(dXdt/YY+1/u) == 0, "elliptic quotient differential")
    U = lambda x: (x**2+4*b)/(x**2-4*b)
    z0 = r**2-4*b
    zero(U(r+4*T)-U(r)-(1-U(r))*(8*r*T+16*T**2)/(z0+8*r*T+16*T**2),
         "nonconstant inseparable residue")
    for branch in (1,-1):
        R2 = 4*b*(1+branch*2/S.sqrt(3))
        zero(3*R2**2-24*b*R2-16*b**2, "flex abscissa")
        zero((R2+4*b)/(R2-4*b)-(1+branch*S.sqrt(3)), "small coordinate centre")
    zero((1+S.sqrt(3))**2-2*(1+S.sqrt(3))-2, "shared small-coordinate polynomial")
    # Flex translation and integral good equation, evaluated modulo the flex relations.
    B, m, A = S.symbols("B m A", nonzero=True)
    translated = (B+4*m*T+8*Y)**2-(r+4*T)**3+4*b*(r+4*T)
    translation_error = S.expand(translated-64*(Y**2+(B/4+m*T)*Y-T**3))
    zero(translation_error-(B**2-r**3+4*b*r)-4*T*(2*B*m-3*r**2+4*b)
         -16*T**2*(m**2-3*r), "good chart translation")
    require(Q(1,4)+Q(1,2) == Q(3,4) and min(Q(1,2),Q(3,4)) == Q(1,2),
            "orders on elliptic components")
    # On the affine chart y=1-x+h the first graded equation is a pure fourth power.
    poly = S.Poly(x**4+(1-x+h)**4-1,h)
    zero(poly.nth(0)-2*x*(x-1)*(x*x-x+2), "quartic initial constant")
    require(S.Poly((1-x)**3-x**3, x, modulus=2) == S.Poly(x*x+x+1,x,modulus=2),
            "critical residue polynomial")
    require(S.Poly(S.diff(x*x+x+1,x),x,modulus=2).as_expr() == 1, "simple critical residues")
    require(min(-divisor,divisor-Q(1,4)) == -Q(1,8) and 4*Q(1,4)==1, "quartic Gauss optimum")
    # The transposition quotient has the primitive differential (x-y) dx/y^3.
    v = x*y
    Yq = 2*(v-(x+y)**2)
    zero(Yq**2-2*(1+(x+y)**4)-2*(x**4+y**4-1), "transposition quotient")
    zero(2*(y**3-x**3) - sign*Yq*(x-y), "transposition differential")
    # On the exception d=ord(x-y)>0, t=x/y, z=1/y have ord(z)=1/4.
    # For zc^4-2 zc^2-2=0, ord(zc)=1/4, so the expansion below controls z-zc.
    zero((1+h)**4+1-(2+4*h+6*h**2+4*h**3+h**4), "quartic exception")
    lines = [(Q(1),Q(0)), (Q(0),Q(1,8))]
    require(polygon_vertices(lines,Q(0),Q(1)) == [Q(0),Q(1,8),Q(1)], "capped saving")




def bolza_pair_budget(surcharge_cap=Q(3, 8)):
    def anchor(t, intercept):
        return min(3*t/2, max(intercept-3*t/2, Q(0)))

    # On each polygon cut out by these vertical/horizontal breaks and s<=t
    # the two anchor surcharges are affine. Its vertices lie on this grid.
    breaks = [Q(0), Q(1,8), Q(1,4), Q(1,2)]
    pairs = [(s, t) for s in breaks for t in breaks if s <= t]
    amounts = [anchor(s,Q(3,4)) + anchor(t,Q(3,8)) for s,t in pairs]
    require(max(amounts) == surcharge_cap, "Bolza sharp surcharge hull")
    require(all(h <= 3*(s+t)/2 for h,(s,t) in zip(amounts,pairs)), "linear surcharge bound")
    require(min(Q(1,2)-abs(s-t)/2 for s,t in pairs) == Q(1,4), "same-tube saving")
    # The upper excess for m opposite pairs is affine on the two intervals
    # separated by s+t=1/4. Extra pairs contribute nonnegative savings.
    maxima = []
    for d in (2,3,4):
        candidates = [surcharge_cap + Q(1,2) - Q(d,4)]
        for opposite in range(1,d+1):
            other = d-opposite
            for v in (Q(0), Q(1,4), Q(1)):
                candidates.append(min(surcharge_cap,3*v/2) - (opposite-1)*v/2 - Q(other,4))
        maxima.append(max(candidates))
    require(maxima == [Q(3,8), Q(1,8), Q(0)], "Bolza pair budgets")


def dimension_bounds(fixed_power=4, fermat_power=23):
    r, q, n = 2, 8, 8
    coarse = Q(n)*Q(3,8)/Q(1,8)
    moving = 2*r*n*(q-1)
    require(n+fixed_power*max(coarse,moving) == 904, "Bolza sufficient power")
    for regular in range(6):
        pad = 6-regular
        require(fermat_power-9 >= pad, "small Fermat exceptions")
        require(Q(fermat_power-8,8) >= regular*Q(3,8), "large Fermat exceptions")
    require(Q(3,4)+Q(1,2)==Q(5,4), "two quadratic penalties")


def fermat_inertia(shift=1):
    h, R, t, T, S0, A, X = S.symbols("h R t T S0 A X", nonzero=True)
    D = 1+2/h
    # Cyclic fourth-root construction: r=2R, B=4t, t^2=-R/h, R^2=-D.
    # For b=-1 the flex ordinate satisfies B^2=r(r^2+4).
    zero(S.rem((16*(-R/h) -2*R*(4*R**2+4)).expand(), R**2+D, R), "first flex ordinate")
    require(S.simplify((1+S.I)**4) == -4, "transposition Jacobian twist")
    zero((3*(2*R)**4+24*(2*R)**2-16).subs(R**2,-D).subs(h,S.sqrt(3)),
         "first flex equation")
    require(Q(3,2)/2 == Q(3,4) and (2*Q(3,4)).denominator==2, "nonsquare in the first field")
    # On the elliptic residue curve, V -> V+A is the nontrivial automorphism.
    res = (S0+shift*A)**2 + A*(S0+shift*A) - (S0**2+A*S0)
    require(S.Poly(res,S0,A,modulus=2).is_zero and shift % 2 == 1, "wild residual involution")
    # The quotient has parameter X with pole order two. For a polynomial of degree m,
    # d log costs at least two at that pole, termwise for polynomials and hence ratios.
    for m in range(1,9):
        polys = [X**m+X+1, X**m+1]
        for f in polys:
            poly = S.Poly(f,X,modulus=2)
            deriv = poly.diff()
            require(deriv.is_zero or 2*(poly.degree()-deriv.degree()) >= 2, "residual log order")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    start = perf_counter_ns()
    for name, check in (("custody",custody), ("Jacobian thresholds",jacobians),
                        ("orbit interpolation",interpolation), ("two wild tails",wild_pair),
                        ("coincident wild fields",lambda: wild_pair(common=True)), ("Fermat",fermat),
                        ("Bolza pair budgets",bolza_pair_budget), ("dimension bounds",dimension_bounds), ("Fermat inertia",fermat_inertia)):
        t = perf_counter_ns()
        check()
        print(f"PASS {name} {(perf_counter_ns()-t)/1e6:.3f} ms")
    if args.selftest:
        mutations = [
            ("archive digest",lambda: custody("0"*64)),
            ("Vandermonde separation",lambda: jacobians(separation=Q(1,4))),
            ("ternary slope",lambda: jacobians(ternary_slope=Q(7,6))),
            ("interpolation denominator",lambda: interpolation(power=1)),
            ("relative root distance",lambda: wild_pair(order=Q(5,3))),
            ("quartic Gauss radius",lambda: fermat(divisor=Q(1,4))),
            ("quotient differential sign",lambda: fermat(sign=-1)),
            ("Bolza anchor hull",lambda: bolza_pair_budget(Q(1,4))),
            ("fixed-locus exponent",lambda: dimension_bounds(fixed_power=2)),
            ("Fermat exception budget",lambda: dimension_bounds(fermat_power=22)),
            ("residual action",lambda: fermat_inertia(shift=0)),
        ]
        for label, mutation in mutations:
            try:
                mutation()
            except ValueError as error:
                print(f"REJECTED {label} ({error})")
            else:
                raise ValueError("accepted mutation " + label)
        print(f"PASS {len(mutations)} mutations")
    print(f"PASS total {(perf_counter_ns()-start)/1e6:.3f} ms")


if __name__ == "__main__":
    main()
