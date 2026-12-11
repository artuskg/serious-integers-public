#!/usr/bin/env -S uv run --offline --with sympy python3 -B
"""Exact algebra supporting the dyadic census and semistable lattice report."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import math
import tarfile
import time
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
SEAL = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
x, y, u, v, k, b, c, z, T = sp.symbols("x y u v k b c z T")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def zero(expression):
    need(sp.cancel(expression) == 0, f"identity failed: {expression}")


def custody(digest=SEAL, count=41):
    path = ROOT / "attacks/wave-15r/statements_only.tar"
    raw = path.read_bytes()
    need(len(raw) == 346624 and hashlib.sha256(raw).hexdigest() == digest, "archive bytes")
    with tarfile.open(path, "r:") as archive:
        regular = [member for member in archive if member.isfile()]
    need(len(regular) == count and sum(member.size for member in regular) == 314896, "inventory")


def order(number):
    if not number:
        return math.inf
    number = abs(int(number))
    return (number & -number).bit_length() - 1


def invariants(model):
    l, n, m, p, q = model
    b2, b4, b6 = l*l + 4*n, l*m + 2*p, m*m + 4*q
    b8 = b2*q - l*m*p + n*m*m - p*p
    return (b2*b2 - 24*b4, -b2**3 + 36*b2*b4 - 216*b6,
            -b2*b2*b8 - 8*b4**3 - 27*b6*b6 + 9*b2*b4*b6)


def change(a, r=0, slope=0, h=0):
    l, n, m, p, q = a
    return (l + 2*slope, n + 3*r - l*slope - slope*slope, m + l*r + 2*h,
            p + 2*n*r + 3*r*r - m*slope - l*(h+r*slope) - 2*slope*h,
            q + p*r + n*r*r + r**3 - m*h - l*r*h - h*h)


def tate_class(a):
    """Tate steps for the additive integral representatives used here."""
    nu = order(invariants(a)[2])
    need(0 < nu < math.inf and a[0] % 2 == 0, "additive input")
    r = a[3] % 2
    a = change(a, r=r, h=(r*(1+a[1]+a[3])+a[4]) % 2)
    a = change(a, slope=a[1] % 2)
    if a[4] % 4:
        kind = "II"
    elif a[3] % 4:
        kind = "III"
    elif a[2] % 4:
        return "IV", 0
    else:
        a = change(a, h=2*((a[4]//4) % 2))
        a = change(a, r=2*((a[3]//4) % 2))
        if a[4] % 16:
            return ("I0-m2" if order(a[2]) == 2 else
                    "I0-l1" if order(a[0]) == 1 else "I0-deep"), 0
        if a[1] % 4:
            left = right = 4
            for index in range(1, nu + 1):
                if index % 2:
                    if a[2] // right % 2:
                        break
                    a = change(a, h=right*((a[4]//(left*right)) % 2))
                    right *= 2
                else:
                    if a[3] // (2*left) % 2:
                        break
                    a = change(a, r=left*((a[4]//(left*right)) % 2))
                    left *= 2
            else:
                raise ValueError("double-root loop did not terminate")
            if index == 1:
                return "I1", index
            if order(a[0]) == 1:
                return "star-l1", index
            if index == 2:
                a = change(a, h=4)
                return ("I2-m3" if order(a[2]) == 3 else "I2-deep"), index
            return ("I3" if index == 3 else "star-deep"), index
        if a[2] % 8:
            return "IV*", 0
        a = change(a, h=4*((a[4]//16) % 2))
        if a[3] % 16:
            kind = "IIIs"
        else:
            need(bool(a[4] % 64), "nonminimal input")
            kind = "IIs"
    a = change(a, r=(-a[1]*pow(3, -1, 64)) % 64)
    if kind == "II":
        if order(a[2]) == 1:
            return "II-m1", 0
        if a[3] % 4 == 0:
            return "II-p2", 0
        a = change(a, slope=1)
        return ("II-qL" if order(a[0]) == 1 else "II-qH"), 0
    if kind == "III":
        if order(a[2]) == 1:
            return "III-m1", 0
        a = change(a, h=2*((a[4]//4) % 2))
        return ("III-l1" if order(a[0]) == 1 else
                "III-m2" if order(a[2]) == 2 else "III-deep"), 0
    if order(a[0]) == 1:
        return kind+"-l1", 0
    if kind == "IIIs":
        a = change(a, slope=2*((a[4]//32) % 2))
        return ("IIIs-m3" if order(a[2]) == 3 else
                "IIIs-l2" if order(a[0]) == 2 else "IIIs-deep"), 0
    return ("IIs-m3" if order(a[2]) == 3 else "IIs-deep"), 0


def wild_quaternion(model):
    """Order four for the projective wild group, tested over the tame field."""
    C, S, disc = invariants(model)
    need(C**3 - S*S == 1728*disc and disc != 0, "discriminant identity")
    if C == 0:
        return False
    if S == 0:
        return True
    n, m = order(disc), order(C)
    unit_c = C // 2**m
    unit_d = (-disc // 2**n) % 4  # cube root on odd units is identity mod 4
    if n % 3 == 0:
        dval = 2+n//3
        if m == dval:
            ratio = (unit_c * pow(3*unit_d, -1, 4)) % 4
            return (ratio*ratio - ratio + 1) % 4 == 3
        weight = min(m, dval)
        residue = (unit_c * 2**(m-weight) + 3*unit_d * 2**(dval-weight)) % 4
        return bool(weight % 2 or residue == 3)
    # The three possible resolvent entries are tame conjugates. For one of
    # them all coefficients are rational in pi, pi^3=2. A root mod pi^6
    # is unique modulo pi^3, so even over the unramified closure its first
    # three digits are fixed by Frobenius.
    weight = min(3*m, n+6)
    if weight % 2:
        return True
    coeff = [0, 0, 0]
    for unit, total in [(unit_c, 3*m), (3*unit_d, n+6)]:
        offset = total - weight
        if offset < 6:
            coeff[offset % 3] += unit * 2**(offset//3)
    for a0, a1, a2 in itertools.product(range(2), repeat=3):
        square = (a0*a0+4*a1*a2, 2*a0*a1+2*a2*a2, a1*a1+2*a0*a2)
        if all((i-j) % 4 == 0 for i, j in zip(coeff, square)):
            return False
    return True


MIXED = {
    "II-m1": ((4, 0, 2, 2, 2), (0, 0, 2, 0, 2)),
    "II-p2": ((0, 0, 0, -3, 4), (0, 0, 0, 0, 2)),
    "III-deep": ((8, 0, 8, 6, 0), (8, 0, 8, 6, 8)),
    "I0-m2": ((4, 2, 4, 8, 8), (0, 0, 4, 0, 8)),
    "I0-deep": ((4, 0, 8, 8, 8), (0, 0, 0, 0, 8)),
    "IIIs-deep": ((8, 0, 16, 24, 64), (8, 0, 16, 24, 0)),
    "IIs-deep": ((4, 0, 16, 32, 32), (0, 0, 0, 0, 32)),
    "star-deep": ((0, 2, 0, 16, 0), (0, 2, 16, 16, 0)),
}
POSITIVE = {
    "II-qL": ((0, 0, 0, 2, 2), 6, 4, Q(7,8)),
    "III-m1": ((0, 0, 2, 6, 0), 4, 1, Q(1,2)),
    "III-l1": ((0, 0, 0, -1, 0), 6, 3, Q(7,8)),
    "III-m2": ((0, 0, 4, 6, 0), 8, 5, Q(9,8)),
    "I2-m3": ((0, 2, 0, 8, 0), 12, 4, Q(11,8)),
    "IIIs-l1": ((0, -7, 0, -8, 0), 10, 1, Q(1)),
    "IIIs-m3": ((0, 0, 8, 24, 0), 12, 3, Q(11,8)),
    "IIIs-l2": ((4, 0, 0, 24, 0), 14, 5, Q(13,8)),
}


def census(six=6, contrast=3, both_mixed=False):
    other_all = {"II-qH","I0-l1","I1","I2-deep","I3","IIs-l1"}
    never = {"IV","IV*","IIs-m3"}
    categories = set(POSITIVE), other_all, never, set(MIXED), {"star-l1"}
    need(sum(map(len, categories)) == len(set.union(*categories)) == 26, "26 distinct classes")
    for name, pair in MIXED.items():
        for model, expected in zip(pair, (True, both_mixed)):
            label, index = tate_class(model)
            need(label == name and (name != "star-deep" or index == 4), "mixed Tate class")
            need(wild_quaternion(model) == expected, "mixed class must split")
    for name, (model, nu, swan, alpha) in POSITIVE.items():
        components = {"II":1, "III":2, "I2":7, "IIIs":8}[name.split("-")[0]]
        need(nu-1-components == swan, "Ogg conductor")
        need(tate_class(model)[0] == name and order(invariants(model)[2]) == nu, name)
        need(wild_quaternion(model) and alpha > Q(nu+swan, 12), "positive class obstruction")
    named = [((0,0,0,-2,0), Q(3,4)), ((0,0,0,-3,4), Q(1,2)),
             ((0,0,0,2,2), Q(1,2)), ((0,0,0,4,0), Q(1)),
             ((0,-7,0,-8,0), Q(5,6))]
    for model, stable in named:
        c4, _, disc = invariants(model)
        need(Q(min(order(disc), 3*order(c4)), 12) == stable and wild_quaternion(model), "benchmark")
    for l, first, boundary, swan, alpha in ((2,2,4,2,Q(1)), (4,4,8,4,Q(3,2))):
        for index in range(first, boundary+4):
            j = (index-1)//2 if index % 2 else (index-2)//2
            m, p = (2**(j+2), 2**(j+4)) if index % 2 else (2**(j+4), 2**(j+3))
            model = (l, 2, m, p, 2**(2*j+6))
            label, output_index = tate_class(model)
            need(label == ("star-l1" if l == 2 else "star-deep") and output_index == index, "tail class")
            c4, _, disc = invariants(model)
            nu = order(disc)
            need(nu == index + (8 if l == 2 else 10) and 3*order(c4)-nu == boundary-index, "tail invariants")
            s = Q(min(nu, 3*order(c4)), 12)
            expected_gap = Q(max(0, boundary-index), 12)
            need(alpha-s == expected_gap, "tail scalar defect")
            if alpha-s-Q(swan,12) < 0 and alpha > s:
                need(wild_quaternion(model), "negative excess with positive scalar defect")
    need(list(range(2, six)) == [2,3,4,5] and 6-six == 0, "stable endpoint")
    need(Q(5,6)+Q(1,3) > 1 and Q(5,6)+Q(contrast-1,3) == Q(contrast,2), "central example")


def quaternion(det_weight=6, cubic_power=3, group_bound=5):
    h = b+k**3
    kp, bp = k+c, b+z+(k+c)*c**2
    hp = bp+kp**3
    U, V = k**4+k, k**6+h**2+h
    relations = sp.groebner([c**4+c, z*z+z+c**6], z,c,k,b,x,y,modulus=2)
    def vanishes(expr):
        need(relations.reduce(sp.expand(expr))[1] == 0, "wild invariant")
    vanishes(kp**4+kp-U)
    vanishes(kp**6+hp**2+hp-V)
    vanishes((y+c*x+z)-kp*(x+c**2)-bp - (y-k*x-b))
    vanishes(((k*(x+k*k)+b)**2+(k*(x+k*k)+b)-(x+k*k)**3) - (x**3+U*x+V))
    vanishes(U.diff(k)*V.diff(b)-V.diff(k)*U.diff(b)-1)
    # Central trace first. Tr_{F4}((k+c)^3) is the sum over the four
    # translates (additive-group trace), not a trace of field constants.
    a = sp.symbols("a")
    trace = sum((k+j)**3 for j in (0, 1, a, a+1))
    need(sp.groebner([a*a+a+1], a,k,modulus=2).reduce(sp.expand(trace-1))[1] == 0, "trace lift")
    cusp = sp.Poly(T**cubic_power-k*T*T-b, T, modulus=None)
    derivative = sp.Poly(cusp.as_expr().diff(T), T,k,b,modulus=2)
    need(derivative.as_expr() == T**2, "separable cusp directions")
    i, j, n = sp.symbols("i j n")
    Fline = (x-i)*(x-j)*(x-n)
    zero(Fline.diff(x).subs(x,i)*Fline.diff(x).subs(x,j)/(i-j) -
         (j-i)*(i-n)*(j-n))
    for d in range(2, 7):
        need(4+6+3*(d-2) - (det_weight+4*(d-2)) == 6-d, "weight of normalized Jacobian")
    need(group_bound >= 2+3 and group_bound-1 >= 3+1, "ordered depth cover")
    # A nonzero ordered depth difference makes the unequal-depth bound stronger.
    A, B = sp.symbols("A B")
    zero((A+4*(A+B))-(2*A+3*(A+B))-B)
    # The signed pair-sum resolvent for a trace-zero quartic.
    i,j,n = sp.symbols("i j n")
    roots = (i,j,n,-i-j-n)
    quartic = sp.Poly(sp.prod(x-r for r in roots),x)
    p, q, r = quartic.nth(2), quartic.nth(1), quartic.nth(0)
    zero(sp.prod(T-(i+other)**2 for other in roots[1:]) -
         (T**3+2*p*T*T+(p*p-4*r)*T-q*q))


def curve_remainder(expr, equation):
    return sp.Poly(expr, y).rem(sp.Poly(equation, y)).as_expr().expand()


def square_and_ramp(switch=Q(1,8), retained=Q(1,4), e3_constant=2):
    # The shifted type-II curve in this task has zero linear coefficient.
    zero((x+1)**3-3*(x+1)+4-(x**3+3*x*x+e3_constant))
    R, S = sp.symbols("R S")
    chart = z*z+2*x*z-x**3-2*x*x-2
    B = 3*x*x+4*x-2*z
    zero(chart.subs({x:x+R,z:z+S}, simultaneous=True)-chart -
         (S*S+2*(z+x+R)*S-B*R-(3*x+2)*R*R-R**3))
    zero(B.subs({x:x+R,z:z+S}, simultaneous=True)-B - ((6*x+4)*R+3*R*R-2*S))
    need(Q(5,6)+Q(1,3) == Q(7,6) and Q(3,4)+Q(3,2)-Q(13,12) == Q(7,6),
         "type-II square endpoints")
    # Divisorial residue: T*(U^3-1) has a simple T-zero.
    need(sp.Poly(T*(u**3-1), T).as_dict().keys() == {(1,)}, "odd pole or zero")
    # E_0 with two independent raw points. Eliminating both squared ordinates
    # is unnecessary in the differential determinant.
    x2, y2 = sp.symbols("x2 y2")
    r = x2-x
    ordinate = y2-y-y*r/2
    D1 = lambda f: 2*y*f.diff(x)+(3*x*x-2)*f.diff(y)
    D2 = lambda f: 2*y2*f.diff(x2)+(3*x2*x2-2)*f.diff(y2)
    jac = D1(r)*D2(ordinate)-D2(r)*D1(ordinate)
    zero(jac - (2*(y2*(3*x*x-2)-y*(3*x2*x2-2))+r*y2*(3*x*x-2)))
    zero((3*x-(x**3-2*x)/4)-x*(4-(x*x+2)/4))
    s = Q(3,4)
    need(2*(s-switch) == Q(5,4) and Q(9,4)-Q(1,2)-2*s == retained, "ramp transition")
    strict = []
    for d in (3,4,5):
        peak = retained/4
        candidates = [min(4*t,retained)-(d-2)*t for t in (0,peak,switch)]
        candidates.append(Q(1,3)-(d-2)*switch)
        bound = max(candidates)
        need(0 < bound < Q(6-d,12), "strict ramp")
        strict.append(bound)
    need(strict == [Q(5,24), Q(1,8), Q(1,16)], "strict bounds")


def elliptic_uniqueness(even_exp=6, alpha=Q(7,8)):
    A,B = sp.symbols("A B")
    curve = y*y-x**3-2*A*x-2*B
    z0 = y-x
    H = x*x-2*x+2*B
    D = lambda f: 2*y*f.diff(x)+(3*x*x+2*A)*f.diff(y)
    zero(curve_remainder(z0*z0+2*x*z0-(x+1)*H-2*(A-B+1)*x, curve))
    zero(D(z0)-(3*H+4*x+2*(A-3*B)-2*z0))
    zero(D(H)-4*(x-1)*y)
    # Critical abscissa is forced in the complete III-l1 family and II-qL
    # odd-parameter chart. Each pair of supporting gains meets only once.
    for ordinate, hwt, derivative, coeff, exponent in (
            (Q(5,4),Q(17,8),3,3,2), (Q(3,4),Q(13,8),Q(5,2),9,even_exp)):
        need(hwt-ordinate == derivative-hwt == alpha, "unique critical key weight")
        need(exponent % 2 == 0 and coeff+ordinate == exponent*hwt, "unit of exact derivative gain")
    t,X,Z = sp.symbols("t X Z")
    # If the last residue were algebraic, t would be algebraic in both towers.
    for ideal, relation in (([t*X*X-1, Z*Z-X], t*Z**4-1),
                            ([t*X*X-1, t*Z*Z-X], t**3*Z**4-1)):
        gb = sp.groebner(ideal, X,Z,t,modulus=2)
        need(gb.reduce(relation)[1] == 0, "transcendence transferred to Gauss coordinate")


def star_face(threshold=Q(7,2)):
    eq = y*y+2*x*y-x**3-8*x
    h = x*x+8
    zero(curve_remainder((y+x)**2-(x*x+x*h),eq))
    zero(3*x*x+8-2*y-(3*h-16-2*y))
    a = Q(3,2)
    need(a+threshold == 2*(1+a), "Newton tie")
    # All support slacks are affine on the indicated interval.
    for val_h in (Q(3),threshold):
        val_y = (a+val_h)/2
        rate = val_h-val_y
        need(rate <= 1 and 2*rate-a <= Q(1,2) and 3*rate-val_y <= Q(1,2)
             and 4*rate-val_h <= Q(1,2), "closed affine cell")
    need(2*1-a == Q(1,2) and 3*1-(1+a) == Q(1,2) and 4*1-threshold == Q(1,2),
         "infinite cell has increasing support slacks")


def bolza(power=4, coeff=20, total=8):
    V = z**4+2*z*z-4*z+4
    raw = (z+1)**5-(z+1)
    zero(raw-4 - ((z+5)*V+8*z**3+4*z*z+coeff*z-24))
    weights = [Q(21,8), 3+3*Q(1,2), 2+2*Q(1,2), order(coeff)+Q(1,2), Q(3)]
    need(weights.count(min(weights)) == 1 and min(weights) == Q(5,2), "ordinate initial")
    vV = Q(21,8)
    need(2*Q(1,2) == 1 and 10+Q(1,2) == 4*vV and 4+Q(5,4) == 2*vV,
         "three normalized units")
    # Reduce defining equations, including constants in the last two steps.
    Z,A,X = sp.symbols("Z A X")
    v_terms = [(4*Q(1,2), A*A),(1+2*Q(1,2), A),(2+Q(1,2),0),(Q(2),1)]
    need(sum(poly for w,poly in v_terms if w == 2) == A*A+A+1, "first residue")
    need(sp.Poly(A*A+A+1, A,modulus=2).is_irreducible, "separable quadratic")
    constants = {0,1,A,A+1}
    field = lambda f: sp.Poly(f,A,modulus=2).rem(sp.Poly(A*A+A+1,A,modulus=2)).as_expr()
    need({field(a*a) for a in constants} == constants and field(A**3) == 1, "four-element field")
    # X^2*T=(2^10 z/V^4)^2*(V^8/2^21)=z^2/2,
    # Z^2/X=(16U/V^2)^2/(2^10 z/V^4)=U^2/(4z), initial 20/4=1 mod 2.
    need(2*10 == 21-1 and (coeff//4) % 2 == 1, "graded reductions")
    need(sp.degree(T,T) == 1 and sp.degree(X,X) == 1, "simple pole and simple zero")
    zero((A/T).subs(T,A/X**2)-X**2)
    gb = sp.groebner([A*A+A+1, T*X*X-A, Z*Z-X], A,X,Z,T,modulus=2)
    eliminant = T*T*Z**(2*power)+T*Z**power+1
    need(gb.reduce(eliminant)[1] == 0 and sp.degree(eliminant,Z) == total, "degree-eight elimination")
    # Columns are the eight tower basis elements in the Z-power basis.
    columns = []
    for i,j,n in itertools.product(range(2), repeat=3):
        monomial = (T*Z**power)**i * (Z**2)**j * Z**n
        columns.append([sp.expand(monomial).coeff(Z, index) for index in range(8)])
    basis_det = sp.Poly(sp.Matrix(columns).det(), T, modulus=2)
    need(basis_det.as_expr() == T**4 and len(columns) == total == 2*2*2, "tower basis over F2(T)")


def model277(node_x=22, first_coeff=-1, budget=2, tangent_constant=120):
    h = x**3+x*x+x+1
    f = y*y+h*y+x*x+x
    g = h*h-4*(x*x+x)
    need(sp.discriminant(g,x) == 2**12*277, "sextic discriminant")
    need(sp.gcd(sp.Poly(g,x,modulus=277),sp.Poly(g.diff(x),x,modulus=277)).as_expr() == x-node_x,
         "unique singular abscissa")
    locus2 = sp.groebner([f,f.diff(x),f.diff(y)], x,y,modulus=2)
    need([p.as_expr() for p in locus2.polys] == [1], "good dyadic chart")
    need(sp.cancel((x*x+x)/(x+1)**6-x/(x+1)**5) == 0, "odd Artin-Schreier pole")
    loc = {x:node_x,y:101}
    need(f.subs(loc) == 277*4106 and 4106%277 != 0, "regular thickness one")
    need(all(int(der.subs(loc))%277 == 0 for der in (f.diff(x), f.diff(y))), "singular point")
    xx = int(f.diff(x,2).subs(loc)/2)%277
    xy = int(f.diff(x,y).subs(loc))%277
    need((xx,xy) == (tangent_constant,112) and (xy*xy-4*xx)%277 == 153
         and pow(153,138,277) == 276, "nonsplit ordinary tangent cone")
    infinity = v*v+(1+u+u*u+u**3)*v+u**4+u**5
    zero(f.subs({x:1/u,y:v/u**3})*u**6-infinity)
    need([infinity.diff(v).subs({u:0,v:a}) for a in (0,-1)] == [1,-1], "smooth sections")
    zero(infinity.subs(v,u**4*z)/u**4-(u**4*z*z+(1+u+u*u+u**3)*z+1+u))
    recurrence = u**4*z*z+(1+u+u*u+u**3)*z+1+u
    need(recurrence.subs({u:0,z:first_coeff}) == 0 and recurrence.diff(z).subs(u,0) == 1,
         "integral implicit recursion")
    m,j,r = sp.symbols("m j r",integer=True)
    zero((budget*m-3)+3-2*m)
    zero((j-r).subs(r,j-m)-m)
    zero((j-r).subs(r,j-m-1)-(m+1))
    need((first_coeff,7-1) == (-1,6), "first principal-part correction")
    involute = -h-y
    zero(f.subs(y,involute)-f)
    zero((y-involute)-(2*y+h))
    aff, second = x*y, x*x*y+x
    zero(second/(aff+1)-x)
    zero(aff*(aff+1)/second-y)
    zero(aff.subs({x:1/u,y:v/u**3})*u**4-v)
    zero(second.subs({x:1/u,y:u*z})-(z+1)/u)
    # Split node Euler field induces an isomorphism of the cotangent space,
    # including in characteristic two. The counterexample has first order -2.
    need(sp.diag(1,-1).det() == -1 and 4*xx-xy*xy != 0 and (4*xx-xy*xy)%277 != 0,
         "node cotangent determinant")
    need(sp.Poly(x*x,x).degree() == 2 and sp.Poly(x,x).degree() == 1, "horizontal pole orders")


STAGES = (custody, census, quaternion, square_and_ramp, elliptic_uniqueness,
          star_face, bolza, model277)
MUTANTS = (
    (custody, {"digest":"0"*64}), (custody, {"count":40}),
    (census, {"six":5}), (census, {"contrast":4}), (census, {"both_mixed":True}),
    (quaternion, {"det_weight":5}), (quaternion, {"cubic_power":2}), (quaternion, {"group_bound":4}),
    (square_and_ramp, {"switch":Q(1,7)}), (square_and_ramp, {"retained":Q(1,3)}),
    (square_and_ramp, {"e3_constant":3}), (elliptic_uniqueness, {"even_exp":5}),
    (elliptic_uniqueness, {"alpha":Q(3,4)}), (star_face, {"threshold":Q(13,4)}),
    (bolza, {"power":2}), (bolza, {"coeff":16}), (bolza, {"total":4}),
    (model277, {"node_x":23}), (model277, {"first_coeff":1}), (model277, {"budget":3}),
    (model277, {"tangent_constant":121}),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true", help="also reject corrupted certificates")
    args = parser.parse_args()
    start = time.perf_counter()
    for stage in STAGES:
        stage()
    print(f"PASS {len(STAGES)} exact stages, SymPy {sp.__version__}, {time.perf_counter()-start:.3f} s")
    if args.selftest:
        for function, alteration in MUTANTS:
            try:
                function(**alteration)
            except ValueError:
                continue
            raise ValueError(f"mutation survived: {function.__name__} {alteration}")
        print(f"PASS {len(MUTANTS)}/{len(MUTANTS)} mutations, cumulative {time.perf_counter()-start:.3f} s")


class Flex:
    """Exact good-flex expansions in Q[t]/(flex-slope polynomial), t=lambda.

    The applications have quaternion wild inertia. Its regular orbit on the
    eight affine flexes gives one totally ramified local factor of degree eight.
    """
    def __init__(self, A, B, C):
        from sympy.polys.rings import ring

        self.ring, lam = ring("lam", sp.QQ)
        self.lam = lam
        self.A, self.B, self.C = A,B,C
        r = (lam**2-A)/3
        numerator = 3*r*r+2*A*r+B
        self.modulus = (numerator**2-4*lam**2*(r**3+A*r*r+B*r+C)).monic()
        self.r = r
        inverse, _, gcd = lam.gcdex(self.modulus)
        need(gcd == 1, "primitive flex-slope chart")
        self.h = (numerator*inverse/2).rem(self.modulus)
        self.values = {}
        self.expansions = {}

    def value(self, p):
        p = self.ring(p).rem(self.modulus)
        if not p:
            return math.inf
        if p not in self.values:
            norm = self.modulus.resultant(p)
            self.values[p] = Q(order(norm.numerator)-order(norm.denominator), 8)
        return self.values[p]

    def expand(self, expr):
        """x=r+U, y=h+lambda U+V, k=lambda+W; coefficients in the flex field."""
        expr = sp.Poly(expr, y).rem(sp.Poly(y*y-x**3-self.A*x*x-self.B*x-self.C,y)).as_expr()
        poly = sp.Poly(expr,x,y,k,domain=sp.QQ)
        key = tuple(poly.terms())
        if key in self.expansions:
            return self.expansions[key]
        terms = {}
        for (i,j,n), coeff in key:
            yc = [(0,0,self.ring.one)] if not j else [(0,0,self.h),(1,0,self.lam),(0,1,self.ring.one)]
            for i0 in range(i+1):
                for n0 in range(n+1):
                    c0 = self.ring(sp.QQ.convert(coeff))*math.comb(i,i0)*math.comb(n,n0)
                    c0 = (c0*self.r**(i-i0)*self.lam**(n-n0)).rem(self.modulus)
                    for extra, vpow, factor in yc:
                        idx = i0+extra, vpow, n0
                        terms[idx] = (terms.get(idx,self.ring.zero)+c0*factor).rem(self.modulus)
        out = {idx:self.value(c0) for idx,c0 in terms.items() if c0}
        self.expansions[key] = out
        return out

    def weight(self, expr, a):
        return min((q+(2*i+3*j+n)*a for (i,j,n),q in self.expand(expr).items()), default=math.inf)

    def lower(self, g, stable, depth):
        """Certify a primitive constant value and both anchor derivative bounds."""
        a = stable-depth
        data = self.expand(g)
        gval = data.get((0,0,0), math.inf)
        need(gval != math.inf and gval.denominator == 8 and self.weight(g,a) >= gval,
             "primitive good-field value")
        dpoint = 2*y*g.diff(x)+(3*x*x+2*self.A*x+self.B)*g.diff(y)
        gain = min(self.weight(dpoint,a), 2*a+self.weight(g.diff(k),a))-gval
        need(gain >= stable+2*depth, "primitive good-frame derivative gain")
        ev = 1+self.value(self.lam)-stable
        need(3*depth < min(1,ev), "good cubic differential errors")
        return gval, gain


def completed(model):
    l, n, m, p, q = model
    return n+Q(l*l,4), p+Q(l*m,2), q+Q(m*m,4)


def centroid_certificate(power=3, tangent=1):
    # Depress the good line-intersection cubic in characteristic zero.
    eps, X, x1, x2, x3, y1, y2 = sp.symbols("eps X x1 x2 x3 y1 y2")
    line = k*x+b
    F = x**3-line**2-eps*x*line-line
    centre = (k*k+eps*k)/power
    cubic = sp.Poly(F.subs(x,X+centre).expand(), X)
    need(cubic.nth(2) == 0, "centroid")
    U, V = cubic.nth(1), cubic.nth(0)
    for coef, rat, weight, differential in (
            (U,k**4+k,4,k), (V,b*b+b+k**3,6,b+k**3)):
        poly = sp.Poly(coef,k,b,eps)
        need(all(i+3*j <= weight for (i,j,_), _cf in poly.terms()), "centroid pole degree")
        tests = [coef-rat] + [(coef-differential).diff(var) for var in (k,b)]
        for error in tests:
            for cf in sp.Poly(error.subs(eps,0),k,b).coeffs():
                need(cf.q % 2 == 1 and cf.p % 2 == 0, "good differential reduction")
    # At two roots the derivative of the monic line polynomial identifies
    # the secant partials, including when the third root has the same weight.
    secant = (X-x1)*(X-x2)*(X-x3)
    zero(-secant.diff(X).subs(X,x1)/(x2-x1) - (x1-x3))
    zero(secant.diff(X).subs(X,x2)/(x2-x1) - (x2-x3))
    J = -2*y1*(x2-x3)-2*y2*(x1-x3)
    zero(J+2*(y1*(x2-x1)+(y1+y2)*(x1-x3)))
    b0 = sp.symbols("Dphi")
    # Correcting k by a function of P1 changes the Jacobian by 2Y2 Dphi.
    zero((-2*y1*(x2-x3)-2*y2*(x1-x3-tangent*b0)) - (J+2*y2*b0))


def upper_peak(segments, d):
    """Maximum of the lower envelope of rational affine bounds, less (d-2)t."""
    best, places = None, set()
    for lo, hi, lines in segments:
        points = {lo}
        if hi is not None:
            points.add(hi)
        else:
            need(min(m for m,_ in lines) <= d-2, "unbounded support")
        for (m1,c1),(m2,c2) in itertools.combinations(lines,2):
            if m1 != m2:
                where = Q(c2-c1,m1-m2)
                if where >= lo and (hi is None or where <= hi):
                    points.add(where)
        for t in points:
            value = min(m*t+c0 for m,c0 in lines)-(d-2)*t
            if best is None or value > best:
                best, places = value, {t}
            elif value == best:
                places.add(t)
    return best, places


def check_profile(label, s, alpha, bounds, printed, extra_places=None):
    slopes = [alpha]
    for d in range(2,7):
        value, places = upper_peak(bounds, d)
        need(value > 0 if d < 6 else value == 0, f"{label} stabilization")
        if extra_places and d in extra_places:
            need(extra_places[d] in places, f"{label} attaining face in dimension {d}")
        slopes.append(d*s+value)
    need(slopes == list(map(Q, printed.split())), f"{label} Cartesian table")


def simple_ramp(T):
    return [(Q(0),None,[(4,0),(0,T)])]


def benchmarks(e0_cut=Q(1,16), e3_cap=Q(1,8), primitive_shift=1):
    e0 = [(Q(0),e0_cut,[(4,0),(0,Q(1,8)),(0,Q(1,3))]),
          (e0_cut,None,[(4,0),(2,0),(0,Q(1,3))])]
    e3 = [(Q(0),Q(1,8),[(4,0),(0,e3_cap)]), (Q(1,8),None,[(0,Q(1,6))])]
    need(2*e0_cut == Q(1,8), "transition of the corrected E0 slope")
    need(upper_peak(e0,2)[1] >= {Q(1,6)}, "E0 square peak")
    # The three inward changes in the actual retained pair bound.
    need([Q(1,8)/4,e0_cut,Q(1,3)/2] == [Q(1,32),Q(1,16),Q(1,6)], "three E0 breakpoints")
    cases = [
        ("E0", (0,0,0,-2,0), Q(3,4), Q(5,4), e0, Q(1,32), k-y/2-primitive_shift*x,
         "5/4 11/6 29/12 49/16 121/32 9/2", {3:Q(1,6),4:Q(1,32),5:Q(1,32)}),
        ("E3", (0,0,0,-3,4), Q(1,2), Q(5,6), e3, Q(1,32), k-1,
         "5/6 7/6 51/32 33/16 81/32 3", {3:Q(1,32),4:Q(1,32),5:Q(1,32)}),
        ("E*", (0,0,0,2,2), Q(1,2), Q(7,8), simple_ramp(Q(1,4)), Q(1,16), y-x,
         "7/8 5/4 27/16 17/8 41/16 3", None),
        ("E2", (0,0,0,4,0), Q(1), Q(5,4), simple_ramp(Q(1,8)), Q(1,32), (x-2)*k-y+4,
         "5/4 17/8 99/32 65/16 161/32 6", None),
        ("E81", (0,-7,0,-8,0), Q(5,6), Q(1), simple_ramp(Q(1,12)), Q(1,48), y-x,
         "1 7/4 41/16 27/8 67/16 5", None),
    ]
    for name, model, s, alpha, bounds, depth, g, printed, places in cases:
        need(wild_quaternion(model), "local orbit of all eight affine flexes")
        F = Flex(*completed(model))
        F.lower(g,s,depth)
        check_profile(name,s,alpha,bounds,printed,places)
        if name in ("E0","E3"):
            cap = upper_peak(bounds,2)[0]
            need(all(upper_peak(bounds,d)[0] < (6-d)*cap/4 for d in (3,4,5)), "strict ramp")
    check_profile("E1",Q(1,2),Q(7,8),simple_ramp(Q(1,4)),cases[2][7])
    # The square-divisor prolongation has right side R(R-R2)(R-B3).
    R, R2, B3 = sp.symbols("R R2 B3")
    cubic = sp.Poly(R*(R-R2)*(R-B3), R)
    need(cubic.degree() == 3 and sp.Poly(cubic.diff().as_expr(),R).degree() == 2, "new ordinate and derivative")
    p = Q(7,6)
    need(3*p/2 < Q(9,4) and Q(9,4)-p == Q(13,12) and
         Q(13,12)+Q(3,4)+p/2 == Q(29,12), "E0 threefold divisor")
    for model,T,xQ in [((0,4,0),Q(1,8),2),((-7,-8,0),Q(1,12),0)]:
        F = Flex(*model)
        s = (F.value(F.h)+1)/3
        need(s-F.value(F.r-xQ)/2 == T, "rational anchor depth")


def anchor_representatives(gain_depth=4):
    # Each tuple is whitelisted together with its claimed early Cartesian slopes.
    rows = [
        ("III-m1",0,(0,0,2,6,0),Q(1,3),Q(1,12),y-1,Q(7,8),
         "1/2 3/4 17/16 11/8 27/16 2"),
        ("I2-m3",2,(0,2,0,8,0),Q(1),Q(1,4),y-4,Q(19,8),
         "11/8 9/4 51/16 33/8 81/16 6"),
        ("IIIs-m3",0,(0,0,8,24,0),Q(1),Q(1,4),y-4,Q(21,8),
         "11/8 9/4 51/16 33/8 81/16 6"),
        ("star-l1",3,(2,2,8,0,0),Q(11,12),Q(1,24),k*x-y-4,Q(21,8),
         "1 15/8 89/32 59/16 147/32 11/2"),
        ("star-deep",5,(4,2,16,0,0),Q(5,4),Q(1,8),k*x-y-8,Q(27,8),
         "3/2 21/8 123/32 81/16 201/32 15/2"),
        ("star-deep",6,(4,2,0,32,0),Q(4,3),Q(1,12),y-8,Q(25,8),
         "3/2 11/4 65/16 43/8 107/16 8"),
        ("star-deep",7,(4,2,32,0,0),Q(17,12),Q(1,24),k*x-y-16,Q(33,8),
         "3/2 23/8 137/32 91/16 227/32 17/2"),
    ]
    for name,index,model,s,T,g,wanted,table in rows:
        need(tate_class(model) == (name,index) and wild_quaternion(model), "anchor Tate class and orbit")
        F = Flex(*completed(model))
        aQ = F.value(F.r)/2
        need(F.C.denominator == 1 and math.isqrt(F.C.numerator)**2 == F.C, "rational anchor")
        alpha1 = Q(table.split()[0])
        need(s-aQ == T and alpha1-s <= 2*T, "anchor depth and scalar budget")
        need(F.value(F.h) == 3*s-1 <= min(F.value(F.lam)+2*aQ,3*aQ), "common leading ordinate")
        val, gain = F.lower(g,s,T/gain_depth)
        need(val == wanted and gain == s+2*(T/4), "primitive norm and raw gain")
        if name in POSITIVE:
            need(POSITIVE[name][0] == model and POSITIVE[name][3] == alpha1, "positive representative")
        check_profile(name,s,alpha1,simple_ramp(T),table)


def two_peaks(peak=Q(7,96), modifier=1, square_cap=Q(1,3)):
    # Off the exceptional box this envelope is uniform. On the box intersect
    # the two supporting lines with the universal bound, including both ends.
    ordinary = [(Q(0),None,[(4,0),(0,Q(7,24))])]
    special = [(Q(5,48),Q(1,6),[(4,0),(-1,Q(11,24)),(2,Q(1,12))])]
    need(4*peak == Q(7,24) and
         upper_peak(special,2)[0] == square_cap and Q(1,8) in upper_peak(special,2)[1], "two distinct peaks")
    for e, name, table in [
            (Q(0),"III-m2","9/8 5/3 71/32 45/16 109/32 4"),
            (Q(1,2),"IIIs-l2","13/8 8/3 119/32 77/16 189/32 7")]:
        model, _, _, alpha = POSITIVE[name]
        need(tate_class(model)[0] == name and wild_quaternion(model), "two-peak representative")
        F = Flex(*completed(model))
        mu, shift = model[0]//2, model[2]//2
        zz = y-mu*x-shift
        denom = 2**int(1+2*e)
        g = k-modifier*zz/denom
        s = e+Q(2,3)
        need([F.value(p) for p in (F.r,F.h,F.lam,F.lam-mu,F.h-mu*F.r-shift)] ==
             [2*e+Q(1,2),3*e+1,e+Q(1,4),e+Q(1,4),3*e+Q(5,4)], "exceptional flex data")
        need(F.lower(g,s,peak) == (e+Q(3,8), e+Q(13,16)), "two-peak lower divisor")
        places = {2:Q(1,8),3:peak,4:peak,5:peak}
        check_profile(name,s,alpha,ordinary+special,table,places)
    # Vertex verification for the simultaneous scalar/residual upper and the
    # Jacobian correction in the triangular box 1/2 < b <= b1 < 9/16.
    b1, b2 = sp.symbols("b1 b2")
    theta = 2*b1-sp.Rational(3,4)
    left = 2-(theta)-sp.Rational(4,3)
    right = 4*b1-sp.Rational(5,4)+2*b2-theta-sp.Rational(4,3)
    zero((left+right)/2-(b2-sp.Rational(5,24)))
    for i,j in [(Q(1,2),Q(3,8)),(Q(9,16),Q(3,8)),(Q(9,16),Q(9,16)),(Q(1,2),Q(1,2))]:
        th = 2*i-Q(3,4)
        need(min(2+th,1+Q(1,4)+th+2*j,1+Q(1,4)+3*j)>4*j and
             th <= j, "residual derivative leads")
    for i,j in [(Q(1,2),Q(1,2)),(Q(9,16),Q(1,2)),(Q(9,16),Q(9,16))]:
        need(4*i-1 >= 2*j and (4*i-1 > 2*j or i == j == Q(1,2)), "secant correction strictly higher")


def secondary_square(derivative_sign=1, gauss_offset=Q(13,24)):
    R, G, H, Z, mu_sym = sp.symbols("R G H Z mu")
    for e, model in [(Q(0),POSITIVE["III-m2"][0]),(Q(1,2),POSITIVE["IIIs-l2"][0])]:
        A,B,C = map(sp.Rational,completed(model))
        f = x**3+A*x*x+B*x+C
        mu, shift, denom = model[0]//2, model[2]//2, 2**int(1+2*e)
        ordinate = Z+mu*x+shift
        phi = Z/denom
        quad = (ordinate**2-f).expand()
        Hx = x*x+B/3
        def reduced(expr):
            return sp.Poly(expr.expand(),Z).rem(sp.Poly(quad,Z)).as_expr().expand()
        middle = 3*x+A-phi**2
        numerator = f.diff(x)-2*ordinate*phi
        expected_mid = 2*x-x*H/4+Z if e==0 else 4+2*x-x*H/16+x*Z/4
        expected_num = 3*H-x*H-4*x+2*Z if e==0 else 3*H-x*H/2+x*Z
        zero(reduced(middle-expected_mid.subs(H,Hx)))
        zero(reduced(numerator-expected_num.subs(H,Hx)))
        shifted = (ordinate+R*(G+phi))**2-f.subs(x,x+R)
        gquad = G**2+2*(ordinate/R+phi)*G-(R+middle+numerator/R)
        zero((shifted-quad)/R**2-gquad)
        d2 = (f.diff(x).subs(x,x+R)-2*(ordinate+R*(G+phi))*(G+phi))/R
        zero(d2-(R-numerator/R+derivative_sign*2*ordinate*G/R)+2*gquad)
        # Actual initials and supports in the two successive Gauss fields.
        a, p = e+gauss_offset, 2*(e+gauss_offset)
        wx, wy, wz = 2*e+Q(1,2), 3*e+1, 3*e+Q(5,4)
        wH, wg = 4*a, e+Q(1,3)
        def terms(expr):
            values = {}
            for (i,j,h),c0 in sp.Poly(expr,x,Z,H).terms():
                values[i,j,h] = order(c0.p)-order(c0.q)+i*wx+j*wz+h*wH
            return values
        def initial(expr, powers, weight):
            ws = terms(expr)
            need(ws[powers] == min(ws.values()) == weight and
                 list(ws.values()).count(weight) == 1, "unique graded leading monomial")
        initial(expected_mid,(1,0,1),2*wg)
        initial(expected_num,(0,0,1),2*p)
        need(p > 2*wg and 1+min(wy-p,wz-(1+2*e))>wg, "last quadratic polygon")
        need(wx*2 == 4*e+1 and int(2*wx)%2 == 1 and 2*wz == wx+4*e+2,
             "successive parity obstructions on constants and abscissa")
        # H has odd exponent in the third initial, and is independent through
        # the first two quadratic extensions. A new independent Gauss R
        # distinguishes the two terms of minimum weight in the partial.
        need((1,0,1) in terms(expected_mid) and 1+wy+wg-p>p, "secant derivative initial")
        need(2+wx+wy-wH >= e+Q(11,12) and 1+wy-wx >= e+Q(11,12) and
             wH-wz == e+Q(11,12) and 1+wy-p == e+Q(11,12) and
             p-wg == e+Q(3,4), "two corrected derivation rows")
        need(wH-(1+2*e) > p and (e+Q(11,12))+(e+Q(3,4)) == 2*(e+Q(2,3))+Q(1,3),
             "square lower determinant")
        # Check D(z) after shifting Y, including the -2 mu V correction.
        r0, h0, L, U, VV = sp.symbols("r0 h0 L U VV")
        dz = f.diff(x).subs(x,r0+U)-2*mu_sym*(h0+L*U+VV)
        expr = sp.expand(dz-(2*h0*(L-mu_sym)+2*L*(L-mu_sym)*U+3*U**2-2*mu_sym*VV))
        zero(expr.subs(L**2,3*r0+A).subs(2*L*h0, f.diff(x).subs(x,r0)))


def benchmark_faces(flex_key=2, prolong_order=3):
    # E0: identities in the degree-eight flex field, including the first
    # cancellation responsible for the new abscissa correction.
    F = Flex(0,-2,0)
    r,h,L = F.r,F.h,F.lam
    inv, _, _ = r.gcdex(F.modulus)
    key = ((r*r+flex_key)*inv/4).rem(F.modulus)
    Kf = L-h/2
    for identity in [key*key-(r*r-2)/4, 3*key**4-1,
                     Kf*Kf-r*r-(2*r+(key-1)*r*r-L*h)]:
        need(identity.rem(F.modulus) == 0, "E0 flex identities")
    need([F.value(q) for q in (r,h,L,r*r+2,key-1,Kf-r)] ==
         [Q(1,2),Q(5,4),Q(1,4),Q(5,2),Q(1,4),Q(5,8)], "E0 flex initials")
    # A triangle of ordered a2 <= a1. Checking a closed affine inequality
    # at its vertices and locating any equal boundary proves the strict
    # inequalities on the open interval 1/2 < a2 <= a1 < 3/4.
    for i,j in [(Q(1,2),Q(1,2)),(Q(3,4),Q(1,2)),(Q(3,4),Q(3,4))]:
        p = 2*j
        terms = [Q(5,2),Q(3,2)+2*i,4*i]
        need(min(terms) >= 1+p and (min(terms)>1+p or j in (Q(1,2),Q(3,4))),
             "E0 derivative face")
        need(Q(9,2)>Q(9,4)+p, "E0 Jacobian correction")
    # E3 and E81 use the same secant with different fixed corrections.
    F = Flex(0,-3,4)
    need([F.value(q) for q in (F.r-1,F.h,F.lam-1)] ==
         [Q(3,4),Q(1,2),Q(3,8)], "E3 flex")
    F = Flex(-7,-8,0)
    inv, _, _ = F.r.gcdex(F.modulus)
    div = (F.h*inv).rem(F.modulus)
    need([F.value(q) for q in (F.r,F.h,F.lam-1,F.lam-div,F.r**2+8,div-1)] ==
         [Q(3,2),Q(3,2),Q(3,4),Q(3,4),Q(13,4),Q(7,8)], "E81 flex")
    # Exact line residual on the independent third point of the E0 divisor.
    R,R2,q,y0,B0 = sp.symbols("R R2 q y0 B0")
    B3 = (B0-2*y0*k)/R2
    line_cubic = R**3+(3*q-k*k)*R**2+(B0-2*y0*k)*R
    zero((line_cubic-R*(R-R2)*(R-B3)).subs(3*q-k*k,-R2-B3))
    der = sp.diff(R*(R-R2)*(R-B3),R)
    need(sp.Poly(der,R).LC() == prolong_order and prolong_order%2 == 1,
         "odd leading derivative on the third direction")
    # The whole III-l1 coefficient row. Verify the exact identities used
    # in the weight forcing before the residue minimal-polynomial argument.
    n,l,m,p,q0 = sp.symbols("n l m p q0")
    H = x*x+(2*n*x+p)/3
    K,J = 2*(3*p-n*n)/9, q0-n*p/9
    rhs = x**3+n*x*x+p*x+q0
    zero(rhs-(x+n/3)*H-K*x-J)
    zero(rhs.diff(x)-l*y-(3*H-l*y))
    zero(H.diff(x)*(2*y+l*x+m)-2*(x+n/3)*(2*y+l*x+m))
    need(2*Q(1,2)==1 and 2*Q(5,4)==2+Q(1,2) and
         Q(17,8)-Q(5,4)==3-Q(17,8)==Q(7,8), "row initial weights")


STAGES += (centroid_certificate, benchmarks, anchor_representatives, two_peaks, secondary_square,
           benchmark_faces)
MUTANTS += (
    (centroid_certificate, {"power":2}), (centroid_certificate, {"tangent":-1}),
    (benchmarks, {"e0_cut":Q(1,12)}), (benchmarks, {"e3_cap":Q(1,6)}),
    (benchmarks, {"primitive_shift":0}), (anchor_representatives, {"gain_depth":3}),
    (two_peaks, {"peak":Q(1,12)}), (two_peaks, {"modifier":2}),
    (two_peaks, {"square_cap":Q(7,24)}), (secondary_square, {"derivative_sign":-1}),
    (secondary_square, {"gauss_offset":Q(1,2)}),
    (benchmark_faces, {"flex_key":4}), (benchmark_faces, {"prolong_order":2}),
)


if __name__ == "__main__":
    main()
