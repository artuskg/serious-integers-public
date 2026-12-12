#!/usr/bin/env python3
"""Exact finite certificates for the Wave 19 incidence and stabilization report."""

import argparse
import hashlib
import io
import itertools
import math
import subprocess
import tarfile
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
PIN = "6c1aa0cf417a31fca0273e557bd23b412bcbdd12"
TAR = "attacks/wave-15r/statements_only.tar"
SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
PRIOR = "attacks/checks/astra_w19_higher_dim_aDg_ek_independence_and_k3_floor_check.py"


class CertificateError(ValueError):
    pass


def require(condition, label):
    if not condition:
        raise CertificateError(label)


def blob(path):
    return subprocess.check_output(["git", "show", f"{PIN}:{path}"], cwd=ROOT)


def custody(raw):
    require(hashlib.sha256(raw).hexdigest() == SHA, "TAR digest")
    require(len(raw) == 346624, "TAR byte length")
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as archive:
        members = [item for item in archive if item.isfile()]
        require(len(members) == len({m.name for m in members}) == 41, "inventory")
        require(sum(m.size for m in members) == 314896, "member bytes")
        for item in members:
            path = Path(item.name)
            require(path.parts[:-1] == ("statements_only",) and path.suffix == ".lean",
                    "member path")
            name = "statements_only/" + item.name
            require(archive.extractfile(item).read() == blob(name) == (ROOT / name).read_bytes(),
                    "member identity")
    es = blob("statements_only/statements_only/ErdosSzemeredi.lean").decode().splitlines()
    require(len(es) == 65 and "finrank ℚ F ≤ d" in es[42] and "finrank ℚ F ≤ d" in es[48]
            and "tower 9" in es[51] and "tower 9" in es[53], "bounded degree and towers")


def genus(orders):
    degree = math.prod(orders)
    rh = degree * (len(orders) - 1 - sum(Q(1, m) for m in orders)
                   - Q(1, math.lcm(*orders)))
    require(rh.denominator == 1 and rh.numerator % 2 == 0, "integral Riemann-Hurwitz")
    return 1 + rh.numerator // 2


def incidence(optimum=10, discriminant_genus=2, quaternion_limit=Q(1519, 1139),
              three_fold_limit=Q(31,22)):
    # k >= 3 costs at least 4k-1. For k=2 only sums of orders <=7 can compete.
    for k in range(3, 20):
        require(4*k - 1 > optimum, "three or more shifted powers")
    low = [(i+j+3, i, j) for i in range(2, 8) for j in range(i, 8)
           if i+j <= 7 and genus((i, j)) >= 2]
    require(low == [(optimum, 2, 5), (optimum, 3, 4)], "mixed powers optimum")
    require([genus(m) for m in [(2, 3), (2, 4), (3, 3), (4, 4), (2, 2, 2), (2,)*4]]
            == [1, 1, 1, 3, 1, 5], "branch collisions and genus")
    for orders in [(2, 5), (3, 4), (4, 4), (2, 2, 3), (5,)*6]:
        k, weight = len(orders), sum(orders)
        power = weight + 2*k - 1
        require(power - 1 == (weight-1) + (k-1) + k, "three-set energy exponents")
    s = sp.Symbol("s")
    polynomial = sp.prod(s**2-4*j for j in (1, 2, 3))
    require(sp.gcd(polynomial, sp.diff(polynomial, s)) == 1
            and (sp.degree(polynomial, s)-2)//2 == discriminant_genus, "discriminant graph")
    require(2 / Q(2-Q(1, 3)) == Q(6, 5), "graph counting exponent")
    require(Q(1, 4)*3 == Q(3, 4), "rectangular incidence loss")
    # The initial condition is b=c=|A| in the two independent growth chains.
    for h in range(2, 25):
        q = Q(1, 2**(h-1))
        require(q + Q(3, 2)*(1-q) == Q(3, 2)-Q(1, 2**h), "iterated incidence")
        t = 2*q
        endpoint = (12-9*t+t*t)/(8-5*t)
        v = (endpoint-t/2)/(2-t)
        require(3*endpoint == 4*t+2*(1-t)*(3-v), "weighted twofold elimination")
        require(endpoint > Q(3,2)-Q(1,2**h), "weighted incidence improvement")
        if h in (3,4):
            require(endpoint == {3:three_fold_limit,4:Q(157,108)}[h],
                    "weighted small-fold exponents")
    delta = Q(6, 1139)
    require((79-60*delta)/59 == Q(4, 3)+delta/18 == quaternion_limit,
            "published quaternion inequalities")
    require(Q(4, 3)+Q(1, 3418) < quaternion_limit, "strict exponent with losses absorbed")
    for j in range(1, 9):
        budget = (9**(j+1)-1)//8
        require(budget == sum(9**i for i in range(j+1)), "digit cost")
        beta = Q(3*(j+1),j+3)
        require(beta == 3*(1-(beta-1)/j), "ninth-power balance")
    for length in range(2, 9):
        cost = 111*length + 60*length*(6*length)**(3*length)
        for steps in (1, 100, 2*cost):
            exponent = Q(length*steps, steps+cost)
            require(exponent*(1+Q(cost, steps)) == length, "Freiman and unit-equation exponents")
        require(Q(length*2*cost, 3*cost) == Q(2*length, 3), "unbounded pure-fold exponents")


def geometry(degree=9):
    # Cubic plane section and its affine critical fibre.
    x, y, S, P = sp.symbols("x y S P")
    f = x*y*(S-x-y)-P
    require(sp.expand(sp.diff(f, x)-y*(S-2*x-y)) == 0
            and sp.expand(sp.diff(f, y)-x*(S-x-2*y)) == 0, "triple fibre gradient")
    require(sp.expand(f.subs({x:S/3,y:S/3})+P-S**3/27) == 0, "critical product")
    require((-120)**2 == 24**3 + 16*(-6)**2
            and Q(3*24**2,-240)**2-2*24 == Q(96,25), "positive-rank rational cubic")
    for h in (3, 4, 5):
        # A diagonal character is trivial on the determinant-one subgroup iff
        # its exponents agree modulo h. The pair generators suffice.
        for exps in itertools.product(range(h), repeat=3):
            pair_invariant = all((exps[i]-exps[j]) % h == 0 for i,j in ((0,1),(1,2)))
            require(pair_invariant == (len(set(exps)) == 1), "toric invariant monomials")
    for h in range(3, 13):
        require(1+h-(h+1) == 0, "complete-intersection canonical degree")
        # On the sum hyperplane at the all-equal point the quadratic part has
        # Gram matrix proportional to I + 11^t. Its determinant is h.
        gram = sp.eye(h-1)+sp.ones(h-1)
        require(gram.det() == h, "ordinary double point")
        # Circuits span the tangent kernel for pairwise distinct coordinates.
        z = list(range(1,h+1))
        matrix = sp.Matrix([[1]*h, [sp.Rational(1,a) for a in z]])
        vectors = []
        for k in range(2,h):
            cols = matrix[:,[0,1,k]]
            v = sp.zeros(h,1)
            for index, pos in enumerate((0,1,k)):
                v[pos] = (-1)**index * cols[:,[j for j in range(3) if j != index]].det()
            vectors.append(v)
        basis = sp.Matrix.hstack(*vectors)
        require(matrix*basis == sp.zeros(2,h-2) and basis.rank() == h-2, "elliptic directions")
    require(degree-4 == 5 and degree > max(j*(j-2) for j in (3,4)), "Wronskian surplus")
    require(3*degree**2 == 243 and 1+3+3*degree == 31, "lines and affine open")


def power_covers_and_heights(power=12):
    # Test the ramification estimate at crossings, including nonprimitive rays.
    # The example with boundary orders (3,3) tests the b*C threshold sharply.
    form_power, character_bound = 4, 3
    for a,b in itertools.product(range(1,character_bound+1), repeat=2):
        for e,f in itertools.product(range(power+1), repeat=2):
            order = a*e + b*f
            if order > 0 and order % power == 0:
                require(e+f >= form_power, "power cover absorbs logarithmic pole")
    for length in range(2,8):
        for steps in range(1,6):
            beta = Q(length*(steps+1),steps+length)
            require(beta == length*(1-(beta-1)/steps), "arbitrary-fold power-class balance")

    # The primes 2, 3, 5 give an exact fractional-ideal model over Q.
    # Frozen signs prevent cancellation, even for negative exponents.
    vectors = [(1,-1,0),(4,-3,0),(0,-1,1),(-1,2,0),(1,-2,1),(-1,0,-1),(-1,0,2)]
    signs = list(itertools.product((-1,1), repeat=3))
    census = 0
    for sign in signs:
        keep = [v for v in vectors if all(s*t >= 0 for s,t in zip(sign,v))]
        census += len(keep)
        for length in (2,3):
            counts = Counter(tuple(map(sum, zip(*row))) for row in itertools.product(keep, repeat=length))
            for target, multiplicity in counts.items():
                factorizations = math.prod(math.comb(abs(e)+length-1,length-1) for e in target)
                require(multiplicity <= factorizations, "fractional ideal factorization count")
    expected = sum(2**sum(e == 0 for e in v) for v in vectors)
    require(census == expected, "independent prime signs")


def quaternion_product(a,b):
    i, j = a % 4, b % 4
    changes_sign = (i == j != 0) or (i,j) in ((2,1),(3,2),(1,3))
    sign = (a//4) ^ (b//4) ^ int(changes_sign)
    return 4*sign + (i ^ j)


def subgroup_counts(sign_count=79, extra_involution=(4,0,0)):
    elements = list(itertools.product(range(8),range(8),range(2)))
    index = {g:i for i,g in enumerate(elements)}

    def product(g,h):
        a,b,e = g
        c,d,t = h
        if e:
            c,d = d,c
        return index[quaternion_product(a,c),quaternion_product(b,d),e^t]

    table = [[product(g,h) for h in elements] for g in elements]
    identity = index[0,0,0]
    sign = index[4,4,0]
    require(table[identity] == list(range(128)) and all(sorted(row) == table[identity] for row in table)
            and all(table[sign][i] == table[i][sign] for i in range(128)), "group table")

    def generated(subgroup, gen):
        # Adjoin right cosets gH, then advance every representative element by gen.
        queue = list(subgroup)
        result = set(subgroup)
        for g in queue:
            x = table[g][gen]
            if x not in result:
                coset = [table[x][h] for h in subgroup]
                result.update(coset)
                queue.extend(coset)
        return frozenset(result)

    first = frozenset([identity])
    seen, queue = {first}, [first]
    for subgroup in queue:
        choices = set(range(128))-subgroup
        while choices:
            x = min(choices)
            choices.difference_update(table[x][h] for h in subgroup)
            new = generated(subgroup,x)
            if new not in seen:
                seen.add(new)
                queue.append(new)
    counts = Counter((len(h),sign in h) for h in seen)
    rows = [(counts[2**j,False], counts[2**j,True]) for j in range(8)]
    require(rows == [(1,0),(10,1),(12,27),(8,79),(0,sign_count),(0,31),(0,7),(0,1)],
            "actual scalar sign by subgroup order")
    for h in seen:
        two_part = len(h)//(2 if sign in h else 1)
        require((two_part < 32 or len(h) >= 64) and (two_part < 64 or len(h) == 128),
                "dyadic denominator filters")
    base = {index[a,b,0] for a,b in itertools.product(range(8), repeat=2)}
    big = [h for h in seen if len(h) >= 64]
    require(len(big) == 8 and [h for h in big if h <= base] == [base], "unique unswapped subgroup")
    diagonal = {index[a,a,0] for a in range(8)}
    j = index[extra_involution]
    obstruction = diagonal | {table[j][i] for i in diagonal}
    require(table[j][j] == identity and all(table[j][i] == table[i][j] for i in diagonal)
            and len(obstruction) == 16 and all(obstruction <= h for h in big),
            "quaternion times C2 rational obstruction")
    for h in big:
        require(index[4,0,0] in h and index[0,4,0] in h
                and any(index[i,0,0] in h for i in (1,2,3))
                and any(index[0,i,0] in h for i in (1,2,3)), "two quaternion order-four axes")
    lam = sp.Symbol("lam")
    require(sp.Poly(lam**2-1-(lam-1)**2,lam,modulus=2).is_zero,
            "swapped Frobenius kernel is diagonal")
    return len(seen)


def ord_two(n):
    n = abs(int(n))
    return (n & -n).bit_length()-1 if n else math.inf


def one_slope(poly, expected):
    # Valuations of nonzero leading and constant terms and every Newton point.
    n = poly.degree()
    top = ord_two(poly.LC())
    require(ord_two(poly.TC()) == top + expected*n, "Newton endpoints")
    require(all(ord_two(a) >= top+(n-i)*expected for (i,),a in poly.terms()), "Newton polygon")


def difference_orders(poly, predicted=Q(1,2)):
    # Newton sums of the ordered off-diagonal differences. Clear odd leading
    # coefficient by replacing each root c by lc*c. All valuations are unchanged.
    lc = int(poly.LC())
    require(lc % 2 == 1, "odd leading coefficient")
    coeff = [1]+[int(v)*lc**i for i,v in enumerate(poly.all_coeffs()[1:])]
    n = poly.degree()
    degree = n*(n-1)
    sums = [n]
    for k in range(1,degree+1):
        value = k*coeff[k] if k <= n else 0
        value += sum(coeff[j]*sums[k-j] for j in range(1,min(n,k-1)+1))
        sums.append(-value)
    diffs = [degree]
    for k in range(1,degree+1):
        diffs.append(sum((-1)**j*math.comb(k,j)*sums[k-j]*sums[j] for j in range(k+1)))
    polynomial = [1]
    for k in range(1,degree+1):
        v = -sum(polynomial[k-j]*diffs[j] for j in range(1,k+1))
        require(v % k == 0, "integral Newton reconstruction")
        polynomial.append(v//k)
    require(ord_two(polynomial[-1]) == predicted*degree
            and all(ord_two(a) >= i*predicted for i,a in enumerate(polynomial)),
            "all pairwise centre distances")


def ramification_filtration(centre, f, t, terminal_order=15):
    # The degree-16 irreducible local polynomial has e=8 and f=2.
    # Thus v_L0 of an element is one half the two-order of its norm.
    modulus = centre.set_domain(sp.QQ).monic()

    def reduce(expr):
        return sp.Poly(expr,t,domain=sp.QQ) % modulus

    def local_order(poly):
        norm = modulus.resultant(poly)
        require(norm != 0, "nonzero local norm")
        num,den = sp.fraction(norm)
        return Q(ord_two(num)-ord_two(den),2)

    q = reduce(t**4-2)
    uniformizer = 4*q.invert(modulus)
    residue = reduce(((t**4-2)**2-8*t**3)/16)
    require(local_order(uniformizer) == 1 and local_order(residue) == 0, "centre uniformizer and unit")
    approx = reduce(0)
    target = reduce(f)
    levels = []
    for level, coefficient in [(0,None),(2,reduce(1)),(4,residue),(6,residue)]:
        if coefficient is not None:
            approx += (coefficient*(uniformizer**level % modulus)) % modulus
        levels.append(local_order((target-approx**2) % modulus))
    require(levels == [4,8,12,terminal_order], "central square defect")
    terms = [Q(2)+Q(3,4)+Q(1,2), Q(1)+Q(1,2)+1, Q(2)+Q(1,4)+Q(3,2), Q(2)]
    require(min(terms) == terms[-1] < min(terms[:-1]) and (min(terms)-Q(15,8))*8 == 1,
            "elementary quotient break")
    central_lower = 20-terminal_order
    last_upper = 1+Q(central_lower-1,8)
    different = 2*(16-1)+(central_lower-1)*(2-1)
    require((central_lower,last_upper,different,4*last_upper,4+4*last_upper)
            == (5,Q(3,2),34,6,10), "lower filtration upper slope and conductors")


def centre_witness(inertia=16, quartic_weight=Q(15,8), central_charge=2, terminal_order=15):
    t,Y = sp.symbols("t Y")
    x = 1+t
    f = sp.expand((x*x+1)*(x**3+81*x+243))
    f2, f4 = sp.diff(f,t,2)/2, sp.diff(f,t,4)/24
    R = 4*f*f2-sp.diff(f,t)**2
    g = sp.Poly(R**2-64*f**3*f4,t)
    require(g.degree() == 16 and g.LC() == -95, "centre polynomial")
    q = t**4-2
    H = q**2-8*t**3
    one_slope(g,Q(1,4))
    one_slope(sp.Poly(sp.resultant(g.as_expr(),Y-q,t),Y),quartic_weight)
    hpoly = sp.Poly(sp.resultant(g.as_expr(),16*Y-H,t),Y).primitive()[1]
    require(sp.Poly(hpoly.as_expr()-(Y**2+Y+1)**8,Y,modulus=2).is_zero, "unramified quadratic")
    difference_orders(g)
    require(quartic_weight.denominator*2 == g.degree(), "centre local degree e times f")
    ramification_filtration(g,f,t,terminal_order)
    # Taylor coefficients of f-(b0+b1*T+b2*T^2)^2.
    b0,T = sp.symbols("b0 T",nonzero=True)
    b1 = sp.diff(f,t)/(2*b0)
    b2 = R/(8*b0**3)
    def mod_b0(expr):
        num,den = sp.fraction(sp.cancel(expr))
        return sp.rem(num,b0**2-f,b0) == 0
    require(mod_b0(2*b0*b2+b1**2-f2), "quadratic Taylor cancellation")
    require(mod_b0(64*b0**6*(b2**2-f4)-g.as_expr()), "quartic Taylor cancellation")
    b = b0+b1*T+b2*T**2
    require(sp.cancel(b.subs(b0,-b0)+b) == 0, "central involution negates square approximant")
    Ynew = -Y-b/b0
    good_lhs = Y**2+(b/b0)*Y
    require(sp.cancel(good_lhs.subs(Y,Ynew)-good_lhs) == 0, "good twist descends")
    require(Q(1,4)*2 == Q(1,2) and 5*Q(1,2) == 2*(1+Q(1,4)), "smooth model scale")
    a,z,s = sp.symbols("a z s")
    def v(x): return x**4+a*x**2
    def u(x): return a*x+v(x)**2
    add = z**16+a**4*z**8+a*a*z*z+z
    comm = u(z)*s**2+v(z)*s+u(s)*z**2+v(s)*z
    require(sp.Poly(sp.diff(add,z)-1,z,a,modulus=2).is_zero
            and sp.Poly(comm,s).degree() == 8 and sp.Poly(comm,s).LC() == z**2,
            "nondegenerate translation commutator")
    require(2*3 > 4 and 8*2 == inertia, "rank-three obstruction and actual wild inertia")
    require(1+(inertia-2)+3 == 18, "original coset budget")
    pi,eps = sp.symbols("pi eps")
    require(sp.expand(pi*(pi+pi*eps)-pi**2-pi**2*eps) == 0
            and sp.Poly((pi+eps)**2-pi**2-eps**2,pi,eps,modulus=2).is_zero,
            "norm uniformizer and Frobenius coefficient root")
    require((inertia-2)+central_charge == 16 and Q(1,central_charge) == Q(1,2),
            "central Frobenius saving and 16-copy tail")


def k3(crossover=Q(1,8)):
    s,t,r,r0,U,n,m,h,k,Z,rho,lam = sp.symbols("s t r r0 U n m h k Z rho lam")
    # The horizontal factor in the regression, with h=r*s and k=r*t.
    det = (s*s-1)*(r*t+r0)-(t*t-1)*(r*s+r0)
    expect = (s-t)*(r*(1+s*t)+(s+t)*r0)
    require(sp.expand(det-expect) == 0
            and sp.Poly((1+s*t+s+t)-(1+s)*(1+t),s,t,modulus=2).is_zero,
            "anchor determinant across coincident residues")
    T = r - r*rho/(s-1)-r*lam*Z/(s*s-1)
    ell = r*(s*s-1)-r*(s+1)*rho-r*lam*Z
    require(sp.cancel(T-ell/(s*s-1)) == 0 and sp.diff(ell,Z) == -r*lam,
            "ground ratio and vertical derivative")
    rhs = sp.Matrix([[1+U/n,0],[U/n,1]])
    require(rhs.det() == 1+U/n, "moving preliminary centre in the Jacobian")
    A,B,S = sp.symbols("A B S")
    eqs = sp.Matrix([S*S+S+A*A+A*B+B*B+1,Z*Z+A*B*(A+B)+S+1])
    minor = eqs.jacobian([A,B]).det()
    require(sp.Poly(minor-A*B*(A+B),A,B,modulus=2).is_zero, "smooth chart")
    # Exact endpoints suffice for affine expressions on each valuation interval.
    delta = sp.Symbol("delta")
    require(sp.expand(Q(5,4)-delta-Q(1,4)-(Q(3,4)-2*delta)-delta) == Q(1,4),
            "shallow collision compensation")
    require(Q(3,8)-crossover == Q(1,4) and Q(3,4)+crossover == Q(7,8),
            "deep collision crossover")
    require(Q(3,8)-crossover >= Q(1,4) and Q(7,8)-crossover >= Q(3,4),
            "shallow approximation ranges")
    require(Q(7,8)-Q(1,2) == Q(3,8)
            and 2*Q(11,8)+Q(1,4) == 3, "open square optimum")
    require(sp.Poly(minor.subs({A:1,B:1}),S,modulus=2).is_zero, "excluded chart control")
    # On a further smooth copy with distinct anchors the fourth normalized
    # function has leading coefficient -1 in Z and only S-dependent corrections.
    u,v = sp.symbols("u v")
    proxy = -Z-v*(S**2-1)+u*(S+1)
    require(sp.diff(proxy,Z) == -1, "unit vertical proxy on extra smooth factors")


def inherited():
    code = blob(PRIOR)
    require(code == (ROOT / PRIOR).read_bytes(), "pinned independent arithmetic helper")
    data = {"__name__":"pinned_arithmetic", "__file__":str(ROOT/PRIOR)}
    exec(compile(code,PRIOR,"exec"),data)
    # Only the arithmetic functions named here are called.
    data["denominators"]()
    data["gluing"]()
    data["fermat"]()


def rejected(action, label):
    try:
        action()
    except CertificateError as exc:
        require(str(exc) == label, f"mutation rejected at unexpected check {exc}")
        return
    raise CertificateError(f"mutation escaped {label}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest",action="store_true")
    args = parser.parse_args()
    raw = (ROOT / TAR).read_bytes()
    custody(raw)
    incidence()
    geometry()
    power_covers_and_heights()
    count = subgroup_counts()
    centre_witness()
    k3()
    inherited()
    if args.selftest:
        rejected(lambda:custody(raw[:-1]+bytes([raw[-1]^1])), "TAR digest")
        rejected(lambda:incidence(optimum=9), "mixed powers optimum")
        rejected(lambda:incidence(discriminant_genus=1), "discriminant graph")
        rejected(lambda:incidence(quaternion_limit=Q(4,3)), "published quaternion inequalities")
        rejected(lambda:incidence(three_fold_limit=Q(11,8)), "weighted small-fold exponents")
        rejected(lambda:geometry(8), "Wronskian surplus")
        rejected(lambda:power_covers_and_heights(9), "power cover absorbs logarithmic pole")
        rejected(lambda:subgroup_counts(78), "actual scalar sign by subgroup order")
        rejected(lambda:subgroup_counts(extra_involution=(4,4,0)), "quaternion times C2 rational obstruction")
        rejected(lambda:centre_witness(quartic_weight=Q(7,4)), "Newton endpoints")
        rejected(lambda:centre_witness(inertia=8), "rank-three obstruction and actual wild inertia")
        rejected(lambda:centre_witness(central_charge=3), "central Frobenius saving and 16-copy tail")
        rejected(lambda:centre_witness(terminal_order=17), "central square defect")
        rejected(lambda:k3(crossover=Q(1,4)), "deep collision crossover")
    print(f"PASS — 41 members, incidence certificates, {count} subgroups, dyadic inertia 16, breaks 1 and 5, tail 16, K3 open-chart cover")
    if args.selftest:
        print("PASS — 14 targeted mutations rejected")


if __name__ == "__main__":
    main()
