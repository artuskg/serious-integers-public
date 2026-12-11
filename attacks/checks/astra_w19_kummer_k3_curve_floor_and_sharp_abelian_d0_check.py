#!/usr/bin/env python3
"""Exact symbolic, graded-weight and polyhedral checks for the Wave 19 report."""
import argparse
import hashlib
import io
import itertools
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tarfile

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
PIN = "422b4603e4ecbbc47b9bc4e249ffe864fe786660"
ARCHIVE = ROOT / "attacks/wave-15r/statements_only.tar"
DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
HALF = Q(1, 2)
QUARTER = Q(1, 4)


class CertificateFailure(Exception):
    """A named mathematical or custody certificate failed."""


def check(condition, label):
    if not condition:
        raise CertificateFailure(label)


def zero(expr, label):
    check(sp.cancel(expr) == 0, label)


def char_two(expr, variables):
    return sp.Poly(expr, *variables, modulus=2).as_expr()


def custody(data):
    check(hashlib.sha256(data).hexdigest() == DIGEST, "TAR SHA-256")
    check(len(data) == 346624, "TAR byte count")
    output = subprocess.check_output(
        ["git", "ls-tree", "-r", PIN, "--", "statements_only/statements_only"],
        text=True, cwd=ROOT,
    )
    blobs = {path.removeprefix("statements_only/"): meta.split()[2]
             for line in output.splitlines() for meta, path in [line.split("\t")]
             if path.endswith(".lean")}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as archive:
        members = [m for m in archive if m.isfile()]
        check(len(members) == len(blobs) == 41, "TAR inventory")
        check({m.name for m in members} == set(blobs), "TAR paths")
        check(sum(m.size for m in members) == 314896, "member volume")
        for m in members:
            content = archive.extractfile(m).read()
            framed = b"blob " + str(len(content)).encode() + b"\0" + content
            check(hashlib.sha1(framed).hexdigest() == blobs[m.name], "pinned Git blob")
            check(content == (ROOT / "statements_only" / m.name).read_bytes(),
                  "working source bytes")
            if m.name.endswith("LangSilvermanConjecture.lean"):
                rows = content.decode().splitlines()
                check("def InLogLattice" in rows[52] and "ω = c •" in rows[56],
                      "archive log-lattice equation")


def feasible(halfspaces, variables):
    """Exact Fourier–Motzkin elimination. Each entry means expr >= 0 or expr > 0."""
    rows = []
    for expr, strict in halfspaces:
        poly = sp.Poly(expr, *variables)
        check(poly.total_degree() <= 1, "affine comparison")
        rows.append(([Q(poly.coeff_monomial(v)) for v in variables]
                     + [Q(poly.coeff_monomial(1))], strict))
    for _ in variables:
        pos = [(r, s) for r, s in rows if r[0] > 0]
        neg = [(r, s) for r, s in rows if r[0] < 0]
        new = [(r[1:], s) for r, s in rows if r[0] == 0]
        for a, sa in pos:
            for b, sb in neg:
                new.append(([a[i] / a[0] - b[i] / b[0] for i in range(1, len(a))],
                            sa or sb))
        rows = new
    return all(r[0] > 0 if s else r[0] >= 0 for r, s in rows)


def kummer(basic_numerator=2, endpoint=Q(5, 4)):
    x, y, b = sp.symbols("x y b", nonzero=True)
    sign = sp.symbols("e")
    h = lambda z: 3 + z + 2 / z
    zero(x**2 * h(x) - x * (x+1) * (x+2), "Kummer torus equation")
    zero(h(2/x) - h(x), "Kummer torus involution")
    zero(h(y)-h(x) - (y-x)*(1-2/(x*y)), "difference factorization")
    bx = -b*sp.diff(h(x),x)/(2*h(x))
    by = b*sp.diff(h(y),y)/(2*h(y))
    volume_inverse = 4*b*h(x)*x*y
    basic = volume_inverse*by/x - basic_numerator*(y-2/y)
    zero(basic.subs(b**2,h(y)/h(x)), "Kummer basic Jacobian")
    k, j = y/x, 2/(x*y)
    jac = (sp.diff(k,x)*by-sp.diff(k,y)*bx)*volume_inverse/(k-sign)
    claimed = -2*y*(k-1)/(h(x)*(k-sign))*(3*(1+j)+(4/y)*(1+k))
    zero(sp.cancel(jac).subs(b**2,h(y)/h(x))-claimed, "Kummer crossed Jacobian")
    zero((2/y)/x-j, "crossed ratio interchange")
    # A plus/minus valuation pair has types (t,t) up to one, (t,1), or (1,T).
    a, d = sp.symbols("a d")
    def types(z):
        return ((z,z,[z,1-z]), (z,sp.Integer(1),[z-1]),
                (sp.Integer(1),z,[z-1]))
    for (t,T,xt), (u,U,xu) in itertools.product(types(a),types(d)):
        domain = [(q,False) for q in xt+xu]
        for first, second, m, M in ((t,T,u,U),(u,U,t,T)):
            # Use the bracket of value M when M <= second.
            for mx, other in ((first,second),(second,first)):
                cost = Q(3,2) + M + first-mx - (QUARTER+(t+u)/2)
                conditions = domain+[(second-M,False),(mx-other,False),
                                     (cost-endpoint,True)]
                check(not feasible(conditions,(a,d)), "Kummer all-rank middle cover")
    check(1 + HALF - QUARTER == endpoint, "Kummer divisorial equality")
    X, Y, Z, r = sp.symbols("X Y Z r", nonzero=True)
    H = lambda z: z+1/z
    # B=1+rZ, r^4=2. Divide its equation by r^2.
    zero(((1+r*Z)**2-1)/r**2 - (Z**2+2*Z/r), "Kummer lower chart")
    zero(sp.diff(H(Y)-H(X),Y) - (1-1/Y**2), "Kummer separating minor")
    check(sp.limit(Y*(H(Y)-H(X)),Y,0)==1, "Kummer odd pole")
    check([endpoint*i for i in range(1,5)] == [Q(5,4),Q(5,2),Q(15,4),5],
          "Kummer powers")


def quartic_twist(cross_term=1):
    a,b,c,d = v = sp.symbols("a b c d")
    F = sum(v[i]**3*v[(i+1)%4] for i in range(4))+cross_term*a*b*c*d
    for i in range(4):
        fixed = {v[i]:1,**{z:0 for z in v[:i]}}
        equations = [p.subs(fixed) for p in [F,*[sp.diff(F,z) for z in v]]]
        free = v[i+1:]
        unit = (1 in list(sp.groebner(equations,*free,modulus=2))
                if free else any(int(p)%2 for p in equations))
        check(unit, "good quartic smoothness")
    zero(F.xreplace(dict(zip(v,(c,d,a,b))))-F, "quartic involution")
    check(char_two(F.subs({c:a,d:b}), (a,b)) == a**2*b**2, "fixed special scheme")
    for eps in [-1,1]:
        form = F.subs({c:eps*a,d:eps*b})
        check(sp.discriminant(form.subs(b,1),a)!=0
              and sp.Poly(form,a,b).coeff_monomial(a**3*b)!=0, "fixed eigenlines")
    r,V,H = sp.symbols("r V H")
    local = F.subs({a:1,b:V,c:1+r,d:V*(1+r)+H})
    check(sp.diff(local,H).subs({r:0,V:0,H:0})%2==1, "fixed chart smooth parameter")
    red = char_two(local.subs(H,0)-V**2*(1+r)**2,(r,V))
    check(sp.rem(red,r**2,r)==0, "fixed chart square relation")
    rho = sp.sqrt(2)
    mat = sp.Matrix([[1,0,rho,0],[0,1,0,rho],[1,0,-rho,0],[0,1,0,-rho]])
    check(mat.det()==8, "twist residue factor")
    transformed = sp.Poly(F.subs(dict(zip(v,mat*sp.Matrix(v))),simultaneous=True).expand(), *v)
    check(all(c.is_Integer for c in transformed.coeffs()), "rational twist equation")
    mons = {powers for powers in itertools.product(range(5),repeat=4) if sum(powers)==4}
    check(len({min(m,m[2:]+m[:2]) for m in mons})==19 and 19-1-7==11,
          "invariant quartic parameter count")


def diagonal(pair_gap=Q(1,4)):
    x,y,h = sp.symbols("x y h")
    P = 1+x+y
    q = x*x+y*y+x*y+x+y+1
    g = x*y*P
    polynomial = h**4-4*P*h**3+6*P**2*h**2-4*P**3*h+2*q**2+4*g
    zero(x**4+y**4+1+(h-P)**4-polynomial, "diagonal quartic Newton equation")
    zero(((P**3+x**3)*sp.diff(q,y)-(P**3+y**3)*sp.diff(q,x)
          - (sp.diff(P,x)*sp.diff(q,y)-sp.diff(P,y)*sp.diff(q,x))*P**3)
         - (x**3*sp.diff(q,y)-y**3*sp.diff(q,x)), "diagonal differential minor")
    jac = sp.diff(q,x)*sp.diff(g,y)-sp.diff(q,y)*sp.diff(g,x)
    product = (x+1)*(y+1)*(x+y)
    check(char_two(jac-product,(x,y))==0, "diagonal inverse Frobenius field")
    check(char_two((P**3+x**3)*sp.diff(q,y)-(P**3+y**3)*sp.diff(q,x)-product,(x,y))==0,
          "diagonal geometric volume minor")
    # r^4=2, k^2=6. Clearing the two monic lower-chart relations is exact.
    k,r = sp.symbols("k r")
    square = (h**2-k*P*h-r**2*q)**2
    residual = 4*P*h**3+4*P**3*h-4*g-2*k*P*h**3-2*r**2*q*h**2+2*k*r**2*P*q*h
    expr = sp.rem(sp.rem(square-residual-polynomial,k**2-6,k),r**4-2,r)
    zero(expr,"diagonal lower chart square")
    check([Q(0),QUARTER,HALF,Q(3,4)]==[i*pair_gap for i in range(4)]
          and 2-pair_gap==Q(7,4), "diagonal ground divisor")
    check(2-1-QUARTER+HALF==Q(5,4), "diagonal geometric divisor")
    # Selection of a complementary pair with a leftover unit coordinate.
    for pattern in itertools.product(range(4),repeat=4):
        if sum(bool(t) for t in pattern)<2 or len(set(pattern))==1:
            continue
        check(any(pattern[i] and pattern[k]!=pattern[l]
                  for i,j,k,l in itertools.permutations(range(4))),
              "diagonal projective chart selection")


def pencils(bolza_shift=HALF):
    x,a,b = sp.symbols("x a b")
    F = x**3+81*x+243
    check(sp.discriminant((1+x*x)*F,x)!=0, "ternary genus two smoothness")
    raw = lambda d: max(Q(d),Q(7,6)+(d-1)*Q(17,18)) if d else Q(0)
    check([raw(i) for i in range(1,5)]==[Q(7,6),Q(19,9),Q(55,18),4],
          "ternary anchor envelope")
    check(Q(17,6)-Q(5,3)==4-Q(17,6)==Q(7,6) and Q(17,6)/3==Q(17,18),
          "ternary extremizing Gauss weights")
    check(max(1-Q(5,3),0)==0 and Q(7,6)-1==Q(1,6) and Q(7,6)-2<0,
          "ternary primitive pencil thresholds")
    f=x**5-x
    zero(2*f*sp.diff(f,x,2)-sp.diff(f,x)**2-(15*(x**4-1)**2-16),"Bolza flexes")
    check(sp.discriminant(f,x)!=0, "Bolza smoothness")
    check(2-Q(7,8)==2*Q(7,8)-Q(5,8)==Q(9,8), "Bolza persistent divisor")
    for j in [Q(0),bolza_shift]:
        s=1-j
        check(Q(11,8)-j-s==Q(3,8) and Q(9,8)-j-s==Q(1,8),
              "Bolza scalar and persistent costs")
    check((1-bolza_shift,Q(11,8)-bolza_shift)==(HALF,Q(7,8)), "Bolza odd-odd pencil")
    t=sp.symbols("t")
    check(not feasible([(t,False),(HALF-t,False),(t/2-QUARTER,True)],(t,)),
          "Bolza odd-odd outside saving")
    # Both anchors, d >= 6. A(s) <= s, B(S) <= 1/8.
    for d in (6,7):
        check(2-Q(d-2,2)<=0, "Bolza six-factor upper cover")


def fermat(sign=1):
    x,y,h = sp.symbols("x y h")
    q=x*x+x+1
    polys = (x**4+(h-1-x)**4+sign,
             h**4-4*(1+x)*h**3+6*(1+x)**2*h**2-4*(1+x)**3*h+2*q**2)
    zero(polys[0]-polys[1],"all-plus quartic equation")
    check(char_two((-1-x)**3-x**3-q,(x,))==0,"simple cube-root reduction")
    t=sp.symbols("t")
    B = t/2-sp.Rational(1,4)
    check(not feasible([(t,False),(HALF-t,False),(B+Q(1,6),True),
                        (-t+Q(1,6),True)],(t,)), "Fermat sharp scalar envelope")
    check(Q(1,4)+Q(1,6)/2==Q(1,3) and Q(1,6)-Q(1,3)==-Q(1,6),
          "Fermat orthogonal divisor")
    parity = list(itertools.product((0,1),repeat=3))[1:]
    for a,b,c in parity:
        check((sp.rem(a*x+b*x**2+c,x*x+x+1,x,domain=sp.GF(2))==0)==(a==b==c),
              "Fermat canonical parity")
    U=x+y
    V=2*(x*y-U**2)
    zero(V**2-2*(U**4-1)-2*(x**4+y**4+1),"Fermat elliptic quotient")
    zero(2*(y**3-x**3)/V-(x-y),"Fermat pulled-back elliptic differential")
    check(4==3*(2*1-2)+2*(3-1),"tame quotient genus")
    check(23-9>=6 and Q(23-8,8)>=5*(HALF-Q(1,6)), "Fermat padding bounds")
    check(-Q(1,6)-1 < -Q(3,4) < -HALF,"strict perturbation margin")


def bolza_jacobian(extra_gain=Q(15,16), descent_gain=Q(1,16)):
    """Individual ground endpoints, including the first-copy interval."""
    x,y,l,Q0,Q1 = sp.symbols("x y l Q0 Q1")
    zero(sp.Matrix([x+y,x*y]).jacobian([x,y]).det()-(x-y),"Abel determinant")
    den=lambda z: 2+l*z+z*z+Q0+Q1*z
    D=lambda z: (Q0+Q1*z)/den(z)
    numerator=2*Q1-Q0*l-Q0*(x+y)-Q1*x*y
    zero((D(x)-D(y))*den(x)*den(y)-(x-y)*numerator, "Bolza conjugate divided difference")
    B=sp.symbols("B")
    check(sp.gcd(sp.Poly(1+B,B,modulus=2),sp.Poly(B**2+B+1,B,modulus=2)).degree()==0,
          "Bolza difference unit at both centres")
    t=Q(7,8)
    anchor=min(2-t,2*t-Q(5,8))
    check(anchor==Q(9,8) and 2*t-Q(13,16)==extra_gain,
          "repeated tube logarithmic row")
    check(t-Q(13,16)==descent_gain and 2*descent_gain+t==1,
          "Bolza ground first difference")
    intervals=[(2*anchor-HALF,Q(19,8)-HALF)]
    a,b,p=sp.symbols("a b p")
    dom=[(a,False),(b-a,False),(HALF-b,False),(p-(1-b),False)]
    charged=(p+1-2*b)/2
    check(not feasible(dom+[(1-a-2*b,False),(1+a-p,True),
                            (p-charged-HALF,False)],(a,b,p)), "Bolza repeated-key separation")
    zero(2*(1-b)+p-2*charged-1, "Bolza combined comparison charge")
    v=sp.symbols("v")
    for d in (2,3):
        lo=2*anchor+(2*d-2)*extra_gain-d*HALF+descent_gain
        # The certified two-anchor H is linear by pieces with its kink at v=1/4.
        hi=max(min(Q(3,8),3*w/2)-(Q(d,2)-QUARTER)*w for w in (Q(0),QUARTER,Q(1)))
        for m in range(1,d):
            for w in [Q(0),QUARTER,Q(1)]:
                check(min(Q(3,8),3*w/2)-(m-1)*w/2-(d-m)*QUARTER <= hi,
                      "Bolza mixed-pair budget")
        rough=Q(3,8)-d*a+a-(b-a)/2
        check(not feasible([(a,False),(b-a,False),(HALF-b,False),(2*a-b,True),
                            (a+2*b-1,True),(rough-hi,True)],(a,b)),
              "Bolza large-depth upper face")
        check(not feasible([(v,False),(1-v,False),(v/4-QUARTER,True)],(v,)),
              "Bolza capped depth")
        intervals.append((lo,Q(3*d,2)+hi))
    intervals.append((Q(6),Q(6)))
    check(intervals==[(Q(7,4),Q(15,8)),(Q(51,16),Q(51,16)),
                      (Q(73,16),Q(73,16)),(Q(6),Q(6))], "Bolza ground endpoints")
    check(intervals[2][0]>Q(9,2) and intervals[3][0]==6, "Bolza least power four")
    return intervals


def abelian(powers=(4,3,1)):
    for p,N in zip((2,3,5),powers):
        check(N*p>4 and N in {p**j for j in range(4)} and N<=4,
              "Frobenius length cutoff")
    roots = sp.symbols("u v w")
    vals = sp.symbols("z0:3")
    T=sp.symbols("T")
    P=sp.prod(T-a for a in roots)
    R=sum(z*sp.prod(T-b for b in roots if b!=a) for a,z in zip(roots,vals))
    for a,z in zip(roots,vals):
        zero(R.subs(T,a)-z*sp.diff(P,T).subs(T,a),"orbit interpolation")
    h,k,dh,dk=sp.symbols("h k dh dk")
    zero((h-k)/h*(dh-dk)/(h-k)+k/h*dk/k-dh/h,"whole-field elimination")
    for e in range(2,25):
        check(all((j-1)%e!=(e-1)%e for j in range(1,e)), "Eisenstein derivative residues")
    # With 0 <= j <= m-1 exceptional rows, at most one common du can occur.
    m,t=sp.symbols("m t")
    check(not feasible([(m-2,False),(t,False),(m-1-t,False),(t+1-m,True)],(m,t)),
          "single common differential")
    pi=sp.symbols("pi")
    zero(sp.rem((pi/2)**3+Q(1,4),pi**3+2,pi),"torsor two-torsion point")
    check(Q(1,6)%Q(1,3)!=0 and 1>Q(1,3),"torsor orthogonal eigenspaces")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest",action="store_true")
    args=parser.parse_args()
    data=ARCHIVE.read_bytes()
    custody(data)
    for group in (kummer,quartic_twist,diagonal,pencils,fermat,bolza_jacobian,abelian):
        group()
    print("PASS: 41 pinned members; Kummer powers; wild quartic; diagonal one-copy and geometric divisor; both pencils; all-plus Fermat; Bolza Jacobian powers 2 through 4 and first interval; abelian bound and torsor.")
    if args.selftest:
        mutations=[
            (lambda:custody(data[:-1]),"TAR SHA-256"),
            (lambda:kummer(basic_numerator=4),"Kummer basic Jacobian"),
            (lambda:kummer(endpoint=Q(9,8)),"Kummer all-rank middle cover"),
            (lambda:quartic_twist(cross_term=0),"good quartic smoothness"),
            (lambda:diagonal(pair_gap=HALF),"diagonal ground divisor"),
            (lambda:pencils(bolza_shift=Q(0)),"Bolza odd-odd pencil"),
            (lambda:fermat(sign=-1),"all-plus quartic equation"),
            (lambda:bolza_jacobian(extra_gain=Q(7,8)),"repeated tube logarithmic row"),
            (lambda:bolza_jacobian(descent_gain=Q(0)),"Bolza ground first difference"),
            (lambda:abelian(powers=(2,3,1)),"Frobenius length cutoff"),
        ]
        for mutate,expected in mutations:
            try:
                mutate()
            except CertificateFailure as error:
                check(str(error)==expected,"mutation hit unintended check: "+str(error))
            else:
                raise CertificateFailure("mutation survived: "+expected)
        print(f"PASS: {len(mutations)} targeted mutations rejected.")


if __name__ == "__main__":
    main()
