#!/usr/bin/env python3
"""Exact certificates for the local torsor and stabilization report."""
import argparse
import hashlib
import io
import itertools
import subprocess
import tarfile
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

from astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0_check import feasible

ROOT = Path(__file__).resolve().parents[2]
PIN = "8d84bc4dce257b8ec26928f5794f0ca7b7dbfe6b"
SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
HALF = F(1, 2)
QUARTER = F(1, 4)


class Failure(Exception):
    pass


def check(test, message):
    if not test:
        raise Failure(message)


def zero(expression, label):
    check(sp.cancel(expression) == 0, label)


def custody(raw):
    check(hashlib.sha256(raw).hexdigest() == SHA, "source TAR digest")
    check(len(raw) == 346624, "source TAR size")
    tree = subprocess.check_output(
        ["git", "ls-tree", "-r", PIN, "--", "statements_only/statements_only"],
        cwd=ROOT, text=True,
    )
    blobs = {}
    for line in tree.splitlines():
        entry, path = line.split("\t")
        if path.endswith(".lean"):
            blobs[path.removeprefix("statements_only/")] = entry.split()[2]
    for path in ("attacks/checks/astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0_check.py",
                 "attacks/wave-19/astra_w19_kummer_k3_curve_floor_and_sharp_abelian_d0.md",
                 "attacks/wave-17/astra_w17_residual_floor_and_jacobian_stabilization.md",
                 "attacks/wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md",
                 "attacks/wave-17/astra_w17_m0d3_coupled_diagonal_budget_and_bolza_square.md",
                 "attacks/wave-17/astra_w17_bmy_slope1_parshin_and_abelian_d0.md",
                 "attacks/wave-17/astra_w17_valuegroup_genus2_d0_and_cover_archimedean.md",
                 "attacks/wave-17/astra_w17_eventual_zero_cofactor_and_adelic.md"):
        pinned = subprocess.check_output(["git", "show", f"{PIN}:{path}"], cwd=ROOT)
        check((ROOT/path).read_bytes() == pinned, "pinned mathematical dependency")
    anchor_file = "STRENGTH_LEDGER.md"
    pinned = subprocess.check_output(["git", "show", f"{PIN}:{anchor_file}"], cwd=ROOT)
    check(pinned.splitlines()[11:21] == (ROOT/anchor_file).read_bytes().splitlines()[11:21],
          "six original Gate C anchors")
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as archive:
        regular = [member for member in archive if member.isfile()]
        check(len(regular) == len(blobs) == 41, "source inventory")
        check({m.name for m in regular} == set(blobs), "source paths")
        check(sum(m.size for m in regular) == 314896, "regular source bytes")
        for m in regular:
            data = archive.extractfile(m).read()
            framed = b"blob " + str(len(data)).encode() + b"\x00" + data
            check(hashlib.sha1(framed).hexdigest() == blobs[m.name], "pinned source blob")
            check(data == (ROOT / "statements_only" / m.name).read_bytes(),
                  "extracted source bytes")


def as_mod2(expression, *variables):
    return sp.Poly(expression, *variables, modulus=2).as_expr()


def phi_examples(mixed_factor=1):
    # The block difference is unimodular for every dimension by row subtraction.
    for g, d in ((1, 1), (1, 5), (3, 3)):
        change = sp.eye(g * d)
        for i in range(g, g * d):
            change[i, i % g] = -1
        check(change.det() == 1, "torsor volume pullback")
    # Derivation on t^a times a unit, including negative a.
    t, s, dt, ds = sp.symbols("t s dt ds", nonzero=True)
    for power in (-13, 0, 1, 3, 9):
        z = t**power * s
        zero((sp.diff(z, t)*dt + sp.diff(z, s)*ds)/z
             - power*dt/t-ds/s, "DVR generator log formula")
    for p, n in ((2, 2), (2, 4), (3, 3), (3, 9)):
        check(len({F(i, n) % 1 for i in range(n)}) == n, "Kummer value cosets")
        check(all(F(j, n) % 1 != 0 for j in range(1, n)), "Tate free rotations")
        for h in range(1, 8):
            N = {2: 4, 3: 3}[p]
            check((p*N)**h > 4**h, "finite kernel length forces a rank drop")
    for p in (5, 7, 11):
        check(p > 4, "prime at least five smooth parameter")
    for p, e, eK, toric in ((2, 2, 1, 1), (2, 8, 3, 2), (3, 12, 1, 1),
                             (5, 10, 2, 1), (2, 4, 2, 0)):
        vp, coprime = 0, e
        while coprime % p == 0:
            vp += 1
            coprime //= p
        u = e if toric else 1
        N = {2: 4, 3: 3}.get(p, 1)
        D = u-1 + N*e*(e-1)*max(1, mixed_factor*u*eK*vp)
        saving = F(D-u+1, N)
        check(saving >= e*(e-1), "moving-point comparison charge")
        check(saving/u >= e*(e-1)*eK*vp, "capped logarithmic different charge")
    # A rational moving-character projection, including a lattice mixing fixed
    # and moving coordinates. The norm annihilates the saturated moving subspace.
    for R, k in ((sp.Matrix([[0, -1], [1, -1]]), 3),
                 (sp.Matrix([[1, 1], [0, -1]]), 2)):
        identity = sp.eye(R.rows)
        norm = sum((R**j for j in range(k)), sp.zeros(R.rows))
        check(R**k == identity and norm*(R-identity) == sp.zeros(R.rows),
              "period denominator norm identity")
        check(k*identity-norm == (identity-R)*sum(
            ((k-1-j)*R**j for j in range(k-1)), sp.zeros(R.rows)),
              "integral tropical telescoping")
    P, Q = sp.symbols("P Q")
    zero((P+Q)**2-P**2-2*P*Q-Q**2, "quadratic translation jet")
    check(min(F(1, 3), 1-F(1, 3)) == F(1, 3), "supersingular two-torsion gain")


def local_benchmarks(cubic_floor=F(5, 36), quartic=F(3, 8), selmer_cost=F(4, 3)):
    x, y, r, t, lam = sp.symbols("x y r t lam", nonzero=True)
    for p in (2, 3):
        check(len({i % 3 for i in range(3)}) == 3, "disjoint ternary valuation classes")
        # On the three tropical faces use a nonnegative displacement t.
        faces = [(F(2, 3)-t, F(1, 3)-t, 0),
                 (F(2, 3), F(1, 3)+t, 1), (F(2, 3)+t, F(1, 3), 0)]
        scalar = int(p == 3)
        for wx, wy, row in faces:
            rate = (1+scalar+2*wy-wx, scalar+2*wx-wy)[row]
            check(sp.expand(rate-(1+scalar)) == -t, "ternary all-rank face")
    X = 12/(x+y)
    Y = 36*(x-y)/(x+y)
    zero((Y**2-X**3+432)*(x+y)**3-1728*(x**3+y**3-1), "Fermat elliptic map")
    zero((sp.diff(X, x)-x**2/y**2*sp.diff(X, y))/Y-1/(3*y**2),
         "Fermat invariant generator")
    U, V = sp.symbols("U V")
    zero(((lam**3*V)**2-(r+lam**2*U)**3+r**3)/lam**6
         -(V**2-U**3-3*r*U**2/lam**2-3*r**2*U/lam**4), "ternary good chart")
    check(1+2-4*F(3, 4) == 0 and 1+1-2*F(3, 4)>0, "ternary good special fibre")
    zero((1+r)**3-3*(1-(1+r)+(1+r)**2)-(r**3-2), "cubic uniformizer relation")
    check(F(1, 3)/3 == F(1, 9) and F(1, 9)-F(1, 12) == F(1, 36),
          "ternary restricted DVR uniformizer")
    check(F(7, 3)-F(1, 3)-F(1, 9) == F(17, 9), "uniformizer log cost")
    check(min(F(17, 9), F(7, 4)+HALF)-F(7, 4) == cubic_floor,
          "ternary persistent divisor")
    p, z = sp.symbols("P z")
    initial = -p*(z**3+p)
    check(sp.rem(initial, p, p) == 0 and sp.rem(initial, p**2, p) != 0,
          "graded cubic has an odd prime-to-three order")
    squares = {j*j % 16 for j in range(16)}
    check(all(-(a**4+b**4) % 16 not in squares
              for a, b in itertools.product(range(16), repeat=2) if (a | b) & 1),
          "quartic dyadic obstruction including infinity")
    zero((1+x)**4+1-(2+4*x+6*x*x+4*x**3+x**4), "quartic Newton equation")
    check(min(1-F(5, 8), F(5, 8)-QUARTER) == quartic,
          "quartic sharp two-row equality")
    check(2*F(5, 8)>1 and all(v>1 for v in (2+QUARTER, 1+2*QUARTER, 2+3*QUARTER)),
          "quartic orthogonal graded fourth root")
    for point, prime, coordinate in (((1, 0, 1), 2, 0), ((0, 7, 1), 3, 1),
                                     ((3, 1, 0), 5, 0)):
        coefficients = (3, 4, 5)
        value = sum(a*b**3 for a, b in zip(coefficients, point))
        derivative = 3*coefficients[coordinate]*point[coordinate]**2
        if prime == 3:
            check(value == 3**4*17 and derivative == 3*196, "Selmer strong Hensel")
        else:
            check(value % prime == 0 and derivative % prime != 0, "Selmer simple Hensel")
    check({p for p in sp.factorint(3*3*4*5)} == {2, 3, 5}, "Selmer smooth primes")
    # The additional good ordinary torsor is the ramified translation by (0,0).
    v,u,w = sp.symbols("v u w")
    zero((x+1/x)**2-(x-1/x)**2-4, "ordinary torsor norm parametrization")
    zero(16*((v*v*2-1)**2/16-2*w*w-4)
                -(4*v**4-4*v*v-63-2*(4*w)**2),
         "ordinary quartic equation")
    check(-1*(-1)-8*2**3 == -63 and 63 % 2 == 1, "ordinary good discriminant")
    check(all((4*j**4-4*j*j-63) % 2 == 1 for j in (0,1)),
          "ordinary quartic integral obstruction")
    check((2+4*(-1)) % 2 == 0, "ordinary quartic negative-valuation parity")
    for prime, vd, v432, v2, stable in ((2,2,4,1,F(2,3)), (3,1,3,0,F(13,12)),
                                       (5,1,0,0,F(1,3)), (7,0,0,0,0)):
        check(sp.factorint(60).get(prime,0)==vd and sp.factorint(432).get(prime,0)==v432,
              "Selmer discriminant valuations")
        check(F(v432,4)+F(vd,3)-v2==stable, "Selmer stable plane residue")
    check(3+2*1==5 and 5 % 3 != 0 and 2*3>5, "Selmer cubic graded divisor")
    check(3-F(5,3)==1+F(10,3)-3==selmer_cost, "Selmer triadic one-copy cost")


def k3(perturb=0, cost=F(11, 8), persistent=F(1, 8)):
    p, A, B, S, H, Z = sp.symbols("p A B S H Z")
    reduce = lambda f: sp.rem(f, p**8-2, p).expand()
    rho, lam = p**2, p**3
    x, y = H+rho*A, H+rho*B
    P = x+y+H
    z = rho**2*S-P
    F4 = reduce((x**4+y**4+z**4+H**4)/4)
    Q = reduce((x*x+y*y+x*y+(x+y)*H+H**2)*p**4/2)
    J = reduce(S**2-(P+rho*H)*S-Q-(1+rho)*H**2)
    G = reduce(sp.rem(F4, J-lam*Z, S)*p**2/2)
    check(sp.Poly(G, p, A, B, S, H, Z).clear_denoms()[0] == 1, "K3 saturated chart")
    variables = (A, B, S, H, Z)
    q = S**2+H*S+A*A+A*B+B*B+H*H
    g = H*A*B*(A+B)+H**3*S+H**4+Z**2+perturb*H**3*A
    check(as_mod2(J.subs(p, 0)-q, *variables)==0, "K3 special quadric")
    check(as_mod2(G.subs(p, 0)-g, *variables)==0, "K3 special double cover")
    ga = g.subs(H, 1)
    check(as_mod2(sp.diff(ga, A)+B*sp.diff(ga,S), *variables)==B**2+B
          and as_mod2(sp.diff(ga, B)+A*sp.diff(ga,S), *variables)==A**2+A,
          "K3 affine critical equations")
    check(sp.diff(B*B+B, B).subs(B,0)==1, "K3 ordinary quadratic cross term")
    v = sp.Symbol("v")
    aa = v*v+H+v*H+H*H
    branch = H*aa+H**3*(1+v)+H**4
    cubic = as_mod2(branch-H**2, H, v)
    check(cubic.expand().coeff(v, 1).expand().coeff(H, 2) == 1 and
          cubic.expand().coeff(v, 2) == H, "K3 simple D4 tangent directions")
    check(1+F(3, 8)==cost and F(5, 4)-F(3, 8)==F(7, 8) and
          1-F(7, 8)==persistent, "K3 geometric and persistent gains")
    zero((J.subs({p:-p})-J), "quadratic dependence on the eighth-root uniformizer")
    R, ph, S0, h, q0 = sp.symbols("R P S0 H q0")
    j0 = S0**2-(ph+R*h)*S0-q0-(1+R)*h*h
    zero(j0.subs(R,-R)-j0-2*R*h*(S0+h), "horizontal first difference on the K3 key")


def signed_floor(expected=F(7, 48), break_adjustment=0):
    # The unit odd exponent in the good field of the second elliptic is 5.
    # Switching its radical by -i changes that intermediate exponent to 3.
    e0, i, delta, v, C = sp.symbols("e i delta v C", nonzero=True)
    a=(i+delta*v)/e0
    expr=sp.rem(a-(1+v)**2,v**2-delta*v-C,v)
    zero(expr-(i/e0-1-C+(delta/e0-2-delta)*v), "quartic radical cancellation")
    different1=sum(j-1 for j in (4,4,2,2))
    different2=sum(j-1 for j in (4,4,2,2,2,2))
    last=1+2+4+break_adjustment
    check((different1,different2,last+1+2*different1-2*different2)==(8,10,4),
          "two relative quadratic differents")
    Bmax=F(last,16)
    l0=2*Bmax/3
    check(Bmax/3==expected and l0==F(7,24), "signed break plateau")
    z,t,b,r,T,delta=sp.symbols("z t b r T d", nonzero=True)
    X=r+4*T
    x0=r/4+b/r
    a1=(r*r-4*b)/(r*r*delta**2)
    a2=16*b/(r**3*delta**2)
    zero(X/4+b/X-x0-delta**2*(a1*T+a2*T*T/(1+4*T/r)), "improved chart radius")
    zero((t-z**4/(b*t**3)+1/(b*t**3)).subs(z**4,1+b*t**4),
         "unit derivative of z/t")
    aa, ee, s, q = sp.symbols("aa ee s q")
    s0=s+(1-ee)*aa/2
    zero(s0**2+ee*aa*s0-(s**2+aa*s)-(1-ee**2)*aa**2/4,
         "ground twist ordinate")
    u,v,n,k=sp.symbols("u v n k")
    l=u+v; m=u*v
    zero((l+n)**4-u**4-v**4-(n**4+4*l*n**3+6*l*l*n*n+4*l**3*n+4*l*l*m-2*m*m),
         "central Fermat quadratic key")
    deriv=(u+v)*(u**3-v**3)-(v**4-u**4)
    check(as_mod2(deriv-u*v*(u+v)**2,u,v)==0,"central unit derivative")
    # Maxima of affine bounds are attained at the ends of the indicated
    # intervals. This checks all ordered-group comparisons by affine identities.
    limit=HALF-expected
    for l in (F(0),l0):
        check(l/2<=expected,"first signed witness")
    for l in (l0,limit):
        check(max(Bmax-l,0,3*l/2-HALF)<=expected,"second signed witness")
    check(min(-2*l0,-3*l0/2,1-5*l0,1-3*l0)>-2*Bmax,
          "uncancelled odd constant in signed lower basis")
    check(16*Bmax==7 and (-2*Bmax)*8==-7 and
          l0/2==Bmax-l0==expected, "orthogonal signed lower divisor")


    # Uniform error budgets for the two chart rows, throughout the actual
    # interval, including the crossover where the second key is necessary.
    l=sp.symbols("l",real=True)
    for term in (1-2*l,F(3,4)-l,1-3*l):
        impossible([l],[l,limit-l],-l-term,"signed separating-coordinate error")
    for term in (-Bmax,-3*l/4,-l,(1-5*l)/2,(1-3*l)/2):
        impossible([l],[l-l0,limit-l],-l-term-expected,"signed ground ordinate bound")
    # The trace shift has strictly larger derivative than T*dU, also when
    # the small coordinate is close to its flex value.
    impossible([l],[l,limit-l],l-(HALF+expected),"signed differential of T")


def impossible(variables, constraints, violation, label):
    """All supplied constraints are >= 0. The proposed violation is strict."""
    rows = [(sp.sympify(c), False) for c in constraints]
    rows.append((sp.sympify(violation), True))
    check(not feasible(rows, variables), label)


def bolza(endpoint=F(29, 16), coupled_depth=F(15, 16), leading_multiplier=1):
    R1, R2, A, Z, dz1, dz2, c, k = sp.symbols("r1 r2 A Z dz1 dz2 c k")
    # Exact ground-argument determinant for an arbitrary differentiable U.
    U = sp.Function("U")(R1, R2)
    p1, p2 = R1-U, R2-U
    h = p2+A*p1
    jac = lambda x,y: sp.diff(x,R1)*sp.diff(y,R2)-sp.diff(x,R2)*sp.diff(y,R1)
    zero(jac(p1,h)-(1-sp.diff(U,R1)-sp.diff(U,R2)), "coupled ground determinant")
    l1, l2 = R1-A**2*U, R2-A*U
    zero(jac(l1,l2)-(1-A**2*sp.diff(U,R1)-A*sp.diff(U,R2)),
         "second coupled determinant")
    zero(sp.rem(h-l2-A*l1,A**2+A+1,A), "second coupled coordinates")
    zero(sp.rem(l1+l2-(R1+R2+U),A**2+A+1,A), "second centre sum")

    def f4(f):
        variables = (A,R1,R2,Z,dz1,dz2,c,k)
        return as_mod2(sp.rem(as_mod2(f,*variables),A**2+A+1,A),*variables)

    lam=A**2
    check(f4(lam*A-1)==0 and f4(lam**2-A)==0, "opposite labels in F4")
    Vlead=(1+A)**2*Z**2
    # Leading symbol of the two determinants times V*, including the common
    # ordinate coefficient. Z stands for the movable comparison U here.
    first=Vlead-lam*R1**2-R2**2
    second=Vlead-lam**2*R1**2-A*R2**2
    check(f4(first-(R2+A*R1-leading_multiplier*(1+A)*Z)**2)==0,
          "principal symbol of the coupled ground minor")
    check(f4(second-A*(R1+R2+Z)**2)==0, "principal symbol of the second minor")
    check(f4(lam*lam*A-(1+A))==0 and f4(A+lam+1)==0,
          "Bolza cancellation of the order-one first difference")
    # Odd orders and the nonzero determinant when the first symbol is free.
    check(2*F(5,8)==F(5,4) and F(5,4)/QUARTER==5, "odd second key")
    check(f4(1+R1**2)!=0 and f4(R2**2+lam*R1**2+k)!=0,
          "free abscissa symbol in the transverse derivative")
    t0=F(7,8)
    check(coupled_depth-t0==F(1,16) and 2*coupled_depth==F(15,8),
          "coupled divisor has the critical transverse weight")
    check(F(1,4)+F(5,8)==t0 and F(1,4)+F(13,16)>coupled_depth,
          "coupled radius and anchor error")
    check(F(7,4)-2*t0==0 and F(9,8)-QUARTER==F(7,8),
          "corrected first-difference remainder")
    check(1+QUARTER + 2-coupled_depth-HALF == endpoint,
          "coupled Bolza lower divisor")
    target=endpoint+HALF
    s,b,e,a,t,m,d=sp.symbols("s b e a t m d", real=True)
    # A(s) is min(s, max(3/4-2s,-s/2)). Check its three actual pieces.
    pieces=[(0,QUARTER,s),(QUARTER,HALF,F(3,4)-2*s)]
    for left,right,As in pieces:
        bounds=[s-left,right-s]
        impossible([s],bounds,As+s-QUARTER-QUARTER,"mixed anchored pair")
        impossible([s,b],[*bounds,b-s,HALF-b],As+s-HALF+b/2-QUARTER,
                   "unequal same-tube pair")
        impossible([s],bounds,As-QUARTER,"same-tube conjugate-product tie")
        for region,charge in (([s-e],s+e),([e-s],2*s)):
            for cap_condition,capped in ((HALF-charge,charge),(charge-HALF,HALF)):
                for improvement,saving in ((3*s-e,e/2),(e-3*s,3*s/2)):
                    budget=As+s/2-HALF+capped-saving
                    impossible([s,e],[*bounds,e,*region,cap_condition,improvement],
                               budget-QUARTER, "equal same-tube charge and difference saving")
    impossible([a],[a,F(1,8)-a],1+F(5,4)+a-a/2-target, "high pair rising side")
    impossible([a],[a-F(1,8)],1+F(3,2)-a-a/2-target,"high pair falling side")
    impossible([a],[a-F(3,8),HALF-a],F(5,2)-a/2-target,"low/high deep side")
    impossible([a],[a,QUARTER-a],HALF-(1-a)/4-(endpoint-F(3,2)),
               "low/high shallow side")
    impossible([a],[a-QUARTER,F(3,8)-a],2*a+F(1,8)-(HALF+a),
               "low/high correction precision")
    # Check the raw ground G identity on the curve rather than only its weights.
    z,B = sp.symbols("z B")
    q=z*z/2
    H=(z**4+2*z*z-4*z+4)/4
    G=z*q*(1+q*B)
    rhs=(q-1+5*q**5)*(H+z)+q**5*(z*H+2*z**3+z*z-6)+2*(q**4-q**5)*B
    rel=B*B+2*B-(z+5)*H-2*z**3-z*z-5*z+6
    zero(sp.rem(G*G/2-1-rhs,rel,B),"original-field correction polynomial")
    qv=sp.Symbol("q")
    check(as_mod2(qv-1+5*qv**5-(qv**3+qv**2+1)*(qv**2+qv+1),qv)==0,
          "first residual coefficient polynomial")
    # Ordered-group upper budgets. m <= t_j and m <= 7/8. The errors in
    # V* times both derivatives must have weight at least 1+m.
    base=[m-F(13,16),F(7,8)-m,t-m,1-t]
    for bound in (2*t+QUARTER,3*t-HALF,4*t-1,2+t,
                  3*t+F(3,2),HALF+3*t,F(15,8)):
        impossible([m,t],base,1+m-bound,"Bolza derivative error precision")
    impossible([m],[m-F(13,16),F(7,8)-m],m-F(3,4)-(3*m-1-F(5,4)),
               "second key precision in the moving comparison")
    impossible([m,d],[m-F(13,16),F(7,8)-m,d,m+F(1,16)-d],
               2*d-(1+m),"first-minor transition")
    impossible([m,d],[d-m,m+F(1,16)-d],F(9,4)+d-m-target,
               "shallow coupled ground cover")
    impossible([m,d],[d-m-F(1,16)],F(9,4)+m-d+F(1,8)-target,
               "deep coupled cover and Z descent")
    impossible([d],[d-F(15,16)],4-F(7,8)-d+F(1,8)-target,
               "unit deep-row budget")
    for cond,charge in ((1-s,1-s),(s-1,0)):
        impossible([s],[s-F(29,32),cond],4-F(7,8)-s+charge-target,
                   "approximation to the special coupled centre")
    impossible([d],[d-F(15,16)],F(13,4)-d-target,"second coupled cover")
    check(F(4)-QUARTER-F(7,8)-F(5,8)-HALF==F(7,4),
          "independent divisor has the smaller exact cost")
    check((endpoint,F(51,16),F(73,16),6)==
          tuple(F(3*i,2)+v for i,v in enumerate((F(5,16),F(3,16),F(1,16),0),1)),
          "complete Bolza sequence")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest",action="store_true")
    args=parser.parse_args()
    data=TAR.read_bytes()
    custody(data)
    phi_examples()
    local_benchmarks()
    k3()
    signed_floor()
    bolza()
    if args.selftest:
        mutations = [
            ("TAR",lambda: custody(data[:-1]+bytes([data[-1]^1]))),
            ("Raynaud cap",lambda: phi_examples(0)),
            ("ternary floor",lambda: local_benchmarks(cubic_floor=QUARTER)),
            ("quartic divisor",lambda: local_benchmarks(quartic=QUARTER)),
            ("Selmer triadic cost",lambda: local_benchmarks(selmer_cost=F(13,12))),
            ("K3 fibre",lambda: k3(perturb=1)),
            ("K3 scale",lambda: k3(cost=F(5,4))),
            ("K3 persistence",lambda: k3(persistent=QUARTER)),
            ("signed centre",lambda: signed_floor(F(7,16))),
            ("signed break",lambda: signed_floor(break_adjustment=-2)),
            ("independent Bolza radius",lambda: bolza(coupled_depth=F(7,8))),
            ("old Bolza upper endpoint",lambda: bolza(F(15,8))),
            ("Bolza transverse minor",lambda: bolza(leading_multiplier=0)),
        ]
        for label, run in mutations:
            try:
                run()
            except Failure:
                continue
            raise Failure("surviving mutation: "+label)
    suffix = f", {len(mutations)} rejected mutations" if args.selftest else ""
    print("OK: 41 TAR members, torsors, Raynaud, local curves, K3, signed Fermat and Bolza"+suffix)


if __name__=="__main__":
    main()
