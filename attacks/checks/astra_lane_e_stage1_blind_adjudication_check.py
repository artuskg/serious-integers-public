"""Offline arithmetic audit. Optional input custody and resumable stage results."""

import argparse
import cmath
import hashlib
import itertools
import json
import math
import signal
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form


X = sp.symbols("x")
F = sp.Poly(X**5 - X**3 - 2*X**2 + 1, X)
INPUTS = {
    "candidate_1": "2975f42d1aa284a85d6ae371e044252de6e36338a234e7e405326cf6490848de",
    "candidate_2": "7c7196e026e0341109a7cd2ed3c97bc3607aca6792a750b118847ca9eaf78ea8",
    "candidate_3": "4ea2c25e295576ebb1029e01e416b2befba8302ab3097a07961b2b6540fa073c",
    "candidate_4": "b1612241da36c9c0a418fec21e052bdd8eb8bdb5f85fa3caaa7aa87d6eae94c8",
    "candidate_5": "df182712f03d180d78d2c70185defd70c21c49966236a4ba98a273e1ac2c5824",
    "candidate_6": "3b7386f5144602ad8a0f6fde49ef61ddfcefa3f91725e44a9cce76a944946dc9",
    "candidate_7": "61616d92d0808fa5ee726b7802ba3d6ef359a8436774ed1aa64fc8ad8802c232",
}


def require(condition, description):
    if not condition:
        raise ValueError(description)


def rounded(actual, printed, digits=6):
    require(abs(float(actual) - printed) < 0.50001 * 10**-digits,
            f"rounding mismatch: {float(actual):.12g} against {printed}")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def companion(poly):
    n = poly.degree()
    matrix = sp.zeros(n)
    matrix[1:, :-1] = sp.eye(n-1)
    matrix[:, -1] = sp.Matrix([-poly.nth(i) for i in range(n)])
    return matrix


def trace_gram(matrix):
    n = matrix.rows
    traces = [int((matrix**k).trace()) for k in range(2*n - 1)]
    return sp.Matrix(n, n, lambda i, j: traces[i+j])


def ideal_count(square, index):
    """Count column Hermite lattices stable under the generator t, t² = -square."""
    count = 0
    for a in sp.divisors(index):
        d = index // a
        for b in range(a):
            if a % d == 0 and b % d == 0 and (square*d + b*(b//d)) % a == 0:
                count += 1
    return count


def probe():
    polys = [sp.Poly(expr, X) for expr in (X**2+4, X**2+1, X**2-2*X+2)]
    generators = [companion(poly) for poly in polys]
    grams = [trace_gram(matrix) for matrix in generators]
    j, pmat = sp.diag(1, 2), sp.Matrix([[1, 1], [0, 1]])
    shifted = pmat.inv()*j
    require(shifted == sp.Matrix([[1, -2], [0, 2]]) and pmat.det() == 1, "inclusion")
    require(grams == [sp.diag(2, -8), sp.diag(2, -2), sp.Matrix([[2, 2], [2, 0]])],
            "trace Gram matrices")
    require(grams[0] == j.T*grams[1]*j == shifted.T*grams[2]*shifted, "trace transport")
    metrics = [gram*sp.diag(1, -1) for gram in grams[:2]]
    require(metrics[0] == j.T*metrics[1]*j and pmat.T*metrics[1]*pmat == sp.Matrix([[2,2],[2,4]]),
            "positive metric transport")
    require([g.det() for g in grams] == [-16,-4,-4], "discriminants")
    t, v, _ = generators
    require([abs(int(s)) for s in smith_normal_form(2*t, domain=sp.ZZ).diagonal()] == [2,8]
            and [abs(int(s)) for s in smith_normal_form(2*v, domain=sp.ZZ).diagonal()] == [2,2],
            "integral differential groups")
    require(2*(4*v) == (2*v)*4 and abs(int((4*v).det())) == 16, "cotangent chain map")
    require((2*v).inv()*(2*sp.eye(2)) == -v, "du maps into the relations (2v)")
    rows = {}
    for p, rank, degrees in [(2,1,[1]), (3,2,[2]), (5,2,[1,1])]:
        frob = [sp.Matrix.hstack(sp.eye(2)[:,0], (m**p)[:,0]) % p for m in generators]
        fa, fb, fw = frob
        require((fb*j-j*fa) % p == sp.zeros(2) and (fb*pmat-pmat*fw) % p == sp.zeros(2),
                "Frobenius transport")
        for poly in polys:
            factors = poly.set_modulus(p).factor_list()[1]
            require(sorted(g.degree() for g, e in factors) == degrees, "residue degrees")
        ring = list(itertools.product(range(p), repeat=2))
        image = {(a, 2*b % p) for a,b in ring}
        nil = [[(a,b) for a,b in ring if (a*sp.eye(2) + b*m)**2 % p == sp.zeros(2)]
               for m in generators]
        require(len(image) == p**rank and all(len(s) == (2 if p==2 else 1) for s in nil),
                "image and nilradicals")
        if p == 2:
            require(nil == [[(0,0),(0,1)],[(0,0),(1,1)],[(0,0),(0,1)]], "nil generators")
        rows[p] = {"dimensions": [rank,2-rank,2-rank], "degrees": degrees,
                   "frobenius": [[[int(c) for c in r] for r in h.tolist()] for h in frob]}
    require([(2*v % 5, v, (1+v) % 5) for v in (2,3)] == [(4,2,3),(1,3,4)],
            "component matching")
    require([ideal_count(4, 2**k) for k in range(7)] == [1,1,3,3,3,3,3] and
            [ideal_count(1, 2**k) for k in range(7)] == [1]*7 and
            [ideal_count(q, 20) for q in (4,1)] == [6,2], "ideal counts")
    # Gamma_C has a factor 2. Recreate the order theta transform directly from ideals.
    counts = [ideal_count(4,n) for n in range(1,96)]
    for root_conductor,expected in [(4,[1.5]*3),(2,[.50069,.50259,.50748])]:
        def order_theta(t):
            return 2*sum(a*math.exp(-2*math.pi*t*n/root_conductor) for n,a in enumerate(counts,1))
        for t,target in zip((1.25,1.6,2),expected):
            rounded((order_theta(1/t)-t*order_theta(t))/(t-1),target,5)
    rounded(3*math.pi/8,1.178097)
    rounded(math.pi/4,.785398)
    log2 = math.log(2)
    rounded((4-1)*log2/2,1.039721)
    rounded((2-1)*log2/2,.346574)
    rounded(log2/(math.log(10)/2+log2),.375804)
    require(2+3**10*109==23**5,"marked-point example")
    rounded(math.log(23**5)/math.log(2*3*109*23),1.629912)
    rounded(math.log(2*3*109*23)-log2/2,9.272028)
    require(abs((math.log(3)+log2/2+log2)-math.log(6)-log2/2)<1e-14,"tower law at 8/9")
    theta = lambda a: sum(math.exp(-math.pi*a*k*k) for k in range(-20,21))
    for a, h0, hdual in [(8,0.003728,1.390022),(2,0.007456,0.700603)]:
        first, dual = math.log(theta(2)*theta(a)), math.log(theta(.5)*theta(1/a))
        rounded(first,h0)
        rounded(dual,hdual)
        require(abs(first-dual+math.log(2*a)/2) < 2e-14, "Poisson identity")
    rounded(math.pi/(2*math.log(2)), 2.266180)
    require(sp.Poly(X**2+25,X,modulus=5).sqf_part().degree() == 1
            and polys[1].set_modulus(5).sqf_part().degree() == 2,
            "closed-point factor does not descend through almost-everywhere order equivalence")
    # Compute the bracket representation independently on the standard three generators.
    h,e,f = sp.diag(1,-1), sp.Matrix([[0,1],[0,0]]), sp.Matrix([[0,0],[1,0]])
    brackets = [sp.Matrix.hstack(*[sp.Matrix([c[0,0],c[0,1],c[1,0]])
                for b in (h,e,f) for c in [a*b-b*a]]) for a in (h,e,f)]
    killing = sp.Matrix(3,3,lambda i,j: (brackets[i]*brackets[j]).trace())
    op = (brackets[1]-brackets[2])/2
    frame = sp.Matrix([1,sp.I,sp.I])
    require(op**3 == -op and -killing*(sp.eye(3)+2*op**2) == sp.diag(8,4,4)
            and op*frame == sp.I*frame and (frame.H*killing*frame)[0] == 16, "period frame")
    return {"discriminants": [-16,-4,-4], "fibres": rows, "differential_orders": [16,4],
            "relative_differentials_order": 4, "map_on_absolute_differentials": "zero",
            "closed_point_degrees_at_5_for_index_5_comparison": [[1],[1,1]],
            "ideal_counts_at_4": [3,1], "ideal_completion_conductors": [16,4]}


def torus():
    log = math.log
    unit = 1+math.sqrt(2)
    height, delta = log(unit)/2, log(8)/2
    rounded(height, .440687)
    rounded(log(unit), .881374)
    rounded(math.sqrt(2)*log(unit), 1.246450)
    rounded(log(8)/4, .519860)
    rounded(log(unit)/math.sqrt(2), .623225)
    require(trace_gram(companion(sp.Poly(X**2-2,X))) == sp.diag(2,4), "real quadratic trace")
    qfield = sp.Poly(X**2-2, X)
    local = {}
    for p, norm, scalar in [(2,2,Fraction(4,3)),(3,9,Fraction(81,80)),(5,25,Fraction(625,624))]:
        factors = qfield.set_modulus(p).factor_list()[1]
        require(len(factors)==1 and p**factors[0][0].degree()==norm, "torus residue norm")
        require(Fraction(norm*norm,norm*norm-1)==scalar, "character Euler value")
        local[p] = [norm, str(scalar)]
    # Even quadratic character modulo 8, Dirichlet generalized Bernoulli value.
    b2 = lambda x: x*x-x+Fraction(1,6)
    lb = -4*sum(chi*b2(Fraction(a,8)) for a,chi in [(1,1),(3,-1),(5,-1),(7,1)])
    require(-lb/12 == Fraction(1,12), "zeta at minus one")
    a,b = 1,0
    ratios, powers = {}, {}
    for k in range(1,33):
        a,b = a+2*b,a+b
        powers[k] = (a,b)
        for sign in (-1,1):
            c = sign*a-1
            rad = 0
            for p in sp.factorint(abs(c*c-2*b*b)):
                # For odd unramified p the total degree is two precisely when p divides both.
                deg = 2 if p!=2 and c%p==0 and b%p==0 else 1
                rad += deg*log(p)/2
            ratios[k,sign] = k*height/(rad+delta)
    for k, expected in zip((1,2,4,8,16,32),(.317888,.635777,1.271553,1.418763,1.325842,1.207779)):
        rounded(ratios[k,1], expected)
    require(max(range(1,33),key=lambda k:ratios[k,1])==8 and max(ratios,key=ratios.get)==(14,-1),
            "distinct positive and signed maxima")
    require(powers[8] == (577,408) and powers[14] == (114243,80782), "unit powers")
    rounded(14*height,6.169615)
    # Exhaustion by annuli: area of e^-n < |t| < e^n for dt/t is 4 pi n.
    return {"unit_height": height, "base_term":delta, "local_norms_and_values":local,
            "positive_max": [8,ratios[8,1]], "signed_max": [-1,14,ratios[14,-1]],
            "signed_max_radical":log(2)/2+log(13), "annulus_area": "4*pi*n"}


def invariants(model):
    a2,a3,a4,a6 = model  # All models used here have a1 = 0.
    b2,b4,b6,b8 = 4*a2,2*a4,a3*a3+4*a6,a2*(a3*a3+4*a6)-a4*a4
    c4 = b2*b2-24*b4
    disc = -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
    return c4,disc


def point_count(model, p):
    a2,a3,a4,a6 = model
    ys = [0]*p
    for y in range(p):
        ys[(y*y+a3*y)%p] += 1
    return 1+sum(ys[(x**3+a2*x*x+a4*x+a6)%p] for x in range(p))


def short_model(model):
    a2,a3,a4,a6 = map(Fraction,model)
    return a4-a2*a2/3, a6+a3*a3/4-a2*a4/3+2*a2**3/27


@mp.workdps(45)
def periods(short):
    """Integrate the real and imaginary cycles using complete elliptic integrals."""
    a,b = short
    roots = [mp.mpc(str(re),str(im)) for z in sp.nroots(X**3+sp.Rational(a)*X+sp.Rational(b),n=45)
             for re,im in [z.as_real_imag()]]
    real = sorted([z.real for z in roots if not z.imag], reverse=True)
    if len(real)==3:
        e1,e2,e3 = real
        scale, m = mp.sqrt(e1-e3), (e2-e3)/(e1-e3)
        halves = 1
    else:
        r, = real
        c = next(z for z in roots if z.imag>0)
        distance = abs(r-c)
        scale, m = mp.sqrt(distance), (1-(r-c.real)/distance)/2
        halves = 2  # For one real component the rectangular period pair has index two.
    re = float(2*mp.ellipk(m)/scale)
    im = float(2*mp.ellipk(1-m)/scale)
    return re, re*im/halves


def velu(short, xs):
    a,b = short
    return (a-5*sum(3*x*x+a for x in xs),
            b-7*sum(5*x**3+3*a*x+2*b for x in xs))


def cm_height(tau):
    # Reduce before evaluating the eta product. The scalar is modular invariant.
    while True:
        tau -= round(tau.real)
        if abs(tau) >= 1-1e-12:
            break
        tau = -1/tau
    q = cmath.exp(2j*math.pi*tau)
    log_eta = -math.pi*tau.imag/12 + sum(math.log(abs(1-q**n)) for n in range(1,18))
    return -math.log(2*math.pi)-2*log_eta-math.log(tau.imag)/2


def central_value(model, conductor, eta_levels):
    """Weight two, positive root number. Check eta coefficients against fibre counts."""
    cutoff = 72
    a = [0,1]+[0]*(cutoff-1)
    for n in range(2,cutoff+1):
        p = min(sp.factorint(n))
        if n==p:
            a[n] = p+1-point_count(model,p)
        else:
            a[n] = a[p]*a[n//p]
            if conductor%p and n%(p*p)==0:
                a[n] -= p*a[n//(p*p)]
    eta = [0,1]+[0]*(cutoff-1)
    for level in eta_levels:
        for k in range(level,cutoff,level):
            for _ in range(2):
                for i in range(cutoff,k-1,-1):
                    eta[i] -= eta[i-k]
    require(a==eta, "modular coefficients from independent point counts and eta product")
    return 2*sum(a[n]*math.exp(-2*math.pi*n/math.sqrt(conductor))/n for n in range(1,cutoff+1))


def elliptic():
    e0, e11 = (0,0,-1,0), (-1,1,-10,-20)
    c0,d0 = invariants(e0)
    c11,d11 = invariants(e11)
    require((c0,d0,c11,d11)==(48,64,496,-11**5) and c0**3//d0==1728
            and Fraction(c11**3,d11)==Fraction(-122023936,161051), "minimal invariants")
    # Translate the cusp by x=X+1,y=Y+X. The new coefficients have a6=0 and b8=-4.
    a1,a2,a3,a4,a6 = 2,2,0,2,0
    b8 = a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
    require(b8%8==4 and d0.bit_length()-1+1-2==5, "type III, two components, conductor exponent 5")
    counts = [[point_count(e,p) for p in (2,3,5,11)] for e in (e0,e11)]
    require(counts[0][:3]==[3,4,8] and counts[1]==[5,5,5,11], "projective point counts")
    require(point_count((0,0,-4,0),5)==4, "equal stable height, different Euler factors at five")
    for p in list(sp.primerange(3,24)):
        require((point_count(e0,p)==p+1)==(p%4==3), "supersingular trace")
    found0,found11 = set(),set()
    for x in range(-5,10**6):
        rhs = x*(x*x-1)
        if rhs>=0 and math.isqrt(rhs)**2==rhs:
            y = math.isqrt(rhs)
            found0.update([(x,y),(x,-y)])
        square = 4*(x**3-x*x-10*x-20)+1
        if square>=0 and math.isqrt(square)**2==square:
            y = (math.isqrt(square)-1)//2
            found11.update([(x,y),(x,-y-1)])
    require(found0=={(-1,0),(0,0),(1,0)} and found11=={(5,5),(5,-6),(16,60),(16,-61)},
            "bounded integral points")
    # On 11a1, doubling gives P -> (16,-61) -> (5,-6) = -P.
    def double(x,y):
        m = Fraction(3*x*x-2*x-10,2*y+1)
        xx = m*m+1-2*x
        return xx,-y-1-m*(xx-x)
    require(double(5,5)==(16,-61) and double(16,-61)==(5,-6), "order five")
    # The normalized local duplication formula in units of log(11) has correction v(2y+1)-5/4.
    pheight,qheight = sp.symbols("pheight qheight")
    heights = sp.solve([4*pheight+1-sp.Rational(5,4)-qheight,
                        4*qheight+2-sp.Rational(5,4)-pheight],(pheight,qheight))
    require(heights=={pheight:sp.Rational(1,60),qheight:-sp.Rational(11,60)}, "local heights")
    real0,area0 = periods(short_model(e0))
    real11,area11 = periods(short_model(e11))
    rounded(real0,2.622058)
    rounded(area0,6.875186)
    rounded(real11,1.269209)
    rounded(area11,1.851544)
    rounded(area11/real11**2,1.149390)
    h0,h11 = -math.log(area0)/2,-math.log(area11)/2
    stable0 = h0-math.log(d0)/12
    rounded(h0,-.963959)
    rounded(stable0,-1.310533)
    rounded(h11,-.308010)
    require(abs(cm_height(1j)-stable0)<2e-14, "CM height of the square lattice")
    cm_shifts = {}
    for p,expected in ((2,.173287),(3,.274653),(5,.804719)):
        lines = [p*1j]+[(1j+k)/p for k in range(p)]
        shifts = [cm_height(z)-cm_height(1j) for z in lines]
        require(abs(sum(shifts)-(p-1)*math.log(p)/2)<3e-14, "Hecke height sum")
        nonideal = [z for z in shifts if abs(z)>1e-12]
        cm_shifts[p] = sum(nonideal)/len(nonideal)
        rounded(cm_shifts[p],expected)
    cm_quotient = velu(short_model(e0),[-1])
    require(cm_quotient==(-11,14), "2-isogeny coefficient")
    real_cm,area_cm = periods(cm_quotient)
    require(abs(real_cm-real0)<1e-13 and abs(area_cm*2-area0)<1e-12,
            "real period equality and unequal covolumes on the 2-isogenous curves")
    rounded(-math.log(area_cm)/2,-.617386)
    start = (-1,1,0,0)
    quotient = velu(short_model(start),[Fraction(x)-Fraction(1,3) for x in (0,0,1,1)])
    require(quotient==short_model(e11), "first rational 5-isogeny")
    end = velu(quotient,[Fraction(x)-Fraction(1,3) for x in (5,5,16,16)])
    areas = [periods(short_model(start))[1],area11,periods(end)[1]]
    for i,target in enumerate([-1.112729,-.308010,.496709]):
        rounded(-math.log(areas[i])/2,target)
    l0 = central_value(e0,32,(4,8))
    l11 = central_value(e11,11,(1,11))
    rounded(l0,.655514)
    rounded(l11,.253842)
    require(abs(l0/(2*real0)-1/8)<1e-12 and abs(l11/real11-1/5)<1e-12, "numerical period ratios")
    require(sum(n-1 for n in (4,2,2,4))==8 and sum(n-1 for n in (3,)*4+(2,)*6+(11,1))==24,
            "ramification passports")
    y,z = sp.symbols("y z")
    plane = X**5+y*y*z**3-z**5
    require(all(d.subs({X:0,y:1,z:0})==0 for d in [plane,*[sp.diff(plane,v) for v in (X,y,z)]]),
            "singular projective quintic")
    return {"point_counts_at_2_3_5_11":counts, "discriminants":[d0,d11],"conductors":[32,11],
            "areas":[area0,area11],"relative_heights":[h0,h11],"stable_E0":stable0,
            "CM_conductor_shifts":cm_shifts,"central_values":[l0,l11],
            "bounded_integral_points":[sorted(found0),sorted(found11)],
            "local_height_coefficients_at_11":["1/60","-11/60"],
            "ramification_of_x_squared_over_0_1_infinity":[[4],[2,2],[4]]}


def quintic():
    c = companion(F)
    gram = trace_gram(c)
    expected = [[5,0,2,6,2],[0,2,6,2,5],[2,6,2,5,14],[6,2,5,14,7],[2,5,14,7,18]]
    require(gram.tolist()==expected and gram.det()==F.discriminant()==-4511
            and sp.factorint(4511)=={13:1,347:1}, "quintic discriminant")
    diff = 5*c**4-3*c**2-4*c
    require(abs(diff.det())==4511, "differential group of squarefree order")
    shapes = {}
    for p in (2,3,5,7,11,13,347):
        shapes[p] = sorted((g.degree(),m) for g,m in F.set_modulus(p).factor_list()[1])
    require(all(shapes[p]==[(5,1)] for p in (2,3,5,7)) and shapes[11]==[(2,1),(3,1)]
            and shapes[13]==shapes[347]==[(1,1),(1,2),(2,1)], "residue degrees and ramification")
    for p,printed in [(2,Fraction(256,341)),(3,Fraction(6561,7381)),(5,Fraction(390625,406901))]:
        require(1/sum(Fraction(1,p**(2*j)) for j in range(5))==printed, "augmentation value")
    roots = [complex(r) for r in F.nroots(n=28)]
    real = [r.real for r in roots if not r.imag]
    require(len(real)==F.count_roots(-sp.oo,sp.oo)==3, "signature")
    height = sum(math.log(max(1,abs(z))) for z in roots)/5
    delta = math.log(4511)/5
    rounded(height,.138797)
    rounded(delta,1.682855)
    rounded(-math.log(4511)/2,-4.207137)
    unit = sp.Poly(1,X)
    norms,ratios = [],[]
    for k in range(1,25):
        unit = (unit*sp.Poly(X,X)) % F
        minus_one = unit-1
        norm = int((c**k-sp.eye(5)).det())
        norms.append(norm)
        radical = 0
        for p in sp.factorint(abs(norm)):
            g = (F.set_modulus(p)).gcd(minus_one.set_modulus(p))
            radical += sum(v.degree() for v,m in g.factor_list()[1])*math.log(p)/5
        ratios.append(k*height/(delta+radical))
    require(norms[:6]==[1,1,1,13,41,19] and ratios.index(max(ratios))+1==18, "unit-power scan")
    for q,printed in zip(ratios[:3]+[max(ratios)],[.082477,.164955,.247432,.697316]):
        rounded(q,printed)
    bound = math.factorial(5)/5**5*4/math.pi*math.sqrt(4511)
    rounded(bound,3.2838,4)
    regulator = abs(float(sp.Matrix([[math.log(abs(r+i)) for i in (0,-1,1)] for r in real]).det()))
    rounded(regulator,.628579)
    rounded(2*regulator,1.257158)
    rounded(8*regulator,5.028633)
    rounded(8*math.pi*regulator/math.sqrt(4511),.235214)
    units_in_box = certify_units()
    # The proposed implication from values only at 0,+1,-1 to the cube is invalid in general.
    # Use a monic, irreducible perturbation that fixes ALL THREE evaluations of F.
    other = sp.Poly(F.as_expr()+X**3-X,X)
    require(all(other(a)==F(a) for a in (0,1,-1)) and other.is_irreducible
            and abs(other.resultant(sp.Poly(X**3-1,X)))!=1, "cube needs a separate norm check")
    return {"trace_gram":expected,"discriminant":-4511,"signature":[3,1],
            "factor_degrees_with_multiplicities":shapes,"height":height,
            "norms_theta_k_minus_one":norms[:6],"ratio_max":[18,max(ratios)],
            "minkowski_bound":bound,"regulator":regulator,"unit_index":1,
            "units_in_enclosing_box":units_in_box,
            "class_formula_residue":8*math.pi*regulator/math.sqrt(4511)}


def certify_units():
    """Reduce log-unit exponents into a centered parallelepiped, then exhaust its integral box."""
    iv = mp.iv
    scale = 10**6
    centres = [(-770018,0),(648791,0),(1433752,0),(-656263,-982564),(-656263,982564)]
    real,nonreal = F.intervals(all=True,eps=sp.Rational(1,10**7))
    rectangles = [(a,b,0,0) for (a,b),_ in real]
    rectangles += [(sp.re(a),sp.re(b),sp.im(a),sp.im(b)) for (a,b),_ in nonreal]
    embedding_caps = [3170,2700,2840,1550,1550]  # thousandths
    coefficient_caps = [3,4,2,2,2]
    coefficient_bounds = [iv.mpf(0) for _ in range(5)]
    log_rows = []
    for (x,y),(lo,hi,bot,top),cap in zip(centres,rectangles,embedding_caps):
        require(max(abs(scale*lo-x),abs(scale*hi-x))+max(abs(scale*bot-y),abs(scale*top-y))<10,
                "isolated embedding disk")
        r = iv.mpc(iv.mpf([x-10,x+10])/scale,iv.mpf([y-10,y+10])/scale)
        sizes = [abs(r+k) for k in (0,-1,1)]
        if y==0:
            log_rows.append([iv.log(t) for t in sizes])
        bound = iv.sqrt(math.prod(max(t.b,(1/t).b) for t in sizes))
        require(bound < iv.mpf(cap)/1000, "embedding bound for centered logarithms")
        # Lagrange coefficients of F(X)/((X-r)F'(r)) bound integral power-basis coordinates.
        numerator = [r**4-r**2-2*r,r**3-r-2,r**2-1,r,1]
        den = abs(5*r**4-3*r**2-4*r)
        for k,num in enumerate(numerator):
            coefficient_bounds[k] += (iv.mpf(cap)/1000)*abs(num)/den
    require(all(v<m+1 for v,m in zip(coefficient_bounds,coefficient_caps)), "coefficient bounds")
    a,b,c = log_rows
    determinant = a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    require(determinant<0 or determinant>0, "independent log units")
    # Approximate log coordinates propose exponents. Polynomial identity certifies each witness.
    generators = []
    for shift in (0,-1,1):
        g = sp.Poly(X+shift,X)
        require(abs(F.resultant(g))==1, "unit generator")
        generators.append((g,g.invert(F)))
    reals = [x/scale for x,y in centres if not y]
    inv_logs = mp.matrix([[math.log(abs(r+k)) for k in (0,-1,1)] for r in reals])**-1
    def centre_powers(x,y):
        a,b,out = 1,0,[]
        for k in range(5):
            out.append((a*scale**(4-k),b*scale**(4-k)))
            a,b = a*x-b*y,b*x+a*y
        return out
    monomials = [centre_powers(x,y) for x,y in centres[:4]]
    kept = 0
    for v in itertools.product(*(range(-m,m+1) for m in coefficient_caps)):
        for cap,powers_at_root in zip(embedding_caps,monomials):
            a = sum(c*z[0] for c,z in zip(v,powers_at_root))
            b = sum(c*z[1] for c,z in zip(v,powers_at_root))
            # At |r|<2 the derivative is bounded by 100, so the centre error is at most .001.
            if (a*a+b*b)*1000**2 > ((cap+1)*scale**4)**2:
                break
        else:
            poly = sp.Poly.from_list(list(reversed(v)),X)
            if abs(F.resultant(poly))!=1:
                continue
            logs = mp.matrix([math.log(abs(sum(c*r**i for i,c in enumerate(v)))) for r in reals])
            exponents = [round(z) for z in inv_logs*logs]
            witness = sp.Poly(1,X)
            for k,(g,inv) in zip(exponents,generators):
                witness = (witness*(g if k>=0 else inv)**abs(k))%F
            require((poly-witness).is_zero or (poly+witness).is_zero,"unit without a subgroup witness")
            kept += 1
    return kept


def character_cone():
    """Induce every linear character, one representative per conjugacy class of subgroups."""
    group = list(itertools.permutations(range(5)))
    pos = {g:i for i,g in enumerate(group)}
    mul = [[pos[tuple(a[k] for k in b)] for b in group] for a in group]
    inv = [row.index(0) for row in mul]
    conj = [[mul[mul[g][a]][inv[g]] for a in range(120)] for g in range(120)]
    def generated(gens):
        queue, seen = [0],{0}
        for h in queue:
            for g in gens:
                u = mul[h][g]
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
        return frozenset(seen)
    trivial = frozenset([0])
    reps, all_groups = [(trivial,())],{trivial}
    for subgroup, gens in reps:
        for g in range(1,120):
            if g in subgroup:
                continue
            new = generated(gens+(g,))
            if new in all_groups:
                continue
            all_groups.update(frozenset(col[h] for h in new) for col in conj)
            reps.append((new,gens+(g,)))
    require(len(all_groups)==156, "subgroup count")
    chars,orders = [],[]
    for i,g in enumerate(group):
        std = sum(a==b for a,b in enumerate(g))-1
        std2 = sum(a==b for a,b in enumerate(group[mul[i][i]]))-1
        sign = (-1)**sum(g[a]>g[b] for a in range(5) for b in range(a+1,5))
        five = (std**2+std2)//2-std-1
        chars.append([1,sign,std,sign*std,five,sign*five,(std**2-std2)//2])
        u,k = i,1
        while u:
            u,k = mul[u][i],k+1
        orders.append(k)
    roots = [cmath.exp(-2j*math.pi*k/60) for k in range(60)]
    tests = set()
    for subgroup,gens in reps:
        for phases in itertools.product(*(range(0,60,60//orders[g]) for g in gens)):
            values,queue = {0:0},[0]
            valid = True
            for h in queue:
                for g,v in zip(gens,phases):
                    u = mul[h][g]
                    expected = (values[h]+v)%60
                    if values.setdefault(u,expected)!=expected:
                        valid = False
                        break
                    if u not in queue:
                        queue.append(u)
                if not valid:
                    break
            if valid:
                coeffs = [sum(chars[h][j]*roots[v] for h,v in values.items())/len(subgroup)
                          for j in range(7)]
                require(all(abs(z-round(z.real))<1e-9 for z in coeffs),"linear character induction")
                tests.add(tuple(round(z.real) for z in coeffs))
    require(len(tests)==43,"distinct monomial characters")
    def short_vectors(slots, budget, prefix=()):
        if not slots:
            yield prefix
            return
        m = math.isqrt(budget)
        for n in range(-m,m+1):
            yield from short_vectors(slots-1,budget-n*n,prefix+(n,))
    negative = []
    for v in short_vectors(7,9):
        degree = sum(i*j for i,j in zip(v,chars[0]))
        if 0<=degree<=3 and sum(i*i for i in v)<=degree**2 and min(v)<0:
            if all(sum(i*j for i,j in zip(v,test))>=0 for test in tests):
                negative.append((degree,v))
    expect = {(3,(1,0,-1,0,0,0,1)),(3,(0,1,0,-1,0,0,1))}
    require(set(negative)==expect,"effectivity obstruction and its sign twist")
    theta = expect.copy().pop()[1]
    require(all(abs(sum(a*b for a,b in zip(theta,c)))<=3 for c in chars), "degree bound")
    return {"subgroups":156,"distinct_induced_characters":43,
            "negative_survivors_at_degree_at_most_three":sorted(negative)}


def ideal_coefficients(limit):
    a = [0]*(limit+1)
    a[1] = 1
    for p in sp.primerange(2,limit+1):
        for factor, _ in F.set_modulus(p).factor_list()[1]:
            norm = p**factor.degree()
            for i in range(1,limit//norm+1):
                a[norm*i] += a[i]
    return [(n,c) for n,c in enumerate(a) if c]


@mp.workdps(48)
def quintic_analytic():
    """Two-contour evaluation of the completed Dedekind zeta using its classical functional equation."""
    limit = 8192
    coeff = ideal_coefficients(limit)
    scale = mp.sqrt(4511)/(2*mp.pi**mp.mpf("2.5"))
    def gamma_factor(s):
        return 2*scale**s*mp.gamma(s/2)**3*mp.gamma(s)
    # Adding the reflected contour leaves the simple pole pair at zero and one.
    # Determine its residue from the supplied three units, then independently test the
    # index at s=5 using the positive Dirichlet series and its elementary divisor bound.
    real = [mp.mpf(str(r)) for r in F.nroots(n=48) if r.is_real]
    reg = abs(mp.det(mp.matrix([[mp.log(abs(r+d)) for d in (0,-1,1)] for r in real])))
    residue = 8*reg
    c,h = 8,mp.mpf("0.25")
    zline, sample = [],[]
    phases = [mp.exp(-1j*h*mp.log(n)) for n,a in coeff]
    terms = [mp.mpc(a)/n**c for n,a in coeff]
    for k in range(225):
        z = c+1j*k*h
        zline.append(z)
        sample.append(gamma_factor(z)*sum(terms)*(h/mp.pi)*(1 if k else mp.mpf(".5")))
        terms = [a*b for a,b in zip(terms,phases)]
    def integral(s):
        # On the critical line or real axis the reflected kernel has real coefficients.
        return sum(mp.re(v*(1/(z-s)+1/(z-(1-s)))) for z,v in zip(zline,sample))
    s = 5
    partial = sum(mp.mpf(a)/n**s for n,a in coeff)
    recovered = (gamma_factor(s)*partial-integral(s))*s*(s-1)
    # a_n <= d_5(n), so sum_{n>B} a_n/n^5 <= zeta(2)^5/B^3.
    err = gamma_factor(s)*s*(s-1)*mp.zeta(2)**5/limit**3
    require(abs(recovered-residue)<err and err<residue/100, "unit subgroup index via positive series")
    def completed(t):
        s = mp.mpf(".5")+1j*t
        return integral(s)-residue/(mp.mpf(".25")+t*t)
    # Fixed grid establishes the indicated sign brackets, not simplicity or exclusion of even zeros.
    brackets = []
    prev = completed(mp.mpf(0))
    for k in range(1,106):
        t = mp.mpf(k)/20
        val = completed(t)
        if val*prev<0:
            brackets.append((t-mp.mpf(".05"),t))
        prev = val
    zeros = []
    for lo,hi in brackets:
        left = completed(lo)
        for _ in range(18):
            mid = (lo+hi)/2
            if completed(mid)*left<=0:
                hi=mid
            else:
                lo=mid
        zeros.append(float((lo+hi)/2))
    require(len(zeros)==3,"critical-line sign brackets")
    for z,printed in zip(zeros,(3.095928,3.983917,5.182440)):
        require(abs(z-printed)<1.1e-6,"critical-line ordinate")
    first_riemann = mp.im(mp.zetazero(1))
    hardy = []
    for delta in [mp.mpf("-.05"),mp.mpf(0),mp.mpf(".05")]:
        t = first_riemann+delta
        hardy.append(float(completed(t)/abs(gamma_factor(mp.mpf(".5")+1j*t))))
    require(abs(hardy[1])<2e-12 and .47<hardy[0]<.49 and -.49<hardy[2]<-.47,
            "quintic Hardy values around the first Riemann zero")
    return {"sign_bracket_roots":zeros,"completed_residue":float(residue),
            "residue_from_positive_series":float(recovered),
            "positive_series_tail_bound_on_completed_residue":float(err),
            "Hardy_values_below_at_above_first_Riemann_zero":hardy,
            "index_test":"numerical contour plus exact class number and divisor bound"}


STAGES = {"probe":probe, "torus":torus, "elliptic":elliptic,
          "quintic":quintic, "characters":character_cone, "analytic":quintic_analytic}


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage",choices=["all",*STAGES],default="all")
    parser.add_argument("--candidate-dir",type=Path,help="verify the seven fixed input byte strings")
    parser.add_argument("--checkpoint",type=Path,help="durable results, written after each passing stage")
    parser.add_argument("--resume",action="store_true",help="reuse a matching checkpoint")
    args = parser.parse_args()
    if args.resume and not args.checkpoint:
        parser.error("--resume requires --checkpoint")
    start = time.monotonic()
    if args.candidate_dir:
        for name,digest in INPUTS.items():
            require(sha((args.candidate_dir/(name+".md")).read_bytes())==digest,"input custody "+name)
    identity = {"version":1, "verifier_sha256":sha(Path(__file__).read_bytes()), "inputs":INPUTS}
    def timeout(_signum,_frame):
        raise TimeoutError("stage exceeded 15 seconds")
    signal.signal(signal.SIGALRM,timeout)
    with tempfile.TemporaryDirectory() as scratch:
        checkpoint = args.checkpoint or Path(scratch)/"checkpoint.json"
        completed = {}
        if args.resume:
            saved = json.loads(checkpoint.read_bytes())
            body = saved["payload"]
            require(sha(canonical(body))==saved["sha256"] and body["identity"]==identity,
                    "checkpoint integrity or identity")
            completed = body["completed"]
            require(set(completed)<=set(STAGES), "unknown checkpoint stage")
        elif checkpoint.exists():
            raise ValueError("checkpoint already exists; supply --resume or use a new one")
        for name,stage in STAGES.items():
            if args.stage not in ("all",name):
                continue
            if name in completed:
                print(name, "RESUMED")
                continue
            before = time.monotonic()
            signal.alarm(15)
            try:
                result = stage()
                completed[name] = {"result":result,"seconds":round(time.monotonic()-before,6)}
                payload = {"identity":identity,"completed":completed}
                # Normalize integer dictionary keys before hashing, as JSON reads them back as strings.
                payload = json.loads(json.dumps(payload))
                envelope = {"payload":payload,"sha256":sha(canonical(payload))}
                with tempfile.TemporaryDirectory(dir=checkpoint.parent) as staging:
                    pending = Path(staging)/"next.json"
                    pending.write_bytes(canonical(envelope))
                    pending.replace(checkpoint)
            finally:
                signal.alarm(0)
            print(name, "PASS", f"{completed[name]['seconds']:.6f}s", flush=True)
    elapsed = time.monotonic()-start
    require(elapsed<15,"total runtime exceeded 15 seconds")
    print("PASS",f"{elapsed:.6f}s")


if __name__ == "__main__":
    run()
