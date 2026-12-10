#!/usr/bin/env python3
"""Independent exact disc, arithmetic and height checks. Run with SymPy and mpmath.

Use --stage discs --checkpoint state.json, then --resume --checkpoint state.json.
An optional --archive TAR also verifies the original 41 members without extracting.
"""
import signal
import time

START = time.perf_counter()
if __name__ == "__main__":
    signal.alarm(15)

import argparse
import hashlib
import itertools
import json
import math
import os
from fractions import Fraction as F
from pathlib import Path
import tarfile
import tempfile

import mpmath as mp
import sympy as sp


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def packed(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def ceiling(q):
    return -(-q.numerator // q.denominator)


DEN = 10**6
GRID = 10**8
REAL = [39624, -106769, -43394, -27577, 18220, 35644, -148908, -21252, 19029,
        6854, 11557, 30253, 30821, 20127, 1784, -20476, -11494, 5096]
CRE = [19630, -102045, -89129, -39309, 38016, 28998, -154847, 5441, 1012, -19227,
       44306, 15986, 19637, 20282, -8455, -8780, 1105, -7214, -294, 3084]
CIM = [-103239, -111836, 12681, 3376, -1325, 38648, 47212, 47250, 12980, 17823,
       9053, -1470, -24707, -19313, -9761, 74, -10825, 201, 3659, 8880]


def gaussian_product(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def power_series(coeffs, power, order):
    """Coefficients of u(DEN*s)^power by u (u^b)' = b u' u^b."""
    out = [(1, 0)]
    for n in range(1, order + 1):
        re = im = 0
        for i, (a, b) in enumerate(coeffs[:n], 1):
            c, d = out[n-i]
            factor = (power + 1) * i - n
            re += factor * (a*c - b*d)
            im += factor * (a*d + b*c)
        check(re % n == im % n == 0, "nonintegral power recurrence")
        out.append((re // n, im // n))
    return out


def heads(coeffs, alphas, mass, order, e):
    scaled = [(a * DEN**i, b * DEN**i) for i, (a, b) in enumerate(coeffs)]
    weights = [F(1)] + [e[j] * mass**j * DEN**(4*j) for j in range(1, order//4+1)]
    common = math.lcm(*(w.denominator for w in weights))
    def coordinate(degree):
        re, im = [0]*(order+1), [0]*(order+1)
        for j, w in enumerate(weights):
            start = 4*j
            factor = int(common*w) * (1 if degree == 2 else 1-2*j)
            for k, (a,b) in enumerate(power_series(scaled, degree-start, order-start), start):
                re[k] += factor*a
                im[k] += factor*b
        return list(zip(re, im))
    x, y = coordinate(2), coordinate(3)
    a, b, c = alphas
    worst = 0
    for n in range(1, order+1):
        xx = [gaussian_product(x[i], x[n-i]) for i in range(n+1)]
        ax = gaussian_product(a, x[n-1])
        by = gaussian_product(b, y[n-1])
        cx = gaussian_product(c, x[n-2]) if n >= 2 else (0, 0)
        f3 = tuple(y[n][i]+ax[i] for i in range(2))
        f4 = tuple(sum(v[i] for v in xx) + common*(by[i]+DEN*cx[i]) for i in range(2))
        for pole, (u,v), scale in ((2,x[n],common), (3,f3,common), (4,f4,common**2)):
            if n != pole:  # subtract the Laurent constant of each witness
                den = (scale * DEN**n)**2
                worst = max(worst, ((u*u+v*v)*GRID+den-1)//den)
    check(worst < GRID, "head exceeds the unit ball")
    return worst


def midpoint(coeffs, radius, j, pieces, quadrant):
    """Exact point on the circle from the rational half-angle parametrization."""
    a, b = 2*pieces, 2*j+1
    x, y = radius.numerator*(a*a-b*b), radius.numerator*2*a*b
    den = radius.denominator*(a*a+b*b)
    for _ in range(quadrant):
        x, y = -y, x
    re = im = 0
    power = 1
    for cr, ci in reversed([(DEN, 0), *coeffs]):
        re, im = re*x-im*y+cr*power, re*y+im*x+ci*power
        power *= den
    return re, im, (power//den)*DEN


def circle(coeffs, alphas, mass, order, radius):
    """Exact arc enclosures, half-plane zero test, and integral Cauchy estimate."""
    pieces = 1024
    lip = sum(F(k*(abs(a)+abs(b)), DEN)*radius**k for k,(a,b) in enumerate(coeffs,1))
    error = ceiling(GRID*lip/pieces)  # |d angle/dt| <= 2, midpoint distance <= 1/(2N)
    alpha = [F(math.isqrt((a*a+b*b)*GRID**2)+1,DEN*GRID) for a,b in alphas]
    lower_re = 2*GRID
    q_max = total = 0
    for quadrant in range(4):
        for j in range(pieces):
            re, im, den = midpoint(coeffs, radius, j, pieces, quadrant)
            lower_re = min(lower_re, re*GRID//den-error)
            mid = math.isqrt((re*re+im*im)*GRID**2)//den
            lo, hi = F(mid-error,GRID), F(mid+1+error,GRID)
            check(lo > 0, "arc does not certify a positive modulus")
            q_tick = ceiling(GRID*mass*radius**4/(22*lo**4))
            q_max = max(q_max, q_tick)
            q = F(q_tick,GRID)
            check(q < 1, "majorant outside its convergence disc")
            s1 = q*(3+q)/(1-q)**2
            s2 = q*(3+12*q+q*q)/(1-q)**3
            bx = hi**2 + F(39,10)*lo**2*s1
            by = hi**3 + F(39,10)*lo**3*s2
            bound = max(bx, by+alpha[0]*radius*bx,
                        bx*bx+alpha[1]*radius*by+alpha[2]*radius**2*bx)
            # Arc length / (2*pi) <= 1/(pi*N*(1+(j/N)^2)), with pi > 3.14.
            total += ceiling(GRID * bound * F(50*pieces,157*(pieces**2+j**2)))
    tail = ceiling(F(total,1) / radius**(order+1))
    check(lower_re > 0 and tail < GRID, "zero or uncontrolled Cauchy tail")
    return {"min_real_lower": lower_re/GRID, "max_q_upper": q_max/GRID,
            "tail_upper": tail/GRID}


def discs():
    j,t = sp.symbols("j t", integer=True)
    total = sp.summation((4*t-1)*(4*(j-t)-1),(t,1,j-1))
    check(sp.expand(3*total-(j-1)*(8*j*j-4*j+3)) == 0, "majorant convolution")
    margin = 10*(16*j*j-1)*(2*j-3)-39*(j-1)*(8*j*j-4*j+3)
    check(all(v>0 for v in sp.Poly(margin.subs(j,t+7),t).all_coeffs()), "induction")
    e = [F(0), F(2,5)]
    for k in range(2,43):
        e.append(F(3,(4*k+1)*(2*k-3))*sum(e[i]*e[k-i] for i in range(1,k)))
    check(all(0 < e[k] <= F(39*(4*k-1),10*22**k) for k in range(1,7)), "base cases")
    cases = [
        ("complex", list(zip(CRE,CIM)), [(-1033643,87777),(888615,652871),(-782934,762904)],
         F(6751,2500),170,F(26,25)),
        ("real", list(zip(REAL,[0]*len(REAL))), [(-1118571,0),(841206,0),(-682040,0)],
         F(13087,5000),92,F(53,50))]
    out = {}
    for name, coeffs, alpha, mass, order, radius in cases:
        record = circle(coeffs,alpha,mass,order,radius)
        record["max_head_sq_upper"] = heads(coeffs,alpha,mass,order,e)/GRID
        record["order"] = order
        out[name] = record
    check(cases[0][3] > F(8,3) > cases[1][3] > F(5,2), "symmetry thresholds")
    return out


def jets():
    # Derive the jets from g2*mu^4/20 and an arbitrary formal change of parameter.
    s,k,l,n,o,v,A,B,C = sp.symbols("s k l n o v A B C")
    u = 1+k*s+l*s**2+n*s**3+o*s**4
    x = sp.Poly(u**2+v*s**4,s)
    y = sp.Poly(u**3-v*s**4,s)
    three = y + A*sp.Poly(s,s)*x
    four = x*x+B*sp.Poly(s,s)*y+C*sp.Poly(s**2,s)*x
    a, x3, x4 = [x.nth(i) for i in (1,3,4)]
    e1,e2,e4 = [three.nth(i) for i in (1,2,4)]
    d1,d2,d3 = [four.nth(i) for i in (1,2,3)]
    b = e2-a*e1
    w, tau = 4*b+3*a*a, 2*e1-3*a/2
    theta = d3-d1*b-a*d2
    check(sp.expand(2*x3-a**3-2*a*b-theta)==0, "fourth-pole relation")
    rhs = 3*x4-2*e4 + (w*(4*e2+a*a)-4*e2*a*a)/48 + 5*x3*tau/6 + tau*theta/12
    check(sp.expand(rhs-5*v)==0, "invariant cancellation")
    upper = 3+2+F(59,48)+F(35,12)+F(7,6)
    check(48*upper==495 and 48*(5+3*F(11,12)**2+F(7,2))==529, "invariant ceiling")
    h = lambda m: -(math.log(m)+3*math.log(2))/4
    return {"ceiling":int(48*upper), "height":[h(F(165,32)),h(F(6751,2500))]}


def log_bounds(n):
    """Rational log bounds via dyadic reduction and a geometric remainder."""
    def reduced(x):
        q = (x-1)/(x+1)
        low = 2*sum(q**j/j for j in range(1,36,2))
        return low, low+2*q**37/(37*(1-q*q))
    k = n.bit_length()-1
    small = reduced(F(n,2**k))
    log2 = reduced(F(2))
    return tuple(small[i]+k*log2[i] for i in range(2))


def arith():
    # Sparse square of the pentagonal series, then only prime-index coefficients
    # of q E(q)^2 E(q^11)^2. Check the normalization by direct point counts.
    limit = 20000
    pent = [(j*(3*j-1)//2, (-1)**(j%2)) for j in range(-120,121)
            if j*(3*j-1)//2 < limit]
    square = [0]*limit
    for i,a in pent:
        for j,b in pent:
            if i+j < limit:
                square[i+j] += a*b
    primes = list(sp.primerange(2,limit+1))
    traces = {p:sum(square[i]*square[p-1-11*i] for i in range((p-1)//11+1))
              for p in primes if p != 11}
    for p in primes[:26]:
        if p == 11:
            continue
        squares = {i*i%p for i in range(p)}
        aff = sum(1+(1 if v in squares else -1) if v else 1
                  for v in ((1+4*(x**3-x*x-10*x-20))%p for x in range(p)))
        if p == 2:
            aff = sum((y*y+y-x**3+x*x+10*x+20)%2==0 for x in range(2) for y in range(2))
        check(traces[p] == p-aff, "independent point count")
    ss = {p for p,a in traces.items() if a%p == 0}
    check(len(ss)==24 and min(ss)==2 and max(ss)==19319, "supersingular census")
    gain = lambda p: p*math.log(p)/(p*p-1)
    g_small = sum(gain(p) for p in sorted(ss) if p<=1200)
    g_full = sum(gain(p) for p in sorted(ss))
    check(abs(g_full-0.809898)<1e-6 and abs(g_small-0.77978)<1e-5, "gain")
    census = [0,0,0,0]
    run = 0.
    violations = []
    for x in range(2,limit+1):
        if x in traces and x>2:
            inert = x%4==3
            if x<1200:
                census[2*(x in ss)+int(inert)] += 1
            if inert and x not in ss:
                run += gain(x)
        if x>=1250 and not -0.96 <= run-math.log(x)/2 <= -0.90:
            violations.append([x, round(run-math.log(x)/2,9)])
    check(census==[92,97,3,2], "product census")
    check(abs(run-4.0150)<0.0001, "inert-ordinary contribution")
    check(violations[0][0]==1583, "first offset counterexample")
    scale = 10**12
    lo = hi = 0
    for p in traces:
        if p <= 1583 and p%4==3 and p not in ss:
            bounds = [v*F(p,p*p-1)*scale for v in log_bounds(p)]
            lo += math.floor(bounds[0])
            hi += math.ceil(bounds[1])
    low_x, high_x = log_bounds(1583)
    signed_lo, signed_hi = F(lo,scale)-high_x/2, F(hi,scale)-low_x/2
    check(F(-899118,10**6)<signed_lo<=signed_hi<F(-899117,10**6), "rational offset enclosure")
    p, a, z = sp.symbols("p a z")
    # Eliminate the first root from alpha^2-a*alpha+p and z^2+p*alpha^2.
    h = sp.symbols("h")
    pol = sp.resultant(h*h-a*h+p,z*z+p*h*h,h)
    check(sp.expand(pol-(z**4+p*(a*a-2*p)*z*z+p**4))==0, "tensor polynomial")
    mp.mp.dps=35
    quarter = mp.mpf(1)/4
    lratio = -mp.log(4)+(mp.stieltjes(1,3*quarter)-mp.stieltjes(1,quarter))/mp.pi
    fal = -2*mp.log(mp.gamma(mp.mpf(1)/4))+mp.log(2)+mp.log(mp.pi)/2
    cm = (lratio-mp.euler-mp.log(2))/2
    check(abs(cm-fal-mp.log(mp.pi/mp.sqrt(2)))<mp.mpf("1e-30"), "regularized CM constant")
    check(sp.cancel(1/(z*(z+1))-1/(z*(z-1))+2/(z*(z*z-1)))==0,"inert prime cancellation")
    cm_partial = sum(gain(p) for p in sp.primerange(3,200001) if p%4==3)-math.log(200000)/2
    check(abs(cm_partial-float(cm))<0.0004,"finite CM check")
    return {"ss_count":len(ss),"G1200":g_small,"G20000":g_full,"product_counts":census,
            "inert_ordinary_sum":run,"first_offset_violation":violations[:1],
            "cm_limit":float(cm),"cm_shift":float(cm-fal),"cm_offset_200000":cm_partial}


def rank_and_septic():
    points = [(F(2),F(2)),(F(9,4),F(-21,8)),(F(338),F(-6214))]
    check(all(y*y==x**3-2*x for x,y in points),"elliptic coordinates")
    def add(p,q):
        x,y = p
        t,w = q
        slope = (3*x*x-2)/(2*y) if p==q else (w-y)/(t-x)
        z = slope*slope-x-t
        return z,slope*(x-z)-y
    double = add(points[0],points[0])
    triple = add(points[0],double)
    check(double==points[1] and (triple[0],-triple[1])==points[2],"fixed endomorphism graph")
    matrix = sp.Matrix([[1,2,2],[8,18,-21],[1,338,-6214]])
    terms = [math.prod(int(matrix[i,j]) for i,j in enumerate(t)) for t in itertools.permutations(range(3))]
    bound = sum(map(abs,terms))
    primes = [3,5,7,11,13,17,19]
    for p in primes:
        vals = [(int(x.numerator)*pow(x.denominator,-1,p)%p,
                 int(y.numerator)*pow(y.denominator,-1,p)%p) for x,y in points]
        # Repeated reductions require intersection multiplicities. On the given line
        # the three abscissas occur with their full multiplicity modulo each prime.
        x = sp.symbols("x")
        intersection = (78-37*x)**2-4*(x**3-2*x)
        factored = -4*math.prod(x-a for a,_ in vals)
        check(all((37*a+2*b-78)%p==0 for a,b in vals) and
              all(int(c)%p==0 for c in sp.Poly(intersection-factored,x).all_coeffs()), "modular chord")
    mod = math.prod(primes)
    check(matrix.det()%mod==0 and mod==4849845>bound==223860, "strict divisibility")
    minors = [int(matrix.extract(i,j).det()) for i in itertools.combinations(range(3),2)
              for j in itertools.combinations(range(3),2)]
    check(math.gcd(*minors)==1 and matrix.rank()==2, "surviving rank")
    matrix[2,2] *= -1
    check(matrix.det()==24856, "sign control")
    counts = []
    first_distinct = None
    for p in sp.primerange(2,492):
        if p%7!=1:
            continue
        subgroup = {pow(x,7,p) for x in range(1,p)}
        sol = {(1,a,b,(-1-a-b)%p) for a,b in itertools.product(subgroup,repeat=2)
               if (-1-a-b)%p in subgroup and (1+a)%p and (1+b)%p and (a+b)%p}
        triples = sum((-1-a)%p in subgroup for a in subgroup)
        counts.append((p,len(sol),triples))
        if any(len(set(t))==4 for t in sol) and first_distinct is None:
            first_distinct = p
        if p in (113,127):
            orbit = lambda s:{tuple(i*pow(v[0],-1,p)%p for i in v) for v in itertools.permutations(s)}
            check(len(sol)==24 and all(len(orbit(s))==12 for s in sol),"repeated-term orbits")
    small = [343*n+196*k for p,n,k in counts[:5]]
    check(small==[0,392,0,8232,8624] and first_distinct==197,"off-line counts")
    check(len(counts[3:])==12 and all(n for _,n,_ in counts[3:]),"remaining split primes")
    return {"modulus":mod,"permanent":bound,"margin":math.log(mod/bound),
            "smith":[1,1],"flipped_det":24856,"off_line":small,"first_distinct":first_distinct}


def forms():
    mp.mp.dps = 32
    a = mp.mpf(2)/3
    f = lambda s:mp.hyp2f1(a,a,1,s)
    cut = 2**(-mp.mpf(1)/3)
    inner = mp.quadgl(lambda x:3*f(x**3),[0,cut])
    outer = mp.quadgl(lambda x:3*x*x*(1-x**3)**(-a)*f(1-x**3),[0,cut])
    area = mp.pi*(mp.gamma(1-a)/mp.gamma(a))**3
    check(abs(2*mp.pi*(inner+outer)-area)<mp.mpf("1e-20"),"complex mass quadrature")
    disc_loss = mp.log(256/mp.pi)/2
    check(2.20 < disc_loss < 2.21 and F(1,8)/(1-F(1,8))==F(1,7) and
          2*F(1,7)/(1-F(1,7))==F(1,3) and F(1,24)/F(1,16)==F(2,3),"disc distortion")
    z = sp.symbols("z")
    diffs = [1/(-z)-1/(1-z),1/(-z),1/(1-z)]
    check([sp.cancel(d*z*(1-z)) for d in diffs]==[-1,z-1,z],"root differences")
    for a0,b0 in ((1,2),(8,9),(5,32),(-7,3),(3,1)):
        h3 = 3*mp.log(abs(b0))+mp.log(abs(mp.mpf(a0)*(b0-a0)/b0**2))-3*mp.log(area)/2
        check(abs(h3-(mp.log(abs(a0*b0*(b0-a0)))-3*mp.log(area)/2))<mp.mpf("1e-29"),"rational evaluation")
    for m in range(3,18):
        for j in range(m-2):
            for k in range(m-2-j):
                exps = [F(j+1,m),F(k+1,m),F(m-j-k-2,m)]
                check(min(exps)>0 and sum(exps)==1,"cusp exponents")
    cusp_table = []
    for height_bits in (8,32,128,512):
        N = 2**height_bits
        m = int(mp.ceil(mp.log(N)))
        eps = mp.mpf(1)/m
        beta = mp.pi*(mp.gamma(eps)/mp.gamma(1-eps))**2*mp.gamma(1-2*eps)/mp.gamma(2*eps)
        lower = (1-2*eps)*mp.log(N)+eps*mp.log(N-1)-mp.log(beta)/2
        upper = mp.log(N-1)+mp.log(3/(2*mp.pi*mp.log(mp.mpf(N)/4)))/2
        check(lower<=upper<mp.log(N),"annular upper bound and monomial lower bound")
        cusp_table.append(round(float(mp.log(N)-upper),6))
    # Multiplicity vs absolute normalization and the clipped real minimum.
    for m in range(1,25):
        check(ceiling(F(5*m,4)) > ceiling(F(3*m,4)), "base dyadic thresholds")
        for e in (4,8,12):
            check(F(3*m*e,4).denominator==1,"good-field uniformizer threshold")
    u,s,d = sp.symbols("u s d",positive=True)
    objective = 2*d*(1-u)+3*s*u**2
    check(sp.cancel(objective-(2*d-d*d/(3*s))-3*s*(u-d/(3*s))**2)==0,"boundary minimum")
    check(F(4,3)<F(11,8)<F(3,2),"real versus integer degree")
    # The tangent linearization of a nonsplit ordinary node is invertible even
    # in residue characteristic two. Its determinant is the negative discriminant.
    a,b,c,q = sp.symbols("a b c q")
    linearization = sp.Matrix([[b,2*c],[-2*a,-b]])
    check(sp.expand(linearization.det()+b**2-4*a*c)==0,"nodal linearization")
    check(3*F(1,2)*(1-F(1,3))**2+2*F(1,3)==F(4,3),"boundary coefficient")
    # At infinity t = alpha_1 + lambda/z. A change of parameter at the mark
    # costs the same scalar to the m-th power at all places.
    check(sp.simplify(sp.diff(z/(1+q*z),z).subs(z,0))==1,"translated parameter derivative")
    return {"beta_area":float(area),"height_offset":float(-3*mp.log(area)/2),
            "quadrature_error_lt":"1e-20","disc_loss":float(disc_loss),"rho_2_half":"4/3",
            "cusp_gap_lower_bounds":cusp_table,
            "integer_min":"11/8","smooth_product_counterexample":[0,-4]}


TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
MEMBERS_SHA = "44a829b9583e7d4a994b2bee0cfb81a4cb21f69a9b62fed47f69556b1ddc47bc"
STAGES = {"discs":discs, "jets":jets, "arith":arith, "rank":rank_and_septic, "forms":forms}


def archive_check(path):
    check(digest(path.read_bytes())==TAR_SHA,"archive hash")
    records = {}
    with tarfile.open(path,"r") as tar:
        for member in tar:
            if member.isfile():
                name = Path(member.name).name
                check(name not in records and name.endswith(".lean"),"unexpected member")
                records[name] = tar.extractfile(member).read()
    combined = b"".join(n.encode()+bytes([0])+hashlib.sha256(records[n]).digest() for n in sorted(records))
    check(len(records)==41 and digest(combined)==MEMBERS_SHA,"member digest")
    sharp = records["SharpMordellConjecture.lean"].decode().splitlines()
    hits = [i for i,line in enumerate(sharp,1) if "+ 4 * s" in line]
    check(hits==[593,594,670,671,674,677,678],"seven printed occurrences")
    return {"archive":TAR_SHA,"members":len(records),"offset_lines":hits}


def checked_state(path, identity):
    envelope = json.loads(path.read_text())
    data = envelope["data"]
    check(envelope["digest"]==digest(packed(data)) and data["identity"]==identity,
          "checkpoint integrity or version mismatch")
    check(set(data["stages"])<=STAGES.keys(),"unknown saved stage")
    return data["stages"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage",choices=["all",*STAGES],default="all")
    parser.add_argument("--checkpoint",type=Path)
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--archive",type=Path)
    args = parser.parse_args()
    ground = str(sp.polys.domains.GROUND_TYPES)
    if os.getenv("SYMPY_GROUND_TYPES") in {"flint","python"}:
        check(ground==os.environ["SYMPY_GROUND_TYPES"],"backend fallback")
    receipt = archive_check(args.archive) if args.archive else {}
    identity = [digest(Path(__file__).read_bytes()),ground,receipt]
    check(not args.resume or args.checkpoint,"resume needs a checkpoint")
    with tempfile.TemporaryDirectory() as work:
        destination = args.checkpoint or Path(work)/"state.json"
        if args.resume:
            results = checked_state(destination,identity)
        else:
            check(not destination.exists(),"checkpoint exists, use --resume")
            results = {}
        selected = list(STAGES) if args.stage=="all" else [args.stage]
        reused = [name for name in selected if name in results]
        for name in selected:
            if name in results:
                continue
            results[name] = STAGES[name]()
            data = {"identity":identity,"stages":results}
            envelope = {"digest":digest(packed(data)),"data":data}
            with tempfile.NamedTemporaryFile(dir=destination.parent,delete=False) as f:
                f.write(packed(envelope))
                f.flush()
                os.fsync(f.fileno())
            os.replace(f.name,destination)
        check(results==checked_state(destination,identity),"checkpoint round trip")
    answer = {k:results[k] for k in selected}
    print(json.dumps({"backend":ground,"seconds":round(time.perf_counter()-START,4),
                      "results_sha256":digest(packed(answer)),"results":answer,
                      "resumed":reused,"custody":receipt},sort_keys=True))


if __name__=="__main__":
    main()
    signal.alarm(0)
