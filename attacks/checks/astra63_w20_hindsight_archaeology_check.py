#!/usr/bin/env python3
"""Finite exact controls for the hindsight calculations. Standard library.
Run with python3 -B. Nothing is read or written. No floating-point verdicts.
The general proofs, analytic hypotheses and archive boundaries are in the report.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, lcm, prod

counts = Counter()
rejected = []


def verify(ok, why):
    if not ok:
        raise ArithmeticError(why)


def mut(label, f):
    try:
        f()
    except ArithmeticError as err:
        verify(str(err) in counts, "mutation failed outside a tested invariant")
        rejected.append((label, str(err)))
        return
    raise RuntimeError("survived " + label)


def chk(x, tag):
    verify(x, tag)
    counts[tag] += 1


def vp(x, p):
    verify(x != 0, "valuation of zero")
    a = 0
    while x % p == 0:
        x //= p
        a += 1
    return a


def det(rows):
    t = [list(a) for a in rows]
    den = sign = 1
    for j in range(len(t)-1):
        k = next((k for k in range(j, len(t)) if t[k][j]), None)
        if k is None:
            return 0
        if j != k:
            t[j], t[k] = t[k], t[j]
            sign *= -1
        for i in range(j+1, len(t)):
            for h in range(j+1, len(t)):
                num = t[i][h]*t[j][j] - t[i][j]*t[j][h]
                verify(num % den == 0, "Bareiss exact division")
                t[i][h] = num // den
        den = t[j][j]
    return sign*t[-1][-1]


def slope(change="", n=160):
    # Coefficients from the differential equation, independently of the quotient.
    s = [F(0)]
    for k in range(n):
        b = sum(s[j]*s[k-j] for j in range(k+1))
        c = 2*(k-1)*s[k-1] if k >= 2 else 0
        s.append((c-b-(k == 0)-(2*s[k-1] if k else 0))/(2*(k+1)))
    f = [F(1)] + [F(0)]*n
    for k in range(2, n+1, 2):
        f[k] = f[k-2]*F((2*k-3 + (change == "period"))**2, 4*k*(k-1))
    den = 1
    ps = [p for p in range(3, n+2, 2) if all(p % d for d in range(2, isqrt(p)+1))]
    for k in range(1, n+1):
        lhs = sum(s[j]*f[k-j] for j in range(1, k+1))
        rhs = 2*(k+1)*f[k+1] - (2*k-1)*f[k-1] if k < n else None
        if rhs is not None:
            chk(lhs == rhs, "period-ode")
        den = lcm(den, s[k].denominator)
        for p in ps:
            inert = p % 4 == (1 if change == "split" else 3)
            exponent = (k+(change != "shift"))//(p+(change != "length")) if inert else 0
            chk(vp(den, p) == exponent, "slope-lcm")
        chk(vp(den, 2) <= 2*(k+1), "dyadic")


def jets(drop=False, factor=4):
    # On the smooth Fermat quintic the canonical sections are plane quadrics.
    mons = [(i, j) for i in range(5) for j in range(5-i)]
    U = [{(2, 0): 1, (0, 0): -1}, {(0, 2): 1, (0, 0): -1}]
    U += [{e: 1} for e in [(1, 1), (1, 0), (0, 1)]]
    if drop:
        U[0] = U[1]
    rows = []
    for i in range(5):
        for j in range(i, 5):
            c = Counter()
            for (a, b), x in U[i].items():
                for (d, e), y in U[j].items():
                    c[a+d, b+e] += x*y
            rows.append([c[m] for m in mons])
    chk(det(rows) != 0, "quadrics")
    for g in range(3, 44):
        # Degree of pullback of an equation for nu_2(C) from original sections.
        chk(factor*(2*g-2)+1 > 2*2*(2*g-2), "jets-degree")


def circuit(mode=""):
    for a in range(1, 29):
        for b in range(1, 26):
            if gcd(a, b) > 1:
                continue
            c = a+b
            for u,v in ((a,b),(b,a),(a,-c),(b,-c)):
                w = u+v
                z = [u*u, u*v, v*w]
                h = max(map(abs, z))
                vals = z+[sum(z)]
                chk(vals[3] == w*w and gcd(*vals) == 1, "primitive-circuit")
                for S in [(2,), (3, 7), (2, 3, 5, 7, 11, 13)]:
                    left = F(abs(prod(z)), h**3)
                    for p in S:
                        exps = sorted(vp(t, p) for t in vals)
                        left /= p**sum(exps[:3] if mode == "omit" else exps[1:])
                    def part(t):
                        return abs(t)//prod(p**vp(t, p) for p in S)
                    miss = part(u)**3*part(v)**(3 if mode == "b" else 2)*part(w)**3
                    chk(left == F(miss, h**3*w*w), "circuit-pricing")
                chk(min(max(abs(u),abs(v)),max(abs(v),abs(w))) >= F(c,2)
                    or abs(w)*2 < c, "normal-edges")
            U,V,W = sorted((a,b,c))
            chk((U**3*V**3*W**2)**3 <= (U*V*W)**(8-(mode == "profile")),
                "symmetric-price")
    for u,v,w in product(range(-4,5), repeat=3):
        if not (u or v or w):
            continue
        for a,b in [(2,3),(3,-5),(4,5),(5,3)]:
            if u*a*a+v*a*b+w*b*(a+b) == 0:
                chk(u % b == w % a == 0, "normal-divisibility")


def periods(mode=""):
    for r in range(1, 5):
        ps = [7, 13, 19, 31][:r]
        if mode == "repeat" and r == 2:
            ps[1] = ps[0]
        rad = [prod(p for j,p in enumerate(ps) if m >> j & 1) for m in range(1 << r)]
        chk(len(set(rad)) == (1 << r), "squareclasses")
        for i,p in enumerate(ps):
            for j,x in enumerate(rad):
                y = rad[j ^ (1 << i)]
                q = (1 if mode == "field" else p) if x % p == 0 else 1
                chk(y*q*q == p*x, "radical-action")
    for p,h in product([3,5,7,11,13,19,29], range(1,8)):
        # Unscaled Gram of (p+1) times each projected slot.
        a,b = (p*(p+1))**h, ((1 if mode == "sign" else -1)*(p+1))**h
        chk(a-b > 0 and (a+p*b == 0 if h == 1 else a+p*b > 0), "slot-gram")


def windows(mode=""):
    # Discrete character orthogonality. Nonzero offsets divisible by the
    # sample length are exactly the aliases, with strictly positive weights.
    for length in [5, 7, 13, 17]:
        x = [1+i*(length-i) for i in range(length)]
        M = length-(mode == "alias")
        energy = sum(a*b for i,a in enumerate(x) for j,b in enumerate(x) if (i-j)%M == 0)
        chk(energy == sum(a*a for a in x), "sampling")
    for b,m in product(range(1,16), range(-8,9)):
        j = ((b-m)**2-(b+m)**2)*(-1 if mode == "swap" else 1)
        chk(max(0,j) == 4*b*max(0,-m), "signed-window")
    for spin in range(0,18,2):
        for d in range(spin//2+1):
            for R in range(6):
                a,c = spin//2-d,-d
                val = R+2*a+4*c+2*d
                j = ((3 if mode == "spin" else 4)*d)**2-(R+spin)**2
                chk((j > 0) == (val < 0), "spin-73")
    # Ind(lambda - lambda^2) on the 5-cycle, in Q[z]/Phi_5.
    left = [0,1,-1,-1,1] if mode != "bare" else [1,1,0,0,1]
    chk(sum(left) == 0 and left[2] == -1, "theta-restriction")
    # Exact central samples as squared-amplitude differences.
    for m,ref,want in [(-2,2,4),(-1,5,5),(1,5,0)]:
        gain = (ref-m)**2-(ref+m)**2
        chk(max(0,gain) == 4*want, "sample-price")
    lo,hi = F(8316528,10**7),F(8316530,10**7)
    t = F(26096,800000)
    for n in (7,8):
        a = 3-F(12,5)*sum((-t)**j/factorial(j) for j in range(n+1))
        length = (a-F(1,2))/(3 if mode == "length" else 2)
        beta = 1-3*(1+a)/(2*(10-length+3*(1+a)))
        chk(lo < beta < hi and F(10,3)+F(25,4)+5*length/3 < 10-length,
            "moment-price")
        chk((10-length)/(6*F(295,1000)) > F(559,100) and
            (1+a)/(2*F(205,1000)) < F(410,100), "wall-795")


def expo(x, steps=38):
    # Rational lower/upper enclosure for exp(x), x >= 0.
    verify(0 <= x < steps, "range")
    low = sum(x**i/F(factorial(i)) for i in range(steps))
    return low, low+x**steps/factorial(steps)/(1-x/(steps+1))


def elliptic(mode=""):
    plo,phi = F(333,106),F(355,113)
    y0 = F(866,1000)
    chk(y0*y0 < F(3,4) and expo(2*plo*y0)[0] > 230 and expo(2*plo)[0] > 500,
        "nome")
    fee = F(0) if mode == "fee" else F(1,50)
    for y in (y0, F(1)):
        rhs = F(3,4)+phi*y/6+F(460,229**2)-fee
        chk(4*plo*y > expo(2*rhs)[1], "disk-endpoints")
    chk(F(240,500-16)<F(1,2) and (4*plo)**2 > 2*expo(F(3))[1],
        "E4")
    for n in range(2,25):
        pts = [F(i,n) for i in range(n)]
        for u in [pts, [F(0)]*n, sorted(F(i*i%29,29) for i in range(n))]:
            B = sum((x-y)**2-abs(x-y)+F(1,6) for x in u for y in u)
            d = [x-F(i,n) for i,x in enumerate(u)]
            bonus = F(1,5) if mode == "Bernoulli" else F(1,6)
            chk(B == bonus+2*n*sum(x*x for x in d)-2*sum(d)**2, "bernoulli")
        chk(sum((x-y)**2 for x in range(n) for y in range(n))
            == F(n*n*(n*n-1), 5 if mode == "variance" else 6), "variance")
    for eta in [F(1,3), F(1)]:
        c = F(1,4) if mode == "height" else F(1,5)
        chk(expo(F(7,10))[0] > 2 and (eta-F(1,12)-F(37,600))/4 >= c*eta**3,
            "height-floor")
    for k in range(1,90):
        # eta < 1/3, A=1+ceil(1/(3 eta)), check the worst endpoints.
        n = k+2
        chk(n <= 3*k and n+1 <= 4*k, "height-rounding")
    for n in range(3,11):
        pairs = {(i,j) for i,j in product(range(n),repeat=2) if i != j}
        orbit_one = {(i,(i+1)%n) for i in range(n)}
        chk(len(pairs) == len(orbit_one)*(1 if mode=="pairs" else n-1), "pair-action")
    for sizes in [(1,1,1,1), (2,1,1), (2,2), (4,)]:
        # One inertia orbit contributes ALL distinct colliding pairs.
        hit = sum(comb(b,2) for b in sizes)
        labels = [i for i,b in enumerate(sizes) for _ in range(b)]
        chk(sum(i == j for i,j in combinations(labels,2)) == hit, "inertia-orbits")


def b5(mode=""):
    p = 29
    w = 10
    chk((w*w+1727)%p == 0 and pow(-1,14,p)==1, "split-branch")
    a = -pow(48,-1,p)%p
    pts = [(1,2),(7,4)]
    out = []
    for x,y in pts:
        chk((x**3+a*x-y*y)%p == 0, "node-curve")
        dup = ((3*x*x+a)**2*pow(4*y*y,-1,p)-2*x)%p
        other = ((x**2-a)**2*pow(4*(x**3+a*x),-1,p))%p
        chk(dup == other, "doubling")
        out.append(dup)
    for offset,want in [(0,15),(pow(12,-1,p),25)]:
        d = ((1-offset)*(out[1]-offset)-(7-offset)*(out[0]-offset))%p
        chk(d == (0 if mode == "cancel" else want), "two-multiple")
    for k in range(1,11):
        # One branch has a pole of order 2k, the other is integral.
        chk(2*k <= (2 if mode == "weight" else 4)*F(k,2), "trace-cost")
    for a0 in [1,2,5,9,21,81]:
        for q in range(a0+1,2*a0):
            val = (1728*a0-1)**2+1728*q
            chk((1728*a0-1)**2 < val < (1728*a0)**2, "norm-window")


def jet_mass(n, dim=2):
    left = n
    cost = j = 0
    while left:
        k = min(left, comb(j+dim-1, dim-1))
        cost += k*j
        left -= k
        j += 1
    return cost


def tree(points, p, mode=""):
    q = p
    mass = 0
    while True:
        cells = Counter(tuple(x % q for x in a) for a in points)
        if max(cells.values()) == 1:
            return mass
        mass += sum(jet_mass(m, 1 if mode == "dimension" else len(points[0]))
                    for m in cells.values())
        q *= p
        if mode == "truncate":
            return mass


def orbit(mode=""):
    for p in (2,3,5,7):
        for n in range(3,11):
            pts = [(p*i,) for i in range(n)]
            vd = sum(vp(x[0]-y[0],p) for x,y in combinations(pts,2))
            chk(tree(pts,p,mode if mode=="truncate" else "") == vd, "vandermonde")
        for h in range(2,6):
            exps = [(i,j) for i in range(h) for j in range(h-i)]
            for scale in [1,p,p*p]:
                pts = [(scale*i,scale*j) for i,j in exps]
                rows = [[x**i*y**j for i,j in exps] for x,y in pts]
                actual = vp(det(rows), p)
                exact = sum(vp(factorial(i)*factorial(j)*scale**(i+j),p) for i,j in exps)
                chk(actual == exact and tree(pts,p,mode) <= actual, "surface-tree")
                if p >= h:
                    chk(tree(pts,p) == actual, "surface-sharp")
    for n in range(1,1400):
        d = jet_mass(n)
        chk(9*(d+n)**2 >= (9 if mode == "lead" else 8)*n**3, "jet-asymptotic")
    for x,y in [(F(0),F(0)),(F(1,2),0),(0,F(1,3))]:
        # Matrix of h on the reduced order basis by rational quaternion products.
        def mul(u,v):
            a,b,c,d = u
            e,f,g,h = v
            return (a*e-b*f+3*c*g+3*d*h,a*f+b*e-3*c*h+3*d*g,
                    a*g+c*e-b*h+d*f,a*h+d*e+b*g-c*f)
        def star(u):
            a,b,c,d = u
            return (a,-2*b+3*c,-b+2*c,d)
        S = (1,x,x,y)
        basis = [(2,0,0,0),(0,2,0,0),(1,1,1,1),(-1,1,1,-1)]
        gram = [[mul(S,mul(star(u),v))[0] for v in basis] for u in basis]
        chk(all(int(z) == z for row in gram for z in row), "integral-gram")
        r = F(det([[int(z) for z in row] for row in gram]),4**4)
        chk((9 if mode == "pairing" else F(9,16)) <= r <= F(9,4)
            and r == F(9,4)*(1-2*x*x-3*y*y)**2, "orbit-regulator")
    # Height budget C*n*R^(1/4)/pi for differences. A diameter-2r ball
    # then has (volume/covolume) / n^2 = C^2/32.
    for c in (F(8),F(8)+F(1,10000)):
        ratio = (c-(mode=="volume"))**2/32
        chk((ratio == 2 if c == 8 else ratio > 2), "ball-cost")
    chk(F(8,3)*F(1,4) <= F(9,10)-F(2880,2**14), "orbit-rounding")
    chk(F(8,3)*F(1,6) <= F(94,100)-F(1,4)-F(2880,2**14), "orbit-rounding")


def mixed(mode=""):
    # Integral left and right orbits of E12 under lower unipotents.
    for p,t in product((2,3,5,7),(1,2,3)):
        h = p**t
        cols = [[h*j,1,h*h*i*j,h*i] for i,j in product((0,1),repeat=2)]
        if mode == "diagonal":
            cols[1] = cols[2]
        chk(abs(det(cols)) == h**4, "independent-translates")
        # When b=1 the torus injects into the reverse kernel. A subgroup
        # <(a,1)> has trivial intersection with the first coordinate.
        for a in range(0,min(h,7)):
            for k in range(h):
                second = k*(p if mode == "kernel" else 1)%h
                chk((second == 0) == (k == 0), "cyclic-projection")
    for p,q in product([3,5,7],[11,13,17]):
        # A later row may still carry the previous lcm.
        n1,n2 = p*p,q
        row2 = n2 if mode=="forget" else n2*n1
        chk(row2%(n1*n2) == 0, "ordered-row")
    for G,T in product([F(j,10) for j in range(10,45)],range(1,101)):
        B = int((7 if mode=="floor" else 8)*G)+1
        chk(isqrt(B*T)**2 >= 4*G*T, "packing")


def good_primes(mode=""):
    # Compute every point order on small reductions, including the quadratic
    # twists. The selected point must have maximal order in the chosen group.
    by_multiplier = {}
    for p in range(5, 86, 2):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        nonsquare = next(i for i in range(2,p) if pow(i,(p-1)//2,p) == p-1)
        for A,B in ((1,0),(1,1),(-1,1)):
            if (4*A**3+27*B**2)%p == 0:
                continue
            for d in [1,nonsquare]:
                a,b = A*d*d%p,B*d**3%p
                pts = [(x,y) for x,y in product(range(p),repeat=2)
                       if (y*y-x**3-a*x-b)%p == 0]
                size = len(pts)+1

                def order(x,y):
                    u,v = x,y
                    for k in range(2,size+1):
                        if u == x:
                            if (v+y)%p == 0:
                                return k
                            lam = (3*x*x+a)*pow(2*y,-1,p)%p
                        else:
                            lam = (v-y)*pow(u-x,-1,p)%p
                        u = (lam*lam-x-u)%p
                        v = (lam*(x-u)-y)%p
                    raise ArithmeticError("point order")

                orders = [order(x,y) for x,y in pts]
                n = min(orders) if mode == "arbitrary" else max(orders)
                h = size//n
                chk(size == h*n and n%h == 0 and (p-1)%h == 0, "exponent-group")
                chk((p-1-n*h)**2 <= 4*n*h, "hasse-inverted")
                for k in (1,2,6):
                    m = n*k+(mode == "miss")
                    chk(m%n == 0, "multiple-support")
                    by_multiplier.setdefault(m,set()).add(p)
    for m,ps in by_multiplier.items():
        tau = sum(m%i == 0 for i in range(1,m+1))
        chk(len(ps)**2 <= 25*m*tau**4, "support-price")


def Fg(a,s):
    return 2*a-3*s if 3*s <= a else a*a/(3*s)


def bridge(mode=""):
    for a in (1,2):
        for t in range(2,5):
            # Enumerate contact rows, with zero valuation meaning absent.
            for row in product([0,1,2,5,11],repeat=t):
                if not sum(row):
                    continue
                chk(sum(F(1,x) for x in row if x) <= t-1+F(t,sum(row)), "reciprocal-row")
        for M in [5, 31, 10000]:
            t = 2
            d = 3*a
            # t=2 equality limit when 3a is even.
            s1 = F(d//2)+F(d-d//2,M)
            s2 = F(d-d//2)+F(d//2,M)
            ratio = Fg(a,F(d,M+1))/(Fg(a,s1)+Fg(a,s2))
            chk(ratio <= F(4 if mode == "ratio" else 9,1 if mode == "ratio" else 2),
                "crossing-ratio")
        for t,e in product(range(2,26), range(1,6)):
            for s in [F(0),F(1,50), F(a,3*e),F(a,2),F(3*a)]:
                ub = 3*a*(t-1)+t*s
                chk(3*ub*e*Fg(a,e*s) <= 18*e*(t-1)*a*a, "ramification")
    for E in range(1,200):
        t = 18*E-(2 if mode == "cutoff" else 1)
        chk(t*t >= 18*E*(t-1), "cutoff")
    chk(Fg(1,F(1,3))-2*Fg(1,F(6,5)) == F(4,9), "old-crossing")


def main():
    jobs = ((slope, ("period","split","shift","length")),
            (jets, (True,)), (circuit, ("omit","b","profile")),
            (periods, ("repeat","field","sign")),
            (windows, ("alias","swap","spin","bare","length")),
            (elliptic, ("fee","Bernoulli","variance","height","pairs")),
            (b5, ("cancel","weight")), (orbit, ("dimension","truncate","lead","pairing","volume")),
            (mixed, ("diagonal","kernel","forget","floor")),
            (good_primes, ("arbitrary","miss")),
            (bridge, ("ratio","cutoff")))
    for job,_ in jobs:
        job()
    baseline = counts.copy()
    for job,changes in jobs:
        for change in changes:
            mut(job.__name__+"/"+str(change), lambda: job(change))
    mut("jets/degree",lambda: jets(factor=3))
    print("baseline", sum(baseline.values()), dict(sorted(baseline.items())))
    for label,why in rejected:
        print("REJECT",label,"by",why)
    print("PASS",len(rejected),"mutations rejected, finite controls only")


if __name__ == "__main__":
    main()
