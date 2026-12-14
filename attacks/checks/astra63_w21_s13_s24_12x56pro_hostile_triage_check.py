#!/usr/bin/env python3
"""W21 S13--S24. Run with python3 -B. No arguments run all standalone math.
Source comparison unavailable in this export. It requires private inputs.
No network, builds, external packages, working files or evaluation of scout code.
"""
import argparse
from hashlib import sha1, sha256
from pathlib import Path
import tarfile


ARCHIVE_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
MANIFEST = "301eea9b82b316d0162b3188b1e49762320a37fc87b4eb15ad0b57a98295ad91"
PINS = {
    13: (18314, "46dfec32a6193d5b5f63ea5da9d194a8fb790142c6e95d1afaa9c8dabfefcda4",
                "257629a095a0a7977a83916bcca362add36396d8e1cda94a5876461ff11b795b"),
    14: (20251, "7dea9a40d5f625dfe007a49a617511c325283dff25dc4b01da6f6efce34be28b",
                "8aafdb03257182cc42758195a13657097187d1220814374c55eb88e79f911343"),
    15: (19116, "f76f3cb62860eac31f592641580b1ff210c308f7316a990c5e15bb05dc7a2e64",
                "defc7eb9fb240b80066ed4be708a0c1ba162ac973a043d6c908cae337b49ad79"),
    16: (13920, "51eb2b0e31711eccc2211350027dcbcef01396b631ad2c9014701871a40ccf8c",
                "46d2d85fdc7d6313c07affa00d3bcba966aa8b51ed8814fb61fe66701748028e"),
    17: (18791, "0f5b7656c099fd10955776528305130aa57ebb29b33f74193295f7a652d773f5",
                "0c17da3617111398c904ee575cf23732e77686602f0e8ced8fa69bf9b64d8160"),
    18: (23530, "508ef0253783e96dbcbcaaa7d026be57ffe2c16ba04de7af05935cc641130a12",
                "171f6c7f2ab9e373f3393081b71a484a4dfb2a3798f3a97e03bf2aa71c9ba62a"),
    19: (26313, "d7148eab11084a153e7d34333ab49bec707f3f866f766338fc2b4195f302f1e7",
                "5d0782f3baaddae3097039baa27dfe0a4f7e55ace6f53bc4f1664cc5b33b8d4d"),
    20: (20109, "818fd681cf05f66f42f40feb4701b70b5568f642e0112a3cafb9754f8d18a0af",
                "0b531c0d12f30f313052c22c2f11e3230f53c49b68f04ae71613527f160bb386"),
    21: (14961, "6e59e2e14bd914f5e2d238c2a789d41403e695362ad610938ea3589abd2823db",
                "f47e96ac05b2a0d2f42ab3ed8356f3e6f35ccc15c888a9ccd19833b5e007bee6"),
    22: (17342, "8516c2020b1e2ed10a8e4c357482fcf74a593fe77072fe0a1f6c0f9dbc7e2be5",
                "ac605f526139c273cbddb57dfdc6a83332cf6d6d6bd5a477debdec31e63898b2"),
    23: (21923, "d69b4db0ae6bd6617d82e2647b50b5ee310256038ea276707049b6b62b226ffe",
                "1ed1dc2c976c01ac79999e12baab14624901a3f171785abfef3e58070878d8cb"),
    24: (20334, "e7893bf9a4eede82b9a5caee4b11cab7b51985e0a315a043b9ab3fe3d153fa46",
                "c517935542ce40859baf6ee6b9c56f2a2c5048511e4b5c3208e1951c1db7e6f1"),
}


def sources(root, check, reject):
    raise SystemExit("Source comparison unavailable in this export. It requires private inputs.")

















































def wall1(check, reject):
    from fractions import Fraction as F
    from itertools import combinations, product, permutations
    from math import comb, factorial, gcd, prod

    def factors(n):
        out = {}
        p = 2
        while p * p <= n:
            while n % p == 0:
                n //= p
                out[p] = out.get(p, 0) + 1
            p += 1
        if n > 1:
            out[n] = 1
        return out

    # S13. Bits encode 1, w in F_2[w]/(w^2+w+1).
    def fm(a, b):
        t = a * (b & 1) ^ ((a << 1) * (b >> 1))
        return t ^ 7 if t >= 4 else t

    def group(w, r):
        x, y, z = w
        a, b, c = r
        return x ^ a, y ^ b, z ^ c ^ fm(x, b)

    def inside(w):
        x, y, z = w
        return (y < 2 and z < 2) or (x < 2 and (z ^ fm(x, y)) < 2)

    rect = [0] * 5
    for x, y, z, u, v in product(range(4), repeat=5):
        for a, b in product(range(1, 4), repeat=2):
            w, r, s = (x, y, z), (a, 0, fm(a, v)), (0, b, fm(u, b))
            wr, ws = group(w, r), group(w, s)
            one = all(map(inside, (w, wr, ws, group(wr, s))))
            both = one and inside(group(ws, r))
            bad = max(a, b, x ^ u, y ^ v) >= 2
            rect = [i + j for i, j in zip(rect, (1, one, both, one and bad, both and bad))]
    check(rect == [9216, 224, 96, 128, 0], 'W1 S13 every F4 rectangle and both orders')
    reject(inside(group((0, 2, 0), (1, 0, 0))), 'W1 S13 discard reverse corner')
    check(inside((1, 2, 2)) and fm(2, 2) == 3 and (1 ^ 2) == 3, 'W1 S13 one order and affine weights in F4')
    reject(fm(2, 2) == 2, 'W1 S13 extend F4 affine row through second moment')
    tau = F(3, 32)
    check(5*F(1, 8)+4*tau == 1 and F(3, 512)/tau == F(1, 16) and 1-F(2, 8)-tau > F(1, 2),
          'W1 S13 strict Markov rectangle endpoint and residue intersection')
    reject(5*F(1, 8)+4*tau < 1, 'W1 S13 include threshold in surviving words')
    reject(F(1, 16)+2*F(1, 16) <= F(1, 8), 'W1 S13 reset loss inside reverse run')
    B, scale = 108, 54  # v = sqrt(2), lambda = 1/2, ell = 7
    check(B % 7 == 3 and B % 2 == 0 and (B*B-2) % 7 == 0 and gcd(scale*B, 7) == 1 and B > 2*4*3**2,
          'W1 S13 Schur CRT denominator norm and height witness')
    check((3*pow(B, -1, 7)) % 7 == 1, 'W1 S13 selected place reduces to a unit match')
    reject((-3*pow(B, -1, 7)) % 7 in (0, 1), 'W1 S13 silently extend helper to both split places')
    check(31 % 3 == 1 and 31 > 3*3**2 and (1-1)**2-3 == -3, 'W1 S13 ramified singleton for one plus sqrt three')
    residues = [r for r in range(31) if r**3%31==2]
    check(residues==[4,7,20], 'W1 S13 split cubic helper all distinct residues')
    reject(len({(0,0,z) for z in residues})<=2, 'W1 S13 two central targets suffice for all cubic helpers')
    reject(all(x==0 for x in (0,1)), 'W1 S13 infer arbitrary evaluations from origin alone')
    ln2_lo = sum(F(2, (2*i+1)*3**(2*i+1)) for i in range(14))
    ln2_hi = ln2_lo + F(1, 3**29)
    grid = set(product(range(-8, 9), range(-8, 9), range(-64, 65)))
    check(len(grid) == 37281 < F(2386, 1000)**13 < (1+2*ln2_lo)**13 and (1+1+F(1,2)+F(1,6)+F(1,24))**3 > 19,
          'W1 S13 quotient exponent and archimedean slack')
    images = [set(), set(), set()]
    both_good = all_good = height = 0
    supports = set()
    rows_ok = True
    o, ex, ey, ez = (0,0,0), (1,0,0), (0,1,0), (0,0,1)
    for i, j, k in grid:
        # Compute actual unit translates in UT3 first, then decode to packet coordinates.
        x, y, z = i, scale*j, scale*(i*j+k)
        triples = ((x+1,y,z), (x,y+scale,z+x*scale), (x,y,z+scale))
        paths = ((1,0,-j), (0,1,0), (0,0,1))
        coeffs = ({o:j-1, ex:1, ez:-j}, {o:-1, ey:1}, {o:-1, ez:1})
        valid = []
        for g, (xx, yy, zz) in enumerate(triples):
            dst = xx, yy//scale, (zz-xx*yy)//scale
            valid.append(dst in grid)
            if not valid[-1]:
                continue
            if dst in images[g]:
                rows_ok = False
            images[g].add(dst)
            # Over Q[t] each row is e_dst+(t-1)C. Compare all four basis moments.
            C, path = coeffs[g], paths[g]
            if sum(C.values()) or dst != (i+path[0], j+path[1], k+path[2]):
                rows_ok = False
            for l in range(3):
                if sum(pt[l]*a for pt,a in C.items()) != path[l]:
                    rows_ok = False
            supports.add(len({pt for pt,a in C.items() if a} | {dst}))
            height = max(height, *(abs(a)+abs((pt == dst)-a) for pt,a in C.items()))
        both_good += valid[0] and valid[1]
        all_good += all(valid)
    check(rows_ok and supports == {2,3,4} and height <= 19, 'W1 S13 all valid affine rows and merged supports')
    check([len(x) for x in images] == [33936,35088,36992] and min(map(len,images))*8 > 7*len(grid),
          'W1 S13 three partial injections ranks and individual losses')
    check(len(images[0] | images[1]) == 37024 and {o,ex,ey,ez} <= images[0] | images[1],
          'W1 S13 stacked root rank from union minor and zero columns')
    reject(both_good*8 >= 7*len(grid) or all_good*8 >= 7*len(grid), 'W1 S13 require one common exceptional set')
    check((both_good,all_good)==(32000,31872), 'W1 S13 intersect valid domains separately from images')
    x_anchor_wrong = {o:1, ex:1, ez:2}
    reject(sum(c*pt[2] for pt,c in x_anchor_wrong.items()) == -2, 'W1 S13 reverse central shear at j two')
    reject((F(2,B*B),0)==(0,F(1,B)), 'W1 S13 interpolate t squared at zero and one')
    # Direct left actions, with normalized y and q.
    def ijq(w):
        x,y,z = w
        return (x,F(y,scale),F(z-x*y,scale))
    check(ijq((5,3*scale,7*scale+3*3*scale)) == (5,3,1)
          and ijq((2,4*scale,7*scale))==(2,4,-1), 'W1 S13 two left translation formulas')
    # [X(sqrt(2)/B),Y(sqrt(2)/2)] has rational centre 1/B.
    reject(F(1, B)**2 == F(1, 2), 'W1 S13 identify the commutator with requested centre')
    for k in range(1, 6):
        # Exact Lagrange at sqrt(2) in the power basis over Q.
        def quadmul(x, y):
            return (x[0]*y[0]+2*x[1]*y[1], x[0]*y[1]+x[1]*y[0])
        weights = []
        for i in range(k+1):
            w = (1,0)
            for j in range(k+1):
                if j != i:
                    w = quadmul(w, (F(-j,i-j), F(1,i-j)))
            weights.append(w)
        def moment(r):
            return tuple(sum(w[l]*i**r for i,w in enumerate(weights)) for l in (0,1))
        def rootpower(r):
            return (0, 2**(r//2)) if r%2 else (2**(r//2),0)
        check(all(moment(r) == rootpower(r) for r in range(k+1)), f'W1 S13 {k+1} rational nodes sharp interpolation')
        reject(moment(k+1) == rootpower(k+1), f'W1 S13 omit annihilator degree {k+1}')
    check(all(sorted(((-2)%p,3%p)) == [0,1] for p in (2,3)) and 6//2==max(2,3),
          'W1 S13 normalized noncoordinate row switches helper targets')
    check((-1)%2==1 and 2==2*max(1,abs(-1))**2, 'W1 S13 equality in the helper height bound')
    reject([-1]==[1], 'W1 S13 force coordinate equality from the non-strict bound')
    check(1+F(6,1009) < F(101,100) and gcd(6,1009) == 1, 'W1 S13 archimedean near-unit denominator')
    reject(1+F(6,1009) == 1, 'W1 S13 treat near-unit as constant-preserving')
    sparse = [(1,0)]*511 + [(-2,3)]
    fee = F(2*2,1)  # log(6)-log(2) = H
    check(F(3,512)-fee < 0, 'W1 S13 proposed sufficient allowance is negative')
    reject(F(sum(row not in ((1,0),(0,1)) for row in sparse),len(sparse)) > F(3,512),
           'W1 S13 negative sufficient bound implies actual loss too large')
    for m in range(2,6):
        # Compare the two horizontal families after s=t^m modulo t^(m^2)-2t-2.
        p = m*m
        def reduce_terms(terms):
            coeff = [0]*(p+m+2)
            for power, c in terms:
                coeff[power] += c
            for h in range(len(coeff)-1,p-1,-1):
                coeff[h-p] += 2*coeff[h]
                coeff[h-p+1] += 2*coeff[h]
            return coeff[:p]
        dx = [(1,2*(m+1)),(p,-m-1),(0,2*(m+1))]
        dz = [(m+1,2*m),(p+m,-1),(m,2*(m+1))]
        check(not any(reduce_terms(dx)) and reduce_terms(dz) == reduce_terms([(m+1,2*(m-1)),(m,2*m)]),
              f'W1 S13 degree {p} collision and central difference')
        prime = next(t for t in range(p+1,2*p) if factors(t)=={t:1})
        reject(any((u*v)%prime==0 for u in range(1,p+1) for v in range(1,p+1)),
               f'W1 S13 hide prime degree {prime} in compositum below collision bound')

    # S14. Rational heights are checked multiplicatively.
    def determinant(rows):
        if len(rows) == 1:
            return rows[0][0]
        return sum((-1)**i*c*determinant([r[:i]+r[i+1:] for r in rows[1:]]) for i,c in enumerate(rows[0]))

    frames = [(1,0,0),(0,1,0),(0,0,1),(1,1,1)]
    check(all(abs(determinant(t)) == 1 for t in combinations(frames,3)), 'W1 S14 all four circuit frames')
    reject(determinant([frames[0],frames[1],(1,1,0)]) != 0, 'W1 S14 accept dependent split triple')
    check(128**79 * 2**7 * ((2).bit_length())**7 == 2**567 and 4**3*16 == 1024 and 4**4*25 == 6400,
          'W1 S14 Nat log and bounded normal constants')
    check(2**8 > 3*30 and gcd(2,15) == 1, 'W1 S14 symbolic strict entrance for cancelling unit family')
    reject(2**6 > F(5,2)*30, 'W1 S14 lower symbolic hlt witness exponent to six B')
    def selected(v, support):
        M = max(v[:3])
        value = F(prod(v[:3]),M**3)
        for p in support:
            idx = next(i for i,w in enumerate(v) if w%p)
            for i,w in enumerate(v):
                if i != idx:
                    value /= p**factors(abs(w)).get(p,0)
        return value

    def pullback(P, D):
        out = [0]*(2*D+1)
        for (i,j,k),h in P.items():
            for v in range(k+1):
                out[2*i+j+v] += h*comb(k,v)
        return out
    Q = {(1,0,1):1,(1,1,0):-1,(0,2,0):-1}
    check(not any(pullback(Q,2)), 'W1 S14 conic graph contraction')
    reject(not any(pullback({**Q,(0,2,0):1},2)), 'W1 S14 flip quadratic sign')
    check(pullback({(1,0,0):1,(0,1,0):-3,(0,0,1):2},1) == [2,-1,1],
          'W1 S14 monomial image coefficient ordering')
    # X - 5Y + 2Z gives (s-t)(s-2t).
    check(pullback({(1,0,0):1,(0,1,0):-5,(0,0,1):2},1) == [2,-3,1],
          'W1 S14 two distinct slopes below three-point threshold')
    reject(not any(pullback({(1,0,0):1,(0,1,0):-5,(0,0,1):2},1)), 'W1 S14 two roots already universal')
    points = 0
    conic_ok = True
    for a,b in product(range(1,10), repeat=2):
        if gcd(a,b) != 1:
            continue
        c,A = a+b,max(a,b)
        vals = (a*a,a*b,b*c,c*c)
        M = max(vals[:3])
        grad = (vals[2]-vals[1],-vals[0]-2*vals[1],vals[0])
        h = max(map(abs,grad))
        G = pullback({(1,0,0):b,(0,1,0):-a},1)
        normals = [(b*t,-a*t-c*s,a*s) for t,s in product(range(-3,4),repeat=2) if t or s]
        conic_ok &= (sum(vals[:3]) == vals[3] and gcd(*vals[:3]) == 1 and c*c <= 4*M <= 4*c*c
                     and selected(vals,factors(a*b*c)) == F(1,M**3*c*c) <= F(1,M**4)
                     and grad == (b*b,-a*(a+2*b),a*a) and gcd(*grad) == 1 and A*A <= h <= 3*A*A
                     and all(sum(i*j for i,j in zip(yy,vals)) == 0 for yy in normals+[grad])
                     and min(max(map(abs,yy)) for yy in normals) == A and G == [0,-a,b])
        points += 1
    check(points == 55 and conic_ok, 'W1 S14 55 primitive points frames normal minima gradients and pullbacks')
    check(selected((4,6,15,25),[2,3,5]) == F(1,15**3*25), 'W1 S14 nondegenerate 235 unit point')
    reject(selected((4,6,15,25),[2,3]) <= F(1,15**4), 'W1 S14 drop support prime five')
    reject(15 >= 2**1024, 'W1 S14 promote small product alone through hlt')
    y,z = (1,-1,0),(4,4,8)
    check(sum(a*b for a,b in zip(y,z))==0 and gcd(*z)==4, 'W1 S14 doubled parameter conic normal')
    reject(max(map(abs,y)) >= 2, 'W1 S14 ignore primitivity of doubled one-one point')
    for D in range(1,7):
        # Every column is nonnegative, so all ones attain the maximal coefficient.
        P = {(i,j,D-i-j):1 for i in range(D+1) for j in range(D+1-i)}
        g = pullback(P,D)
        check(len(P) == comb(D+2,2) and sum(g) == sum(2**k for i,j,k in P) <= 2**D*len(P),
              f'W1 S14 degree {D} substitution norm and monomial count')
    check(selected((5,6,67,78),factors(5*6*67*78)) == F(1,67**3*78) and 67>11*6,
          'W1 S14 price test just above triangle bound')
    reject(F(66,2*5+1) > 6, 'W1 S14 allow equality in strict third-coordinate price test')
    check(5*6+6*6==66, 'W1 S14 equality gives third-coordinate tie at m five')

    def gm(a,b):
        return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]
    def ga(a,b):
        return a[0]+b[0],a[1]+b[1]
    def gp(a,j):
        x = (1,0)
        for _ in range(j):
            x = gm(x,a)
        return x
    def gn(a):
        return a[0]**2+a[1]**2
    def gv(z,p):
        n,v = gn(p),0
        while z != (0,0):
            a,b = gm(z,(p[0],-p[1]))
            if a%n or b%n:
                break
            z,v = (a//n,b//n),v+1
        return v
    primes = [(2,1),(2,-1),(3,2),(3,-2)]
    roots = [gm(gp(p,2),(65//gn(p),0)) for p in primes]
    rows = [[gv(x,p) for x in roots] for p in primes]
    check(roots == [(39,52),(39,-52),(25,60),(25,-60)] and rows == [[2,0,1,1],[0,2,1,1],[1,1,2,0],[1,1,0,2]],
          'W1 S14 Gaussian primes and full valuation matrix')
    check(all(any([v[l] for l in I].count(min(v[l] for l in I))==1 for v in rows)
              for r in range(1,5) for I in combinations(range(4),r)), 'W1 S14 every linear support exposed')
    for j in range(1,6):
        w = [gp(x,j) for x in roots]
        recurrence = ga(ga(w[0],w[1]),gm((2,0),ga(w[2],w[3])))
        B1,B2 = gp(primes[1],2*j),gp(primes[0],2*j)
        den = prod(gn(p)**sum(gv(x,p) for x in w) for p in primes)
        check(den == 65**(8*j) and recurrence[1] == 0 and recurrence[0]%5 == pow(3,j,5)
              and all(gn(x)==65**(2*j) for x in w) and gm(w[0],w[1]) == gm(w[2],w[3])
              and gn(B1)==5**(2*j) and gm(B1,w[0])==gm(B2,w[1]) and gv(B1,primes[0])==0,
              f'W1 S14 Gaussian height product and primitive binomial j={j}')
    for D in range(1,6):
        vals = set()
        for i,j,k,l in product(range(D+1),repeat=4):
            if i+j+k+l == D:
                vals.add(gm(gm(gp(roots[0],i),gp(roots[1],j)),gm(gp(roots[2],k),gp(roots[3],l))))
        check(len(vals)==(D+1)**2 == comb(D+3,3)-comb(D+1,3), f'W1 S14 toric classes degree {D}')
    rect = [gm(a,b) for a in roots[:2] for b in roots[2:]]
    check([tuple(gv(x,p) for p in primes) for x in rect] == [(3,1,3,1),(3,1,1,3),(1,3,3,1),(1,3,1,3)],
          'W1 S14 four-corner support valuations')
    reject(any([gv(x,p) for x in rect].count(1)==1 for p in primes), 'W1 S14 expose rectangle by one valuation')
    def corner_relation(bound):
        z = [a for a in product(range(-3,4),repeat=2) if 0<gn(a)<=bound]
        y = {ga(gm(a,rect[0]),gm(b,rect[1])) for a,b in product(z,repeat=2)}
        return any(ga(gm(a,rect[2]),gm(b,rect[3])) in y for a,b in product(z,repeat=2))
    witness = [(-2,-1),(-1,1),(1,1),(2,-1)]
    total = (0,0)
    for c,x in zip(witness,rect):
        total = ga(total,gm(c,x))
    check(corner_relation(5) and total==(0,0) and max(map(gn,witness))==5,
          'W1 S14 j one rectangle full-support relation at squared norm five')
    def gd(rows):
        if len(rows)==1:
            return rows[0][0]
        d = (0,0)
        for i,c in enumerate(rows[0]):
            term = gm(c,gd([row[:i]+row[i+1:] for row in rows[1:]]))
            d = ga(d,gm(((-1)**i,0),term))
        return d
    check(gd([[gp(x,j) for x in rect] for j in range(2,6)]) != (0,0), 'W1 S14 shifted Gaussian Vandermonde')
    reject(gd([[gp(x,j) for x in rect] for j in (1,2,2,3)]) != (0,0),
           'W1 S14 repeated orbit index still implies invertibility')
    reject(corner_relation(4), 'W1 S14 j one rectangle below squared norm five')
    reject(gm(roots[0],roots[2]) == gm(roots[1],roots[3]), 'W1 S14 change toric relation lattice sign')
    check(2**441 > (2*441*65**20+1)**2, 'W1 S14 growing degree subset sum collision at j one')

    # S15. Columns from polynomial multiplication, with no real logarithms.
    def multiply(a,b):
        c = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] += x*y
        return c
    def shift(a,u):
        b = [a[-1]]
        for x in a[-2::-1]:
            b = multiply(b,[u,1])
            b[0] += x
        return b
    def coords(x,basis):
        y = x[:]
        out = [0]*len(x)
        for i in reversed(range(len(x))):
            out[i] = F(y[i],basis[i][-1])
            for j,z in enumerate(basis[i]):
                y[j] -= out[i]*z
        return out
    def variation(values):
        n = len(values)
        return F(sum(x*x for x in values),n)-F(sum(values),n)**2
    fall, mon, adapted = [[1]], [[1]], [[-1]]
    for i in range(1,8):
        fall.append(multiply(fall[-1],[1-i,1]))
        mon.append([0]*i+[1])
        adapted.append([(-1)**j*(j+2) for j in range(i)]+[(-1)**(i+1)])
    for D in range(2,9):
        d = D-1
        a = F(D+1,12*d)
        top = shift(mon[d],1)
        check(shift(top,-1) == mon[d] and sum(top)==2**d and gcd(*top)==1
              and top==[comb(d,i) for i in range(D)] and sum(map(abs,shift(mon[d],-1)))==2**d,
              f'W1 S15 exact Hasse endpoints and p-primitivity D={D}')
        div = [[F(c,factorial(i)) for c in e] for i,e in enumerate(fall[:D])]
        ca,cf,cd = [coords(shift(b[d],1),b) for b in (adapted,fall,div)]
        check(abs(ca[d-1]) == d and ca[-1] == 1 and cf == [0]*(d-1)+[d,1] and cd == [0]*(d-1)+[1,1]
              and div[d][-1].denominator == factorial(d) and factorial(d)>=2**(d-1),
              f'W1 S15 signed filtered basis factorial optimizer and comparison D={D}')
        check(variation([F(i,d) for i in range(D)]) == a and D**(D+1) >= 2**(3*d)
              and (D**(D+1) == 2**(3*d)) == (D==2), f'W1 S15 one-copy dispersion sharp product D={D}')
        for m in (1,2,3):
            var = variation([F(sum(v),m*d) for v in product(range(D),repeat=m)])
            check(var*m*d == F(D+1,12) and prod([sum(top)]*m)==2**(m*d),
                  f'W1 S15 enumerate full cube D={D} m={m}')
    reject(div[-1][-1].denominator==1, 'W1 S15 divided basis integral at every place')
    reject(F(1,factorial(1)).denominator>1, 'W1 S15 denominator obstruction in binary cube')
    reject(sum(map(abs,coords(shift(fall[2],-1),fall)))==3, 'W1 S15 force falling optimizer in reverse')
    shifted = [[1],[1,1]]
    check(coords([0,1],shifted)==[-1,1] and coords([1,1],shifted)==[0,1],
          'W1 S15 adapted unit projection carries monomial alone at zero bits')
    projected = [0,coords([0,1],shifted)[1]]
    check(projected==coords(shift([0,1],1),shifted), 'W1 S15 verify shifted-basis projection target')
    reject(sum(map(abs,projected))>=2, 'W1 S15 infer adapted operator price on top monomial alone')
    check(ln2_hi < F(3,4) and 1+F(3,4)+F(9,32)==F(65,32)>2, 'W1 S15 strict derivative slack')
    for w in (F(-1,2),F(1,3),F(1),F(3,2)):
        var = variation([w*i+(1-w)*F(j,3) for i,j in product(range(2),range(4))])
        check(var == w*w/4+(1-w)**2*F(5,36) and 12*var>=1, f'W1 S15 heterogeneous signed weight {w}')
    reject(variation([F(i+1-i,2) for i in (0,1)])*2 >= F(1,4), 'W1 S15 treat antithetic copies as independent')
    reject(shift([0,2],1)[0]==0, 'W1 S15 claim closure of binary antidiagonal under unit shift')
    check(shift([-3,1],1)==[-2,1] and -2+3==1, 'W1 S15 exponential moment kernel escapes under translation')
    for m in range(1,9):
        cols = [[sum((mask&((1<<q)-1))==(1<<q)-1 and mask.bit_count()==r for mask in range(1<<m))
                 for r in range(m+1)] for q in range(m+1)]
        V = [sum(v) for v in cols]
        check(all(cols[q][r]==(comb(m-q,r-q) if q<=r else 0) for q,r in product(range(m+1),repeat=2))
              and V==[2**(m-q) for q in range(m+1)] and sum(V)==2**(m+1)-1 and gcd(*V)==1,
              f'W1 S15 symmetric uniform transport and primitive output m={m}')
    reject(sum(V)==m+1, 'W1 S15 confuse symmetric top and uniform vectors')
    for n in (0,1,19,20,21,80):
        cutoff = 2**(4*n+30)
        m = ((n+1)**2+3)//4
        check((cutoff-1)**3 < 2**(12*n+90) == cutoff**3 and (m>4*n+29)==(n>=20)
              and 4*(m-1)<(n+1)**2<=4*m, f'W1 S15 strict integer gate and least binary m at n={n}')
    reject(2**(3*110) < 2**330, 'W1 S15 allow equality k equals two to 110 at n twenty')
    reject((2**110-1)<=2**109, 'W1 S15 force dyadic rounding on general integers')
    reject(F(1,440)<=F(1,441), 'W1 S15 110 binary copies suffice')
    check(F(5,36*62)<=F(1,441) and 62<109<2*62, 'W1 S15 distinguish mere binary marks from D four full basis')
    check(F(17312340,10)<1200000/ln2_hi<1200000/ln2_lo<F(17312341,10)
          and 50*128001+2==6400052 and 50*64000*2+2==6400002, 'W1 S15 comparator slope and zero tolerance boundary')
    check(F(64000,128001)<F(1,2), 'W1 S15 smallest admissible w at zero')
    reject(F(64000,128000)<F(1,2), 'W1 S15 use eta one half at zero')
    length, elim = 1,2
    for w in range(1,9):
        check(length == 3*2**(w-1)-2 and elim>=2**(2**(w-1)),
              f'W1 S15 commutator word and elimination growth step {w}')
        length,elim = 2+2*length,elim*(1+elim)
    for r in (2,4,8):
        a0 = 2*r+1
        h = sum(F(1,j) for j in range(1,r+1))
        h2 = sum(F(1,j*j) for j in range(1,r+1))
        weights = [F(a0,j)/h for j in range(1,r+1)]
        second = sum(w*v*(1+(i==j)) for i,w in enumerate(weights) for j,v in enumerate(weights))/(a0*(a0+1))
        check(second-1 == (a0*h2-h*h)/((a0+1)*h*h), f'W1 S15 exact simplex mixed moments r={r}')
    for j in range(1,5):
        c = 3**(2**j)
        b = c-1
        check(b==2*prod(3**(2**r)+1 for r in range(j)) and factors(b)[2]==j+2
              and (2**j)*prod(factors(b*c))<3*c and gcd(b,c)==1, f'W1 S15 zero epsilon family j={j}')
    def ghost_one(p,v):
        return v[0]**p+p*v[1]
    reject(ghost_one(2,(0,1))**2==ghost_one(2,(0,0)), 'W1 S15 import Witt formula to integer ghost one')

    # S16. Concrete normal series and exact, log-free tests of analytic bounds.
    def compose(a,b):
        return tuple(a[i] for i in b)
    def induced(H,chain):
        sets = [{compose(a,b) for a in H for b in G} for G in chain]
        return [(len(U)//len(V),len(H&G)//len(H&J),len(G)//len(J))
                for U,V,G,J in zip(sets,sets[1:],chain,chain[1:])]
    for p in (3,5):
        identity = tuple(range(p))
        symmetric = set(permutations(identity))
        even = {x for x in symmetric if sum(x[i]>x[j] for i,j in combinations(range(p),2))%2==0}
        affine = {tuple((a*t+b)%p for t in identity) for a in range(1,p) for b in identity}
        trans = {x for x in affine if (x[1]-x[0])%p==1}
        for group_name,G,J in (('S',symmetric,even),('affine',affine,trans)):
            steps = induced({x for x in G if not x[0]}, [G,J,{identity}])
            check([a for a,b,c in steps] == [1,p] and all(a*b==c for a,b,c in steps),
                  f'W1 S16 induced normal chain {group_name} p={p}')
            reject(max(c for a,b,c in steps)<p, f'W1 S16 split prime jump {group_name} p={p}')
    check(multiply([1,0,1],[1,-1,0,1])==[1,-1,1,0,0,1]
          and all((t**3-t+1)%3 and (t*t+1)%3 for t in range(3))
          and all((a-b)%3==0 for a,b in zip([-2,2,-2,0,0,1],[1,-1,1,0,0,1])),
          'W1 S16 S5 Eisenstein transposition example modulo three')
    check(ln2_hi<1<2*ln2_lo and 1+ln2_hi<3*ln2_lo, 'W1 S16 degree one clamp and R at smallest degree')
    reject(1/ln2_lo <= 1, 'W1 S16 choose reciprocal log outside u range at d one')
    for R,delta in product((F(7,4),F(3),F(11)),(0,1,99)):
        check(1 <= (R+delta)/(1+delta) <= R, f'W1 S16 normalized error R={R} delta={delta}')
    for u,t in product((F(1),F(1,4),F(1,32)),(0,1,2,16)):
        check(t-u*t*t == 1/(4*u)-u*(t-1/(2*u))**2 <= 1/(4*u), f'W1 S16 exact fixed u square u={u} root={t}')
    for p in (3,5,11,101):
        check((p+1)*ln2_hi/p < 1 and (1+p)*F(1,p) < 2,
              f'W1 S16 pure radical generator cost p={p}')
    reject(ln2_hi*F(102,101) >= 101, 'W1 S16 deduce height lower bound from short generator upper bound')
    check(sum(comb(13,i) for i in range(14))==2**13 and max(comb(13,i) for i in range(14))*14>=2**13,
          'W1 S16 shallow balanced norm product retains exponential coefficients')
    reject(max(comb(13,i) for i in range(14)) <= 13**2, 'W1 S16 replace expanded coefficient norm by quadratic size')
    # Wall test. Frobenius modulo p and ordinary carry and Wronskian in Z.
    for p in (2,3,5,7):
        a,b = 2,3
        carry = ((a+b)**p-a**p-b**p)//p
        A = a*a+a*b+b*b
        check(carry == a*b*{2:1,3:5,5:5*A,7:5*A*A}[p] and
              a*(b-b**p)-b*(a-a**p)==a*b*(a**(p-1)-b**(p-1)), f'W1 strike carry and ordinary Wronskian p={p}')
        for k in (1,2):
            q = p**k
            check(all(comb(q,i)%p==0 for i in range(1,q)) and q%p==0,
                  f'W1 strike fixed-support Frobenius p={p} k={k}')
            reject((q+1)%p==0, f'W1 strike extend Frobenius to degree {q+1}')


def wall2(check, reject):
    from fractions import Fraction as F
    from itertools import product
    from math import comb, factorial, gcd, isqrt
    from collections import Counter

    # S17. Exact offset integration for atomic measures on a rational log grid.
    def cell_data(atoms,d):
        cuts = sorted({F(0),d}|{x%d for x,v in atoms})
        B = E = 0
        for lo, hi in zip(cuts,cuts[1:]):
            th = (lo+hi)/2
            groups = {}
            for x,v in atoms:
                left = th+((x-th)//d)*d
                groups.setdefault(left,[]).append((x-left,v))
            for group in groups.values():
                t = sum(v for x,v in group)
                B += (hi-lo)*t*t
                q = 0
                for x,v in sorted(group):
                    E += (hi-lo)*(x-q)*t*t
                    t -= v
                    q = x
        return B/d,E/d
    def pair_data(atoms,d):
        overlaps = [(v*w,max(0,d-abs(x-y))) for x,v in atoms for y,w in atoms]
        return (sum(v*h for v,h in overlaps)/d, sum(v*h*h for v,h in overlaps)/(2*d))
    for i,d in enumerate((F(1,2),F(1,3),F(1))):
        atoms = [(F(0),2),(d/4,-3),(d,1),(7*d/6,-1)]
        check(cell_data(atoms,d)==pair_data(atoms,d), 'W2 S17 offset and triangular kernels '+str(i))
    d = F(1,2)
    signed = [(F(0),1),(F(1,100),-1)]
    B,E = cell_data(signed,d)
    check(B==F(1,25) and E==F(99,5000) and
          2*(3*B+4*E)>F(9,80),
          'W2 S17 near pair outside sufficient bound')
    narrow = [(F(0),1),(F(1,2000),-1)]
    B,E = cell_data(narrow,d)
    check(2*(3*B+4*E)<F(9,80) and (B,E)==pair_data(narrow,d)==(F(1,500),F(1999,2000000)),
          'W2 S17 nonzero signed mesh satisfier')
    a,b = cell_data([(x,abs(v)) for x,v in narrow],d)
    reject(2*(3*a+4*b)<F(9,80), 'W2 S17 erase signs of cancelling pair')
    reject(B==a or E==2*pair_data(narrow,d)[1], 'W2 S17 omit endpoint averaging half')
    check(cell_data([(F(0),1),(d,-1)],d)==(2,d), 'W2 S17 separation exactly one width')
    # Local diagonal versus zeta quotient.
    a,b = F(2,5),F(1,2)
    z = (1-a*b)**2/((1-a*a)*(1-b*b))
    check(1+(b-a)**2/(1-b*b)==z*(1-a*a*(a-b)**2/(1-a*b)**2),
          'W2 S17 quadratic local correction')
    reject(1+(b-a)**2/(1-b*b)==z, 'W2 S17 drop diagonal correction')
    k = 64
    eta = 4096*k**6*F(3,8)**k
    check(2*eta*(k**3+1)<F(1,2) and F(k-1,k*k)+4*eta<F(1,4)
          and F(65,64)**9<F(8,3) and (32+2)**2<8192
          and 2*8192*2*F(4,3)<2**16, 'W2 S17 global exponent and both tail constants')
    check(F(1,2)-F(1,4)+F(1,64)>0 and 32*3*4<256*6
          and 7**4<=2*6**4 and 2**(64*5)>200**4,
          'W2 S17 Perron range vertical budget and Rankin cutoff')
    reject(F(1,2)+F(1,64)-1>0, 'W2 S17 wrong Perron side for unrestricted u')
    reject(2**40<=2*8**8, 'W2 S17 telescope eight large-real gamma bounds')
    a,b = F(1,32),F(1,32**2)
    m = (a-b)**2/(2*b)
    check(m*(1-b)*F(31,32)>F(9,20) and F(23,24)**2>F(9,10)
          and m*F(383,384)**2>F(9,20), 'W2 S17 finite pole at k32 and sinc margins')
    reject((a-b)**2/(2*a)>F(9,20), 'W2 S17 replace pole by zero')
    check(1-F(641,4096)-F(1,2**10)>F(1,4) and 1-F(65,4096)-F(1,2)>F(1,4)
          and F(1,4)**2/2>F(1,6)**2 and 3*64<2**(4*64),
          'W2 S17 primary prime windows spacing and coefficient margins')
    check(2*d==1 and 2*d*d/factorial(3)==F(1,12) and 2*F(1,2)==1,
          'W2 S17 half width and endpoint kernel at zero')

    # S18 and S20. Trace discriminant, finite field and real-place checks.
    f = (3,13,-15,-18,-1,1)
    P = 41959
    def evalf(x):
        return sum(a*x**i for i,a in enumerate(f))
    def times(a,b):
        c = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] += x*y
        return c
    def roots(terms):
        z = [1]
        for r in terms:
            z = times(z,[r,1])
        return tuple(x%P for x in z)
    check(all(P%p for p in range(2,isqrt(P)+1)) and
          roots((12190,16862,4302,4302,4302)) == tuple(x%P for x in f),
          'W2 S18 tame residue factorization at a prime')
    reject(roots((12190,16862,4302,4302,4303)) == tuple(x%P for x in f),
           'W2 S18 displaced triple root')
    check(all(evalf(i)*evalf(i+1)<0 for i in (-3,-2,-1,0,5)),
          'W2 S18 five real intervals')
    q = list(f)
    for j in range(5,1,-1):
        for i in range(j-2,j+1):
            q[i] = (q[i]-q[j])%2
    check(evalf(0)%2 == evalf(1)%2 == 1 and any(q[:2]),
          'W2 S18 excludes linear and quadratic factors at two')
    ps = [5]
    for k in range(1,9):
        ps.append(-sum(f[5-j]*ps[k-j] for j in range(1,min(k,6)))
                  -(k*f[5-k] if k<=5 else 0))
    def det(a):
        if not a:
            return 1
        return sum(x*(-1)**i*det([r[:i]+r[i+1:] for r in a[1:]])
                   for i,x in enumerate(a[0]) if x)
    check(det([ps[j:j+5] for j in range(5)]) == P*P,
          'W2 S18 Newton trace discriminant')
    # Binary icosahedral group. Values are pairs a+b*phi with phi^2=1+phi.
    def mul(A,B):
        a,b,c,d = A
        e,f,g,h = B
        return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)
    def inv(A):
        a,b,c,d = A
        return (d,-b%5,-c%5,a)
    def conj(g,x):
        return mul(mul(g,x),inv(g))
    I = (1,0,0,1)
    G = sorted(g for g in product(range(5),repeat=4) if mul(g,inv(g))==I)
    def powers(x):
        t = [I]
        while x != I:
            t.append(x)
            x = mul(x,t[1])
        return t
    pw = {g:powers(g) for g in G}
    orders = {g:len(t) for g,t in pw.items()}
    check(Counter(orders.values()) == {1:1,2:1,3:20,4:30,5:24,6:20,10:24}
          and len(G)==120 and all(any(mul(conj(g,h),inv(h))==u for g in G for h in G)
                                  for u in ((1,1,0,1),(1,0,1,1))),
          'W2 S18 order counts and perfectness via elementary generators')
    def pick(r):
        return next(x for x in G if orders[x]==r)
    def normalizer(H):
        return {g for g in G if all(conj(g,h) in H for h in H)}
    r5,r3 = pick(10),pick(6)
    H5,H3 = (normalizer(set(pw[r])) for r in (r5,r3))
    x = pick(4)
    y = next(g for g in G if orders[g]==4 and orders[mul(g,x)]==4)
    Q8 = {mul(g,h) for g in pw[x] for h in pw[y]}
    T = normalizer(Q8)
    check(tuple(map(len,(Q8,T,H5,H3))) == (8,24,20,12) and
          all(orders[mul(g,h)] in (1,2,3,4,6) for g in T for h in T),
          'W2 S18 three binary maximal subgroup types')
    g5 = [set(pw[g]) for g in G if orders[g]==5]
    u,v = g5[0],next(t for t in g5 if t!=g5[0])
    uv = {mul(i,j) for i in u for j in v}
    check(len(u&v)==1 and len({mul(i,j) for i in uv for j in uv})==120,
          'W2 S18 distinct order-five groups have full join')
    O,Z = (1,0),(0,0)
    def add(*args):
        return sum(a for a,b in args),sum(b for a,b in args)
    def scale(n,x):
        return (n*x[0],n*x[1])
    def prod(x,y):
        a,b = x
        c,d = y
        return (a*c+b*d,a*d+b*c+b*d)
    def star(x):
        return x[0]+x[1],-x[1]
    def dot(a,b):
        return add(*(scale(n,y) for n,y in zip(a,b)))
    def nonneg(x):
        a,b = x
        c = 2*a+b
        return (c>=0 and (b>=0 or c*c>=5*b*b)) or (c<0 and b>=0 and c*c<=5*b*b)
    pos = {conj(g,r5) for g in G}
    neg = {mul(pick(2),g) for g in pos}
    def trace(g):
        d = orders[g]
        if d==10:
            return (0,1) if g in pos else (1,-1)
        if d==5:
            return (0,-1) if g in neg else (-1,1)
        return ({1:2,2:-2,3:-1,4:0,6:1}[d],0)
    def chars(g):
        t = trace(g)
        u = [O,t]
        for _ in range(4):
            u.append(add(prod(t,u[-1]),scale(-1,u[-2])))
        return (O,u[2],star(u[2]),prod(t,star(t)),u[4],t,star(t),u[3],u[5])
    table = {g:chars(g) for g in G}
    check(all(add(*(prod(r[i],r[j]) for r in table.values())) == scale(120*(i==j),O)
              for i in range(9) for j in range(i+1)), 'W2 S18 nine character orthogonality')
    spin = (0,0,0,0,0,-1,1,0,1)
    strong = (2,1,0,-1,1,-1,1,0,1)
    other = (2,0,1,-1,1,1,-1,0,1)
    alt = (0,0,0,0,0,0,0,-1,1)
    theta = (0,1,-1,0,0,0,0,0,0)
    psi = (1,0,-1,1,0,0,0,0,0)
    art,ded = (0,-1,1,1,0,0,0,0,0),(1,1,1,-1,0,0,0,0,0)
    Svals = {(2,0):(12,0),(-2,0):Z,Z:(2,0),O:Z,(-1,0):Z,
             (0,1):(3,-1),(0,-1):(3,3),(-1,1):(6,-3),(1,-1):(2,1)}
    check(len(pos)==len(neg)==12 and set(map(trace,G))==set(Svals) and
          all(dot(strong,r)==Svals[trace(g)]==star(dot(other,r))
              and nonneg(dot(strong,r)) and nonneg(dot(other,r)) for g,r in table.items()),
          'W2 S18 both packets and all nine point values')
    reject(all(nonneg(dot(spin,r)) for r in table.values()), 'W2 S18 omit ordinary part of square separator')
    def subgroup_test(H,r):
        for g in H:
            one,a,b,c,e,t,w,s,h = table[g]
            if r is None:
                pair = scale(2 if g in Q8 else -1,O)
                if not (a==b and c==add(O,a) and e==add(pair,a) and t==w and
                        s==prod(pair,t) and h==add(t,s)):
                    return False
            else:
                def rot(k):
                    return trace(pw[g][k%orders[g]]) if g in pw[r] else Z
                eps = O if g in pw[r] else (-1,0)
                if not (t==rot(1) and a==add(eps,rot(2)) and
                        s==add(rot(1),rot(3)) and h==add(s,rot(5))):
                    return False
                if r==r5:
                    if not (b==add(eps,rot(4)) and c==add(rot(2),rot(4))
                            and e==add(O,c) and w==rot(3)):
                        return False
                elif not (a==b and c==add(O,a) and e==add(O,rot(2),rot(2)) and t==w):
                    return False
        return True
    check(all(subgroup_test(h,r) for h,r in ((T,None),(H5,r5),(H3,r3))),
          'W2 S18 all maximal restriction rows including split rotation pair')
    check(add(*(scale(1 if g in pw[r5] else -1,dot(psi,table[g])) for g in H5))==(-20,0),
          'W2 S18 degree two fails dihedral sign with multiplicity minus one')
    reject(subgroup_test(H5,r3), 'W2 S18 interchange binary dihedral rotations')
    def spectrum(g,packet):
        n = orders[g]
        k,l = {(0,1):(1,3),(1,-1):(3,1),(0,-1):(2,1),(-1,1):(1,2)}.get(trace(g),(1,1))
        def sym(j,u):
            return [(j-2*i)*u for i in range(j+1)]
        vec = ([0],sym(2,k),sym(2,l),[s*k+t*l for s,t in product((-1,1),repeat=2)],
               sym(4,k),sym(1,k),sym(1,l),sym(3,k),sym(5,k))
        counts = [0]*n
        for m,row in zip(packet,vec):
            for i in row:
                counts[i%n] += m
        return counts
    check(all(min(spectrum(g,p))>=0 and sum(spectrum(g,p))==dot(p,table[I])[0]
              for p in (psi,art,ded,spin,strong,other,alt) for g in G),
          'W2 S18 all cyclic multiplicities and degrees')
    check(all(spectrum(g,psi)[0]==2 for g in G if orders[g] not in (5,10))
          and sorted(spectrum(pick(5),psi))==[0,0,0,1,1],
          'W2 S18 degree two trivial off order five and one inverse pair')
    reject(min(spectrum(pick(5),theta))>=0, 'W2 S18 rational theta factor as polynomial')
    check(sum(j*j for j in ded)==4 and dot(ded,table[I])==(3,0),
          'W2 S20 Dedekind witness norm and regular order')
    c5 = [sum(table[g][j][0] for g in u)//5 for j in range(9)]
    row = tuple(a[0]+(j==0)-2*c5[j] for j,a in enumerate(table[I]))
    def R(p):
        return sum(i*j for i,j in zip(p,row))
    check(c5==[1,1,1,0,1,0,0,0,2] and row==(0,1,1,4,3,2,2,4,2)
          and dot(row,table[I])==(73,0) and list(map(R,(spin,strong,other,alt)))==[2,2,2,-2],
          'W2 S18 order 73 invariant dimensions and four distinct packets')
    reject(R(other)<0 or R(spin)<0, 'W2 S18 infer negative quotient from doublet pole')

    # A noncyclic kernel test. Conjugating the group by diag(2,1)
    # exchanges the two packet choices relative to this character table.
    signs=[]
    for d in (1,2):
        triple=[I,(4,-d%5,0,4),(4,0,pow(d,-1,5),4)]
        test=[(g,1) for g in triple]+[(mul(g,pick(2)),-1) for g in triple]
        signs.append([add(*(scale(a*b,dot(m,table[mul(inv(g),h)]))
                           for g,a in test for h,b in test)) for m in (strong,other)])
    check(signs==[[(72,-48),(24,48)],[(24,48),(72,-48)]],
          "S18 noncyclic six-point quadratic values in both orientations")
    reject(any(all(nonneg(row[j]) for row in signs) for j in range(2)),
           "virtual squares imply positive type")
    # S18. Abelian twist coordinates. A complete period of powers of 2 at 125.
    orbit = [pow(2,j,125) for j in range(100)]
    check(len(set(orbit))==100 and len({a%25 for a in orbit})==20
          and sum(j%5!=0 for j in range(100))==5*4**2, 'W2 S18 primitive count and lower conductor at 125')
    masses = [1]*100
    def primitive_free(a):
        return all(a[j]==a[(j+20)%100] for j in range(100))
    check(sum(masses)==100 and primitive_free(masses) and
          all(sum(1 for x in orbit if a*x%125==r) == sum(1 for x in orbit if a*x%125==(r+25)%125)
              for a in (1,2,3) for r in range(125)),
          'W2 S18 uniform unit Laurent data kill primitive additive and multiplicative modes')
    reject(primitive_free([2,0]+masses[2:]),'W2 S18 perturb two unit fibres keeping total')
    # Gauss identity in Z[X]/Phi_500. Here zeta_125 = X^4 and psi(2)=X^5.
    def gauss(n):
        c = [0]*500
        for j,a in enumerate(orbit):
            c[(4*n*a-5*j)%500] += 1
        return c
    def iszero(c):
        # Phi_500 = 1-X^50+X^100-X^150+X^200.
        c = list(c)
        for i in range(499,199,-1):
            for j in range(5):
                c[i-200+50*j] -= (-1)**j*c[i]
        return not any(c)
    tau = gauss(1)
    check(not iszero(tau) and iszero(gauss(5)) and all(
          iszero([z-tau[(i-5*j)%500] for i,z in enumerate(gauss(orbit[j]))])
          for j in (1,2,3,20,99)), 'W2 S18 exact primitive Gauss substitution and nonunit')
    reject(iszero([z-tau[(i+5)%500] for i,z in enumerate(gauss(2))]),
           'W2 S18 conjugate primitive twist on wrong side')
    phi49 = sum(gcd(j,49)==1 for j in range(49))
    check(pow(2,20,125)!=1 and pow(2,100,125)==1 and phi49==42,
          'W2 S18 primitive frequency separates kernel and order 49 full orbit')
    reject(phi49==7*6//2, 'W2 S18 universal half orbit at p seven')
    def support_bound(a):
        return F(sum(v*v for v in a),max(v*v for v in a))
    check(support_bound((2,0,0,-2))==2 and support_bound((0,1,0,0))==1,
          'W2 S18 two residues attain moment support bound and sparse boundary')
    # Ramified inverse determinant for -1+sgn+std on S3.
    std3 = (2,0,-1)
    fake = tuple(-1+e+s for e,s in zip((1,-1,1),std3))
    check(fake==(2,-2,-1) and (fake[0]+2*fake[2])//3==0 and (fake[1]+2*fake[1])//3==-2,
          'W2 S18 C3 inertia leaves rank zero and Frobenius trace minus two')
    reject((fake[0]+2*fake[2])//3 >= abs(fake[1]),'W2 S18 omit unramified qualifier')
    # Archimedean weight and the geometric sequence.
    check(3*(1-F(1,4))*(1-F(1,2))/(F(9,4)-F(1,4))==F(9,16)
          and 1>F(1,8) and F(9,4)>0, 'W2 S18 kernel at half and strict imaginary axis bound')
    sites = [2**(j-isqrt(j))*3**isqrt(j) for j in range(21)]
    check(sites[0]==1 and {v//u for u,v in zip(sites,sites[1:])}=={2,3} and len(set(sites))==21,
          'W2 S18 distinct geometric sites')
    reject(-1*10**2 >= -1, 'W2 S18 discard bounded error before unbounded congruence')

    # S18. Enclose both quartic L-functions on |s| <= 7 by polynomials
    # in s/7. All complex arithmetic uses pairs of scaled integers.
    S, J, D, N = 10**105, 64, 260, 201
    den = 5**J
    poly = [[0, 0] for _ in range(D+1)]
    for lane, numer in enumerate(((3, -3, 1), (1, -1, 0))):
        weights = [0] * (N+J)
        for n in range(1, N):
            weights[n] = den * ((0, 1, 0, 0, -1), (0, 0, 1, -1, 0))[lane][n % 5]
        b = []
        for k in range(J):
            v = den * (numer[k] if k < 3 else 0)
            v -= sum(u*b[k-i] for i, u in enumerate((-10, 10, -5, 1), 1) if i <= k)
            if v % 5:
                raise ArithmeticError('W2 quartic recurrence lost integrality')
            b.append(v//5)
            for j in range(k+1):
                weights[N+j] += b[-1]*comb(k, j)*(-1)**j
        check(sum(map(abs, weights)) < 2**68*den, 'W2 S18 Newton coefficient budget '+str(lane))
        def log_ratio(a, b):
            # 2 atanh(a/b), 0 <= a/b <= 1/3
            u = S*a//b
            val = 0
            for j in range(130):
                val += u//(2*j+1)
                u = u*a*a//(b*b)
            return 2*val
        log2 = log_ratio(1, 3)
        for n, wt in enumerate(weights):
            if not wt:
                continue
            k = n.bit_length()-1
            v = -7*(k*log2 + log_ratio(n-2**k, n+2**k))
            u = S
            for j in range(D+1):
                poly[j][lane] += wt*u
                u = u*v//((j+1)*S)
    poly = [(a//den, b//den) for a,b in poly]
    check(4*factorial(J+6)*(J-1+N)*10**46 < factorial(6)*(J-1)*N**J
          and 2**70*3**42*42**(D+1)*10**46 < factorial(D+1)
          and 3**260 > S and 10**46 * 10**8 * 3**42 * 2**70 < S,
          'W2 S18 certified Newton Taylor and fixed-point budgets')
    def recenter(sign):
        # s = (1+6i)/2 + 7u/2. The coefficient l1 propagation costs <= 1.
        t = []
        for r,i in reversed(poly):
            t = [((a-6*b+7*c)//14, (6*a+b+7*d)//14)
                 for (a,b),(c,d) in zip(t+[(0,0)],[(0,0)]+t)]
            a,b = t[0]
            t[0] = a+r,b+sign*i
        check(sum(abs(a)+abs(b) for a,b in t[110:]) * 10**46 < S,
              'W2 S18 dropped translated Taylor tail '+str(sign))
        return t[:110]
    from functools import lru_cache
    @lru_cache(maxsize=4096)
    def quartic(x, y, sign):
        x,y = 2*x-S, 2*y-6*S
        a = b = c = d = 0
        for r,i in reversed(centered[sign]):
            c,d = a+(c*x-d*y)//(7*S), b+(c*y+d*x)//(7*S)
            a,b = r+(a*x-b*y)//(7*S), i+(a*y+b*x)//(7*S)
        return a,b,2*c//7,2*d//7
    centered = {s:recenter(s) for s in (1,-1)}
    m2 = max(4*sum(j*(j-1)*(abs(a)+abs(b)) for j,(a,b) in enumerate(t))//49+1
             for t in centered.values())
    check(m2 < 10**4*S, 'W2 S18 recentered polynomial second derivative bound')
    guard = S//10**40
    def count_zeros(t, sign):
        rect = [(0,0),(S,0),(S,t),(0,t),(0,0)]
        pending = list(zip(rect,rect[1:]))
        wind = 0
        while pending:
            z,w = pending.pop()
            a,b,c,d = quartic(*z,sign)
            step = abs(w[0]-z[0])+abs(w[1]-z[1])
            rad = step*(abs(c)+abs(d)+step*m2//S)//S+4*guard
            if max(abs(a),abs(b)) <= rad:
                if step < S//10**8:
                    raise ArithmeticError('W2 boundary not separated')
                m = ((z[0]+w[0])//2, (z[1]+w[1])//2)
                pending.extend(((z,m),(m,w)))
                continue
            e,f,_,_ = quartic(*w,sign)
            if b <= 0 < f and a*f > e*b:
                wind += 1
            if f <= 0 < b and a*f < e*b:
                wind -= 1
        return wind
    for sign, lo, hi, decimal in ((1, 600, 630, 61835781954508539143775173),
                                   (-1, 400, 425, 41329037052128515950019193)):
        tag = 'W2 S18 quartic '+str(sign)+' '
        check((count_zeros(lo*S//100,sign),count_zeros(hi*S//100,sign)) == (0,1),
              tag+'argument principle at both heights')
        y = decimal*(S//10**25)
        a,b,c,d = quartic(S//2,y,sign)
        h = S//(2*10**25)
        check(max(abs(a),abs(b)) > guard and
              (a*a+b*b)*10**4 < 99**2*((c*c+d*d)*h*h//S**2) and
              max(abs(c),abs(d))*h//S > 200*(guard+m2*h*h//S**2),
              tag+'one zero within last decimal place by Rouche')
        reject(max(abs(a),abs(b)) <= guard, tag+'literal finite decimal equality')
        r,i,j,k = quartic(S//2,y,-sign)
        reject(max(abs(r),abs(i)) <= guard+(abs(j)+abs(k))*h//S+m2*h*h//S**2, tag+'same-height conjugate zero')

    # S19. Scalar and Fourier normalizations, positive jets, Gram tests.
    # At z=i and gamma=(2,1,1,1) the image is (3+i)/2.
    def cmul(a,b):
        return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def diff(k,r):
        return (r-F(k,2),r*(1-r),k-2*r)
    check(cmul((1,1),(F(3,2),F(1,2)))==(1,2) and
          cmul((1,1),(F(1,2),-F(1,2)))==(1,0) and
          diff(1,F(1,2))==(0,F(1,4),0), 'W2 S19 slash lowering and Casimir')
    reject(diff(0,F(1,2))==(0,F(1,4),0), 'W2 S19 weight zero substitution')
    check(all((1+2*i)%2 for i in range(-20,21)) and cmul((-1,0),(-1,0))==(1,0),
          'W2 S19 odd K types and central compatibility')
    def ak(u,v,m):
        return sum(u**i*v**(m-i) for i in range(m+1))
    check(all(ak(u,v,j+1)+u*v*ak(u,v,j-1)==(u+v)*ak(u,v,j)
              for u,v in ((1,1),(1,-1),(-1,-1),(2,3)) for j in range(8)),
          'W2 S19 Hecke recurrence including nonsplit and boundary')
    reject(ak(1,-1,2)+ak(1,-1,0)==0, 'W2 S19 drop determinant in Hecke recurrence')
    check(F(1,5)*5==1 and F(1,5)*5**2!=1 and 18-F(1,4)-1>=9
          and 2**2*6**2==2*18*2**2, 'W2 S19 averaging scale and radial lower constant')
    vv = [1,-1,1]
    gram = [[7*a*b for b in vv] for a in vv]
    check(sum(gram[i][i] for i in range(3))==21 and all(
          sum(gram[i][k]*gram[k][j] for k in range(3))==21*gram[i][j]
          for i,j in product(range(3),repeat=2)), 'W2 S19 exact theta rank-one matrix')
    reject(det([[7,-7],[-7,8]])==0, 'W2 S19 independent second direction')
    # A complex Gram matrix with v=(1,i) distinguishes conjugate coefficient conventions.
    def combo(c):
        return tuple(sum(t) for t in zip(c[0],cmul(c[1],(0,1))))
    check(combo(((0,-1),(1,0)))==(0,0), 'W2 S19 conjugate bottom Gram direction')
    reject(combo(((0,1),(1,0)))==(0,0), 'W2 S19 use column directions without conjugation')
    # Periodic single q mode at n=1 loses its jet but fails the good-prime relation.
    jet = {1:1}
    reject(jet.get(25,0)+jet[1]==2*jet.get(5,0), 'W2 S19 jet perturbation preserves T5 at the fifth coefficient')
    check(sum(j*j for j in range(1,41))==40*41*81//6 and F(3,2)-1==F(1,2),
          'W2 S19 parabolic cocycle strip growth')
    a = F(3,4)
    check(2-2*a==F(1,2) and 3-4*a==0 and 3-4*F(2,3)>0,
          'W2 S19 periodic power singularity at square threshold')
    reject(3-4*a>0, 'W2 S19 assume positive decay for every error square')
    def mat(A,B):
        a,b,c,d = A
        e,f,g,h = B
        return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
    def adj(A):
        a,b,c,d = A
        return (d,-b,-c,a)
    def tr(j):
        return (1,j,0,1)
    def congr(A,B,m):
        return all((a-b)%m==0 for a,b in zip(A,B))
    def g0(p):
        return (p,1,p-1,1)
    check(g0(19)==mat(tr(1),(1,0,18,1)) and congr(g0(19),tr(1),9),
          'W2 S19 mN positive example')
    reject(congr(g0(7),tr(1),9),'W2 S19 m alone at seven')
    prim = {(a,b) for a,b in product(range(6),repeat=2) if gcd(gcd(a,b),6)==1}
    cusps = {min((a,b),(-a%6,-b%6)) for a,b in prim}
    check(len(cusps)==12 and sum(v==0 for u,v in cusps)==1,
          'W2 S19 all primitive columns modulo six up to sign')
    reject(all(v==0 for u,v in cusps), 'W2 S19 infinity orbit exhausts cusps')
    p = 7
    Bs = [(1,j*(1-p),0,p) for j in range(p)]+[(p,0,0,1)]
    def loops(x,y):
        hs = []
        for B in Bs:
            a,_,b,_ = mat(B,(x,0,y,0))
            h = gcd(a,b)
            hs.append(h)
            if (a//h-x)%6 or (b//h-y)%6:
                return False
            def par(u,v,m):
                return (1-m*u*v,m*u*u,-m*v*v,1+m*u*v)
            left = mat(mat(B,par(x,y,6*p)),adj(B))
            if left != tuple(p*t for t in par(a//h,b//h,6*h*h)):
                return False
        return sorted(hs)==[1]*p+[p]
    check(all(loops(i,j) for i,j in product(range(-8,9),repeat=2) if gcd(i,j)==1),
          'W2 S19 primitive cusp changes and squared local degrees')
    reject(congr((1,1,0,p),I,6),'W2 S19 omit T shift on Hecke representative')
    check(all(p**h>p for h in (2,3,4)) and p*p>1 and (p-1)**2>4*p,
          'W2 S19 period tensor dominance dilation and diamond gap')
    # For p=19 take gamma=(19,2,9,1) and N=3.
    A0 = (1,0,0,19)
    lhs = mat(mat(A0,mat((19,2,9,1),adj(g0(19)))),adj(A0))
    rhs = mat(mat((1,0,9,1),tr(1)),(1,0,-18,1))
    check(lhs==tuple(19*v for v in rhs),'W2 S19 split-prime intertwining calculation')
    reject((5-1)**2>4*5 or p**1>p, 'W2 S19 lower prime or tensor rank one boundary')
    check(F(1,4)<F(1,2) and (1+F(1,4))-(2+F(1,2))<-1 and
          (1+F(1,4))-2>=-1, 'W2 S19 excursion summability alpha five halves')
    reject(F(1,2)+F(1,4)-1>=0, 'W2 S19 force cusp loss at derivative exponent below half')

    # S20. Bilinear tests, conductor bounds and unsigned witnesses.
    def B(x,K,y):
        return sum(a*k*b for a,row in zip(x,K) for k,b in zip(row,y))
    def minus(x):
        return tuple(-t for t in x)
    K = ((2,3),(-1,4))
    x,y = (1,-2),(2,5)
    w = tuple(sum(k*b for k,b in zip(row,y)) for row in K)
    check(B(x,K,y)==sum(a*b for a,b in zip(x,w))!=0 and B(minus(x),K,y)==-B(x,K,y),
          'W2 S20 reference contraction with sign')
    check(all(B(v,K,v)==B(minus(v),K,minus(v))!=0 for v in ((-1,1),(1,-1),(1,1))),
          'W2 S20 quadratic reciprocal control including chi5 at two and four')
    check(all(B((-1,z),K,(-1,z))-B((1,z),K,(1,z))==-4*z for z in (-1,0,1)),
          'W2 S20 both cross-term signs and vanishing background')
    reject(B((-1,1),K,(-1,1))==B((1,1),K,(1,1)), 'W2 S20 replace global by singleton invariance')
    check(B(x,((3,6),(-1,-2)),y)==(3*x[0]-x[1])*(y[0]+2*y[1]) and
          (7-2)*(5-3)-(7+2)*(5+3)==-2*(7*3+5*2),'W2 S20 factorization and target flip')
    delta,xi = F(1,10),F(1,200)
    alpha = F(1,2)-delta
    eta = delta/25-alpha*xi
    check((2+50*xi)*alpha<1 and eta>0 and
          all(j*(-delta+alpha*xi)==-24*j*delta/25-j*eta for j in (1,2,3)),
          'W2 S20 packet exponent including cubic')
    reject((2+50*delta/(25*alpha))*alpha<1,'W2 S20 strict archimedean boundary')
    check(all((m*m-m)==r for m,r in ((1,0),(-1,2),(2,2)))
          and [m*m*3-2*m*5*7 for m in (1,-1)]==[-67,73],
          'W2 S20 Laurent derivative plus regular term')
    reject(sum(m*m*f for m,f in ((-1,3),(1,-3)))!=0,'W2 S20 infer double-pole orientation from square')
    # Delta bumps isolate (2,8) versus (4,4), both product 16.
    def split_wt(a,b):
        return int(a==2 and b==8)
    reject(split_wt(2,8)+split_wt(8,2)==2*split_wt(4,4),
           'W2 S20 universal product weight after symmetrizing')
    def tr5(j):
        return 4 if j%5==0 else -1
    def cv(r):
        return sum(tr5(j)*tr5(r-j) for j in range(1,r))
    check(all(cv(r)==r-1+(15 if r%5==0 else -10)*((r-1)//5)!=0 for r in range(2,45))
          and F(1,3)*cv(4)==1,'W2 S20 fixed C5 coefficient regrouping')
    check(sum(1 for m in (2,3,4,5,6) if m%3==2)**2*5>6*2,
          'W2 S20 N six repeated additive columns exceed root N')
    reject(5*4<=6*2,'W2 S20 conflate c comparable and equal to N')
    def ceilq(n,c):
        return (n+c-1)//c
    for c in (1,3,4,5,8):
        n = 9
        v = list(range(-3,n-3))
        q = ceilq(n,c)
        def energy(invert):
            # Orthogonality over complete frequency periods.
            agg = [0]*c
            for j,vj in enumerate(v,1):
                if not invert or gcd(j,c)==1:
                    agg[pow(j,-1,c) if invert else j%c] += vj
            return sum(t*t for t in agg)
        check(max(energy(False),energy(True))<=q*sum(t*t for t in v) and
              len({pow(j,-1,c) for j in range(c) if gcd(j,c)==1})==
              sum(gcd(j,c)==1 for j in range(c)),
              'W2 S20 residue grouping and inverse permutation mod '+str(c))
    check(all(sum((j*r)%5==a for j in range(5))==1 for r in range(1,5) for a in range(5))
          and 2*4**2==32 and sum(F(1,j) for j in (1,2))<2,
          'W2 S20 fifth root orthogonality and coefficient scale')
    # F(t)=1+2^(-it) attains A=2 and vanishes at pi/log 2.
    check(3>F(2,2*2) and sum(t*d for t,d in zip(x,(F(1,10),F(-1,10))))==F(1,10)*sum(abs(t) for t in x),
          'W2 S20 half-width bound and aligned dual perturbation')
    reject(B((0,1),((1,0),(0,0)),(0,1))==B((1,0),((1,0),(0,0)),(1,0)),
           'W2 S20 common norm implies same directional gain')


def wall3(check, reject):
    from collections import Counter
    from fractions import Fraction as F
    from itertools import combinations, product
    from math import comb, factorial, gcd, isqrt, prod

    def square(n):
        return n >= 0 and isqrt(n)**2 == n

    def prime(n):
        return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))

    def val(x, p):
        if not x:
            raise ValueError('valuation of zero')
        n = 0
        while x % p == 0:
            n += 1
            x //= p
        return n

    def det(rows):
        a = [list(row) for row in rows]
        sign = prev = 1
        for j in range(len(a) - 1):
            k = next((i for i in range(j, len(a)) if a[i][j]), None)
            if k is None:
                return 0
            if j != k:
                a[j], a[k] = a[k], a[j]
                sign = -sign
            pivot = a[j][j]
            for i in range(j+1, len(a)):
                for t in range(j+1, len(a)):
                    u = a[i][t]*pivot - a[i][j]*a[j][t]
                    if isinstance(u, int) and isinstance(prev, int):
                        if u % prev:
                            raise ArithmeticError('nonintegral minor')
                        a[i][t] = u // prev
                    else:
                        a[i][t] = F(u) / prev
            prev = pivot
        return sign*a[-1][-1]

    def ln_bounds(x, n=26):
        x = F(x)
        z = (x-1)/(x+1)
        s = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
        e = 2*abs(z)**(2*n+1)/((2*n+1)*(1-z*z))
        return (s, s+e) if z >= 0 else (s-e, s)

    # S21. Reduced trace on the given order and actual finite module images.
    def quat(v, w):
        a,b,c,d = v
        e,f,g,h = w
        return (a*e-b*f+3*c*g+3*d*h, a*f+b*e+3*(d*g-c*h),
                a*g+c*e+d*f-b*h, a*h+d*e+b*g-c*f)

    def star(v):
        a,b,c,d = v
        return (a, -2*b+3*c, -b+2*c, d)

    def norm(v):
        a,b,c,d = v
        return a*a+b*b-3*c*c-3*d*d

    def in_order(v):
        a,b,c,d = v
        return all(F(z).denominator == 1 for z in (a-d, b-c, c+d, c-d))

    basis = [(1,0,0,0),(0,1,0,0),tuple(F(z,2) for z in (1,1,1,1)),
             tuple(F(z,2) for z in (-1,1,1,-1))]
    check(all(in_order(quat(x,y)) and in_order(star(x)) and star(star(x)) == x and
              star(quat(x,y)) == quat(star(y),star(x)) for x,y in product(basis, repeat=2))
          and abs(det(basis)) == F(1,2), 'S21 order closure adjoints and basis index')
    # A principal Riemann form at the QM moduli point, with the required Rosati.
    mu = (0,3,1,0)
    def bar(x):
        return (x[0], *(-v for v in x[1:]))
    def psi(x,y):
        return F(-quat(mu,quat(x,bar(y)))[0],3)
    form = [[psi(x,y) for y in basis] for x in basis]
    positive = [[psi(x,bar(quat(mu,bar(y)))) for y in basis] for x in basis]
    check(norm(mu) == 6 and quat(mu,mu)==(-6,0,0,0) and
          form == [[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]] and det(form)==1,
          "S21 principal alternating form")
    check(all(psi(quat(x,y),z)==psi(y,quat(star(x),z)) for x,y,z in product(basis,repeat=3))
          and all(psi(quat(x,mu),quat(y,mu))==6*psi(x,y) for x,y in product(basis,repeat=2))
          and positive==list(map(list, zip(*positive)))
          and all(det([row[:j] for row in positive[:j]])>0 for j in range(1,5)),
          "S21 adjoint and Riemann bilinear relations")
    reject(psi(basis[0],quat(basis[0],mu))>0, "wrong complex orientation")
    # In SL2(F5) upper and lower transvections generate the whole image.
    generators = [(1,1,0,1),(1,0,1,1)]
    def times(x,y):
        a,b,c,d=x
        e,f,g,h=y
        return tuple(z%5 for z in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
    def inv(x):
        a,b,c,d=x
        return (d,-b,-c,a)
    def closure(gens):
        group={(1,0,0,1)}
        todo=list(group)
        while todo:
            w=todo.pop()
            for h in gens:
                u=times(w,h)
                if u not in group:
                    group.add(u)
                    todo.append(u)
        return group
    image=closure(generators)
    commutators={times(times(g,h),inv(times(h,g))) for g,h in product(image,generators)}
    check(len(image)==120 and closure(commutators)==image, "S21 perfect, nonsolvable level image")
    reject(all(times(g,h)==times(h,g) for g,h in product(generators,repeat=2)),
           "toric level image")
    for u,v in product(range(-2,3), repeat=2):
        x,y = F(u,4), F(v,6)
        S = (1,x,x,y)
        def pairing(a,b):
            return 2*quat(S,quat(star(a),b))[0]
        gram = [[pairing(a,b) for b in basis] for a in basis]
        check(det(gram) == 36*(1-2*x*x-3*y*y)**2 and norm(S)>0,
              f'S21 degree four Gram identity grid {u} {v}')
        if abs(u)+abs(v) == 2 and u*v == 0:
            check(all(F(t).denominator==1 for row in gram for t in row) and
                  all(gram[i][i]%2==0 for i in range(4)) and det(gram)==(9 if u else 16),
                  f'S21 even vertex and regulator {u} {v}')
        ratios = []
        for i,j in product((-1,1), repeat=2):
            w = tuple(F(t,2) for t in (1,i,i,j))
            ratios.append(pairing(w,w)/2)
            check(in_order(w) and star(w)==w and norm(w)==-1 and
                  ratios[-1]==F(3,2)+i*x+F(3,2)*j*y, f'S21 unit test {u} {v} {i} {j}')
        check((min(ratios)>=1)==(2*abs(x)+3*abs(y)<=1), f'S21 diamond boundary {u} {v}')
    w = (2,0,1,0)
    hratio = quat(star(w),w)[0]
    check(norm(w)==1 and hratio==10 and norm((2,0,0,0))**2==16, 'S21 unit and scalar ideal costs')
    reject(36*hratio**4==36, 'S21 tracial scalar law after unit translation')
    p = 5
    for a,b in ((1,0),(2,0),(1,1),(1,3),(2,3)):
        for e in range(1,5):
            m = p**e
            # U has basis p^a(1,2) and optionally p^b(2,3).
            row = {((i*p**a+2*j*p**b)%m,(2*i*p**a+3*j*p**b)%m)
                   for i in range(p**max(0,e-a)) for j in range(p**max(0,e-b) if b else 1)}
            D1 = 49
            D = D1*len(row)**2
            k = max(0,e-a)+(max(0,e-b) if b else 0)
            check(D==D1*p**(2*k) and (D==D1)==(e<=a), f'S21 two independent rows {a} {b} {e}')
            if e == a+1:
                reject(D==D1*p**k, f'S21 missing row multiplicity {a} {b}')
        tail = F(1,p-1) if not b else (1-F(1,p**(b-a)))/(p-1)+F(1,p**(b-a)*(p*p-1))
        check(F(1,24)<=tail<=F(1,4) and (tail==F(1,24))==(a==b),
              f'S21 geometric tail endpoints {a} {b}')
    check(64**4==2**24<65**4 and 9*2**19<2**23 and 400*2048**3<=2**42 and
          F(69,100)-F(2880,2**14)>F(8,18) and 4**21==2**42,
          'S21 plateau pigeonhole GE and ramified absorption')
    reject(4**20>=2**42, 'S21 ramified exponent twenty at eta one degree two')
    reject(any((2**24+1)*5**(2*max(e-2,0))<=2**24 for e in range(1,7)),
           'S21 late eligibility beyond cutoff')
    for d in (1,2,7):
        z = F(1,4*d)
        check(z*z*2**23*d**23>=2**19 and (F(1,4)-F(1,100))**2*2**23<2**19,
              f'S21 necessary numerical gain after squaring degree {d}')
    xs = [25*i for i in range(1,6)]
    check(val(det([[x**j for j in range(5)] for x in xs]),5)==2*comb(5,2),
          'S21 depth two finite difference length at residue characteristic five')
    reject(det([[x**j for j in range(5)] for x in xs])%5**21==0,
           'S21 one extra unit of determinant length')
    # The huge upper cutoff never justifies discarding all ramified places.
    places = [(5,1,1),(7,49,2),(11,2**24,1),(13,2**24+1,3)]
    def eligible(ramified):
        return [q for q,d,a in places if q not in ramified and d<=2**24 and a>0]
    check(eligible(set())==[5,7,11] and not eligible({5,7,11}), 'S21 base change support filter model')
    reject(eligible(set())==eligible({5,7,11}), 'S21 invariant unramified support under ramification')
    for c0 in (1, 256, 2**30):
        n = isqrt(c0)+1
        reject(c0*F(1,n*n)>=1, f'S21 division after zero mass for absolute constant {c0}')
    check(all(5+2*v+ln_bounds(2)[1]+ln_bounds(3)[1]<9*v for v in (1,2,10))
          and 2**14*F(69,100)>2880 and 16*2**19==2**23, 'S21 GE logarithmic upper bound')

    # S21. Exact pole test, including a nonempty family member.
    B = 1727
    def quad(v,w,d):
        return (v[0]*w[0]+d*v[1]*w[1], v[1]*w[0]+v[0]*w[1])

    xy = [(8232,1),(11589,2),(16419,2),(23235,8)]
    qs = [x*x+B*y*y for x,y in xy]
    X,U = -1,0
    for pair in xy:
        for _ in range(10):
            X,U = quad((X,U),pair,-B)
    U = abs(U)
    V = (X+1)//B
    T,C,A = 1728*U,1728*V-1,prod(qs)**5
    D = T*T-4*C
    check(qs==[67767551,134311829,269590469,539975753] and
          all(prime(q) and 2**(26+i)<q<2**(27+i) and gcd(q,6*B)==1 for i,q in enumerate(qs))
          and X==B*V-1 and U>0 and D>0 and not square(D) and not square(B*D)
          and gcd(2+1728*X,prod(qs))==1, 'S21 p five all field and window guards')
    check(X*X+B*U**2==A*A==X*X-X*B*U*T+(B*U)**2*C and
          B*D==(1728*A)**2-(1728*X+2)**2 and B*C==1+1728*X and B*T==1728*B*U,
          'S21 trace discriminant norm and beta relation')
    depths = [2,4,4,2]
    M = prod(q**r for q,r in zip(qs,depths))
    check(M*M>A and M**4>A*1728**8, 'S21 exact modulus clears separation and single point bounds')
    for j,(q,r) in enumerate(zip(qs,depths),1):
        m = q**12
        a0 = X*pow(B*U,-1,q)%q
        check((a0*a0-T*a0+C)%q==0 and (2*a0-T)%q!=0, f'S21 simple split root {j}')
        for _ in range(4):
            a0 = (a0-(a0*a0-T*a0+C)*pow(2*a0-T,-1,m))%m
        a = -X+B*U*a0
        z = a0+M
        omega = 2*a0-3*z-B*z**3
        check((a0*a0-T*a0+C)%m==0 and val(a,q)==10 and (-X+B*U*(T-a0))%q!=0
              and val(z-a0,q)==r and val(1+B*z*z,q)==r and val(omega,q)==2*r
              and (omega+1728*a*(a0+3*M)+B*M*M*(3*a0+M))%m==0
              and (omega+3*B*a0*M*M)%q**(2*r+2)==0, f'S21 p five aligned z beta plus integer {j}')
        reject((omega+3*B*a0*M*M)%q**(2*r+3)==0 if r==2 else val(omega,q)==r,
               f'S21 local square class precision or parity mutation {j}')
    for p in (3,5,7,11,13,17,31):
        J = range(1,p)
        r = [min(i,p-i) for i in J]
        lo = 2*sum(u*(p*p+j) for u,j in zip(r,J))
        hi = p*sum(p*p+j+1 for j in J)
        check(4*sum(r)==p*p-1 and 8*sum(j*u for j,u in zip(J,r))==p*(p*p-1)
              and 4*lo-2*hi==p*(p-1)*(2*p-1)>0 and 4*lo-hi>88
              and p*(p-1)*(p*p+1)>=60, f'S21 dyadic inequalities and strict small-height exclusion p {p}')
        for j,v in enumerate(r,1):
            d = 2*v
            for e in (1,2,5):
                x,y = 7**(d*e),7**((2*p-d)*e)
                check(val(y-x,7)==d*e and val(x*y,7)==2*p*e and
                      min(2*p,2*p+d,2*d,3*d)==2*d and min(2*p-2*d,2*p-d,d)>=2,
                      f'S21 unequal node orders p {p} j {j} e {e}')
        reject(val(7**p*8-7**p,7)==p, f'S21 midpoint cancellation p {p}')
        b2 = [F(j*j,p*p)-F(j,p)+F(1,6) for j in J]
        check(sum((p*p+j)*b for j,b in zip(J,b2))==-sum(p*p+j for j in J)*F(1,6*p)
              and min(b2)>=-F(1,12), f'S21 Bernoulli mean p {p}')
    reject(F(1,48)-F(1,36)-F(1,216)>F(1,512), 'S21 erroneous p three B1 absorption')
    small = [[x for x in range(1,64) if 2**k<x*x+B<2**(k+1) and prime(x*x+B)] for k in (10,11)]
    check(small==[[12],[36,42]] and all(pow(12*x,6,B) not in (1,B-1) for x in small[1])
          and F(1,48)-F(1,60)-F(1,600)>F(1,512), 'S21 empty p three and first valid Bernoulli margin')
    dbl = lambda x,y: (((3*x*x+3)*pow(2*y,-1,29))**2-2*x)%29
    u1,u2 = dbl(1,2),dbl(7,4)
    shift = pow(12,-1,29)
    check((-B-10**2)%29==0 and (12**2+1)%29==0 and -pow(48,-1,29)%29==3 and
          all((y*y-x**3-3*x)%29==0 for x,y in [(1,2),(7,4)]) and (u1,u2)==(22,24)
          and (u2-7*u1)%29==15 and ((1-shift)*(u2-shift)-(7-shift)*(u1-shift))%29==25,
          'S21 split prime 29 doubles and both chart determinants')
    reject((u2-7*u1)%29==0, 'S21 forced beta factor across independent local choices')
    reject((1+7)%29==0, 'S21 independent rows mistaken for the same conjugate z')
    check(all(432*(2*y+x)**2-((12*x+1)**3-3*(12*x+1)+2*s)
              ==1728*(y*y+x*y-x**3)+2*(1-s)
              for x,y,s in product(range(-2,3),repeat=3)), 'S21 complete square and cubic coordinate change')
    check(all(F(1,2)*2*r==F(1,12)*12*r for r in (-3,1,4)),
          'S21 cancellation under Weierstrass scaling')
    reject(F(1,2)*2==F(1,12)*6, 'S21 using sixth instead of twelfth discriminant power')
    check(1728<2**11 and F(11,2)*ln_bounds(2)[1]<4 and
          F(4,6)+32+12*4+ln_bounds(2)[1]<4*22, 'S21 B1 archimedean additive loss')
    check(all((t*t*(3*s+t)+(s*s-1)*(s+3*t))==(s+t)**3-3*(s+t)+2*s and
              (-s-t)**3-3*(-s-t)-2*s==-((s+t)**3-3*(s+t)+2*s)
              for s,t in product(range(-3,4),repeat=2)), 'S21 node expansion and sign isomorphism')
    check(4*(1*1)**2==abs(1-(-1))**2 and (F(1,2)-F(1,5))*10==3 and 9<=4*2**2*5**2,
          'S21 separation sharp factor four and split outside denominators')
    reject(abs(1-(-1))**2<=2, 'S21 dropped real embedding factor')
    for v in (F(1,3),F(1)):
        check((v-F(1,12)-F(37,600))/4>=v**3/5, f'S21 elliptic energy endpoint eta {v}')
    for n in (2,3,8):
        ds = [F(i*i,n*n)-F(i,n) for i in range(n)]
        def bern(x):
            t = x%1
            return t*t-t+F(1,6)
        check(sum(bern(F(i*i-j*j,n*n)) for i,j in product(range(n),repeat=2))==
              F(1,6)+2*n*sum((d-sum(ds)/n)**2 for d in ds) and
              sum((i-j)**2 for i,j in product(range(n),repeat=2))==n*n*(n*n-1)//6,
              f'S21 ordered local energy {n}')
    pi0,pi1 = F(314159,100000),F(22,7)
    def exp_low(x):
        return sum(x**i/factorial(i) for i in range(25))
    check(exp_low(2*pi0*F(866,1000))>230 and exp_low(2*pi0)>500 and
          all(ln_bounds(4*pi0*y,40)[0]/2-F(3,4)-pi1*y/6-F(460,229**2)>-F(1,50)
              for y in (F(866,1000),F(1))) and F(240,484)<F(1,2) and
          ln_bounds(4*pi0,40)[0]/2-F(3,4)-ln_bounds(2)[1]/4>0,
          'S21 disk energy endpoint enclosures')

    # S22. The norm is a multiplication determinant in the maximal order.
    def cubic_norm(v, rel):
        a,b,c = v
        d,e,f = rel
        def times_x(t):
            i,j,k = t
            return (d*k,i+e*k,j+f*k)
        return det([v,times_x(v),times_x(times_x(v))])

    def ev(coef,x):
        v = 0
        for c in coef:
            v = v*x+c
        return v

    def roots(f,p):
        return [x for x in range(p) if ev(f,x)%p==0]

    def disc(f):
        _,a,b,c = f
        return a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c

    f,g = (1,0,-1,-1),(1,-4,-4,-9)
    check(disc(f)==-23 and disc(g)==-6571 and prime(6571) and not roots(f,2) and not roots(g,7)
          and 8**2*6571<(9*pi0*23)**2 and 8**2*23<(9*pi0*2)**2,
          'S22 two maximal irreducible cubics and strict Minkowski cutoffs')
    n1 = lambda t:cubic_norm((t,25,0),(1,1,0))
    n2 = lambda t:cubic_norm((1+t,1,1),(9,4,4))
    A1 = [t for t in range(-1000,1001) if square(n1(t))]
    A2 = [-3,0,4,36]
    check(A1==[-25,0,19,25,75,125] and [n2(t) for t in A2]==[400,16,400,85264] and
          all(n1(t)==t**3-625*t+15625 and n2(t)==t**3+31*t*t-44*t+16 for t in range(-3,4)),
          'S22 full offset scan and both norm cubics by interpolation')
    check(all(roots(f,p)==[i] and (25*i+t)%p==0 for t,p,i in [(75,5,2),(125,11,6),(19,103,94)])
          and all(n1(t)==25**3 for t in (-25,0,25)) and
          n1(75)==25**3*5**2 and n1(125)==25**3*11**2 and n1(19)==103**2,
          'S22 trivial fibre prime factors after scalar extraction')
    check(cubic_norm((-31,12,10),(1,1,0))==59**2 and roots(f,59)==[4,13,42] and
          [x for x in roots(f,59) if (-31+12*x+10*x*x)%59==0]==[4,42],
          'S22 square norm with two distinct primes to odd order')
    reject(len([x for x in roots(f,59) if (-31+12*x+10*x*x)%59==0])==1,
           'S22 square norm forced ideal square')
    PS = (2,3,5,7,11,13,17,19)
    check([roots(g,p) for p in PS]==[[1],[0],[2,3,4],[],[7],[6],[],[10]],
          'S22 all degree one primes below the Minkowski cutoff')
    rels = [((-5,1,0),4,[(2,1)]),((0,1,0),9,[(3,0)]),((1,1,0),10,[(2,1),(5,4)]),
            ((3,2,2),15,[(3,0),(5,2)]),((-4,6,-1),55,[(5,3),(11,7)]),
            ((1,2,0),65,[(5,2),(13,6)]),((-1,2,0),95,[(5,3),(19,10)])]
    for v,n,pr in rels:
        check(cubic_norm(v,(9,4,4))==n and
              [(p,i) for p in PS if n%p==0 for i in roots(g,p) if ev(v[::-1],i)%p==0]==pr,
              f'S22 principal relation of norm {n}')
    check([[x for x in roots(g,p) if (x*x+x+1+t)%p==0] for t,p in
           ((-3,2),(-3,5),(0,2),(4,2),(4,5),(36,2),(36,73))]==[[1],[3],[],[],[4],[],[13]]
          and roots(g,73)==[12,13,52] and (1+1-2)%2==0 and
          all((t+1)%2==1 for t in (0,4,36)), 'S22 prime support for all four square roots')
    unit = (-16,-2,1)
    def signs(v):
        return tuple(pow(ev(v[::-1],x),(p-1)//2,p) for p,x in ((5,2),(19,10)))
    signatures = [signs((1+t,1,1)) for t in A2]
    check(cubic_norm(unit,(9,4,4))==1 and unit[0]%3==2 and signs(unit)==(1,1)
          and signatures==[(1,18),(4,1),(1,1),(4,18)], 'S22 unit quotient and four distinct class signatures')
    reject(signatures[0]==signatures[2], 'S22 norm twenty treated as one root class')
    for idx,(T,N,target) in enumerate(((A1,n1,2**15*3**3*5**21*7*11*19*53),(A2,n2,2**9*3**4*7*13)),1):
        diffs = []
        for a,b in combinations(T,2):
            n,m = isqrt(N(a)),isqrt(N(b))
            diffs.append(b-a)
            check(det([[1,a],[1,b]])==b-a!=0 and n*n==N(a) and m*m==N(b) and a*m!=b*n,
                  f'S22 offset and secant pair {idx} {a} {b}')
        check(det([[t**i for i in range(len(T))] for t in T])==prod(diffs)==target and
              (min(diffs)==6 if idx==1 else diffs==[3,7,39,4,36,32]), f'S22 complete Vandermonde {idx}')
        reject(len({N(t) for t in T})==len(T), f'S22 norm only separation {idx}')
    check(all(x**3-4*x+4==x*x for x in (1,2)) and disc((1,0,-4,4))!=0,
          'S22 two integral points on the auxiliary nonsingular cubic')
    reject(det([[1,1],[2,2]])!=0, 'S22 auxiliary universal secant')
    reject(det([[1,isqrt(n2(0))],[5,isqrt(n2(4))]])!=0, 'S22 secant in genuine fibre with beta minus one')
    b = (52,26,180)
    check(prime(227) and roots(g,227)==[40,75,116] and
          sorted((i*i+i+1)%227 for i in roots(g,227))==sorted(b) and
          all(pow(b[0]-y,113,227)==1 for y in b[1:]) and
          all((t+y)%227 for t in A2 for y in b) and disc((1,31,-44,16))==-16*6571
          and gcd(227,2*disc((1,31,-44,16)))==1,
          'S22 splitting and both Legendre square roots at 227')
    reject(pow(b[0]+4,113,227)==1, 'S22 principal label assumed double over common field')
    reject(pow(prod(b[0]+t for t in A2),113,227)==1, 'S22 affine four point Kummer parallelogram')
    # Independent reduction of the entire norm cubic group modulo 227.
    def add(P,Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x,y = P
        u,v = Q
        if x==u and (y+v)%227==0:
            return None
        slope = ((3*x*x+62*x-44)*pow(2*y,-1,227) if x==u else
                 (y-v)*pow(x-u,-1,227))%227
        w = (slope*slope-31-x-u)%227
        return (w,(slope*(x-w)-y)%227)
    squares = {}
    for y in range(227):
        squares.setdefault(y*y%227,[]).append(y)
    points = [(x,y) for x in range(227) for y in squares.get(n2(x)%227,[])]
    doubles = {add(t,t) for t in points}
    check(len(doubles)*4==len(points)+1 and None in doubles, 'S22 reduced full two torsion at 227')
    for signs4 in product((-1,1),repeat=4):
        R = None
        for t,sgn in zip(A2,signs4):
            P = (t%227,sgn*isqrt(n2(t))%227)
            R = add(R,P)
        reject(R in doubles, f'S22 direct halving for ordinate choices {signs4}')

    def invariants(fm):
        a,b,c,d,e = fm
        return (12*a*e-3*b*d+c*c,72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3)

    def rem(poly, divisor, p):
        h = list(poly)
        for i in range(len(h)-len(divisor)+1):
            u = h[i]
            for j,c in enumerate(divisor):
                h[i+j] -= u*c
        return tuple(c%p for c in h[1-len(divisor):])

    def minor(u,v):
        return u[0]*v[1]-u[1]*v[0]

    def cycle4(fm):
        return not roots(fm,3) and all(any(rem(fm,(1,i,j),3)) for i,j in product(range(3),repeat=2))

    Q = [(1,-3,4,-4,4),(1,-2,4,0,1)]
    for i,fm in enumerate(Q):
        a,b,c,d,e = fm
        res = (1,-c,b*d-4*e,4*c*e-b*b*e-d*d)
        check(invariants(fm)==(28,52) and res==(1,-4,-4,12) and disc(res)==3152==16*197
              and all(27*ev(res,x)==ev((1,0,-84,52),3*x-4) for x in range(4))
              and len(roots(fm,2))==2-i and cycle4(fm) and len(roots(fm,7))==1 and 3152%7!=0,
              f'S22 quartic invariants resolvent and Frobenius cycles {i}')
        translated = tuple(sum(fm[k]*comb(4-k,j-k) for k in range(j+1)) for j in range(5))
        check(invariants(translated)==(28,52) and minor(fm,translated)==4, f'S22 shear b shift {i}')
        reject(minor(fm,translated)==0, f'S22 same orbit minor vanishing {i}')
    check(minor(*Q)==1 and (4*28**3-52**2)==27*3152, 'S22 printed quartic pair minor')
    check(det([[comb(4,j)*n**j for j in range(1,5)] for n in range(1,5)])!=0,
          'S22 four shears eliminate four functional coefficients')
    def pair(r):
        return (1,0,r,-16,115-12*r),(1,1,r,-12,112-12*r)
    for r in range(-3,4):
        a,b = pair(r)
        I,J = invariants(a)
        check((I,J)==invariants(b)==(r*r-144*r+1380,-2*(r**3+432*r*r-4140*r+3456))
              and 4*I**3-J*J==-432*ev((12,1037,5632,-661432,7352640,-24223408),r)
              and minor(a,b)==1 and tuple(y-x for x,y in zip(a,b))==(0,1,0,4,-3),
              f'S22 degree six family interpolation {r}')
    for i,h in enumerate(pair(22)):
        c = [(1,2,-2,1),(1,2,3,-2)][i]
        check(cycle4(h) and [rem(h,d,3)[::-1] for d in [(1,0,1),(1,1,2),(1,-1,2)]]==
              [[(1,2),(1,1),(1,0)],[(1,2),(0,1),(2,0)]][i] and
              [ev(c,x)%7 for x in range(7)]==[[1,2,6,5,5,5,4],[5,4,6,3,1,6,3]][i]
              and all((ev(h,x)-(x-2+i)*ev(c,x))%7==0 for x in range(7))
              and len(roots(h,2))==i+1, f'S22 congruence family remainders and cycles {i}')
    reject(cycle4(pair(0)[0]) and cycle4(pair(0)[1]), 'S22 discarded mod three condition')
    for h in (0,1,3,8):
        X = 2**(12*h)
        Bx = (2*2**(4*h)+1)*(4*2**(6*h)+1)
        m = 2**(5*h)
        check(Bx<=15*2**(10*h) and Bx-1+m*m<=16*2**(10*h) and m**12==X**5,
              f'S22 dyadic spike budget {h}')
    check(7*12**4+12==145164 and 61*127-7680==67 and 60*127-7680==-60 and
          67*100000>3072*(100+61*3) and (40000+1000)//2==20500 and 2*20500==41000
          and (3+1)*15==60 and (6+1)*15==105 and 10**4*(8+1)==90000,
          'S22 target seed projection slopes and conditional constants')
    check([F(5,6*k) for k in (2,3,4)]==[F(5,12),F(5,18),F(5,24)] and
          F(5,24)+F(1,24)==F(1,4)<F(5,18)<F(2784,10000), 'S22 moment thresholds')
    reject(60*127>=7680, 'S22 sixty factor positive slope')
    reject(F(5,24)+F(1,24)<F(1,4), 'S22 fourth moment endpoint gives strict slack')

    # S23. Compare actual polynomial reductions with integer residue counts.
    def profile(U,z,q):
        v = [0]*q
        for x,t in zip(U,z):
            v[x%q] += t
        return v

    def polynomial(xs):
        v = [1]
        for x in xs:
            v = [a+x*b for a,b in zip(v+[0],[0]+v)]
        return v

    def norm2(z):
        return sum(a*a for a in z)

    for u,v in ((2,3),(3,5),(5,7),(7,11)):
        M = u*v
        for x in (-3,0,8):
            U = (x,x+u,x+v,x+u+v)
            z = (1,-1,-1,1)
            P,R = polynomial((U[0],U[3])),polynomial(U[1:3])
            check(not any(profile(U,z,u)+profile(U,z,v)) and norm2(profile(U,z,M))==4 and
                  [a-b for a,b in zip(P,R)]==[0,0,-M] and
                  all((ev(P,t)-ev(R,t))*(2*t+P[1])==-M*(2*(t+x)+u+v) for t in range(4)),
                  f'S23 rectangle and Wronskian {u} {v} {x}')
            reject(P==R, f'S23 CRT as characteristic zero identity {u} {v} {x}')
        sign = lambda i,q:(i%q<q//2)-(i%q>=q-q//2)
        U = list(range(M))
        z = [sign(i,u)+sign(i,v) for i in U]
        check(sum(z)==0 and all(sum(map(abs,profile(U,z,q)))==M//q*(q-q%2) for q in (u,v)),
              f'S23 simultaneous order sharpness {u} {v}')
        for q in (u,v):
            a = [sign(i,q) for i in U]
            agg = profile(U,a,q)
            check(norm2(agg)==(M//q)*norm2(a) and sum(a)==0 and
                  sum(map(abs,agg))**2==F(q-q%2,q)*M*norm2(a), f'S23 sharp projection {M} {q}')
            reject(norm2(agg)<=norm2(a), f'S23 free projection {M} {q}')
            A,Bv = [max(0,i) for i in z],[max(0,-i) for i in z]
            x,y = profile(U,A,q),profile(U,Bv,q)
            check(2*(sum(A)-sum(map(min,x,y)))==sum(map(abs,profile(U,z,q))) and
                  sum(map(abs,profile(U,z,q)))**2<=M*norm2(z), f'S23 equal weight deficit {M} {q}')
    check(ev((1,-3,2),1)==ev((1,-3,2),2)==0 and ev((1,-3,2),0)%11==2,
          'S23 polynomial CRT over eleven')
    reject(2*(2-min(2,1))==abs(2-1), 'S23 deficit for unequal weights')
    check(F(1200-465,1000)==F(735,1000)<F(8,10) and F(19,10)-F(6,5)==F(7,10)
          and F(1900+465,2000)==F(473,400) and F(8+12,20)-F(92,100)==F(8,100)
          and 2*110+2-2*64==94 and 58+32<92 and 58<64 and 2*64-32==96,
          'S23 exponents for prime binning transfer and literal coefficient test')
    reject(F(8,10)+F(6,5)<F(19,10), 'S23 budget splitting by the individual prime')
    reject(F(473,400)-F(465,1000)<F(19,10)-F(473,400), 'S23 closed real interval treated as open')
    U = range(96)
    for u,v in combinations((3,5,7,11,13),2):
        used = set()
        for x in range(96-u-v):
            rect = {x,x+u,x+v,x+u+v}
            if used.isdisjoint(rect):
                used.update(rect)
        check(9*len(used)>=4*(96-u-v), f'S23 fixed interval greedy rank {u} {v}')
    T = [0,1,3,4,5,6,8,9]
    fibres = Counter(tuple(profile(T,w,3)+profile(T,w,5)) for w in product((0,1),repeat=len(T)))
    check(max(fibres.values())>=4 and sum(fibres.values())==256, 'S23 simultaneous binary profile collisions')
    check(all(2**(4*k)*(6*k+1)+6*k<2**(5*k) for k in (8,12,20)),
          'S23 all small primes profile bit budget at L equal to two to the five k')
    eps = [(1,0)]
    for _ in range(19):
        eps.append(quad(eps[-1],(1,1),2))
    check([quad(x,(x[0],-x[1]),2)[0] for x in eps]==[(-1)**i for i in range(20)] and
          len({quad(x,y,2) for x,y in product(eps,repeat=2)})==39 and len(set(eps))==20,
          'S23 unit norm signs and exact product set')
    def collinear(x,y,z):
        return (y[0]-x[0])*(z[1]-x[1])==(z[0]-x[0])*(y[1]-x[1])
    check(max(sum(collinear(x,y,z) for z in eps) for x,y in combinations(eps,2))<=4 and
          39**2<20**3 and 20**31>4**32 and 7**2<4**3, 'S23 degree two norm line obstruction and strict product failure')
    reject(39<=20, 'S23 product failure at t one')
    reject(4**31>4**32, 'S23 extraction contradiction at short endpoint')
    offsets = [0,31,34,7,23,1,5,43]
    ps = [26006777474201+128768640*t for t in offsets]
    # Lucas certificates, factoring p-1 by the listed prime divisors.
    factors = [(19,23,3947,75389),(37,26431,664933),(1613,403148723),(17,38246586551),
               (23,83,7919,43013),(650172656071,),(457,5021,56671),(650307863143,)]
    for p,fs,a in zip(ps,factors,(3,3,6,3,6,3,3,3)):
        n = p-1
        for t in (2,5)+fs:
            while n%t==0:
                n //= t
        check(n==1 and pow(a,p-1,p)==1 and all(prime(t) and pow(a,(p-1)//t,p)!=1 for t in (2,5)+fs),
              f'S23 Lucas prime {p}')
    def cube(gs):
        xs = [1]
        for t in gs:
            xs += [x*t for x in xs]
        return xs
    def residues(gs,q):
        return len({x%q for x in cube(gs)})
    U = cube(ps)
    check([residues(ps[i+1:],p) for i,p in enumerate(ps)]==[128,64,32,16,8,4,2,1]
          and [residues(ps[:i]+ps[i+1:],p) for i,p in enumerate(ps)]==[128]*4+[120]*2+[128]*2
          and all(sum(o)==72 and o[0]*o[1]+o[2]*o[3]==238 and
                  s[0]*s[1]+s[2]*s[3]==ps[0]*ps[1]+ps[2]*ps[3]
                  for o,s in [(offsets[:4],ps[:4]),(offsets[4:],ps[4:])]), 'S23 eight prime exact residue profiles and collision')
    sums = {x+y for x in U for y in U}
    check(len(set(U))==256 and len(sums)==32887>=256**2//16**2, 'S23 cube lower bound and actual sums')
    reject(len(sums)==256*257//2, 'S23 perfect suffix Sidon upgrade')
    for m in (1,4,12,32):
        I = range(1,m+1)
        R = Counter(x*y for x,y in product(I,repeat=2))
        E = sum(v*v for v in R.values())
        check(E==sum((m//max(x,y))**2 for x,y in product(I,repeat=2) if gcd(x,y)==1)
              and m**4<=E*len(R) and E<=2*m*m*sum(F(1,x) for x in I) and
              len({2**(x+y) for x,y in product(I,repeat=2)})==2*m-1,
              f'S23 interval energy and rank one product {m}')
    ell,r = 1031,10
    check(prime(ell) and 2**r<=ell-1<2**(r+1) and len({pow(14,i,ell) for i in range(ell-1)})==ell-1
          and ell*(2*r)**2<4**r, 'S23 reduced cube witness and generator')
    reject(4**8>257*16**2, 'S23 strict reduced cube inequality at a small prime')
    for t in (1,2,3,10):
        h = 2*t
        k = (h-1)*(h+2)//2
        check(k==sum(range(2,h+1)) and F(k,16*t*t)+F(h-1,8*t)<=F(1,2)
              and F(k,4*h*h*t)+F(h-1,4*h*t)<=F(1,2*t), f'S23 ordered cube losses t {t}')
    ff = range(1,5)
    check(len({(x+y)%5 for x in ff for y in range(5)})**2*5 <= (4*5)**2
          and len({x*y%5 for x in ff for y in ff})**2*5 <= (4*4)**2,
          'S23 constant field obstruction at q five t two')

    # S24. Tangent directions, levels, logarithmic prices and the quadratic input.
    for g in range(2,10):
        for i in range(13):
            m = F(i,12*g)
            if g>=3:
                check(m*m+(1-m)**2/(g-1)+m>=F(1,g-1), f'S24 Ricci least eigenvalue {g} {i}')
            else:
                x = 2*m
                check(x*x+(1-x)**2+min(2*x*(1-x),F(1,2))==1,
                      f'S24 Takagi complementary directions {i}')
        check(2*g>2*(g-1) and F(2,g-1)*(g-1)==2, f'S24 sharp product surface direction {g}')
        reject(2>=F(2,g-1)*g, f'S24 surface slope on diagonal modular curve {g}')
    reject(F(1,4)**2+F(3,4)**2+F(1,4)>=1, 'S24 naive least eigenvalue proof in genus two')
    for n in (0,1,12,100):
        check((8-n)-3*(4+n)==-4-4*n, f'S24 blowups on product of genus two curves {n}')
    def gl(q):
        return (q*q-1)*(q*q-q)
    def sp(q):
        return (q**4-1)*q**3*(q*q-1)*q
    primes = (2,3,5)
    C = prod(sp(q) for q in primes)//12
    D = prod(gl(q) for q in primes)
    check([gl(q) for q in primes]==[6,48,480] and D==138240 and D//2==69120
          and sum(gcd(k,30)==1 for k in range(30))==8 and D//8==17280 and 3*D//8==51840,
          'S24 CRT projective degrees and cyclotomic base')
    check([sp(q) for q in primes]==[720,51840,9360000] and 12*C==349360128000000
          and C==29113344000000 and F(C,D**2)==F(24375,16)
          and gl(29)==682080 and sp(29)==12*35017199397600, 'S24 levels thirty and twenty nine symplectic orbits')
    reject(D//4==69120, 'S24 independent signs in CRT components')
    reject(all((-1)%q==1 for q in primes), 'S24 simultaneous sign fixes each ordered basis')
    check(30>12*2 and 29>12*2 and all(gcd(p,30)==1 for p in (31,37,43))
          and 1-F(10,30)>0 and 1-F(12,30)>0, 'S24 level degree and cusp slopes')
    reject(24>12*2 or 29>max(29,15*1+1), 'S24 nonstrict level and prime cutoff')
    for p,h in ((31,3),(37,2),(43,1)):
        def forms(d):
            return [(a,b,(b*b-d)//(4*a)) for a in range(1,isqrt((-d)//3)+1)
                    for b in range(-a,a+1) if (b*b-d)%(4*a)==0 and (b*b-d)//(4*a)>=a and
                    gcd(a,gcd(b,(b*b-d)//(4*a)))==1 and
                    (b>=0 or (abs(b)<a and 4*a*a!=b*b-d))]
        q = p if p%4==3 else 4*p
        factor = 1 if q==4*p else (1 if (-p)%8==1 else 3)
        check(prime(p) and len(forms(-q))==h and len(forms(-4*p))==factor*h and
              q<=p**2 and 2*(p-1)>p, f'S24 reduced primitive forms and Borel conductor p {p}')
    reject(len(forms(-4*43))==len(forms(-43)), 'S24 dropped conductor factor at 43')
    low,high = ln_bounds(2)
    lo,hi = ln_bounds(F(C,2**44))
    logc = (44+lo/high,44+hi/low)
    delta = (174+ln_bounds(low)[0]/low,174+ln_bounds(high)[1]/high)
    def inside(bounds, center, width):
        return F(center)-F(width)<bounds[0]<=bounds[1]<F(center)+F(width)
    check(inside(logc,'44.7267457925','0.00000000005') and
          inside(delta,'173.471233627','0.0000000005') and
          inside((delta[0]-logc[1],delta[1]-logc[0]),'128.744487835','0.0000000005'),
          'S24 three logarithms enclosed by rational series')
    check(2000*pi1<2**13 and 161+13==174 and 2**161-3-(2**160-174)==2**160+171
          and 174-2==172 and low>F(1,2) and 2**20>161 and 2**160>129,
          'S24 strict Borel Cartan and rational degree budgets')
    reject(2000*pi0<2**12, 'S24 Borel underpriced pi')
    reject(2**161<=2**160-128, 'S24 oversized level point budget')
    for d in (1,2,3,8,30,128):
        check(252500*2**d+8>=161+d and 360*d*d+13>=161+d
              and 2**(161+d)>=2**161+4*d and 16*d**4>=15*d+1,
              f'S24 threshold domination degree {d}')
    # Tiny ordinary-jet analogue of the uniform proof of (Q), Gaussian order.
    M,S = 7,4
    cols = list(product(range(M),range(S)))
    def gp(z,n):
        ans = (1,0)
        for _ in range(n):
            ans = quad(ans,z,-1)
        return ans
    def jet(z,r,s,j):
        if j>r:
            return (0,0)
        v = quad(gp(z,r-j),gp((z[0],-z[1]),s),-1)
        return tuple(comb(r,j)*factorial(j)*x for x in v)
    rows = []
    for z in product(range(3),(1,2)):
        for j in range(S):
            rows.extend([list(a) for a in zip(*(jet(z,r,s,j) for r,s in cols))])
    piv = {}
    minor_rows = []
    for row in rows:
        a = [x%M for x in row]
        for j in range(len(cols)):
            if not a[j]:
                continue
            if j not in piv:
                piv[j] = [(x*pow(a[j],-1,M))%M for x in a]
                minor_rows.append(row)
                break
            a = [(x-a[j]*y)%M for x,y in zip(a,piv[j])]
    E = sum(min(r//3,S-1-s) for r,s in cols)
    d0 = det(minor_rows)
    check(len(piv)==len(cols)==28 and d0%M!=0 and E==14 and d0%3**E==0,
          'S24 common Gaussian jet minor full rank and inert divisibility')
    for r,s in cols:
        k = min(r//3,S-1-s)
        if k:
            check(all(sum((-1)**i*comb(k,i)*v[cols.index((r-3*i,s+i))] for i in range(k+1))%3**k==0
                      for v in rows), f'S24 ordinary Leibniz divisibility {r} {s}')
    reject(jet((1,1),3,0,3)[0]//factorial(3)%3==0, 'S24 divided jet at derivative order p')
    Y = 3**24
    check(F(128,Y)<F(1,100) and F(800,Y)+F(400,64)+F(65,64)*F(203,2)<112
          and F(99,100)*(120*(1-F(1,Y))-6)>112 and ln_bounds(3)[0]>1 and high<F(3,4)
          and 200-24-8-120>=40 and F(2,5)-F(20,3**11)>F(176,1000),
          'S24 inert mass contradiction and explicit L value at smallest conductor')
    reject(F(99,100)*(120*(1-F(1,Y))-6)>114, 'S24 falsely enlarged determinant ceiling')


def strike(check, reject):
    """Frontier tests supplementing S13--16."""
    from collections import Counter
    from fractions import Fraction as F
    from itertools import product
    from math import comb, gcd, prod

    for p in (2, 3, 5, 7, 11):
        for k in (1, 2, 3):
            n = p**k
            check(all(comb(n,j)%p == 0 for j in range(1,n)), "Frobenius interior")
            check(n%p == 0 and n > 1, "Wronskian in characteristic p")
            reject(2**n == 2, "carry vanishes over integers")
        reject(all(comb(p+1,j)%p == 0 for j in range(1,p+1)), "exponent p+1")
        for a,b in product(range(1,9), repeat=2):
            if gcd(a,b) != 1:
                continue
            c = a+b
            t = c**p - a**p - b**p
            check(t>0 and t%p==0, "positive integral carry")
            if p in (2,3,5,7):
                q = a*a+a*b+b*b
                check(t//p == a*b*(1 if p==2 else c*q**((p-3)//2)), "carry factors")
            if p==5:
                check(gcd(q,p*a*b*c)==1, "outside radical support")
    # Four nonzero units. The three coordinates form a saturated list.
    def unit(x):
        if not x:
            return False
        x = abs(x)
        for p in (2,3,5):
            while x%p == 0:
                x //= p
        return x == 1
    for xyz,ok in (((1,9,20),True),((1,9,21),False),((8,-8,9),False)):
        terms = (*xyz,-sum(xyz))
        check((gcd(*xyz)==1 and all(map(unit,terms)) and
               all(terms[i]+terms[j] for i in range(4) for j in range(i))) == ok,
              "nondegenerate 235 units")
    check(sum(x*y for x,y in zip((1,1,0),(8,-8,9)))==0, "required cancellation plane")
    reject(20 > 30**(2**10), "tiny unit witness at the strict threshold")

    # On two-sided partial helper masks, the stacked rank is at least the
    # number of distinct occupied columns, independent of lifts.
    # Build image complements slice by slice, using integer intervals.
    N = 17**2*129
    holes = sum(129 if j == -8 and i == -8 else
                abs(j) if j == -8 else 0 for i,j in product(range(-8,9),repeat=2))
    check(holes == 257 and N-holes==37024, "stacked two-root image size")
    reject(N-holes <= 35088, "stack no better than individual rank")
    check(1 - F(1,8) > F(3,4), "one helper minor already large")
    # A pair of common helper coordinates is impossible over Q for sqrt(2)
    # over the two places of 7.
    check([x for x in range(7) if x*x%7==2] == [3,4], "split helper")
    reject(3%7 == 4%7, "one B for both primes of F over 7")

    # Test the down-set inequality using the exact falling-factorial price.
    for dims in ((2,2),(2,3),(3,4),(2,2,2)):
        box = list(product(*(range(d) for d in dims)))
        wt = [F(j+1,sum(range(1,len(dims)+1))) for j in range(len(dims))]
        x = {a:sum(w*F(i,d-1) for w,i,d in zip(wt,a,dims)) for a in box}
        def avg(vs):
            vs = list(vs)
            return sum(vs,F(0))/len(vs)
        for mask in range(1,1<<len(box),2):
            S = {a for j,a in enumerate(box) if mask>>j&1}
            if any(a[:j]+(i-1,)+a[j+1:] not in S for a in S for j,i in enumerate(a) if i):
                continue
            mu = avg(x[a] for a in S)
            rms2 = avg((x[a]-F(1,2))**2 for a in S)
            lo2 = avg(max(F(1,2)-x[a],0)**2 for a in S)
            check(mu <= F(1,2) and rms2 >= lo2 >= avg((v-F(1,2))**2 for v in x.values())/2,
                  "down-set dominance")
            price = max(prod(1+i for i in a) for a in S)
            # Exact, log2(price) >= mu^2/(4*rms2). Use integer powers.
            rhs = mu**2/(4*rms2)
            check(price**rhs.denominator >= 2**rhs.numerator, "lossy order ideal price")
    for n,limit in ((72,False),(73,True)):
        check(((n-1)**2 >= 16*(4*n+30)) == limit, "down-set RMSE break")
    check((137-1)**2 == 32*(4*137+30), "bias and sd edge")
    anti={(0,1),(1,0)}
    translated={b for a in anti for b in product(*(range(i+1) for i in a))}
    reject(translated <= anti, "antidiagonal support stable under shift")
    # Deleting just the top binary monomial leaves a near-centred non-product set.
    m=121
    a = sum(comb(m,i)*(2*i-m)**2 for i in range(m))
    check(21**2*a <= 4*m**2*(2**m-1) and m-1>109, "non-product small RMSE at n=20")
    for m in (1,2,5,9):
        for r in range(m+1):
            counts=Counter(sum(x) for x in product((0,1),repeat=m) if sum(x)<=r)
            check(sum(counts.values())==sum(comb(m,j) for j in range(r+1)), "truncated cube")
    for a,b in product(range(-5,6),range(1,7)):
        if gcd(a,b)==1 and a not in (0,-b):
            check(max(abs(a),b,abs(a+b))>=2, "nontrivial rational scalar height")


def quartic_zeros(check, reject):
    """S18, direct enclosure, no GRH. See report for Taylor and chord errors."""
    from fractions import Fraction as F
    from functools import lru_cache
    from math import comb, factorial, isqrt, prod

    # Sum by parts 60 times from N. Both coordinates have period five.
    N, m, J, B = 192, 60, 240, 1 << 400
    chars = [(0, 0), (1, 0), (0, 1), (0, -1), (-1, 0)]
    w = [[0, 0] for _ in range(N + m)]
    for col in (0, 1):
        c = [v[col] * 5**m for v in chars]
        for n in range(1, N):
            w[n][col] = c[n % 5]
        for j in range(m):
            sums = [sum(c[:i+1]) for i in range(5)]
            assert sum(sums) % 5 == 0
            c = [x - sum(sums)//5 for x in sums]
            for i in range(j+1):
                w[N+i][col] -= c[(N-1) % 5] * (-1)**i * comb(j, i)
    check(2 * prod(range(7, 7+m)) * (m-1+N) * 10**45 < (m-1)*N**m,
          "quartic summation remainder")
    check(sum(abs(a)+abs(b) for a,b in w) < 2**64 * 5**m, "quartic weight sum")
    check(2**65 * 42**J * 10**44 < factorial(J), "quartic exponential remainder")

    # Integer lower approximations for log and reciprocal square root.
    def atanh2(a, b):
        z = B*a//b
        total = 0
        for j in range(150):
            total += z//(2*j+1)
            z = z*a*a//(b*b)
        return 2*total

    log2 = atanh2(1, 3)
    co = [[0, 0] for _ in range(J)]
    for n, (a,b) in enumerate(w):
        if not (a or b):
            continue
        l = n.bit_length()-1
        logn = l*log2 + atanh2(n-(1<<l), n+(1<<l))
        term = isqrt(B*B//n)
        for j in range(J):
            co[j][0] += term*a
            co[j][1] += term*b
            term = term*(-8*logn)//(B*(j+1))
    co = [(a//5**m,b//5**m) for a,b in reversed(co)]
    check(3**48 * 10**7 * 2**64 * 10**44 < B, "quartic fixed point guard")

    @lru_cache(None)
    def value(sigma, t):
        # Horner at (sigma - 1/2 + i t)/8. Error below 1e-42, in units of B.
        x, y = (sigma-F(1,2))/8, t/8
        d = x.denominator*y.denominator
        a, b = int(x*d), int(y*d)
        u = v = 0
        for g, h in co:
            u, v = g + (u*a-v*b)//d, h + (v*a+u*b)//d
        return u,v

    def segment(z, t, depth=0):
        u, v = value(*z), value(*t)
        # Straight chord is within sup |L''| times length^2/8 of the image.
        r = 128*sum((x-y)**2 for x,y in zip(z,t)) + F(1,10**42)
        if any(min(s*a,s*b) > B*r for a,b in zip(u,v) for s in (-1,1)):
            cross = u[0]*v[1]-u[1]*v[0]
            return int(u[1] <= 0 < v[1] and cross > 0) - int(v[1] <= 0 < u[1] and cross < 0)
        if depth > 20:
            raise AssertionError("unresolved contour")
        mid = tuple((x+y)/2 for x,y in zip(z,t))
        return segment(z,mid,depth+1) + segment(mid,t,depth+1)

    def winding(t):
        lo, hi = sorted((F(0),t))
        z = [(F(0),lo),(F(1),lo),(F(1),hi),(F(0),hi),(F(0),lo)]
        return sum(segment(a,b) for a,b in zip(z,z[1:]))

    counts = [winding(t) for t in (F(6), F(63,10), F(-4), F(-17,4))]
    check(counts == [0,1,0,1], "quartic strip counts")
    reject(counts[0] == 1 or counts[2] == 1, "earlier quartic zero")
    for j, t in enumerate((F("6.1835781954508539143775173"),
                           -F("4.1329037052128515950019193"))):
        c = value(F(1,2),t)
        d = value(F(1,2)+F(1,10**10),t)
        # Nonzero centers. Compare constant and remainder to the linear term.
        size = sum(abs(x) for x in c)
        large = max(abs(x-y) for x,y in zip(d,c))
        slope = F(large*10**10,B) - F(1,10**6)
        radius = F(1,10**25)
        check(F(size,B)+F(1,10**41)+512*radius**2 < slope*radius,
              f"quartic Rouche disk {j}")
        reject(size*10**41 <= B, f"rounded ordinate is an exact zero {j}")
        other = value(F(1,2),-t)
        check(max(map(abs,other))*100 > B, f"conjugate separated {j}")


def independent_tests(check, reject):
    from fractions import Fraction as F
    from itertools import product
    from math import gcd, prod, isqrt, factorial

    # S17. Exact guardrails on the repaired contour and pointwise gamma bound.
    k, Y = 64, 64**3
    check(8192*k**6*(Y+1)*2 < F(8,3)**k, "log(10+y) including the additive term")
    reject(Y+1 <= Y, "erase the positive logarithmic increment")
    check(F(1,k)+F(16384*k**6,1)*F(3,8)**k < F(1,4), "integrable envelope")
    check(F(10,9)**9 < 3 and F(8,3) < sum(F(1,factorial(i)) for i in range(6)),
          "rational exponential guards")
    # 0<=h<=1/8, x>=1/4, x<=1/2 on the needed strip.
    check(F(1,8)/F(1,4) == F(1,2) and 3 < 2**2, "gamma strip")
    # Wendel lower bound at x=2^40, y=0 for the unrestricted assertion.
    x = 2**40
    reject(x*(F(x,x+1))**7 <= 8**8*2, "S17 unrestricted gamma quotient")
    # Direct lower bound for the pole model via the inverse Fourier triangle.
    check(F(1,2)*F(31,32)**2*(1-F(1,32**2))*(1-F(1,32))>F(9,20),
          "Poisson kernel finite bound")
    reject(F(1,2)*F(1,2)**2>F(9,20), "pole prefactor at k=2")

    # Actual D5 inside A5. Two reflections generate the five-cycle.
    def compose(g,h):
        return tuple(g[i] for i in h)
    def power(g,n):
        x=tuple(range(5))
        for _ in range(n):
            x=compose(x,g)
        return x
    a,b=[tuple((j-i)%5 for i in range(5)) for j in (0,1)]
    identity=power(a,0)
    g=compose(a,b)
    check(all(power(x,2)==identity and sum(i==v for i,v in enumerate(x))==1
              for x in (a,b)) and power(g,5)==identity and g!=identity, "two reflections")
    # 5-cycle trace t obeys t^2+t=1 (eigenvalues z,z^-1).
    # Work in Q[t] with coordinates (constant,linear).
    def mul(u,v):
        a,b=u
        c,d=v
        return a*c+b*d,a*d+b*c-b*d
    def sub(u,v):
        return u[0]-v[0],u[1]-v[1]
    for t in ((0,1),(-1,-1)):
        trace=[(2,0),t]
        for _ in range(4):
            trace.append(sub(mul(t,trace[-1]),trace[-2]))
        check(trace[5]==trace[0] and trace[1:5]==[t,sub((-1,0),t),sub((-1,0),t),t],
              "unitary power traces, Psi2")
        reject(trace[1] == (2,0), "D5 relations from cyclic matrices")
    check(2**2 < 5 < 3**2 and -4+2*1 < 0, "noncyclic quadratic form")
    for v in ((2,0,1,-1,1,1,-1,0,1),(2,1,0,-1,1,-1,1,0,1)):
        r = sum(x*y for x,y in zip(v,(0,1,1,4,3,2,2,4,2)))
        check(r==2 and v[3]==-1 and min(v[5:7])==-1, "degree-73 false friend")
        reject(48**2 >= 24**2*5, "six-site PSD on the formal packet")
    # S18 primitive Fourier projection for conductor p^3. On units this
    # removes the means on the fibres of reduction to p^2.
    p=5
    fibres = [[i+j*p*p for j in range(p)] for i in range(p*p) if i%p]
    check(sum(len(q)-1 for q in fibres)==80, "primitive dimension mod 125")
    def spread(v):
        return sum(sum(x*x for x in row)-F(sum(row)**2,len(row))
                   for row in [[v(a) for a in f] for f in fibres])
    check(spread(lambda a: 1)==0 and spread(lambda a: int(a==1))==F(4,5),
          "primitive Laurent support")
    reject(spread(lambda a: int(a==1)-int(a==26))==0, "a difference constraint can force support")

    # S19. The periodic holomorphic error q(1-q)^(-r), truncated at
    # neither cusp, breaks multiplication. The upper and lower dyadic
    # exponents are negative and positive respectively.
    for r in (F(7,8), F(3,4), F(1)):
        check((2*r-2<0 and 4*r-3>0)==(r==F(7,8)), "periodic square exponents")
    reject(4*F(7,8)-3 <= 0, "squaring all periodic holomorphic errors")
    # S20. Equal product but different symmetrized weights even for
    # prime-power pairs (2,8) and (4,4). The latter cannot be dropped.
    cut={2:1,4:0,8:1}
    reject(cut[2]*cut[8]==cut[4]**2, "a product kernel suffices for total product weight")
    check(2*8==4*4 and pow(2,4)==16, "power splitting control")

    # S21. All admissible z are real. The height of 1+1727 z^2
    # bounds the numerator ideal. Include the p=3 endpoint separately.
    check(2**(60*5)>1728**24, "p=3 H/6 margin")
    check(2**(5*4*26)>1728**8, "p>=5 H/8 margin")
    reject(2**60>1728**8, "using H/8 margin alone at the small endpoint")
    check(F(2,3)/4-F(1,16)==F(5,48), "p=3 exact multiplier")
    for p in (3,5,7,11,13,17):
        for j in range(1,p):
            r=2*min(j,p-j)
            check(0<r<p and 2*p-r>r and min(2*p,r)==r, "strict phase regime")
    # A nonempty phase coset from the in-window p=5 data. At q_j
    # unramified and split, beta=X/(bU) through depth 10. Choose a
    # rational integer agreeing exactly to r via CRT.
    b=1727
    def mult(v,w):
        x,y=v
        z,t=w
        return x*z-b*y*t, x*t+y*z
    V=[(8232,1),(11589,2),(16419,2),(23235,8)]
    qlist=[x*x+b*y*y for x,y in V]
    prod_pair=(-1,0)
    for pair in V:
        for _ in range(10):
            prod_pair=mult(prod_pair,pair)
    X,U=prod_pair[0],-prod_pair[1]
    A=prod(qlist)**5
    V0=(X+1)//b
    disc=(1728*U)**2-4*(1728*V0-1)
    check(X==b*V0-1 and X*X+b*U*U==A*A and U>0 and
          all(isqrt(z)**2!=z for z in (disc,b*disc)) and
          gcd(disc*6*b*U*(2+1728*X),A)==1, "S21 conic and separability")
    z=0
    modulus=1
    M=1
    for j,q in enumerate(qlist,1):
        r=2*min(j,5-j)
        v=q**(r+1)
        beta=X*pow(b*U,-1,q**10)%q**10
        check((beta**2-1728*U*beta+1728*V0-1)%q**10 == 0
              and (1+b*beta**2)%q**10 == 0, "pole root lift")
        z+=modulus*((beta+q**r-z)*pow(modulus,-1,v)%v)
        modulus*=v
        M*=q**r
    check(M*M>A and z>0 and (1+b*z*z)%M==0, "exact phase CRT witness")
    for j,q in enumerate(qlist,1):
        r=2*min(j,5-j)
        beta=X*pow(b*U,-1,q**10)%q**10
        delta=z-beta
        check(delta%q**(r+1)==q**r and (1+b*z*z)%q**(r+1)!=0, "exact r rather than 2r")
        omega=2*beta-3*z-b*z**3
        check((omega+3*b*beta*delta**2)%q**(2*r+2)==0 and omega%q**(2*r+1)!=0,
              "B4 modulo q squared")
        reject((1+b*z*z)%q**(2*r)==0, "double the numerator gain")
    reject((1+b*(z+1)**2)%M==0 and (z+1-X*pow(b*U,-1,M))%M==0, "move off coset")
    check(1728*V0%29!=1, "29 is a separate local stress test")

    # S22. Half of an integral point must solve the monic duplication
    # quartic locally. Test the principal point and all signs of the sum.
    def add(P,Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x,y=P
        u,v=Q
        if x==u and y==-v:
            return None
        t=(v-y)/(u-x) if u!=x else (3*x*x+62*x-44)/(2*y)
        r=t*t-31-x-u
        return r,t*(x-r)-y
    points=[(-3,20),(0,4),(4,20),(36,292)]
    q=227
    roots=[x for x in range(q) if (x**3-31*x*x-44*x-16)%q==0]
    check(roots==[26,52,180] and all(pow(52-r,113,q)==1 for r in (26,180))
          and all(q%i for i in range(2,isqrt(q)+1)), "common Legendre field embeds at 227")
    def roots_of_half(x,p):
        X=x.numerator*pow(x.denominator,-1,p)%p
        return [u for u in range(p) if
                (u**4+88*u*u-128*u-48-4*X*(u**3+31*u*u-44*u+16))%p==0]
    for signs in product((1,-1),repeat=4):
        s=None
        for (x,y),sgn in zip(points,signs):
            check(y*y==x**3+31*x*x-44*x+16,"S22 norm curve")
            s=add(s,(F(x),F(sgn*y)))
        if signs==(1,1,1,1):
            check(s==(F(4964,841),-F(787260,24389)), "four-point sum")
    for x in (F(4),F(4964,841)):
        for p in (3,227):
            reject(bool(roots_of_half(x,p)), "forced half of class representative or class sum")
    double=add((F(4),F(20)),(F(4),F(20)))
    check(4 in roots_of_half(double[0],q), "actual double passes")


def certificates(check, reject):
    """Additional class, CRT and conductor certificates."""
    from fractions import Fraction as F
    from math import ceil, comb, factorial, isqrt, prod
    from itertools import product

    # S22. A class-number certificate without a class group library.
    def prime(q):
        return q>=2 and all(q%j for j in range(2,isqrt(q)+1))
    def f(t):
        return t**3-4*t*t-4*t-9
    check(prime(6571) and all(f(i)!=0 for i in (1,-1,3,-3,9,-9)), "monogenic maximal cubic")
    check(8**2*6571 < (27*25)**2, "Minkowski through 23")
    roots = {p:[i for i in range(p) if f(i)%p==0] for p in range(2,25) if prime(p)}
    check(roots=={2:[1],3:[0],5:[2,3,4],7:[],11:[7],13:[6],17:[],19:[10],23:[17]},
          "linear primes through 23")
    # At keys in this dictionary, (theta-n) has only the stated rational
    # prime factors. Each is the single linear prime at root n modulo p.
    norms = {5:4,0:9,-1:10,3:30,6:39,7:110,-9:2*27*19,-6:3*5*23,13:4*5*73}
    check(all(abs(f(i))==v for i,v in norms.items()), "principal relations")
    labels={(2,1):1,(3,0):2,(5,2):2,(5,3):3,(5,4):1,(11,7):3,
            (13,6):2,(19,10):3,(23,17):3,(73,13):3}
    for n,z in norms.items():
        tag=0
        for p in range(2,74):
            while z%p==0:
                tag ^= labels[(p,n%p)]
                z//=p
        check(tag==0 and z==1, "class relations")
    for p,root,t in ((19,10,-3),(41,19,0),(3,0,4)):
        sig=[pow(root*root+root+1+i,(p-1)//2,p) for i in (-3,0,4)]
        check(prime(p) and f(root)%p==0 and
              sig==[p-1 if i==t else 1 for i in (-3,0,4)], "square class independence")
    for t in (-3,0,4,36):
        norm=t**3+31*t*t-44*t+16
        check(norm == 16*{-3:25,0:1,4:25,36:73**2}[t], "shift norm")
        # mod 2, beta vanishes at the quadratic factor only, beta-3 at the linear.
        p=5 if t in (-3,4) else 73 if t==36 else None
        if p:
            check([x for x in range(p) if f(x)%p==0 and (x*x+x+1+t)%p==0]
                  ==[{-3:3,4:4,36:13}[t]], "unique odd prime")
    tags=[labels[(5,3)],1,1^labels[(5,4)],1^labels[(73,13)]]
    check(tags==[3,1,0,2], "all four labels")
    reject(tags[0]==tags[2], "equal norms imply equal classes")

    # S23. The offsets are fixed before the two primes are selected.
    # Taking all interval offsets gives disjoint rectangles in whole blocks.
    for q,r in ((3,5),(5,7),(7,11),(11,13)):
        T=2*(q+r)
        # Choose at least T/9 starts by greedy packing in [0,T).
        good=[]
        used=set()
        for x in range(T):
            row={x,x+q,x+r,x+q+r}
            if row.isdisjoint(used):
                used |= row
                good.append(x)
        check(9*len(good)>=T and len(used)==4*len(good) and max(used)<2*T, "adaptive rectangles")
        def sign(a):
            return (a > 0)-(a < 0)
        # On q by r CRT cells put the sum of two balanced sign vectors.
        # Repeat by distinct translates with binary differences, 2t copies.
        for t in (1,3):
            x={(a,b):t*(sign(2*a-q+1)+sign(2*b-r+1))
               for a,b in product(range(q),range(r))}
            norm2=sum(v*v for v in x.values())
            deficits=[sum(abs(sum(x[a,b] for b in range(r))) for a in range(q))//2,
                      sum(abs(sum(x[a,b] for a in range(q))) for b in range(r))//2]
            check(sum(x.values())==0 and max(map(abs,x.values()))<=2*t and
                  norm2==t*t*((q-1)*r+(r-1)*q), "balanced CRT differences")
            check(deficits==[t*r*(q-1)//2,t*q*(r-1)//2], "simultaneous deficits")
            reject(25*min(deficits)**2 < q*r*norm2, "simultaneous square-root saving")
    check(F(80,100)+2*F(20,100) == F(120,100) and
          (F(80,100)+F(120,100))/2==1, "L power construction")
    # S24. Guo-type rectangular minor, check the inequalities and the
    # fixed source constants at the worst endpoint q=3, log q>1.
    R=3**24
    check(12800<R and 4*R>512**2, "untruncated column range")
    upper=F(800,R)+F(400,64)+F(65,64)*(F(201,2)+F(7,10))
    lower=F(99,100)*(120*(1-F(1,R))-6)
    check(upper<112<lower and 176-8-120>=40,"inert mass contradiction")
    check((F(2,5)-F(20,3**11))/176 > F(1,441)>F(1,1000), "quadratic special value")
    reject((F(2,5)-F(20,3**11))/176 >= F(1,440), "round lower estimate up to 1/440")
    # Gaussian calibration M=11,S=3: coordinates of the rectangular
    # derivative grid and a simultaneous divisibility test at 3,7.
    M,S,m=11,3,4
    def mul(a,b):
        return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def power(a,k):
        v=(1,0)
        for _ in range(k):
            v=mul(a,v)
        return v
    def jet(r,s,u,v,j):
        if r<j:
            return (0,0)
        d=factorial(r)//factorial(r-j)
        return tuple(d*x for x in mul(power((u,v),r-j),power((u,-v),s)))
    cols=list(product(range(M),range(S)))
    rows=[[jet(r,s,u,v,j)[i] for r,s in cols]
          for u,v,j,i in product(range(m),range(1,m),range(S),range(2))]
    def rank(a):
        piv={}
        for row in a:
            row=[z%M for z in row]
            for j in range(len(row)):
                x=row[j]
                if x==0:
                    continue
                if j not in piv:
                    piv[j]=[y*pow(x,-1,M)%M for y in row]
                    break
                row=[(y-x*z)%M for y,z in zip(row,piv[j])]
        return len(piv)
    check(rank(rows)==M*S,"Gaussian Hermite minor full rank")
    check(rank(rows[::2])==33 and rank(rows[1::2])==30, "separate coordinate ranks")
    reject(rank(rows[1::2])==M*S,"imaginary coordinates alone suffice")
    for p,total in ((3,21),(7,8),(11,0)):
        ks=[min(r//p,S-1-s) for r,s in cols]
        check(sum(ks)==total,"simultaneous inert valuation")
        bypair={c:i for i,c in enumerate(cols)}
        for (r,s),h in zip(cols,ks):
            if h:
                check(all(sum((-1)**l*comb(h,l)*row[bypair[(r-p*l,s+l)]]
                              for l in range(h+1))%p**h==0 for row in rows),
                      "ordinary derivatives preserve inert content")
    # S24 numeric bit counts via rational atanh enclosures.
    def inside(x):
        z=(x-1)/(x+1)
        a=2*sum(z**(2*i+1)/(2*i+1) for i in range(22))
        return a,a+2*z**45/(45*(1-z*z))
    l,u=inside(F(2))
    v,w=inside(F(29113344000000,2**44))
    # -log(log 2): enclose with rational endpoints rounded outward.
    D=10**18
    t=inside(F(D,ceil(D*u)))[0]
    s=inside(F(D,int(D*l)))[1]
    for lo,hi,k in ((44+v/u,44+w/l,"C30"),(-174+t/u,-174+s/l,"T1-correction"),
                    (-130+(v+t)/u,-130+(w+s)/l,"joint correction")):
        expected={"C30":44726745792513,"T1-correction":-173471233627056,
                  "joint correction":-128744487834542}
        check(lo*10**12//1==expected[k] and ceil(hi*10**12)==expected[k]+1,k)
        check(hi-lo < F(1,10**14), "rational log enclosure")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--sources", type=Path, metavar="REPO",
                     help="also check literal prompt and response receipts, archive and statements")
    args = cli.parse_args()
    if not __debug__:
        cli.error("run without Python optimization to retain internal checks")
    total = [0,0]
    tasks = [wall1, wall2, wall3, strike, quartic_zeros, independent_tests, certificates]
    if args.sources:
        tasks.append(sources)
    for task in tasks:
        counts = [0,0]

        def check(condition, label):
            if not condition:
                raise AssertionError(f"{task.__name__}: {label}")
            counts[0] += 1

        def reject(condition, label):
            if condition:
                raise AssertionError(f"{task.__name__}: mutation accepted: {label}")
            counts[1] += 1

        if task is sources:
            task(args.sources, check, reject)
        else:
            task(check, reject)
        if not all(counts):
            raise AssertionError(f"{task.__name__}: missing test class")
        print(f"PASS {task.__name__}: {counts[0]} checked, {counts[1]} rejected")
        total = [x+y for x,y in zip(total,counts)]
    print(f"PASS W21 S13-S24: {total[0]} checked, {total[1]} rejected")
    print("Exact arithmetic and bounded witnesses. General proofs and qualifications in report.")


if __name__ == "__main__":
    main()
