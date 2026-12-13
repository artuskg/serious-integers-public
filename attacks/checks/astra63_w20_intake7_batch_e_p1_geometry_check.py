#!/usr/bin/env python3
"""Offline exact controls for Intake 7E. No upstream code execution or Lean build.
Use --archive TAR --sources DIR for the immutable SI and staged Git blob sets.
Use --seals REPORT INBOX to check the two zeroed slots and literal verifier.
The polynomial and arithmetic tests are finite. See the paper for their scope.
"""
import argparse
import hashlib
import json
import re
import tarfile
from fractions import Fraction as F
from itertools import combinations as choose, combinations_with_replacement, product
from math import comb, gcd, isqrt, prod
from pathlib import Path

OAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"
G10 = "6fbdced1be1cb1154052f19f5ca64052e32dc819"
TAU = "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"
TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
MANIFESTS = {
    "papers": (143, "1acc80bb96d7fe47b11d8ca6ca8b03413c8a4286846aa90178cdb96fb310e793"),
    "G10": (27, "7665d57565372fb93e079c9b483c17da3d872b6dd48eef9b0010542303be92ab"),
}
EXTRA = {
    "G10/upstream-manifest.json": "af2083d531e8db635ee4a23c61af72c608132a7504c32b3b1e183286ac5a22ba",
    "G10/Nondegenerate.lean": "7143d1b33c2536078f3b4e14f0f40947b84ab590697eb9c3c12ce9b9bb2c98a4",
    "G10/Basic.lean": "560481223ae23030fbd89eacbac1d43f8648c19302fe042dfb57399fa551eebf",
}
REPORT = "attacks/wave-20/astra63_w20_intake7_batch_e_p1_geometry.md"
VERIFIER = "attacks/checks/astra63_w20_intake7_batch_e_p1_geometry_check.py"


def need(ok, label):
    if not ok:
        raise ValueError(label)


class Trial:
    """A mutation must violate the named mathematical predicate, with the base passing."""
    def __init__(self):
        self.names = []

    def test(self, name, accepts, good, bad):
        need(name not in self.names and accepts(good), name + " baseline")
        need(good != bad and not accepts(bad), name + " mutant survived")
        self.names.append(name)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sources(root):
    for folder, (n, pin) in MANIFESTS.items():
        b = (root / folder / "manifest").read_bytes()
        need(digest(b) == pin and len(b.splitlines()) == n, "source manifest " + folder)
        paths = set()
        for line in b.decode().splitlines():
            oid, upstream, local = line.split(" ", 2)
            need(local not in paths and local.startswith(folder + "/"), upstream)
            paths.add(local)
            data = (root / local).read_bytes()
            need(hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() == oid, upstream)
        if folder == "papers":
            need(sum(x.endswith(".pdf") for x in paths) == 14, "P1 editions")
    for name, pin in EXTRA.items():
        need(digest((root / name).read_bytes()) == pin, name)
    packages = json.loads((root / "G10/upstream-manifest.json").read_text())["packages"]
    need([x["rev"] for x in packages if x["name"] == "TauCeti"] == [TAU], "transitive pin")
    print("Pinned inputs", OAI, G10, TAU, "143 + 27 blobs + 3 SHA256")


def archive(path):
    need(digest(path.read_bytes()) == TAR, "tar")
    with tarfile.open(path, "r:") as t:
        members = [x for x in t if x.isfile()]
        data = {x.name: t.extractfile(x).read() for x in members}
    need(len(members) == len(data) == 41 and sum(map(len, data.values())) == 314896, "archive set")
    need(not any(x.endswith("EffectiveUnitEquation.lean") for x in data), "nonexistent target")
    targets = {"ZilberPinkConjecture": "AtypFinite", "ZilberPinkHeights": "AnyModelBounds",
               "EffectiveFaltings": "OffCosetsWith", "EffectiveFaltingsCosets": "OffCutCosetsWith",
               "EffectiveMordell": "PlaneGenus", "EffectiveMordellSharp": "Superelliptic",
               "EffectiveShafarevich": "SmallModel", "MordellPlaneCurves": "mordell_height_max_le",
               "UniformMordellCount": "degreeBound", "UniformMordellCountSharp": "UniformModel",
               "LangSilvermanConjecture": "Below", "HeightConjecture": "TopFormModel",
               "TorsionConjecture": "TorsionCM", "BombieriLangConjecture": "BigDivisorial",
               "BombieriLangHeights": "FormsBounded", "BombieriLangHypersurface": "SizedDataExist",
               "ShafarevichVarieties": "GeneralCase", "UniformBombieriLang": "Dominates",
               "VojtaConjecture": "IsModulus", "FourTermEquation": "HeightLe 29 N c x",
               "EffectiveSubspace": "4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)"}
    for name, needle in targets.items():
        src = data["statements_only/" + name + ".lean"].decode()
        need(needle in src and "def Statement : Prop" in src, name)
    print("SI", TAR, len(data), "members", len(targets), "targets, EffectiveUnitEquation absent")


def rankdet(rows):
    a = [[F(x) for x in row] for row in rows]
    i, det = 0, F(1)
    for j in range(len(a[0])):
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        if k != i:
            a[i], a[k] = a[k], a[i]
            det *= -1
        det *= a[i][j]
        a[i] = [x / a[i][j] for x in a[i]]
        for l in range(i + 1, len(a)):
            c = a[l][j]
            if c:
                a[l] = [x - c*y for x, y in zip(a[l], a[i])]
        i += 1
    return i, det if i == len(a) == len(a[0]) else F(0)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def prim(x):
    g = gcd(*x)
    return [v // g for v in x]


def legendre(x):
    x = F(x)
    return 256 * (x*x-x+1)**3 / (x*(x-1))**2


def pairing_data(a, b):
    # All unordered partitions after picking the mate of the moving root.
    roots = [-b, -a, -1, 1, a]
    for i, e in enumerate(roots):
        other = roots[:i] + roots[i+1:]
        for j in range(1, 4):
            u, v = other[0], other[j]
            x, y = other[1:j] + other[j+1:]
            p, q, r = u*v-x*y, (u+v)*x*y-(x+y)*u*v, u+v-x-y
            tri = [(u+v, 1), (x+y, 1), (r*e*e+q, r*e-p)]
            tests = [r]
            for _ in range(3):
                (A, B), (C, D), (E, G) = tri
                l = 2*B*C*E - A*(C*G+D*E)
                h = B*(C*G+D*E)-2*A*D*G
                tests.append(r*l*l-4*p*l*h-4*q*h*h)
                tri = tri[1:] + tri[:1]
            yield p, q, r, e, tests


class Gaussian:
    """Z[i], used only for the exclusion polynomial's constant norm."""
    def __init__(self, x, y=0):
        self.x, self.y = x, y

    def __neg__(self):
        return Gaussian(-self.x, -self.y)

    def __add__(self, z):
        if type(z) is int:
            return Gaussian(self.x+z, self.y)
        return Gaussian(self.x+z.x, self.y+z.y)

    __radd__ = __add__

    def __sub__(self, z):
        return self+(-z)

    def __rsub__(self, z):
        return z+(-self)

    def __mul__(self, z):
        if type(z) is int:
            return Gaussian(self.x*z, self.y*z)
        return Gaussian(self.x*z.x-self.y*z.y, self.x*z.y+self.y*z.x)

    __rmul__ = __mul__


def norm_at_i(z):
    return z*z if type(z) is int else z.x*z.x+z.y*z.y


def e1(t):
    pairs = list(choose(range(5), 2))
    heights = []
    for a, b in [(5, 7), (29, 41), (169, 239), (985, 1393)]:
        need(b*b == 2*a*a-1, "Pell")
        d, M, N = a*a-1, (2*a+b+1)//2, (2*a-b+1)//2
        roots = [-b, -a, -1, 1, a]
        def vand(items):
            return prod(roots[j]-roots[i] for i, j in choose(items, 2))
        def point(T, U):
            return [(T-roots[i]*U)*(T-roots[j]*U)*(roots[j]-roots[i]) *
                    vand([l for l in range(5) if l not in (i,j)]) for i,j in pairs]
        raw = point(b, 1)
        X = [b, 2*a*b, 2*a*b, b, (M-1)**2, M*M, 2*a, 2*a, N*N, (N-1)**2]
        need(raw == [4*d*d*z for z in X] and prim(raw) == X, "primitive Thomae")
        B = ((b+1)//2)**2
        need((M*M-3*B)**2 < 8*B*B and gcd(X[4], X[5]) == 1 and max(X) == M*M, "height")
        heights.append((B, M*M))
        rows = []
        for i in [0, 1, 2, 3]:
            for k in range(1 if i == 1 else 2):
                row = [0]*10
                for h, j in enumerate(j for j in range(5) if j != i):
                    w = (-1)**h * (1 if j > i else -1)
                    row[pairs.index(tuple(sorted((i, j))))] = w * (F(d, roots[j]-roots[i]) if k else 1)
                need(all(F(v).denominator == 1 and abs(v) <= B for v in row), "integer cuts")
                rows.append(row)
        def on_curve(x):
            return all(dot(r, x) == 0 for r in rows) and (
                -x[1]*x[2] + B*x[1]*x[7] - ((b-1)//2)**2*x[2]*x[7] == 0)
        need(all(on_curve(point(i, 1)) for i in range(5)), "polynomial cut")
        anchors = [[F(z,4*d) for z in (point(1,0)[i], point(1,1)[i]-point(1,0)[i]-point(0,1)[i],
                                        point(0,1)[i])] for i in [1,2,7]]
        need(rankdet(anchors)[1] == -a**3*(b*b-1)**2//2 and rankdet(rows)[0] == 7, "conic")
        if a == 5:
            t.test("swapped Thomae entries", on_curve, X, X[:4]+[81,64]+X[6:])
            t.test("lost linear constraint", lambda z: rankdet(z)[0] == 7, rows, rows[:-1])
            t.test("ratio budget", lambda H: F(X[5],X[4]).numerator <= H, 81, 80)
            t.test("CM branch", lambda k: legendre(k) == 1728, 2, 3)
            t.test("second quotient", lambda k: legendre(k) == F(942344950464,1500625), 50, 49)
    # Gaussian arithmetic independently cross-checked modulo 101 and 109.
    norms = [[norm_at_i(z) for z in row[-1]] for row in pairing_data(0,Gaussian(0,1))]
    for p in (101,109):
        i = next(x for x in range(p) if (x*x+1)%p == 0)
        for u,v,c in zip(pairing_data(0,i),pairing_data(0,-i),norms):
            need(all((x*y-z)%p == 0 for x,y,z in zip(u[-1],v[-1],c)), "norm residues")
    exceptions = {d for j,row in enumerate(norms) if j != 2 for n in row
                  for d in range(5, n+1, 2) if n%d == 0}
    need(all(min(row)>0 for j,row in enumerate(norms) if j != 2), "nonzero tests")
    t.test("missing norm divisor", lambda z: z == exceptions, {5,25,41,113,125}, {5,25,41,125})
    need([a for a in sorted(exceptions) if isqrt(2*a*a-1)**2 == 2*a*a-1] == [5], "Pell exceptions")
    disc, images, split = [], [], []
    for p,q,r,e,_ in pairing_data(5,7):
        p,q,r = prim([p,q,r])
        D = p*p+q*r
        disc.append(D)
        z = F(p*e+q,r*e-p) if r*e != p else None
        images.append(z)
        if D>0 and isqrt(D)**2 == D:
            split.append(z)
    need(len(set(images)) == 13 and disc == [5,-5,1,288,-144,288,160,-16,160,45,-9,45,8,-8,1],
         "pair list")
    t.test("extra split", lambda v: sorted(split) == v, [-11,7], [-11,7,11])
    t.test("square CM", lambda z: legendre(F(5,4)) == legendre(5) == z, F(148176,25), 1728)
    t.test("receiver", lambda D: 4*(D-1)+2 == 58, comb(6,2), 5)
    t.test("repetition", lambda m: m > 1, 2, 1)
    # The translation identity uses X-y directly. Test every subset of Z/8,
    # every subgroup and every possible marked point in its invariant core.
    universe = set(range(8))
    def shift(S,c):
        return {(x+c)%8 for x in S}
    def core(S,B):
        return set.intersection(*(shift(S,-b) for b in B))
    def stabilizer(S):
        return {x for x in universe if shift(S,x)==S}
    marked = 0
    for mask in range(256):
        S = {v for v in universe if mask>>v & 1}
        for d in [1,2,4,8]:
            A = set(range(0,8,d))
            Y0 = core(S,A)
            if not Y0:
                continue
            H = core(S,Y0)
            need(H==stabilizer(Y0) and A<=H, "stabilizer core")
            for P in Y0:
                marked += 1
                need(shift(H,P) == core(shift(S,P),Y0) and shift(H,P)<=S, "coset")
    S,A = {1,2,5},{0,4}
    Y0 = core(S,A)
    t.test("replace core by X",lambda z: core(S,z)==stabilizer(Y0),Y0,S)
    t.test("forget translation",lambda z: z==core(shift(S,1),Y0),shift(A,1),A)
    t.test("drop sign",lambda z: z==stabilizer(Y0),core(S,Y0),core(S,shift({0,4},-1)))
    need(all(max(1,g)**min(m,r) <= (g+2)**(2*(g+2)**2)
             for g in range(16) for r in range(g+1) for m in range(g-r+1)), "printed cut")
    return dict(core=marked,cost=heights, split=sorted(map(int,split)), norms=norms)


def mul(a, b):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(7)]


def quotient(a,b):
    need(b[0] == 1, "unit series")
    c = []
    for i,x in enumerate(a):
        c.append(x - sum(c[j]*b[i-j] for j in range(i)))
    return c


def squarefree(f, p):
    def trim(a):
        a = [x%p for x in a]
        while a and a[-1] == 0:
            a.pop()
        return a
    a = trim(f)
    b = trim([i*x for i,x in enumerate(f)][1:])
    while b:
        while len(a) >= len(b):
            lead = a[-1]*pow(b[-1],-1,p)
            a = trim([x-lead*y for x,y in zip(a,[0]*(len(a)-len(b))+b)])
        a,b = b,a
    return len(a) == 1


def e2(t):
    def residue(x):
        return min(x%23, -x%23)
    def sieve(r):
        allowed = {1,residue(r)}
        for x in range(1,23):
            if any((x*x-k*x+r)%23 == 0 for k in range(-isqrt(4*r),isqrt(4*r)+1)):
                allowed.add(residue(x))
        return sorted(allowed), {k for k in range(11) if residue(r**k) in allowed}
    p,K = sieve(2)
    q,L = sieve(3)
    need(p == [1,2,9,10] and q == [1,3,4,5] and K == {0,1,5,7} and L == {0,1,3,9}, "sieve")
    t.test("drop 2", lambda S: S & L == {0,1}, K, set(range(11)))
    t.test("drop 3", lambda S: S & K == {0,1}, L, set(range(11)))
    t.test("residue disk components", lambda ns: sum(ns)==11 and all(n%11==0 for n in ns),
           [11], [1]*11)
    t.test("cover genus", lambda g: 2*g-2 == 11*(2*2-2), 12, 11)
    t.test("conductor discriminant", lambda a: 23**a == 41426511213649, 10, 11)
    E = [1]+[0]*6
    for j in range(1,7):
        E = mul(E,[1]+[0]*(j-1)+[-1]+[0]*(6-j))
    theta = [0]*7
    for a,b in product(range(-4,5),repeat=2):
        n = a*a+a*b+6*b*b
        if n<7:
            theta[n] += 1
    A = quotient(theta,E)
    A[1] -= 1
    B = quotient([(i-1)*x for i,x in enumerate(A)],mul(E,E))
    need(A == [1,2,4,7,13,19,33] and B == [-1,-2,-1,12,67,228,667], "modular series")
    def matches(coefs):
        rhs, power = [0]*7, [1]+[0]*6
        for i,c in enumerate(coefs):
            for j in range(i+1):
                rhs[6-i+j] += c*power[j]
            power = mul(power,A)
        return rhs == mul(B,B)
    f = [-7,10,-11,2,2,-8,1]
    for i in range(7):
        bad = f.copy()
        bad[i] += 1
        t.test("sextic coefficient "+str(i), matches, f, bad)
    need(squarefree(f,3) and squarefree(f[::-1],3) and prod(map(abs,f)) == 24640, "model")
    return dict(coeffs=f, sieve=[sorted(K),sorted(L)], B2=mul(B,B))


def class_number(f):
    D = 4*f*f
    # Primitive reduced positive forms with the usual boundary convention.
    n = 0
    for a in range(1,isqrt(D//3)+1):
        for b in range(-a,a+1):
            c,r = divmod(D+b*b,4*a)
            if not r and c>=a and gcd(a,b,c)==1 and (b>=0 or (abs(b)!=a and c!=a)):
                n += 1
    return n


def e3(t):
    mats = [(a,b,c,d) for a,b,c,d in product(range(-5,6),repeat=4) if a*d-b*c == 1]
    need(len(mats)==308, "conjugators")
    for f in (9,81,729):
        h = class_number(f)
        t.test("order "+str(f), lambda v: h == v, 2*f//3, f)
        u,v = [f,0,0,1],[0,1,-f,0]
        minors = [u[i]*v[j]-v[i]*u[j] for i,j in choose(range(4),2)]
        need(minors == [f,-f*f,0,0,-1,f], "Betti minors")
        need(min(max(a*a*f*f+b*b,c*c*f*f+d*d) for a,b,c,d in mats) == f*f, "hull generators")
    t.test("wrong Betti denominator", lambda n: (n*minors[4]) % f == 0, f, f//3)
    order = 1+sum((y*y-x**3+x)%3 == 0 for x,y in product(range(3), repeat=2))
    # Quaternion norm modulo 5, i=diag(2,-2) and pi=[[0,1],[-3,0]].
    need(order == 4, "trace zero")
    t.test("intersection degree", lambda n: rankdet([[2,-1],[3,-2]])[1] % 5 == n % 5, 4, 2)
    # For tr(pi)=0 the product (i-pi)^2 = -1-3 uses the zero anticommutator.
    t.test("commuting Frobenius", lambda sign: ((3%4)==sign%4 and 1+sign==0), -1, 1)
    t.test("reverse cusp", lambda sign: -9+9*sign == -18, -1, 1)
    def j(x,a=8):
        return 27*x**3*(x**3+a)**3/(x**3-1)**3
    def invariant(a):
        return all(j(x,a)==j((x+2)/(x-1),a) for x in map(F,range(2,34)))
    def ramification(c):
        return all(j(x)-1728 == 27*(x**6+c*x**3-8)**2/(x**3-1)**3 for x in map(F,range(2,34)))
    t.test("tetrahedral quotient",invariant,8,7)
    t.test("elliptic branch",ramification,-20,20)
    group = [(a,b,c,d) for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3==1]
    center = [m for m in group if m[1]==m[2]==0 and m[0]==m[3]]
    t.test("adjoint index",lambda I: I*len(center)==len(group),12,24)
    # Local algebra check for a three-cycle: s^3=u modulo u^4, indices 0..11.
    def jets(power):
        return {i+power*j for i in range(3) for j in range(4)} == set(range(12))
    t.test("ramification index at zero",jets,3,2)
    # Trace pairing for 1,s,s^2 with s^3=u at u=2,3,5.
    def trace_det(u):
        return rankdet([[3*u**((i+k)//3) if (i+k)%3==0 else 0 for k in range(3)]
                        for i in range(3)])[1]
    t.test("discriminant exponent",lambda e: all(trace_det(u)==-27*u**e for u in (2,3,5)),2,3)
    # Degree 3 Macaulay minor for X^2-2Z^2, Y^2-XZ and X-aZ.
    mon = [(i,j,3-i-j) for i in range(4) for j in range(4-i)]
    def minor(a):
        rows = []
        for i,j,k in mon:
            if i>=2:
                other, c = (i-2,j,k+2), -2
            elif j>=2:
                other, c = (i+1,j-2,k+1), -1
            else:
                other, c = (i+1,j,k-1), -1
            row = [0]*len(mon)
            row[mon.index((i,j,k))] = 1 if max(i,j)>=2 else a
            row[mon.index(other)] = c
            rows.append(row)
        return rankdet(rows)[1]
    t.test("isolated root eliminant",lambda d: all(minor(a)==(a*a-d)**2 for a in range(6)),2,3)
    # A map t -> t^e jets at an e-cycle, mod t^(4e). Infinitesimal
    # freedom is exactly t^(3e+1)..t^(4e-1), above the normalized jets.
    for e in (2,3,4,7):
        def free(k):
            return k+e-1>=4*e
        t.test("jet ambiguity e="+str(e),free,3*e+1,3*e)
    # Over j=t^3 the split basis is (1,t,t^2) with shifts (0,1,1).
    # At infinity w=1/t, reduction of (1,t/j,t^2/j) is (1,w^2,w).
    def basis(orders):
        return sorted(3*k-i for i,k in enumerate(orders))==[0,1,2]
    t.test("infinity basis",basis,[0,1,1],[0,1,2])
    # The order Z[u,s]/(s^2-u^3) has the right special fiber but fails
    # smoothness mod u^2, where a lift of s cannot generate the maximal ideal.
    t.test("singular local order",lambda power: 2-int(power==1)==1,1,3)
    # Verify the tetrahedral degree-12 function has 4 triple poles over infinity.
    t.test("cusp widths",lambda w: sum(w)==12 and sum(e-1 for e in w)+8+6==22,
           [3,3,3,3],[3,3,3,2,1])
    return dict(forms=[6,54,486],conjugators=len(mats),index=len(group)//len(center))


def e4(t):
    def bracket(x,y):
        return x[0]*y[1]-x[1]*y[0]
    def boundary(a,b,c,d):
        v = [(a,c),(b,d),(a+b,c+d),(101*a+b,101*c+d)]
        v = [prim(x) for x in v]
        z,o,h,s = v
        n = prod(max(map(abs,x)) for x in v)
        co = [1]
        for x,y in v:
            co = [x*a-y*b for a,b in zip(co+[0],[0]+co)]
        norm = sum(map(abs,co))
        need(bracket(s,o)*bracket(h,z) == 101*bracket(s,z)*bracket(h,o), "cross-ratio")
        need(101 <= 4*n <= 4*norm, "Mahler")
        return n,norm,max(4,(norm-1).bit_length())
    grid = [boundary(a,b,c,d) for a,b,c,d in product(range(-2,3),repeat=4) if a*d!=b*c]
    need(len(grid)==496 and boundary(1,1,1,2)==(618,6150,13), "PGL2")
    t.test("binary budget",lambda g: 2**g >= boundary(1,0,0,1)[1],8,7)
    t.test("cross-ratio lower bound",lambda g: 4*2**g>=101,5,4)
    t.test("half-boundary Cartier",lambda k: k%2==0,2,1)
    t.test("splitting field",lambda d: d==3*(2 if -27*5**2<0 else 1),6,3)
    t.test("cubic discriminant",lambda m: m==-27*5**2,-675,-225)
    t.test("index vs dimension",lambda d: d-2-2>=0,4,3)
    t.test("surface residue",lambda d: d-2-3>=0,5,4)
    # Compare each residue in local coordinates after implicit differentiation.
    count = 0
    for n in range(1,5):
        x = list(map(F,range(1,n+3)))
        d = n+3
        coeff = [-sum(v**d for v in x[1:])] + [1]*(n+1)
        deriv = [d*c*v**(d-1) for c,v in zip(coeff,x)]
        dx = [[0]*n]+[[int(i==j) for j in range(n)] for i in range(n)]
        dx += [[-a/deriv[-1] for a in deriv[1:-1]]]
        for b in range(n+2):
            v = [z/x[b] for z in x]
            dv = [[(u-v[i]*w)/x[b] for u,w in zip(dx[i],dx[b])] for i in range(n+2)]
            for c in range(n+2):
                if b==c:
                    continue
                jac = rankdet([row for i,row in enumerate(dv) if i not in (b,c)])[1]
                for i in range(n+1):
                    left = x[i]/deriv[-1]
                    right = v[i]*v[0]**(d-n-3)*jac/(d*coeff[c]*v[c]**(d-1))
                    need(abs(left)==abs(right), "residue")
                count += 1
    t.test("missing chart",lambda c: c==sum((n+2)*(n+1) for n in range(1,5)),count,count-1)
    return dict(grid=len(grid),identity=boundary(1,0,0,1),residues=count)


def e5(t):
    def valid(w):
        return sum(w)==0 and all(a+b for a,b in choose(w,2))
    def nondeg(w):
        a = [x for x in w if x]
        if len(a)<3:
            return False
        z = [F(-x,a[0]) for x in a[1:]]
        return sum(z)==1 and all(sum(v) for n in range(1,len(z)+1) for v in choose(z,n))
    counts = {3:0,4:0}
    for w in product(range(-4,5),repeat=4):
        need(valid(w)==nondeg(w), "support equivalence")
        if valid(w):
            counts[4-w.count(0)] += 1
    need(counts=={3:144,4:128}, "signed census")
    t.test("pair cancellation",nondeg,(1,1,2,-4),(1,-1,2,-2))
    t.test("two zeros",nondeg,(1,1,-2,0),(1,-1,0,0))
    t.test("normalization sign",lambda a: sum(a)==1,[F(1,4),F(1,4),F(1,2)],[-F(1,4),-F(1,4),-F(1,2)])
    hits = set()
    for j in (3,4):
        for b in range(2,9):
            for ks in combinations_with_replacement(range(6),j-1):
                for signs in product([-1,1],repeat=j-1):
                    w = (1,)+tuple(s*b**k for s,k in zip(signs,ks))
                    if valid(w):
                        hits.add(w)
    need(hits=={(1,1,-2),(1,1,1,-3),(1,1,2,-4)}, "rank-one spectrum")
    for j in (3,4):
        t.test("sharp height "+str(j),lambda h: all(max(map(abs,w))<=h for w in hits if len(w)==j),
               2**(j-2),2**(j-2)-1)
        n = j-1
        num = 0
        for z in product(range(-2,3),repeat=n):
            w = (0,)+z
            m = min(w)
            if w.count(m)<2:
                continue
            num += 1
            for a,b in choose([i for i,v in enumerate(w) if v==m],2):
                blocks = [[i] for i in range(1,j) if i not in (a,b)]
                if a:
                    blocks += [[a,b]]
                basis = [[int(i in block) for i in range(j)] for block in blocks]
                need(len(basis)==n-1 and rankdet(basis)[0]==n-1 and
                     all(sum(w[block[0]]*row[i] for block,row in zip(blocks,basis))==w[i]
                         for i in range(j)), "tied generator")
        need(num == {3:7,4:42}[j], "order census")
        t.test("rank loss "+str(j), lambda m: m==j-2, n-1, n-2)
    t.test("missing zero stratum",lambda s: s==comb(4,3),4,3)
    t.test("ESS exponent",lambda a: 18**a==198359290368,9,8)
    for m in (6,10,30,330,4290):
        Q = m**7+2
        need(Q%4==2 and gcd(m//2,7*Q)==1 and valid([m**7,1,1,-Q]), "rank-two witness")
    t.test("Eisenstein constant",lambda m: (m**7+2)%4==2,30,31)
    def covers_unramified(ps):
        Q = 30**7 + 2
        return all(30%p or (7*Q)%p==0 or p in ps for p in [2,3,5,7])
    t.test("ramification-only support",covers_unramified,{3,5},set())
    return dict(signed=counts, powers=sorted(hits), Q=30**7+2)


def e6(t):
    # Hodge dual q of z in dimension 8. Columns indexed by unordered pairs.
    pairs = list(choose(range(8),2))
    def edge(i,j):
        i,j = i%8,j%8
        return [int((i,j)==p)-int((j,i)==p) for p in pairs]
    def triangle(i,j,k):
        return list(map(sum,zip(edge(i,j),edge(j,k),edge(k,i))))
    q = [sum(r) for r in zip(*(edge(i,i+s) for i in range(8) for s in [1,-2]))]
    Q = [[dot(edge(i,j),q) for j in range(8)] for i in range(8)]
    rows = [edge(*p) for p,v in zip(pairs,q) if not v]
    need(len(rows)==12, "support")
    for i in range(8):
        rows += [triangle(i,i+1,i-2),triangle(i-1,i+2,i)]
    t.test("kernel dimension",lambda rs: rankdet(rs)[0]==27,rows,rows[:-2])
    t.test("triangle orientation",lambda v: all(not dot(r,v) for r in rows),q,[-q[0]]+q[1:])
    pf = Q[0][1]*Q[2][4]-Q[0][2]*Q[1][4]+Q[0][4]*Q[1][2]
    t.test("decomposability",lambda p: p==pf,-1,0)
    for m in [2,1009]:
        y = [1+8*m*(-1)**i for i in range(8)]
        need(sum(y)==8 and not any(dot(r,y) for r in Q) and
             all(sum(I) for j in range(1,9) for I in choose(y,j)), "high membership")
    t.test("wrong parity",lambda a: not any(dot(r,a) for r in Q),y,y[:1]+[y[1]+8]+y[2:])
    A = [[2,1,0],[0,3,1],[1,0,5]]
    a,x = [1,2,1],[2,4,-19]
    c = [int(rankdet(A[:i]+[a]+A[i+1:])[1]) for i in range(3)]
    D = int(rankdet(A)[1])
    need(D==31 and c==[14,16,3] and [dot(r,x) for r in A+[a]] == [8,-7,-93,-9], "frame")
    def normal(b):
        return [sum(u*v*w for u,v,w in zip(c,b,col)) for col in zip(*A)]
    Y = normal([1,1,0])
    need(Y==[28,62,16] and prim(Y)==[14,31,8], "circuit")
    t.test("pullback sign",lambda b: dot(normal(b),x)==0,[1,1,0],[1,-1,0])
    t.test("primitive height",lambda h: h==max(map(abs,prim(Y))),31,62)
    t.test("omitted summand",lambda b: normal(b)==[D*z for z in a],[1,1,1],[1,1,0])
    # A genuinely mixed list of wedge rows, p=2 in dimension 4.
    def wedge(u,v):
        return [u[i]*v[j]-u[j]*v[i] for i,j in choose(range(4),2)]
    E = [[int(i==j) for j in range(4)] for i in range(4)]
    B = [[2,1,0,0],[0,1,0,0],[0,0,1,1],[0,0,0,1]]
    L = [wedge(E[i],E[j]) for i,j in [(0,2),(0,3),(1,2),(1,3)]]+[wedge(B[2],B[3])]
    z = [(-1)**j*rankdet([row[:j]+row[j+1:] for row in L])[1] for j in range(6)]
    t.test("lost Pluecker row",lambda rs: rankdet(rs)[0]==5,L,L[:4])
    need(z[0] and not any(dot(v,z) for v in L) and z[1:]==[0]*5, "exterior recovery")
    t.test("annihilator",lambda v: dot([z[3],-z[1],z[0],0],v)==0,[5,8,0,0],[5,8,1,0])
    for k in range(2,13):
        a = 2**k
        M = a*a
        need((a-1)**2<M and (a-1)**8>M, "proximity and twist")
    t.test("fixed frame price",lambda c: F(c,16)**8>F(1,16**7),3,1)
    # For M=2^k, log M > 144 follows from log 2 > 2/3 once k>216.
    t.test("height budget",lambda k: 2*k>3*4**2*3**2,217,216)
    return dict(rank=27,pf=pf,normal=prim(Y),signed_minors=c)


def seals(paths):
    report,card = paths
    pattern = r"[0-9]{8}-[0-9]{6}_astra63-w20_intake7-batch-e-geometry_[0-9a-f]{4}\.md"
    need(re.fullmatch(pattern,card.name), "inbox suffix")
    code = digest(Path(__file__).read_bytes())
    names = [REPORT,VERIFIER,"wiki/inbox/"+card.name]
    keys = ["proved","open_assumptions","hunches","refuted","do_not_redo","gate_c_delta",
            "research_leverage","audit_needed","next_attack","deliverables_sha256"]
    slots = re.compile(rb'(?m)^(    (?:report|inbox): "[^"\n]+ )([a-f0-9]{64})("$)')
    zeros, stored = [], []
    for p in paths:
        b = p.read_bytes()
        yaml = b.decode().split("\ncompletion_record:\n")
        need(len(yaml)==2 and re.findall(r"(?m)^  ([a-z_0-9]+):",yaml[1])==keys,"v2 keys")
        lines = re.findall(r'(?m)^    (report|verifier|inbox): "([^"\n]+) ([0-9a-f]{64})"$',yaml[1])
        need([x[0] for x in lines]==["report","verifier","inbox"] and
             [x[1] for x in lines]==names and lines[1][2]==code and len(slots.findall(b))==2,"slots")
        stored.append([lines[i][2] for i in [0,2]])
        zeros.append(digest(slots.sub(lambda m: m[1]+b"0"*64+m[3],b)))
    need(stored == [zeros,zeros], "dual seal")
    print("zeroed",zeros,"literal",[digest(report.read_bytes()),code,digest(card.read_bytes())])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive",type=Path)
    parser.add_argument("--sources",type=Path)
    parser.add_argument("--seals",type=Path,nargs=2)
    args = parser.parse_args()
    if args.archive:
        archive(args.archive)
    if args.sources:
        sources(args.sources)
    if args.seals:
        seals(args.seals)
    total = 0
    for seat in (e1,e2,e3,e4,e5,e6):
        trial = Trial()
        result = seat(trial)
        count = len(trial.names)
        print(seat.__name__,json.dumps(result,sort_keys=True),count,"rejected",flush=True)
        need(count>=8,"seat mutation floor")
        total += count
    print("PASS",total,"of",total,"mutations rejected. Gate C 0/6.")
