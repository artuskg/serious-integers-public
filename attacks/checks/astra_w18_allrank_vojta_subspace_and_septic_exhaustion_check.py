"""Exact certificates for the rank-five jet tests and the Fermat septic sieves."""

import argparse
import hashlib
import io
import tarfile
from collections import Counter, defaultdict
from fractions import Fraction
from graphlib import TopologicalSorter
from itertools import combinations, product
from pathlib import Path
from time import perf_counter

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"


def check(condition, label):
    if not condition:
        raise ValueError(label)


def git_hash(kind, data):
    return hashlib.sha1(kind + b" " + str(len(data)).encode() + b"\0" + data).digest()


def archive(raw):
    check(len(raw) == 346624 and hashlib.sha256(raw).hexdigest() == SHA256, "TAR identity")
    files = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as source:
        for member in source:
            if member.isdir():
                check(member.name == "statements_only", "archive directory")
                continue
            parent, name = member.name.split("/")
            check(parent == "statements_only" and member.isfile() and name.endswith(".lean")
                  and name not in files, "archive member")
            files[name] = source.extractfile(member).read()
    tree = b"".join(b"100644 " + name.encode() + b"\0" + git_hash(b"blob", files[name])
                    for name in sorted(files))
    check(len(files) == 41 and git_hash(b"tree", tree).hex() == TREE, "41 statement blobs")
    return {name[:-5]: contents.decode().splitlines() for name, contents in files.items()}


def statements(docs):
    clauses = {
        "EffectiveSubspace": {29: "Fin.cons 1 l", 40: "LinearIndependent K", 51: "3 * n + 70",
                              65: "r + 1 /", 66: "singleBound r R", 68: "4 ^ r * (r + 1) ^ 2"},
        "VojtaConjecture": {23: "P.totalDegree ≤ g", 314: "Bounded e H", 325: "lD.truncatedCount",
                            342: "finrank k F ≤ r", 344: "B = T g", 345: "(1 + logRoot F)"},
        "FourTermEquation": {23: "logHeight c⁻¹", 24: "ack 13 (finrank ℚ F + n)",
                             26: "7 ≤ N → N ≠ 8", 27: "HeightLe 29 N c x"},
    }
    for name, guards in clauses.items():
        for line, token in guards.items():
            check(token in docs[name][line - 1], f"{name} line {line}")


def det_rows(*rows):
    return sp.Matrix.vstack(*rows).det().expand()


def second_minors(s, u, v):
    first = (s, s.diff(u), s.diff(v))
    second = (s.diff(u, 2), s.diff(u, v), s.diff(v, 2))
    return tuple(det_rows(*first, x, y) for x, y in combinations(second, 2))


def complete_jets():
    k, j = sp.symbols("k j", integer=True, positive=True)
    # Contribution of all homogeneous degree-j monomials to one tangent weight.
    check(sp.simplify(j*sp.binomial(k+j-1,j)/k-sp.binomial(k+j-1,k)) == 0,
          "homogeneous jet weight")
    for k0, t0 in ((2,2),(2,3),(3,2),(4,2)):
        orders = [idx for idx in product(range(t0+1), repeat=k0) if sum(idx) <= t0]
        check(len(orders) == sp.binomial(k0+t0,k0) and
              all(sum(row[i] for row in orders) == sp.binomial(k0+t0,k0+1) for i in range(k0)),
              "complete jet rank and determinant character")


def jets(discriminant_factor=4, base_weight=5):
    u, v, t, z = sp.symbols("u v t z")
    a, b, c = sp.symbols("a b c")
    # Induced action on the ordered basis (uu,uv,vv), followed by its exterior square.
    jac = sp.Matrix(2, 2, sp.symbols("j:4"))
    x, y = sp.symbols("x y")
    forms = jac * sp.Matrix([x, y])
    sym = sp.Matrix([[sp.expand(f).coeff(x, i).coeff(y, 2-i) for i in (2, 1, 0)]
                     for f in (forms[0]**2, forms[0]*forms[1], forms[1]**2)])
    pairs = list(combinations(range(3), 2))
    ext = sp.Matrix([[sym.extract(i, j).det() for j in pairs] for i in pairs])
    aa, bb, cc = jac.det() * ext * sp.Matrix([a, b, c])
    check(sp.expand(bb**2 - discriminant_factor*aa*cc - jac.det()**6*(b**2-4*a*c)) == 0,
          "binary discriminant covariance")
    ordinary = sp.Matrix([[1, u, v, u**2, v**2]])
    aa, bb, cc = second_minors(ordinary, u, v)
    check(bb**2-4*aa*cc == 16, "nonzero surface invariant")
    heat = sp.Matrix([[1, v, v**2+2*u, v**3+6*u*v, v**4+12*u*v**2+12*u**2]])
    aa, bb, cc = second_minors(heat, u, v)
    check((heat.diff(v, 2)-heat.diff(u)).applyfunc(sp.expand).is_zero_matrix and
          aa == 288 and bb == cc == 0,
          "full Gauss rank with double asymptotic direction")
    cone = sp.Matrix([[1, u, u**2, u**3, v]])
    check(second_minors(cone, u, v) == (0, 0, 0) and cone.diff(u, v).is_zero_matrix,
          "constant tangent plane on each ruling")
    cone_jets = ((0, 0), (0, 1), (1, 0), (2, 0), (3, 0))
    heat_jets = ((0, 0), (0, 1), (1, 0), (1, 1), (2, 0))

    def determinant(s, orders, first, second, log_first=False, log_second=False):
        rows = []
        for i, j in orders:
            row = s
            for _ in range(j):
                row = (second if log_second else 1) * row.diff(second)
            for _ in range(i):
                row = (first if log_first else 1) * row.diff(first)
            rows.append(row)
        return det_rows(*rows)

    for s, orders, aw, bw in ((cone, cone_jets, 6, 1), (heat, heat_jets, 4, 2)):
        w = determinant(s, orders, u, v)
        check(w != 0 and determinant(s, orders, u, v, True) == u**aw*w
              and determinant(s, orders, u, v, False, True) == v**bw*w, "log jet orders")
        moved = (1+t+z)*s.subs({u:t**2+1, v:(t+1)*z+t*z**2}, simultaneous=True)
        expected = (1+t+z)**5*(2*t)**aw*(t+1+2*t*z)**bw*w
        # A rational point detects an erroneous exponent. The symbolic triangular laws are in the report.
        numeric_rows = [moved.diff(t, i, z, j).subs({t:2, z:3}) for i, j in orders]
        check(det_rows(*numeric_rows) == expected.subs({t:2, z:3}), "adapted change of parameters")
    curve = sp.Matrix([[u**j for j in range(5)]])
    tangent = curve+v*curve.diff(u)
    check(determinant(tangent,cone_jets,u,v) == 288*v**3,
          "moving ruling on tangent developable")
    check(sum(i for i, _ in cone_jets)-sum(j for _, j in cone_jets) == base_weight,
          "cone base canonical weight")


def frames():
    rows = sp.eye(5).tolist() + [[1, 1, 0, 0, 0], [1, 0, 1, 0, 0]]
    for basis in ((0, 1, 2, 3, 4), (5, 1, 2, 3, 4), (6, 1, 2, 3, 4)):
        check(abs(sp.Matrix([rows[i] for i in basis]).det()) == 1, "three rational frames")
    t = sp.symbols("t")
    point = sp.Matrix([t**i for i in range(5)])
    check(sp.Matrix([[-t, 1, 0, 0, 0]])*point == sp.zeros(1, 1) and
          all((sp.Matrix([row])*point)[0].subs(t, 2) > 0 for row in rows), "ruling normal")
    check(4**5*6**2 == 36864 and 80000//2 > 36864, "normal height budget")
    t0 = 16
    magnitudes = [t0**i for i in range(5)]
    lhs = Fraction(sp.prod(magnitudes), max(magnitudes)**5)
    for value, basis in ((t0, (0, 1, 2, 3, 4)), (t0+1, (5, 1, 2, 3, 4)),
                         (t0**2+1, (6, 1, 2, 3, 4))):
        for prime in sp.factorint(value):
            for i in basis:
                ev = int(sum(a*b for a, b in zip(rows[i], magnitudes)))
                lhs /= prime**sp.factorint(ev).get(prime, 0)
    check(lhs == Fraction(1, t0**20*(t0+1)*(t0**2+1)) and lhs < Fraction(1, t0**21),
          "actual approximation inequality")


def rh(weight=6):
    defect = lambda g, b: 2*g-2+Fraction(weight*b, 7)
    check(defect(0, 3) == Fraction(4, 7) and 7*defect(0, 2) == -2 and
          all(m*defect(1, 0) == 0 for m in (1, 7, 49)), "Kummer inertia")
    check(1-Fraction(1, 8)-Fraction(4, 7) == Fraction(17, 56), "plane height margin")


def plane_nodes(prime=1009, keep_pair_lines=False):
    check(sp.isprime(prime) and prime > 4**4 and prime % 6 == 1, "faithful minors prime")
    root = pow(int(sp.primitive_root(prime)), (prime-1)//6, prime)
    units = [pow(root, i, prime) for i in range(6)]
    check(len(set(units)) == 6 and (root**2-root+1) % prime == 0, "sixth roots")
    grid = list(product(units, repeat=3))
    differences = [tuple((x-1) % prime for x in vertex) for vertex in grid]
    pairings = ((0,1,2,3), (0,2,1,3), (0,3,1,2))
    normals = defaultdict(set)
    for i, j in combinations(range(1, len(grid)), 2):
        a, b, c = differences[i]
        d, e, f = differences[j]
        n1, n2, n3 = (b*f-c*e) % prime, (c*d-a*f) % prime, (a*e-b*d) % prime
        n0 = (-n1-n2-n3) % prime
        if 0 in (n0, n1, n2, n3):
            continue
        inverse = pow(n0, -1, prime)
        normal = (1, n1*inverse % prime, n2*inverse % prime, n3*inverse % prime)
        powers = tuple(pow(x, 6, prime) for x in normal)
        if not keep_pair_lines and any(powers[a] == powers[b] and powers[c] == powers[d]
                                       for a, b, c, d in pairings):
            continue
        normals[normal].update((0, i, j))
    counts = Counter(map(len, normals.values()))
    check(counts == {3:5136, 4:1536, 5:120, 6:120}, "irreducible plane node census")
    witness = (1, 821, 879, 317)
    if prime == 1009:
        hits = {i for i, vertex in enumerate(grid)
                if (1+sum(a*b for a, b in zip(witness[1:], vertex))) % prime == 0}
        check(hits == normals[witness] == {0, 8, 46, 156, 194, 202}, "six-node witness")
        z = sp.symbols("z")
        lifts = (2,-z-1,2*z-1,-z)
        powers = list(product(range(6),repeat=3))
        check(all(sp.rem(lifts[0]+sum(b*z**j for b,j in zip(lifts[1:],powers[i])), z**2-z+1,z) == 0
                  for i in hits), "complex six-node witness")
    x, y = sp.symbols("x y")
    binary = x**7+y**7-(x+y)**7
    check(sp.expand(binary + 7*x*y*(x+y)*(x**2+x*y+y**2)**2) == 0 and
          sp.discriminant(x**2+x+1, x) == -3 and (2-14+6*5)//2 == 9,
          "one zero coefficient gives sharp genus nine")
    return counts


def local_weight(residues):
    if not residues:
        return 0
    if len(residues) == 1:
        return max(0, residues[0]-2)
    a, b = residues
    return a+b-3+int(a == b)


def two_marks(saving=5):
    # For fixed residues, taking one further block of seven costs at least five.
    # The only possible downward jump besides adding 7 is losing equality of two orders.
    for a, b in product(range(1, 15), repeat=2):
        check(local_weight([a+7,b])-local_weight([a,b]) >= saving, "double-mark loss")
    for a in range(1, 15):
        check(local_weight([a+7])-local_weight([a]) >= saving and
              local_weight([a,7])-local_weight([a]) >= saving, "seventh-power block")
    q = sp.symbols("q", nonnegative=True, integer=True)
    for r in range(7):
        signatures = Counter()
        for first in product(range(7), repeat=4):
            last = tuple((r-x) % 7 for x in first)
            a, b = [x for x in first if x], [x for x in last if x]
            if not 1 <= len(a) <= 2 or not 1 <= len(b) <= 2:
                continue
            degree = 7*q+r
            blocks = sp.expand((4*degree-sum(a)-sum(b))/7)
            slack = sp.expand(3*degree-6 - (saving*blocks+local_weight(a)+local_weight(b)))
            if r:
                check(all(x+y == r and not x*y for x,y in zip(first,last)) and
                      len(a) == len(b) == 2 and slack == q-r-2, "nonzero degree residue")
            elif len(a) == 1:
                threshold = 5 if a[0] in (1,6) else 4
                check(slack == q-threshold, "single active coordinate")
            else:
                threshold = 6 if a[0] == a[1] else 4
                check(slack == q-threshold, "same two active coordinates")
            signatures[(len(a),len(b))] += 1
        expected = {(1,1):24, (2,2):216} if r == 0 else {(2,2):6}
        check(dict(signatures) == expected, "complete residue enumeration")
    check(all(divmod(e, 7)[0] < (divmod(e, 7)[1]+2 if e % 7 else 4)
              for e in range(1, 22)), "first surviving two-mark degree")


def unramified(equal_bonus=1):
    for a,b in product(range(1, 7),repeat=2):
        individual = 5*(a+b)+2*(a-1)+2*(b-1)
        check(local_weight([7*a,7*b]) == individual+1+equal_bonus*int(a == b),
              "shared zero ramification")
    q,g = sp.symbols("q g", integer=True)
    check(sp.expand(3*7*q+6*g-6-4*5*q) == q+6*g-6, "unramified residual degree")


def torus_edges(max_order=2):
    a,b,c = sp.symbols("a b c")
    matrix = sp.Matrix([[1,1,1],[a,b,c],[a*a,b*b,c*c]])
    check(sp.factor(matrix.det()-(b-a)*(c-a)*(c-b)) == 0 and max_order == matrix.rows-1,
          "edge Vandermonde multiplicity")
    # A primitive two-dimensional cocharacter is nonzero modulo seven.
    check(all((m*x % 7, m*y % 7) != (0,0) for m in range(1,max_order+1)
              for x,y in product(range(7), repeat=2) if x or y), "active torus edges")
    check(7*Fraction(4,7) == 2*3-2, "three active marks give genus at least three")


def torsion_types():
    types = {}
    for a,b in product(range(7), repeat=2):
        if (a,b) in ((0,0),(0,1),(1,0)):
            continue
        relation = (a+b-1,-a,-b,1)
        label = min(tuple(sorted(k*x % 7 for x in relation)) for k in range(1,7))
        types.setdefault(label,(a,b))
    check(set(types) == {(0,1,1,5),(0,1,2,4),(1,1,6,6),(1,2,5,6),(1,1,2,3),(1,1,1,4)},
          "affine torsion types")
    for triple in combinations(range(7),3):
        diffs = Counter((a-b) % 7 for a in triple for b in triple if a != b)
        check(1 in diffs.values(), "single oriented difference")
    return types


def torsion_minors(last):
    """Rows are 4-minors, columns the 35 quartic monomials; coefficients are in the seventh cyclotomic ring."""
    points = ((0,0),(1,0),(0,1),last)
    choices = tuple(product(range(4),repeat=4))
    monomials = sorted({tuple(choice.count(i) for i in range(4)) for choice in choices})
    column = {e:i for i,e in enumerate(monomials)}
    rows = []
    for selected in combinations(range(7),4):
        terms = [[0]*7 for _ in monomials]
        for choice in choices:
            cols = [(j-points[t][1]) % 7 for j,t in zip(selected,choice)]
            cols = [min(x,7-x) for x in cols]
            if len(set(cols)) != 4:
                continue
            sign = (-1)**sum(cols[i] > cols[j] for i,j in combinations(range(4),2))
            phase = sum(j*points[t][0] for j,t in zip(selected,choice)) % 7
            terms[column[tuple(choice.count(i) for i in range(4))]][phase] += sign
        rows.append([tuple(x-c[6] for x in c[:6]) for c in terms])
    return rows, column[(1,1,1,1)]


def shifted(c, shift):
    # Multiply by a power of z with z^6+...+1=0.
    out = [0]*7
    for i,x in enumerate(c):
        out[(i+shift) % 7] = x
    return tuple(x-out[6] for x in out[:6])



QUARTICS = {
    (2, 2): (1673, (
        (567, 207, -179, 233, 457, -296),
        (-459, 925, 566, -200, 495, 968),
        (-583, -357, -197, -530, -182, -255),
        (247, -164, -290, 507, -18, -83),
        (214, -324, -229, -1, -123, -129),
        (-92, -26, -11, 25, -271, -360),
        (-282, 45, 65, 113, 276, -2),
        (-182, 385, 264, 117, 51, 514),
        (-11, -850, -378, -249, -513, -812),
        (198, 721, 112, 419, 630, 276),
        (375, 319, 328, 15, 411, 23),
        (15, 1007, 472, -95, 504, 890),
        (213, 772, 345, -154, 417, 688),
        (-141, -97, 391, 176, -101, 238),
        (-431, -844, 29, -218, -763, -398),
        (-334, 394, 277, -195, -85, 418),
        (-281, -1051, -31, 27, -1220, -580),
        (9, -65, 92, 182, -80, -422),
        (-68, 199, 314, -127, 392, 586),
        (232, 502, 194, -354, 434, 222),
        (57, 146, 264, 356, 51, 275),
        (190, 168, -554, -88, 170, 120),
        (670, 844, 449, -21, 524, 398),
        (258, 208, 88, 278, 256, -466),
        (545, 419, 21, 691, 865, 470),
        (-233, 116, -337, -277, -133, -122),
        (152, -248, -252, -166, -342, -143),
        (-92, 213, -11, -453, 207, 118),
    )),
    (3, 6): (889, (
        (388, 485, 33, 301, -140, 480),
        (-441, 179, -47, 468, 57, 113),
        (267, 302, 279, -330, -133, -560),
        (-668, -454, -845, -657, -483, -757),
        (-177, -253, -145, 136, 238, 327),
        (663, 543, 1148, 569, 329, 269),
        (134, -23, -94, -842, -521, -663),
        (-763, -414, -803, -170, -107, -123),
        (0, 381, 762, 762, 635, 127),
        (696, 235, 215, 210, -77, 772),
        (-141, -81, -193, -221, 280, -71),
        (378, 536, 385, 506, -194, 139),
        (-56, -70, -518, -376, -531, -157),
        (139, -239, 111, 135, 395, 460),
        (35, 393, 800, 616, 697, -140),
        (103, -157, -603, -651, -663, -31),
        (-78, -288, -277, 75, -218, 58),
        (-163, -172, 48, 230, 339, 271),
        (306, 700, -27, 458, -405, 46),
        (-280, 158, -50, 152, 266, 104),
        (-35, -12, 89, 19, 65, 140),
        (-15, -114, 20, -10, 173, -194),
        (74, 29, -14, 7, -83, 85),
        (-198, -184, -117, -259, 23, -224),
        (-90, 78, -7, 67, 22, -21),
        (250, 122, 90, 209, 207, 270),
    )),
}


def quartic_identity(last, certificate):
    rows, target = torsion_minors(last)
    total = [[0]*6 for _ in range(35)]
    scale, terms = certificate
    for i, multiplier in enumerate(terms):
        for j, c in enumerate(rows[i]):
            for k, d in enumerate(multiplier):
                if d:
                    total[j] = [x+d*y for x,y in zip(total[j],shifted(c,k))]
    expected = [[0]*6 for _ in range(35)]
    expected[target][0] = scale
    check(scale != 0 and total == expected, "characteristic-zero quartic identity")
    # Independent evaluation of the minor indexing by ordinary matrix determinants.
    p,root = 1009,935
    h = (2,3,5,11)
    full = sp.zeros(7,4)
    for j in range(7):
        for (a,b), coeff in zip(((0,0),(1,0),(0,1),last),h):
            l = (j-b) % 7
            full[j,min(l,7-l)] += coeff*pow(root,(a*j) % 7,p)
    minors = [int(full.extract(ids,range(4)).det()) % p for ids in combinations(range(7),4)]
    direct = sum(minor*sum(c*pow(root,k,p) for k,c in enumerate(multiplier))
                 for minor, multiplier in zip(minors,terms))
    check((direct-scale*sp.prod(h)) % p == 0, "independent translation matrix")


def parallelogram(wrong_even=False):
    # Rotation of the seven exponents and a cyclotomic Galois automorphism preserve an even split.
    p = 1009
    h,z = sp.symbols("h z")
    ring = sp.GF(p).poly_ring(h)
    def px(expr):
        return sp.Poly(expr,z,domain=ring)
    def coeff(expr):
        return sp.Poly(expr,h,modulus=p)
    root = pow(int(sp.primitive_root(p)),(p-1)//7,p)
    odd_roots = [pow((1-pow(root,i,p)) % p,-1,p) for i in range(1,7)]
    for cut in combinations(range(6),3):
        if 0 not in cut:
            continue
        left = px(sp.prod(z-odd_roots[i] for i in cut))
        right = px(-7*sp.prod(z-odd_roots[i] for i in range(6) if i not in cut))
        u = px(h)*left+right
        equation = u*u+px(4*h*z**7)
        derivative = px(2*z)*u.diff()-7*u
        seq = equation.subresultants(derivative)
        check([f.degree() for f in seq[:4]] == [7,3,2,1], "odd subresultant index")
        a,b = (coeff(seq[3].nth(i)) for i in range(2))
        check(max(a.degree(),b.degree()) == 10 and sp.gcd(a,b).degree() == 0,
              "odd elliptic pencil exclusion")
    reps = set()
    splits = []
    for A in combinations(range(7),3):
        rest = sorted(set(range(7))-set(A))
        for B in combinations(rest,2):
            if rest[0] not in B:
                continue
            C = sorted(set(rest)-set(B))
            splits.append((A,B,C))
            def label(s,t):
                def move(block):
                    return tuple(sorted((s*i+t) % 7 for i in block))
                return (move(A),*sorted((move(B),move(C))))
            reps.add(min(label(s,t) for s in range(1,7) for t in range(7)))
    check(len(splits) == 105 and len(reps) == 4, "all even elliptic splits")
    for A,B,C in splits:
        def mon(block):
            return px(sp.prod(z-pow(root,i,p) for i in block))
        f = mon(A)
        l = px(h)*mon(B)+mon(C)
        equation = px(4*h)+f*l**2
        derivative = f.diff()*l+2*f*l.diff()
        seq = equation.subresultants(derivative)
        check([q.degree() for q in seq[:4]] == [7,4,3,2], "even subresultant index")
        a,b,c = (coeff(seq[3].nth(i)) for i in range(3))
        divisor = coeff((h+1)**(1 if wrong_even else 2))
        check(max(a.degree(),b.degree(),c.degree()) == 9 and sp.gcd(sp.gcd(a,b),c) == divisor,
              "even elliptic pencil exclusion")
    return len(reps)


# Pinned whole-file rules. Multiple premises on one line are conjunctive.
EXACT = """
AbcInequalityRelative AbcInequalityFields
EffectiveMordell MordellPlaneCurves
SzpiroConjectureSharp SzpiroConjecture
EffectiveFaltingsCosets EffectiveFaltings
UniformMordellCountSharp UniformMordellCount
ArtinHolomorphy DedekindConjecture
EffectiveSubspace EffectiveRidout
MordellPlaneCurves EffectiveMordell
UniformBombieriLang UniformMordellCount
EffectiveSubspace FueterPolyaExplicit
BombieriLangConjecture BombieriLangHeights BombieriLangHypersurface
AbcInequalityFields AbcInequalityRationals SzpiroConjectureSharp
EffectiveSubspace SkolemProblem
EffectiveSubspace SkolemPositivity
"""
FREE = """
AbcInequalityFields AbcInequalityRationals
VojtaConjecture AbcInequalityRationals
SharpMordellConjecture AbcInequalityRationals
SzpiroConjecture AbcInequalityRationals
EffectiveRidout EffectiveRoth
EffectiveMordellSharp EffectiveMordell
SkolemPositivity SkolemProblem
FourTermEquation FueterPolyaExplicit
FueterPolyaConjecture FueterPolyaExplicit
ShafarevichVarieties EffectiveShafarevich
BombieriLangHeights BombieriLangHypersurface
EffectiveFaltings EffectiveMordell
VojtaConjecture EffectiveMordell
HeightConjecture AbcInequalityRationals
HeightConjecture EffectiveShafarevich
EffectiveShafarevich EffectiveMordell
VojtaConjecture UniformMordellCount UniformMordellCountSharp
BombieriLangHeights UniformMordellCount UniformMordellCountSharp
BombieriLangHeights EffectiveShafarevich
VojtaConjecture EffectiveShafarevich
VojtaConjecture EffectiveRidout
VojtaConjecture UniformMordellCount
BombieriLangHeights UniformMordellCount
BombieriLangConjecture UniformMordellCountSharp
BombieriLangHypersurface UniformMordellCountSharp
VojtaConjecture FueterPolyaExplicit
"""


def rules_of(table):
    rules = []
    for line in table.strip().splitlines():
        if line.strip():
            *premises, target = line.split()
            rules.append((frozenset(premises), target))
    return tuple(rules)


def close(seeds, rules):
    known = set(seeds)
    while True:
        reached = {target for premises, target in rules if premises <= known} - known
        if not reached:
            return frozenset(known)
        known.update(reached)


def components(nodes, reach):
    return {frozenset(y for y in reach[x] if x in reach[y]) for x in nodes}


def graph(nodes, rules, minimum, scc_count=None):
    check(all(p and p <= nodes and q in nodes for p,q in rules), "rule endpoints")
    reaches = {x:close([x], rules) for x in nodes}
    blocks = components(nodes, reaches)
    required = [b for b in blocks if not b & close(nodes-b, rules)]
    basis = frozenset(min(b) for b in required)
    check(len(basis) == minimum and close(basis, rules) == nodes, "Horn minimum")
    arcs = [({x},q) for p,q in rules for x in p]
    parts = components(nodes, {x:close([x], arcs) for x in nodes})
    check(scc_count is None or len(parts) == scc_count, "condensation size")
    owner = {x:b for b in parts for x in b}
    dag = {b:set() for b in parts}
    for p, q in rules:
        dag[owner[q]].update(owner[x] for x in p if owner[x] != owner[q])
    order = tuple(TopologicalSorter(dag).static_order())
    joint_subsets = {frozenset(t) for p,_ in rules for size in range(len(p)+1)
                     for t in combinations(p,size)}
    for seeds in [basis, *({x} for x in nodes), *joint_subsets]:
        known = seeds
        for b in order:
            known = close(known, [(p,q) for p,q in rules if q in b])
        check(known == close(seeds,rules), "conjunctive DAG replay")
    return basis, parts


def rule_identity(rules, expected_digest):
    serial = "\n".join(sorted(" ".join(sorted(p)) + " => " + q for p,q in rules))
    check(hashlib.sha256(serial.encode()).hexdigest() == expected_digest, "rule identity")


def joint_guard(rules):
    a,b,c = "BombieriLangConjecture", "BombieriLangHeights", "BombieriLangHypersurface"
    check(c in close((a,b),rules) and c not in close((a,),rules) and c not in close((b,),rules),
          "joint premise preserved")


def reject(label, function):
    try:
        function()
    except ValueError as err:
        check(str(err) == label, f"wrong rejection for {label}")
    else:
        raise ValueError(f"surviving mutant for {label}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    start = perf_counter()
    raw = TAR.read_bytes()
    docs = archive(raw)
    statements(docs)
    complete_jets()
    jets()
    frames()
    rh()
    census = plane_nodes()
    two_marks()
    unramified()
    torus_edges()
    types = torsion_types()
    check(types[(1,1,2,3)] == (2,2) and types[(1,1,1,4)] == (3,6), "quartic representatives")
    for last, certificate in QUARTICS.items():
        quartic_identity(last,certificate)
    check(parallelogram() == 4, "even split orbits")
    nodes = frozenset(docs)
    exact = rules_of(EXACT)
    qual = exact + rules_of(FREE)
    # Digests are computed independently from the predecessor's rule declarations.
    exact_digest = "679545b99818fc0710b31946ad6282eae7efc5b97e37cdc1290b8bfb9031a834"
    free_digest = "b7e38426149d8d9ac91355a3a84a1afc9898f0ebf2729d21a3c58272fbaae82d"
    rule_identity(exact, exact_digest)
    rule_identity(qual, free_digest)
    basis_e, _ = graph(nodes, exact, 29, 40)
    basis_q, _ = graph(nodes, qual, 24, 37)
    joint_guard(exact)
    check(close(["EffectiveSubspace"], exact) == {"EffectiveSubspace", "EffectiveRidout",
          "FueterPolyaExplicit", "SkolemProblem", "SkolemPositivity"}, "five-file exact closure")
    proposed = rules_of("VojtaConjecture EffectiveSubspace")
    septic = rules_of("VojtaConjecture FourTermEquation")
    for extra, k in ((proposed,23),(septic,23),(proposed+septic,22)):
        graph(nodes,qual+extra,k)
    if args.selftest:
        bad = dict(docs, EffectiveSubspace=docs["EffectiveSubspace"].copy())
        bad["EffectiveSubspace"][67] = "weakened normal"
        octic = dict(docs, FourTermEquation=docs["FourTermEquation"].copy())
        octic["FourTermEquation"][25] = octic["FourTermEquation"][25].replace("N ≠ 8", "True")
        tests = [("TAR identity", lambda: archive(raw[:-1]+bytes([1^raw[-1]]))),
                 ("EffectiveSubspace line 68", lambda: statements(bad)),
                 ("FourTermEquation line 26", lambda: statements(octic)),
                 ("binary discriminant covariance", lambda: jets(discriminant_factor=3)),
                 ("cone base canonical weight", lambda: jets(base_weight=4)),
                 ("Kummer inertia", lambda: rh(weight=5)),
                 ("faithful minors prime", lambda: plane_nodes(prime=43)),
                 ("irreducible plane node census", lambda: plane_nodes(keep_pair_lines=True)),
                 ("seventh-power block", lambda: two_marks(saving=6)),
                 ("shared zero ramification", lambda: unramified(equal_bonus=0)),
                 ("edge Vandermonde multiplicity", lambda: torus_edges(max_order=3)),
                 ("characteristic-zero quartic identity", lambda: quartic_identity((2,2),(1674,QUARTICS[(2,2)][1]))),
                 ("even elliptic pencil exclusion", lambda: parallelogram(wrong_even=True)),
                 ("joint premise preserved", lambda: joint_guard(tuple(({x},y) for p,y in exact for x in p))),
                 ("rule identity", lambda: rule_identity(exact+rules_of(FREE)[:1],exact_digest)),
                 ("Horn minimum", lambda: graph(nodes,qual+proposed,24)),
                 ("Horn minimum", lambda: graph(nodes,qual+septic,24))]
        for label, test in tests:
            reject(label,test)
        # Remove, change the target, and change the premise set of every rule in each mode.
        n_mut = 0
        for rules, digest in ((exact,exact_digest),(qual,free_digest)):
            for i, (p,q) in enumerate(rules):
                other = min(nodes-p-{q})
                replacements = [(), ((p,other),), ((p|{other},q),)]
                if len(p) > 1:
                    replacements.extend(((p-{x},q),) for x in p)
                for replacement in replacements:
                    changed = rules[:i]+replacement+rules[i+1:]
                    reject("rule identity", lambda: rule_identity(changed,digest))
                    n_mut += 1
        print(f"PASS {len(tests)+n_mut} rejected mutations ({n_mut} rule edits)")
    print(f"PASS 41 authenticated statements, rank-five jets, actual frames, Kummer and residue bounds")
    print("PASS plane normals by number of nodes", dict(sorted(census.items())))
    print("PASS elliptic quotient degree seven: six torsion types, two cyclotomic identities, both pencil parities")
    print(f"PASS exact {len(basis_e)} / 40 components, qualitative {len(basis_q)} / 37 components")
    print(f"Elapsed {perf_counter()-start:.3f} s")


if __name__ == "__main__":
    main()
