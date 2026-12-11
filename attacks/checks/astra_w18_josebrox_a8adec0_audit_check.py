"""Offline exact and outward-interval checks for JoseBrox@a8adec0, Wave 18."""
import argparse
import hashlib
import re
import tarfile
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, prod
from pathlib import Path
from time import perf_counter

from mpmath import iv
from sympy import Matrix, Poly, ZZ, factorint, pi, primitive_root, symbols
from sympy.matrices.normalforms import hermite_normal_form

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / "attacks/wave-15r/statements_only.tar"
REPORT = ROOT / "attacks/wave-18/astra_w18_josebrox_a8adec0_audit.md"
TOPIC = "*_astra-w18_josebrox-a8adec0_*.md"
PINS = ("fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8",
        "44a829b9583e7d4a994b2bee0cfb81a4cb21f69a9b62fed47f69556b1ddc47bc")
BASIS = (-1, 2, 3, 5, 7, 17, 43)
BAD = (5, 7, 17, 43)
MU = F(119, 215)
iv.dps = 55


class Failed(ValueError):
    pass


def check(ok, name):
    if not ok:
        raise Failed(name)


def archive(mut):
    data = ARCHIVE.read_bytes()
    digest = hashlib.sha256(data + (b"!" if mut == "tar" else b"")).hexdigest()
    check(len(data) == 346624 and digest == PINS[0], "TAR seal")
    tree = hashlib.sha256()
    with tarfile.open(ARCHIVE, "r:") as arc:
        files = sorted((m for m in arc if m.isfile()), key=lambda m: m.name)
        check(len(files) == len({m.name for m in files}) == 41, "member count")
        for member in files:
            name = Path(member.name).name
            check(member.name == "statements_only/" + name and name.endswith(".lean"), "member name")
            tree.update(name.encode() + b"\0" + hashlib.sha256(arc.extractfile(member).read()).digest())
    check(tree.hexdigest() == PINS[1], "member tree")
    return "41 regular members bound to the workspace-pin blob tree"


def invariants(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1*a1 + 4*a2, a1*a3 + 2*a4, a3*a3 + 4*a6
    c4, c6 = b2*b2 - 24*b4, -b2**3 + 36*b2*b4 - 216*b6
    disc, rem = divmod(c4**3 - c6*c6, 1728)
    check(rem == 0, "discriminant")
    return b2, c4, c6, disc


CURVES = (((0, -1, 1, -10, -20), 11, 5, (5, 5), (5, 6)),
          ((0, 0, 1, -1, 0), 37, 1, (5, 18), ()),
          ((0, 8, 1, 21, 18), 11, 1, (5, 5), (1, 10)))


def lattice(mut):
    for a, p, m, node, slopes in CURVES:
        a1, a2, a3, a4, a6 = a
        b2, c4, c6, disc = invariants(a)
        check(abs(disc) == p**m and c4 % p, "minimal multiplicative")
        nodes = [(x, y) for x, y in product(range(p), repeat=2)
                 if (y*y+a1*x*y+a3*y-x**3-a2*x*x-a4*x-a6) % p == 0
                 and (a1*y-3*x*x-2*a2*x-a4) % p == (2*y+a1*x+a3) % p == 0]
        check(nodes == [node], "geometric node")
        x, y = node
        check(tuple(t for t in range(p) if (t*t+a1*t-3*x-a2) % p == 0) == slopes, "tangents")
        r = (x if mut == "node" else -x) % p
        z = 12*r - b2
        check((r+x) % p == (z*z-c4) % p == (z**3-c6) % p == 0, "node sign")
        image = {tuple([(u+v*x) % p]*m) for u, v in product(range(p), repeat=2)}
        check(len(image) == p and len(image) <= p**m, "diagonal image")
    # Minimal multiplicative examples in characteristics 2 and 3. Translate the node.
    for p, a in ((2, (1, 0, 0, 0, 2)), (3, (0, 1, 0, 0, 3))):
        check(invariants(a)[1] % p != 0 and invariants(a)[3] % p == 0, "small prime type")
        for shift in range(p):
            # Old x = new x + shift. Singularity of the original equation is (0,0).
            a1, a2, _, _, a6 = a
            nodes = [(x, y) for x, y in product(range(p), repeat=2)
                     if (y*y+a1*(x+shift)*y-(x+shift)**3-a2*(x+shift)**2-a6) % p == 0
                     and (a1*y-3*(x+shift)**2-2*a2*(x+shift)) % p == 0
                     and (2*y+a1*(x+shift)) % p == 0]
            check(nodes == [((-shift) % p, 0)], "small prime coordinate")
    return "11a1 and 37a1, same-(N,r) depths 1 and 5, direct nodes at 2 and 3"


def enc(x):
    x = F(x)
    return iv.mpf(x.numerator) / x.denominator


def interval(a, b):
    return iv.mpf([enc(a).a, enc(b).b])


def sigma(n, k):
    return sum(d**k for d in range(1, n+1) if n % d == 0)


def eisen(q, k):
    # Fourier divisor sums. sigma_(k-1)(n) <= n^k. Uniform on |q| <= 1/1000.
    last, rho = 12, F(1, 1000)
    tail = (last+1)**k * rho**(last+1) / (1-2**k*rho)
    series = sum(sigma(n, k-1)*q**n for n in range(1, last+1))
    return 1 + {2: -24, 4: 240, 6: -504}[k]*(series + interval(-tail, tail))


def j_equation(q, j):
    rho, last = F(1, 1000), 12
    tail = 24*rho**(last+1)/(1-rho)**2
    delta = q*prod((1-q**n)**24 for n in range(1, last+1))*iv.exp(interval(-tail, tail))
    return eisen(q, 4)**3 - enc(j)*delta


def sign(x):
    check(x > 0 or x < 0, "interval sign")
    return 1 if x > 0 else -1


def periods(mut):
    outcomes = []
    for (a, p, _, node, _), size_bound, alpha_bound in zip(CURVES[:2],
            ("1.090264801924", "2.434888265457"), ("-0.047913580484", "0.113219334661")):
        b2, c4, c6, disc = invariants(a)
        lo, hi = (F(-1, 1000), F(-1, 10000)) if disc < 0 else (F(1, 10000), F(1, 1000))
        j = F(c4**3, disc)
        left = sign(j_equation(enc(lo), j))
        check(left == -sign(j_equation(enc(hi), j)), "period bracket")
        for _ in range(65):
            mid = (lo + hi)/2
            if sign(j_equation(enc(mid), j)) == left:
                lo = mid
            else:
                hi = mid
        q = interval(lo, hi)
        y = -iv.ln(abs(q))/(2*iv.pi)
        e2, e4, e6 = (eisen(q, k) for k in (2, 4, 6))
        scale = 4*iv.pi**2 * iv.sqrt(e4/c4)
        area = y*scale
        alpha = -enc(F(b2, 12)) - sign(c6*e6)*iv.pi**2*(e2-3/(iv.pi*y))/(3*scale)
        m = -5
        check((m + node[0]) % p == 0 and abs(alpha+m) < enc(F(p, 2)), "closest lift")
        size = iv.ln(area*abs(alpha+m) / (2*iv.pi if mut == "metric" else iv.pi))
        for value, start in ((alpha, alpha_bound), (size, size_bound)):
            check(enc(F(start)) < value and value < enc(F(start)+F(1, 10**12)), "Hodge enclosure")
        check(size-iv.ln(area) <= iv.ln(p/(2*iv.pi)), "covering radius")
        outcomes.append(size_bound)
    return "certified lower endpoints " + ", ".join(outcomes) + " (width 1e-12)"


def valuation(n, p):
    check(n != 0, "finite valuation")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def rows(mut):
    a, b, c, k0, k1, k2 = symbols("a b c k0 k1 k2")
    for k in range(1, 6):
        A = (a**k, b**k, c**k)
        K = (k0, k1, k2)
        def pieces(i, j):
            return A[j]*(K[j]-K[i]), (A[j]-A[i])*K[i]
        first, second = pieces(0, 1)
        check((first + (0 if mut == "weight" else second) - (A[1]*k1-A[0]*k0)).expand() == 0,
              "moving weight")
        for idx, target in enumerate(((A[1]-A[2])*(k1-k0), (A[2]-A[1])*(k1-k0))):
            check((pieces(0, 1)[idx]+pieces(1, 2)[idx]-pieces(0, 2)[idx]-target).expand() == 0,
                  "triple cross term")
    for M in (2, 3, 5):
        p = 3
        diag = Matrix.diag(*(p**j for j in range(M)))
        adj = Matrix.diag(*(p**(M-1-j) for j in range(M)))
        check(diag*adj == p**(M-1)*Matrix.eye(M) and diag.det() == p**comb(M, 2), "ratio index")
        # In the power basis V^M=u, Z^M=p^M u. A W wrap contributes 1-pV on both sides.
        for i, j in product(range(M), repeat=2):
            zpow, rem = divmod(i+j, M)
            lhs = p**(2*(M-1)-i-j) * (p**M*2)**zpow
            rhs = p**(M-1)*2**zpow*p**(M-1-rem)
            check(lhs == rhs, "conductor adjoint")
    for p in (2, 3, 5, 7, 17, 43):
        for t, lead in ((2, 6), (4, 13)):
            scalar, slope = F(1), 0
            for j in range(2, t+1):
                n, mult = 5-j, comb(j+2, 2)-3
                vp = 0 if mut == "factorial" else valuation(factorial(n-1), p)
                den = (p**(n-1)-1 if n>1 else 1) * p**(n+vp)
                scalar *= F(p**n-1, den)**mult
                slope += mult*(n-1)
            full = F((p**3-1)**3*(p*p-1)**4*(p-1)**5, p**(35+3*int(p == 2)))
            small = F(p**3-1, (p*p-1)*p**(3+int(p == 2)))**3
            check(slope == lead and scalar == (full if t == 4 else small), "Tate determinant")
    return "raw index, both moving terms, conductor adjoint and full/first Tate determinants"


def squareclass(x):
    x = F(x)
    v = int(x < 0)
    n = abs(x.numerator)*x.denominator
    for i, p in enumerate(BASIS[1:], 1):
        e = valuation(n, p)
        v |= (e % 2) << i
        n //= p**e
    check(n == 1, "S-unit support")
    return v


def tensor(x, y):
    return sum(y << (7*i) for i in range(7) if x & (1 << i))


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()-1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def hilbert(a, b, p):
    if p == -1:
        return int(a < 0 and b < 0)
    i, j = valuation(a, p), valuation(b, p)
    u, v = a // p**i, b // p**j
    if p == 2:
        return ((u-1)*(v-1)//4+i*((v*v-1)//8)+j*((u*u-1)//8)) % 2
    return (i*j*((p-1)//2) + j*(pow(u, (p-1)//2, p) != 1)
            + i*(pow(v, (p-1)//2, p) != 1)) % 2


STEINBERG = "1/2 2 1/3 3 2/5 5/2 1/5 3/7 7/3 2/7 1/7 8/17 17/8 7/17 5/17 3/17 18/43 43/18 16/43 15/43 9/43 7/43"
# A234 cases as published in CB106. The swaps are reconstructed from the tensors.
CANDIDATES = (
    (-51170,-17,1,"128/1505 42/17"), (-51170,17,129,"1/10 1505/1377 17/42"),
    (51170,-17,301,"21/17 306/5 301/256"), (51170,17,21,"8/17 28/243 96/215"),
    (-357,-42,129,"1/10 128/1505 42/17"), (-357,42,1,"1505/1377 17/42"),
    (357,-42,21,"8/17 28/243 215/96"), (357,42,301,"4/21 5/306 45/301"),
    (-51170,-42,129,"1/10 243/28 18/17"), (-51170,42,1,"16807/14620 17/42"),
    (51170,-42,21,"9/8 243/215 8/17"), (51170,42,301,"1/10 28/243 8/17"),
    (-357,-17,1,"243/28 18/17"), (-357,17,129,"1/10 16807/14620 17/42"),
    (357,-17,301,"18 243/215 36/85"), (357,17,21,"28/243 8/17"),
)


def steinberg(mut):
    basis = [1 << j for j in range(7)]
    swaps = [tensor(a,b)^tensor(b,a) for a,b in combinations(basis, 2)]
    def relation(x):
        return tensor(squareclass(x), squareclass(1-x))
    rel = swaps + [relation(F(s)) for s in STEINBERG.split()]
    forms = [sum(hilbert(a,b,p) << (7*i+j) for i,a in enumerate(BASIS)
                 for j,b in enumerate(BASIS)) for p in BASIS]
    check(rank(forms) == 6 and rank(rel) == 43, "Hilbert ranks")
    check(all((h&r).bit_count() % 2 == 0 for h,r in product(forms, rel)), "Hilbert kernel")
    for a,b,g,xs in CANDIDATES:
        remainder = (tensor(squareclass(MU),squareclass(a)) ^ tensor(squareclass(b),squareclass(1-MU))
                     ^ tensor(squareclass(g),squareclass(g)))
        for s in xs.split():
            remainder ^= relation(F(s))
        check(rank(swaps + [remainder]) == 21, "sparse primitives")
    for A,B,H,C,D,K in product(range(2), repeat=6):
        # Apply g to k(w)=(-1)^K r^D w^(1-2D); the exponent of r in gk(w) is B xor D.
        sign_bit = (K + A*D + H*(1-2*D)) % 2
        rhs = B*C if mut == "cup" else A*D
        check((sign_bit ^ H ^ K) == rhs and D+B*(1-2*D) == (B^D), "ordered normalization")
    return "rank 6, nullity 43, all 16 sparse primitives, 64 sign compositions"


def local_word(x, p):
    """Return the valuation and unit log in the leading half-nome coordinate."""
    t = F(215, 1536) if p in (5, 43) else F(119, 3440)
    x = F(x)
    v = valuation(x.numerator, p) - valuation(x.denominator, p)
    y = x / t**v
    unit = y.numerator*pow(y.denominator, -1, p) % p
    g = int(primitive_root(p))
    log = next(i for i in range(p-1) if pow(g, i, p) == unit)
    return v, log


def norm_sign119(p, v, k):
    # A leading term t^d times a residue root of unity. The chosen generator of
    # order 16(p-1) has sixteenth power the primitive generator of F_p^*.
    order = 16*(p-1)
    def lead(x):
        depth, log = local_word(x, p)
        return F(depth), 16*log
    def mul(x, y):
        return x[0]+y[0], (x[1]+y[1]) % order
    def inverse(x):
        return -x[0], -x[1] % order
    def half(x):
        check(x[1] % 2 == 0, "linked square root")
        return x[0]/2, x[1]//2
    def act(x):
        inertia = k*order*x[0]
        check(inertia.denominator == 1, "tame inertia")
        return x[0], int((x[1]+inertia)*pow(p, v, order)) % order
    def bit(x, y):
        e = (x[1]-y[1]) % order
        check(x[0] == y[0] and e in (0, order//2), "radical sign")
        return int(e != 0)
    # Leading 215*f1(B)^2 in the two types of Tate chart. Both odd frames give the same square.
    sa = mul(lead(-384), (F(1,2), -order//4)) if p in (5,43) else mul(lead(860), (F(1,2), 0))
    check(bit(mul(sa, sa), lead(25585)) == 0, "norm radicand")
    c = min((lead(160), sa), key=lambda term: term[0])
    check(lead(160)[0] != sa[0], "no leading cancellation")
    h0 = half(c)
    sqrt15 = mul(half(lead(3)), half(lead(5)))
    h1 = mul(sqrt15, inverse(h0))
    h = bit(act(h1 if bit(act(sa), sa) else h0), h0)
    shift = bit(mul(lead(6), sqrt15), half(lead(540)))
    return h, shift


def modmat(A, m):
    return A.applyfunc(lambda x: x % m)


def sym4(g):
    a,b,c,d = map(int, g)
    def entry(i, j):
        i,j = int(i),int(j)
        return (a*d-b*c)*sum(comb(4-j,l)*comb(j,i-l)*a**(4-j-l)*c**l*b**(j-i+l)*d**(i-l)
                                 for l in range(max(0,i-j), min(i,4-j)+1))
    return Matrix(5,5,entry)


def matrix_power(g, exponent, m):
    if exponent < 0:
        g = g.adjugate()*pow(int(g.det()), -1, m)
    result = Matrix.eye(2)
    for b in bin(abs(exponent))[2:]:
        result = modmat(result*result, m)
        if b == "1":
            result = modmat(result*g, m)
    return result


def contraction119(p, v, k, offset, frame):
    # The Hermite lattice of (D*w, tau*w) + 128 Z^11 tests all local primitives at once.
    B = Matrix([[0,frame],[1,-frame]]) if p in (5,43) else Matrix.diag(1,frame)
    gens = []
    for g in (Matrix.diag(p,1), Matrix([[1,2],[0,1]])):
        g = modmat(B.adjugate()*pow(int(B.det()),-1,512)*g*B,512)
        gens.append(modmat(-g if g[1,1] % 4 == 3 else g,512))
    Frob, inertia = gens
    art = modmat(matrix_power(Frob,v,512)*matrix_power(inertia,k,512),512)
    row = (sym4(art)-Matrix.eye(5))[3,:]
    check(all(x % 4 == 0 for x in row), "divided Artin row")
    derivative = Matrix.vstack(*(sym4(g)-Matrix.eye(5) for g in gens), row/4)
    lattice = hermite_normal_form(modmat(derivative,128).row_join(128*Matrix.eye(11)))
    test = 128*lattice.inv()
    check(all(x.is_Integer for x in test), "integral lattice test")
    words = [local_word(x,p) for x in (-119,64715,540,1290)]
    values = set()
    for o in (1,3,5,7):
        rhs = []
        for j, g in enumerate(gens):
            a,b,c,d = [(o*w[1-j]) % 8 for w in words]
            c += (int(g.det())-1)*offset
            rhs.extend((16*(a+2*b),0,64*(d%2),0,32*c))
        z = list(map(int,test*Matrix(rhs+[0])))
        direction = list(map(int,test[:,-1]))
        possible = [q for q in range(128) if all((x+q*y) % 128 == 0 for x,y in zip(z,direction))]
        check(len(possible) == 1, "119 joint kernel")
        values.update(possible)
    check(len(values) == 1, "119 orientations")
    return values.pop()


def local714(p, v, k, mut):
    # Normalized case 3, first admitted frame at each prime in the published enumeration.
    # Inputs are the two strict cocycle columns X, and the two CB106 norm signs on F and I.
    # All eight mixed primitive HM signs are zero in these frames. No final local values are inputs.
    data = {
        5:  ((12,0,16,16,16), (2,0,16,16,30), (0,0), (1,0)),
        7:  ((24,0,16,0,0), (18,0,16,0,0), (0,1), (0,1)),
        17: ((16,0,0,0,0), (10,0,0,0,0), (0,0), (1,1)),
        43: ((14,0,16,16,16), (18,0,16,16,14), (1,0), (1,0)),
    }
    xf, xi, nf, ni = data[p]
    B = Matrix([[0,1],[1,-1]]) if p in (5,43) else Matrix.eye(2)
    equations, divided, global_values = [], [], []
    candidate = tensor(squareclass(MU),squareclass(-51170)) ^ tensor(squareclass(42),squareclass(1-MU))
    for unit in (F(16807,14620), F(17,42)):
        candidate ^= tensor(squareclass(unit),squareclass(1-unit))
    for j,(g,x,signs) in enumerate(zip((Matrix.diag(p,1), Matrix([[1,2],[0,1]])), (xf,xi), (nf,ni))):
        g = modmat(B.inv()*g*B,128)
        if g[1,1] % 4 == 3:
            g = modmat(-g,128)
        derivative = sym4(g)-Matrix.eye(5)
        equations.append(derivative)
        divided.append(derivative[3,:]/4)
        chars = [local_word(a,p)[1-j] % 2 for a in BASIS]
        swaps = sum(chars[a]*chars[b] for a,b in combinations(range(7),2) if candidate >> (7*a+b) & 1)
        primitive = (sum(signs)+swaps) % 2
        if mut == "local sign" and p == 5 and j == 0:
            primitive ^= 1
        z = (x[0]//2+(x[1]+x[2])//16) % 2
        theta = (1-int(g[1,0]//2)%2)*z
        a = int(g[0,0])
        f0 = next(t for t in range(8) if pow(5,t,32) == (a if a%4 == 1 else -a) % 32)
        global_values.append(f0+4*(theta^primitive))
    stacked = Matrix.vstack(*equations,*divided)
    test = 32*hermite_normal_form(modmat(stacked,32).row_join(32*Matrix.eye(12))).inv()
    base = list(map(int,test*Matrix([*xf,*xi,0,0])))
    directions = list(zip(map(int,test[:,-2]),map(int,test[:,-1])))
    answers = set()
    for f, i in product(range(8), repeat=2):
        if all((s+4*f*d+4*i*e)%32 == 0 for s,(d,e) in zip(base,directions)):
            answers.add((v*(global_values[0]-f)+k*(global_values[1]-i))%8)
    check(len(answers) == 1, "714 joint kernel")
    return answers.pop()


def artin(mut):
    lm = 96*pow(215,-1,41) % 41
    affine = sum((y*y-x*(x-1)*(x-lm)) % 41 == 0 for x,y in product(range(41),repeat=2))
    check(1 + affine == 32, "trace at 41")
    chi = lambda x: int(pow(x,20,41) == 40)
    pairs = [(a,b) for a,b,_,_ in CANDIDATES if chi(a) == chi(b)]
    check(pairs == [(a,b) for a,b,_,_ in CANDIDATES[8:]], "good prime character filter")
    possible = [(a,b,c,d) for a,b,c,d in product(range(1,32,2),range(0,32,2),range(0,32,2),range(1,32,4))
                if (a+d)%32 == 10 and (a*d-b*c)%32 == 9 and (c//2)%2 == chi(1290)
                and (b//2)%2 == chi(25585)]
    check(len(possible) == 128, "marked matrix count")
    for a,b,c,d in product(range(1,16,2),range(0,16,2),range(0,16,2),range(1,16,4)):
        det = a*d-b*c
        check(det*a*c**3 % 8 == 0 and 2*det*b*d**3 % 8 == 4*((b//2)%2)
              and 2*det*(a*c*d*d+c*c*b*d) % 8 == 4*((c//2)%2), "mod16 contraction")
    residues119, residues714 = [], []
    for p in BAD:
        v, log = local_word(MU,p)
        k = v*((p-1)//2)-log
        h, offset = norm_sign119(p,v,k)
        c = {contraction119(p,v,k,offset,frame) for frame in (1,3)}
        check(len(c) == 1, "119 frames")
        residues119.append((64*h-c.pop()) % 128)
        residues714.append(local714(p,v,k,mut))
    check(residues119 == [0,64,64,0] and sum(residues119) % 128 == 0, "119 trace")
    check(residues714 == [1,2,0,5] and sum(residues714) % 8 == 0, "714 trace")
    check([(u+4*hilbert(3,25585,p)) % 8 for p,u in zip(BAD,residues714)] == [5,6,4,1],
          "global character shift")
    check(all(hilbert(3,25585,p) == 0 for p in (-1,2,3)), "other places")
    check(119*pow(215,-1,32) % 32 == 1 and 119*pow(215,-1,3) % 3 == 1, "trivial Kummer places")
    for n in (7,8):
        for m in range(0,2**n,16):
            s, a = n-2, 2**(n-5)
            traces = [q for q in range(4) if (2**s*q-a*m) % 2**n == 0]
            check(traces == [2*((m//16)%2)], "dual coefficient trace")
    return "119 full local contractions, 714 on four linked witnesses, global shift, order-four readout"


def cartier(mut):
    V, b, a = symbols("V b a")
    for M in (2,3,5):
        for m in range(2*M-1):
            for wrap in (0,1):
                poly = Poly(V**m*(1-b*V)**wrap,V)
                q, rem = divmod(poly, Poly(V**M-a,V))
                expected = V**(m-M) if m >= M else 0
                if wrap and m+1 >= M and mut != "cross":
                    expected -= b*V**(m+1-M)
                check((q.as_expr()-expected).expand() == 0, "Cartier cross term")
                check(rem.degree() < M, "strict normal form")
    for n, expected in ((1,[1,1,2]),(2,[1,4,2])):
        M = 5**n
        result = []
        for v in (1,5,2):
            # Over the r-DVR reduce the unit diagonal factors of the two-row Jacobian.
            # The image plus r^(Mv)R^2 is generated by (r^(Mn),r^v),(0,r^(Mn)),r^(Mv)e_i.
            # Over a DVR, the index valuation is the minimum valuation of nonzero 2-minors.
            base = min(2*M*n, M*n+M*v, v+M*v, 2*M*v)
            j = next(j for j in range(v+1) if min(base, M*j+v, M*j+M*n, M*j+M*v) == base)
            closed = min(v,max(n,2*n-v//M))
            check(j == closed, "Jacobian order")
            result.append(j)
        check(result == expected, "endpoint exponents")
    for p in (2,3,5,7):
        for n in (1,2,3):
            M, k = p**n, p**(n-1)
            for v in range(1,p+1):
                depth = min(v*j+M*valuation(comb(k,j),p) for j in range(1,k+1))
                cut = v if mut == "reduced" else M*v
                check(depth == v*k < cut and depth <= M, "thick exceptional depth")
                check(all(M*valuation(comb(M,j),p)+j > M for j in range(1,M)), "unit power depth")
                if depth == M:
                    check(k % M != 0, "imperfect residue field")
            check(all(j < M for j in (p**s for s in range(n))), "raw residual Frobenius")
    # Beyond v <= p the full-order extrapolation fails. v=10, r^5=5, r^50=5^10.
    mod = 5**10
    coeff = F(1)
    lift = 1
    for i in range(1,14):
        coeff *= F(1,5)-(i-1)
        coeff *= F(-25,i)
        lift += int(coeff.numerator*pow(coeff.denominator,-1,mod) % mod)*V**i
    diff = Poly(lift,V,domain=ZZ)**5 - Poly(1-25*V,V,domain=ZZ)
    check(all(int(z)%mod == 0 for z in diff.all_coeffs()), "large-depth fifth root")
    return "square-zero profiles (1,1,2)/(1,4,2), all-six Kummer controls and v=10 fifth root"


def counting_and_walls(mut):
    for H in range(3,42):
        for L in range(1,H):
            R = H-L
            if gcd(L,R) != 1:
                continue
            for u in range(1,H):
                P,Q = F(u,H).as_integer_ratio()
                g = gcd(L,u)*gcd(R,H-u)*(H//Q)
                check(g == gcd(L*(H-u),R*u), "pole gcd")
                height = max(L*(H-u), R*u)//g
                check(height*gcd(L,P)*gcd(R,Q-P) == max(L*(Q-P),R*P), "pole height")
    # Test Dirichlet convolution at an integer-valued positive moment (identity is algebraic).
    for m in range(1,301):
        fac = factorint(m)
        q = m//prod(fac)
        local = prod(1+sum(p**(j-1)-p**(j-2) for j in range(2,e+1)) for p,e in fac.items())
        check(q == local, "power-part convolution")
    rays = [(1,0,0,1,0),(1,0,0,0,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,0,1,1),
            (0,0,1,1,1),(0,0,0,0,1),(1,1,0,0,1),(1,0,1,0,1)]
    for v in ((0,-1,1,0,1),(2,1,1,-1,1)):
        check(min(sum(a*b for a,b in zip(v,q)) for q in rays) >= 0 and min(v)<0, "cone witness")
    check(abs(Matrix([rays[i] for i in (6,1,0,4,5)]).det()) == 1, "off-line spanning")
    return "pole height, power-part divisor identity, 7+2 witnesses and unimodular span"


def secondary(mut):
    # R11. Sorted elementary-divisor exponents of an actual integral Vandermonde matrix.
    from sympy.matrices.normalforms import smith_normal_form
    for p,u in ((2,3),(2,5),(3,4),(5,26)):
        d = valuation(u-1,p)
        mat = Matrix([[(u**i)**j for j in range(6)] for i in range(6)])
        exponents = [valuation(int(x),p) for x in smith_normal_form(mat,domain=ZZ).diagonal()]
        predicted = [j*d + valuation(factorial(j),p) + (j//2)*(valuation(u+1,2)-1)
                     *int(p == 2 and d == 1) for j in range(6)]
        # For odd p the suppressed term may involve the valuation of an odd integer, which is zero.
        check(exponents == predicted, "Newton lattice")
    # The common highest/lowest kernel has dimension one at weight zero and zero at 0 < k < p.
    for p in (2,3,5,7):
        for k in range(p):
            joint = [j for j in range(k+1) if j % p == (k-j) % p == 0]
            check(len(joint) == int(k == 0), "symmetric-power endpoint")
    # First Fourier digit of the normalized harmonic kernel. Use B_1=-1/2.
    for p in (5,7,11,13):
        for k in range(1,p-2):
            modulus = p*p
            numerator = sum(pow(a,-k,modulus) + p*k*pow(2*a**(k+1),-1,modulus)
                            for a in range(1,p)) % modulus
            transform = sum(pow(a,-k,p)*((a**(p-1)-1)//p) for a in range(1,p)) % p
            check(numerator == p*((k*transform)%p), "Fermat-quotient transform")
    # Ramanujan gives theta E4=(E2 E4-E6)/3 and theta E6=(E2 E6-E4^2)/2.
    nmax = 10
    E = {k:[1]+[c*sigma(i,k-1) for i in range(1,nmax+1)] for k,c in ((2,-24),(4,240),(6,-504))}
    for n in range(1,nmax+1):
        conv = lambda a,b: sum(E[a][i]*E[b][n-i] for i in range(n+1))
        check(3*n*E[4][n] == conv(2,4)-E[6][n] and 2*n*E[6][n] == conv(2,6)-conv(4,4),
              "pure Tate connection")
        check(-E[2][n] == 24*sigma(n,1), "Tate integrality")
    for n in range(1,7):
        flip = Matrix(n,n,lambda i,j:int(i+j == n-1))
        check(flip.T*flip == Matrix.eye(n) and abs(flip.det()) == 1, "balanced pencil")
    A,N,L,c,d = symbols("A N L c d",positive=True)
    degree = c**2*N*L/(2*pi*A)
    size = A*N*d/pi
    if mut == "area":
        degree *= A
    check((degree*size-c**2*N**2*L*d/(2*pi**2)).expand() == 0, "area bridge")
    return "Newton/Smith, zero-weight endpoint, Fourier digit, Tate series, Hankel and area identity"


def privacy(mut):
    entries = [f for d in ("inbox","archive_inbox") for f in (ROOT/"wiki"/d).glob(TOPIC)]
    check(len(entries) == 1, "unique wiki submission")
    home_roots = ["Users","Volumes","tmp",".vol"]
    forbidden = ["/"+s+"/" for s in home_roots] + ["sand"+"box:", "ar"+"tus@", "ly"+"tiq",
                                                     "perci"+"vio", "oper"+"ator@"]
    pattern = re.compile("|".join(map(re.escape,forbidden)),re.I)
    for path in (REPORT,Path(__file__),entries[0]):
        body = path.read_text()
        if mut == "privacy" and path == REPORT:
            body += forbidden[0].upper()
        check(pattern.search(body) is None, "private marker")
    return "three deliverables, zero forbidden strings"


STAGES = (archive, lattice, periods, rows, steinberg, artin, cartier, counting_and_walls, secondary, privacy)
MUTATIONS = ((archive,"tar","TAR seal"),(lattice,"node","node sign"),(periods,"metric","Hodge enclosure"),
             (rows,"weight","moving weight"),(rows,"factorial","Tate determinant"),
             (steinberg,"cup","ordered normalization"),(artin,"local sign","714 trace"),
             (cartier,"cross","Cartier cross term"),(cartier,"reduced","thick exceptional depth"),
             (secondary,"area","area bridge"),(privacy,"privacy","private marker"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true", help="also require targeted mutations to fail")
    args = parser.parse_args()
    start = perf_counter()
    for stage in STAGES:
        print(f"PASS {stage.__name__} | {stage(None)}")
    if args.selftest:
        for function, mutation, finding in MUTATIONS:
            try:
                function(mutation)
            except Failed as exc:
                check(str(exc) == finding, "mutation failed at the wrong check: "+mutation)
            else:
                raise Failed("undetected mutation: "+mutation)
            print("REJECT", mutation)
    print(f"{len(STAGES)} stages, {len(MUTATIONS) if args.selftest else 0} mutations, {perf_counter()-start:.3f}s")


if __name__ == "__main__":
    main()
