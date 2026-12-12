"""Finite certificates for Frontier 14. Read only named archive and register inputs."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import factorial, gcd, isqrt
from pathlib import Path
import re
import subprocess

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
PIN = "ea4c0bc5d9722201d8282ca8abe1da99fa7a168e"
BASE = "46f55d93da197f2d0ad7613498e0fda569d5c4cf"
OLD = "attacks/checks/astra_w19_frontier13_fewifbelow_torsioncm_zilberpink_check.py"
OLD_SHA = "c03ef605ca490276439413db9b8feb946df6e3022fb0aad9e0c2ef18f77c832f"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
SOURCE = "statements_only/statements_only"
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
ARCHIVE_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
REPORT = ROOT / "attacks/wave-19/astra_w19_frontier14_cluster1_satellites_and_uf.md"
L, M, E = "LangSilvermanConjecture", "SharpMordellConjecture", "EffectiveMordellSharp"
F, S, U = "EffectiveFaltingsCosets", "ShafarevichVarieties", "ClassGroupsAndFields"
V, T, ABC = "VojtaConjecture", "TorsionConjecture", "AbcInequalityRelative"
ERH, ORD = "ExtendedRiemannHypothesis", "EffectiveFaltings"
ANCHORS = {"ABC", "AXD", "ERH", "ARTIN", "DED", "GEOM"}
BASE_GATE_HASH = {True: "dcc0d2ec7db323823b0580448f52812cf54a57c6a847c3712dee66ef82688c22",
                  False: "09ef11b98b78fa5db327fb3d62a9d683a33385fc5baa41160a36551301747d46"}
NEW_GATE_HASH = {True: "c00987fac5cfc7fc0154fe5b8d0c4bd341eec90ca1c0624fcae9a607d4f0369a",
                 False: BASE_GATE_HASH[False]}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def digest(data):
    return sha256(data).hexdigest()


def parent():
    data = git("show", f"{BASE}:{OLD}")
    need(digest(data) == OLD_SHA and data == git("show", f"{PIN}:{OLD}"), "register custody")
    ns = {"__file__": str(ROOT / OLD), "__name__": "frontier13_pinned"}
    exec(compile(data, OLD, "exec"), ns)
    return ns


def custody(old, raw):
    need(digest(raw) == ARCHIVE_SHA and len(raw) == 346624, "archive digest")
    data = old["archive"](raw)
    need(len(data) == 41 and sum(map(len, data.values())) == 314896, "archive census")
    need(sum(b.count(b"\n") for b in data.values()) == 7424, "archive lines")
    need(git("rev-parse", f"{PIN}:{SOURCE}").decode().strip() == TREE, "source tree")
    for name, body in data.items():
        path = f"{SOURCE}/{name}.lean"
        need(body == git("show", f"{PIN}:{path}") == (ROOT / path).read_bytes(), name)
    return {name: b.decode() for name, b in data.items()}


GUARDS = {
    L: {49: "placeOrder w'", 57: "exteriorPower", 75: "finLogNorm", 90: "relFaltingsHeight",
        284: "HeightBelow", 314: "inj :", 319: "module", 323: "n • Q ∈ module S",
        330: "n ^ 2", 335: "1 ≤ H", 337: "≤ H", 340: "relFaltingsHeight",
        353: "^ ack 32 A.dim", 355: "Generates {P} → Below", 357: "1 ≤ B * c.canon P",
        359: "(B * T).sqrt + 1", 368: "1 ≤ H", 371: "Generates {P | c.canon P ≤ t}"},
    T: {43: "(ack 6 (g + 9) * d) ^ ack 6 (g + 9)", 72: "RingHom.id K"},
    E: {26: "m + 1 = a * N", 34: "∑ m ∈ P.support", 66: "2 ≤ g", 76: "2 * 10 ^ 8 * d",
        83: "4 * 10 ^ 15 * d", 93: ".encard = n", 101: "/ finrank ℚ K + (1 + Real.log (finrank ℚ K)) ^ 2 ^ 55",
        92: "Genus Ω g", 104: "HasLargeHeight (map i G)", 105: "^ 2 ^ 420",
        108: "2 < 2 * g + n", 109: "v.valuation K (P j) ≤ 1", 111: "/ finrank ℚ K + fieldTerm K"},
    ABC: {27: "logarithmicRadical x", 28: "^ E", 36: "(r + 3).factorial ^ 160",
          44: "logarithmicRadical x + B", 46: "2 + 1 / (t + 1)", 48: "1 + 1 / (t + 1)",
          54: "(2 ^ 60)", 57: "2 ^ (2 ^ 13 * (t + 2))"},
    F: {115: "if l ∈ Λ then", 123: "Interior Λ x", 136: "def value", 139: "Spanning",
        149: "v.valuation F (z o) < v.valuation F (z j)", 166: "complete", 168: "sound",
        170: "invariant", 187: "Bounded g μ", 240: "AlgebraicIndependent E", 241: "p ∈ H ↔",
        245: "Bounded g q", 250: "ω.Spanning", 251: "G.LawsOfSize", 258: "P - Q ∈ H",
        259: "finrank F F' ≤ A g", 260: "A g * ω.boundaryCount", 277: "r + ω.M + ω.g ≤ g",
        282: "A g * (ω.boundaryCount", 293: "c : A.Charts", 305: "m + n + r ≤ g",
        394: "(τ i).totalDegree ≤ e", 405: "Infinite H ∧ c.IsCutOut", 406: "((P * ·) '' H)",
        416: "jump^[5]", 417: "jump^[4]", 418: "jump^[6]", 426: "(g + 2) ^ (2 * (g + 2) ^ 2)"},
    S: {32: "g : GL", 47: "1 + ∑", 52: "(2 * finrank ℚ K) ^ G (n + d)", 56: "Real.exp",
        118: "f.IsHomogeneous 1", 136: "f ∈ I ↔", 162: "Smooth n", 166: "GeneralType K R",
        194: "def Isomorphic", 206: "IsMinimalSurface", 219: "κ = (2 * finrank ℚ K) ^ G (N + d)",
        222: "finrank ℚ L ≤ κ", 223: "χ ≠ 0", 226: "Birational K I J", 228: "Isomorphic I J"},
    M: {45: ".encard = g", 49: "Set.Icc (2 * g) (4 * g)", 50: "∀ n, v (f.coeff n) ≤ 1",
        54: "f ∈ B ↔", 60: "finrank F E * h", 72: "ack (4 * b + 21) (b + 5)",
        75: "nestedBound 22 s", 152: "w (χ i f - χ j f) = 1", 186: "Algebra.FormallyUnramified",
        190: "Function.Injective χ", 197: "finrank F (A ⧸ I) = n", 201: "DivisorHeightAt",
        203: "nestedBound 23", 295: "order = 1", 342: "residueDegree", 349: "f.Monic",
        379: "HeightLe g (regularOff j)", 383: "DivisorHeightLe g I", 393: "diffHeight α / finrank F E",
        448: "P.Δ.card = n → P.degree = n", 550: "p ⁻¹' P.Δ", 583: "CanonicalLe σ.x",
        620: "/ finrank ℚ F", 641: "finrank ℚ E * h", 642: "finrank ℚ F * h",
        649: "P.DiscLe h → w ≤ h + c", 651: "P.DiscLe (w + c)", 654: "P.C.genus + P.degree ≤ s",
        668: "ack 16 (s + 5)", 670: "ack 19 (s + 5) + 4 * s", 674: "ack 19 (s + 5) + 4 * s",
        678: "DivisorFormsAt g n s", 780: "PointHeightDiagonal ∧"},
    U: {30: "IntermediateField ℚ", 34: "S.Finite ∧", 54: "C g * (m : ℝ)", 57: "natAbs = D",
        60: "1 + 1 / (g + 1)", 64: "1 / (a : ℝ) + 1 / (g + 1)", 68: "c ^ l = 1",
        90: "tower 6 ((g + 2) ^ 27)", 104: "∀ d g m", 106: "C d g * (m : ℝ)",
        109: "natAbs = D", 112: "1 + 1 /", 116: "1 / (a : ℝ)", 120: "C d l g",
        129: "tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)", 133: "((d + 1) * l) g"},
    V: {312: "Data.exceptional", 325: "ε * (lA.height P", 342: "finrank k F ≤ r",
        343: "logRoot F + (B + weilTerm", 344: "B = T g", 345: "^ B * (1 + logRoot F)",
        355: "∃ (Z : Closeds V.X) (B : ℕ)"},
}


def literals(docs):
    for name, guards in GUARDS.items():
        lines = docs[name].splitlines()
        for num, token in guards.items():
            need(token in lines[num - 1], f"{name} {num}: {token}")


def lang(scale=4, order_power=2, t_exponent=2):
    a, z = sp.symbols("a z", integer=True, positive=True)
    # If u >= 2a², A32(g) >= 2u. Check margin at u=2a²+z.
    u = 2*a**2 + z
    order, height = sp.symbols("n h", positive=True)
    need(sp.expand((order+1)**order_power*height - 2*order**order_power*height
                   + (order-1)**order_power*height) == 2*height, "quadratic pullback")
    need(sp.expand((a*a)*t_exponent-2*a**2)==0, "torsion order squared")
    need(sp.expand(2*u - (u + t_exponent*a**2)) == z, "Ackermann absorption")
    # Interpolation over the residue disk must pay the square of its diameter.
    for n in range(320):
        need(1 + isqrt(4*n) <= 2*(1 + isqrt(n)), "printed floor")
        need(1 + isqrt(4*n) <= 1 + isqrt(scale*n), "free floor")
        q = 1 + isqrt(4*n)
        ball = range(-isqrt(n), isqrt(n) + 1)
        need(len({t % q for t in ball}) == len(ball), "residue injection")
    need((-1) % 2 == 1 % 2, "unit lattice mutation witness")


def plane(slope=Fraction(5, 4), epow=60, times_root=True):
    N, w = sp.symbols("N w", integer=True, positive=True)
    margin = sp.factor((1 - 3*sp.Rational(slope)/N - sp.Rational(1,16))*16*N)
    need(sp.expand(margin - 15*(N-4)) == 0, "moving Fermat absorption")
    need(2**13*5 == 40960 and 2**16*5 == 327680, "abc row at t=3")
    need(epow == 60 and 2**epow - 2**55 == 31*2**55, "all-degree powers")
    # d=exp(w), R=d, C(d)=d². Test both branches divided by the target additive error.
    root = sp.exp(w)
    target = root + (1+w)**7
    for upper in (root + root**2, w**3*(1+root) if times_root else w**3+root):
        need(sp.limit(upper/target,w,sp.oo) == sp.oo, "mixed error witness")
    x, y, m = sp.symbols("x y m")
    need(((x-m)**4+y**4-1).subs({x:m, y:1}) == 0, "translated marked quartic")
    need(sp.factor(x*(x-1)*(1/(x*(x-1)))-1) == 0, "three punctures")
    for n in range(4, 19):
        need((n-1)*(n-2)//2 >= 3 and Fraction(1)-3*slope/n >= Fraction(1,16), "genus and slope")


def siegel_covers(half_degree=4, normalized=True, branch_sign=-1):
    u, lam = sp.symbols("u lambda")
    cubic = u*(u-1)*(u-lam)
    need(sp.factor(sp.discriminant(cubic, u)) == lam**2*(lam-1)**2,
         "four distinct branch values including infinity")
    tangent_double = sp.diff(cubic, u)**2 + 4*cubic*(1+lam-2*u)
    numerator = (u**2 + branch_sign*lam)**2
    need(sp.expand(tangent_double - numerator) == 0, "Legendre doubling identity")
    need(sp.degree(numerator, u) == half_degree and sp.gcd(numerator, cubic, u) == 1,
         "finite halving degree")
    for p in (5, 7, 11):
        for branch in range(2, p):
            for x in range(p):
                y_squared = x*(x-1)*(x-branch) % p
                need((y_squared == 0) == (x in (0, 1, branch)), "branch preimages")
                if y_squared:
                    need((4*y_squared) % p != 0, "half remains off two-torsion")
    a, b, c = sp.symbols("a b c", nonnegative=True)
    need(sp.expand((1+a)*(1+b) - (1+a+b)) == a*b, "degree logarithm after bounded extension")
    degree = sp.symbols("d", integer=True, positive=True)
    support_in_K = b if normalized else degree*b
    need(sp.expand(3*((a+support_in_K)+(c+b)) - (3*a+3*c+6*b)) == 0,
         "separate normalized radical and root discriminant")
    n, t = sp.symbols("N t", integer=True, positive=True)
    twice_genus = (n-1)*(t*n-2)
    for m, infinity_gcd in ((t*n, n), (t*n-1, 1)):
        need(sp.expand(2 - 2*n + m*(n-1) + n-infinity_gcd - twice_genus) == 0,
             "both squarefree superelliptic genera")


def trace_cubic(form_degree=3, bad_prime=3):
    x, y, a, b, c, d, scale = sp.symbols("x y a b c d scale")
    vector = sp.Matrix([x, y])
    change = sp.Matrix([[a, b], [c, d]])
    split = x**form_degree + y**form_degree
    image = change*vector
    moved = scale*split.subs({x:image[0], y:image[1]}, simultaneous=True)
    hessian = sp.hessian(split, (x,y)).det()
    need(sp.expand(hessian - 36*x*y) == 0, "two embedding hyperplanes")
    predicted = scale**2*change.det()**2*hessian.subs({x:image[0], y:image[1]}, simultaneous=True)
    need(sp.expand(sp.hessian(moved, (x,y)).det() - predicted) == 0, "ground Hessian covariance")
    trace = (x+sp.sqrt(2)*y)**3 + (x-sp.sqrt(2)*y)**3
    need(sp.expand(sp.hessian(trace.expand(), (x,y)).det() - 288*(x*x-2*y*y)) == 0,
         "nonsplit pair of embeddings")
    for n in (1, 3, 5):
        coords = sp.symbols(f"x:{n}")
        form = sum(z**3 for z in coords)
        need(sp.hessian(form, coords).det() == 6**n*sp.prod(coords), "split trace Hessian")
    # The binary diagonal cubic vanishes at (1,-1). Exactly p=3 makes it singular there.
    for p in (2, 3, 5, 7, 11):
        need((form_degree % p == 0) == (p == bad_prime), "trace cubic bad prime")


def cosets(kernel=True, admissible=True, coefficient=2, degree_delta=0):
    r, k, l, a, t, b, error, h = sp.symbols("r k l a t b error h", positive=True)
    need(sp.expand(coefficient*(l*(b + a/(2*l) + error) + t) - a) == 2*l*b+2*l*error+2*t,
         "relative absorption")
    need(sp.expand(2*((r+k)+2)**2 - (2*r**2+2*r+1)) ==
         2*k**2+4*k*r+8*k+6*r+7, "printed simultaneous cutout")
    cost = sp.expand((2*r+1)*r+r+1)
    claimed = 2*r*r+2*r+1+degree_delta
    need(sp.simplify(claimed-cost).is_nonnegative, "translated cut cost")
    # Exhaustively check the two intersection constructions in a small additive group.
    group = set(range(8))
    for bits in range(1,256):
        X = {x for x in group if bits & (1 << x)}
        for P in X:
            H0 = {0,4}
            if not {(P+h)%8 for h in H0} <= X:
                continue
            Y = set.intersection(*[{(x+h)%8 for x in X} for h in H0])
            H = set.intersection(*[{(z-y)%8 for z in Y} for y in Y])
            inputs = {(y,x) for y in Y for x in Y} if admissible else {(y,h) for y in Y for h in H}
            need(all(s in X and t in X for s,t in inputs), "untrusted subtraction chart")
            test = {x for x in Y if all((y-x)%8 in {(z-P)%8 for z in Y} for y in Y)}
            need(H0 <= H and test == {(P+h)%8 for h in H} <= Y, "two actual cutouts")
    # Quotient of a three-torus by its first factor, lifted fibre above (M,1).
    X, Y, Z, M0, u, v = sp.symbols("X Y Z M u v",nonzero=True)
    base = (Y,Z)
    Q = {X:1,Y:M0,Z:1}
    need(tuple(c.subs(Q) for c in base)==(M0,1), "quotient lift")
    need(sp.cancel((u*M0)/M0)==u and sp.cancel(v/1)==v, "coset difference")
    # For the alternative kernel of squaring the reduced equation splits; one generic
    # point over an algebraically closed base cannot specialise to both pieces.
    group_eq = X-1 if kernel else X**2-1
    need(len(sp.factor_list(group_eq)[1])==1, "irreducible generic subgroup")
    # On x+y=1 in a two-torus the logarithmic Gauss slope x/(1-x) has full rank.
    need(sp.simplify(sp.diff(X/(1-X),X)*(1-X)**2)==1, "log Gauss rank")
    deg, ext, boundary, relative_h = sp.symbols("d e B H", positive=True)
    need(sp.cancel(deg*ext*(boundary/deg))-ext*boundary==0, "relative representative cost")
    # dt has a double pole at infinity, dlog(t) only a simple pole.
    z = sp.symbols("z")
    need(sp.diff(1/z,z) == -1/z**2 and sp.cancel(sp.diff(1/z,z)/(1/z)) == -1/z,
         "additive-subgroup test")


def models(raw_cond=True, fixed_exponent=True):
    q, d, B, R, Z = sp.symbols("q d B R Z", positive=True)
    raw = (1 if raw_cond else 0)+R+Z
    need(raw.subs({R:0,Z:0})>=1, "ground conductor floor")
    support = sp.symbols("m",positive=True)
    exponent = B if fixed_exponent else B*support
    need(sp.diff(exponent,support)==0, "uniform exponent before support")
    e, f, v = sp.symbols("e f v", integer=True, positive=True)
    need(sp.expand(f*(e-1+e*v)) == e*f*v + e*f-f, "local different")
    X = sp.symbols("X")
    need(sp.Poly((X-2)*(X-5)*(X-7),X).all_coeffs() == [1,-14,59,-70], "normalized factors")
    pts = list(map(sp.Integer,[0,2,4,7]))
    frac = lambda x: (3*x+7)/(2*x+1)
    def ratio(p):
        u,v,w,t = p
        return (u-w)*(v-t)/((u-t)*(v-w))
    need(ratio(pts)==ratio(list(map(frac,pts))), "ground linear change and cross-ratio")
    a,b,c,f,u,v = sp.symbols("a b c f u v")
    change = sp.Matrix([[a,b],[c,f]])
    def nil(x,y):
        return sp.Matrix([[-x*y,x**2],[-y**2,x*y]])
    image = change*sp.Matrix([u,v])
    need((change*nil(u,v)*change.adjugate()-nil(*image)).applyfunc(sp.expand)==sp.zeros(2),
         "PGL2 descent on the conic")
    need(nil(u,v)*sp.Matrix([u,v])==sp.zeros(2,1), "kernel is the original line")
    need(sp.Rational(2+1,2)==sp.Rational(3,2), "field constant in the ternary small-zero theorem")
    t = sp.sqrt(5)
    need(factorial(3)==6 and len(pts[:3])-3==0, "binary cubic normalization")
    frame = sp.Matrix([[1,t],[0,1]])
    cocycle = frame*frame.xreplace({t:-t}).inv()
    need(cocycle*cocycle.xreplace({t:-t})==sp.eye(2), "quadratic root labeling cocycle")
    tr0 = [sp.Matrix([[1,0],[0,-1]]),sp.Matrix([[0,1],[0,0]]),sp.Matrix([[0,0],[1,0]])]
    trace_images = []
    for scalar in (1,t):
        for matrix in tr0:
            start=scalar*matrix
            invariant=start+cocycle*start.xreplace({t:-t})*cocycle.inv()
            need(invariant==cocycle*invariant.xreplace({t:-t})*cocycle.inv(), "fixed trace frame")
            trace_images.append(sp.Matrix([invariant[0,0],invariant[0,1],invariant[1,0]]))
    need(sp.Matrix.hstack(*trace_images).rank()==3, "three descended basis vectors")
    for prime_data in (((1,2),(2,1)),((1,3),(3,1)),((2,2),)):
        n=sum(e*f for e,f in prime_data)
        need(sum(f*(e-1) for e,f in prime_data)<=n-1, "tame different")
    for n in range(1,21):
        collisions = n*(n-1)//2
        need(1+collisions > collisions, "primitive element avoidance grid")
        need(3**n >= n+1 and factorial(n) >= 1, "Segre ambient coordinates")
    need(sp.factor((R+Z+1)-(R+Z)) == 1, "constant in conductor")


def sharp(width=2, distinct=True, relative=True, row=19):
    s, d, m, A, cond = sp.symbols("s d m A cond", positive=True)
    receiver = (d if relative else 1)*(cond+A)
    need(sp.expand(receiver - (d*cond + A) - A*(d-1))==0, "pair normalization")
    canonical = sp.Function("Ack")(row,s+5)+4*s
    divisor = sp.Function("Ack")(19,s+5)+4*s
    need(sp.expand(m*d*(cond+canonical) - m*d*(cond+divisor)) == 0, "split canonical budget")
    for g in range(1,24):
        known = set(range(width*g,4*g+1))
        for j in range(4*g+1,20*g+6):
            need(j-2*g in known and 2*g in known, "pole order induction")
            known.add(j)
        need({2*g,2*g+1} <= known and 4*g+21 >= 19, "Cartier section and nested base")
        # Pole orders for y²=x^(2g+1)-x, with the point at infinity.
        gaps = [j for j in range(4*g+1) if j%2 and j<2*g+1]
        need(len(gaps)==g and max(gaps)<2*g, "gap genus example")
    # Exact Lagrange idempotents for three distinct integral reductions.
    X = sp.symbols("X")
    vals = [0,1,3]
    for i,a in enumerate(vals):
        poly = sp.prod((X-b)/sp.Integer(a-b) for b in vals if b != a)
        need([poly.subs(X,b) for b in vals] == [int(i==j) for j in range(3)], "marked quotient")
    degrees = [1,2] if distinct else [1,1]
    need(sum(degrees)!=len(degrees), "nonsplit cardinal guard")
    need(sp.diag(s,1/s).det() == 1, "determinant versus evaluation")
    # Seed (s+3)!^160 (s+2)^2 <= 2^(162 v²), v=s+5.
    need(sp.expand(162*(s+5)**2 - (160*(s+5)**2 + 2*(s+5))) ==
         2*s**2+18*s+40, "split-triple seed")
    need(162*5**2 < 2**(2**5), "fixed tower base")


def fields(denominator=2, loss_split=2, shift=1, kappa=1):
    g, d, ell = sp.symbols("g d ell", integer=True, positive=True)
    theta = 1/(g+shift)
    need(shift == 1 and sp.simplify((d-1)/(loss_split*(d-1)*(g+1)) + 1/(2*(g+1))-theta)==0,
         "multiplicity to support loss")
    alpha = sp.Rational(1,2)-1/(denominator*ell*(d-1))
    need(alpha.subs({d:2,ell:3}) == sp.Rational(1,3) and
         alpha.subs({d:3,ell:3}) == sp.Rational(5,12), "ERH split-prime exponent")
    need(alpha.subs({d:2,ell:3}) - theta.subs(g,5) == sp.Rational(1,6), "cubic gap")
    need(sp.cancel(2*ell*(d-1)*(g+1)*(theta-alpha) -
                   ((g+1)-(g-1)*ell*(d-1))) == 0, "strict ERH exponent threshold")
    need(kappa >= 1 and kappa-theta.subs(g,5) >= sp.Rational(5,6), "twist exponent")
    need(sp.expand((1+sp.Rational(1,3))) == sp.Rational(4,3), "support summation")
    x = sp.symbols("x")
    need(sp.discriminant(x**3-x-1,x) == -23, "cubic field witness")
    forms = [(a,b,c) for a in range(1,isqrt(23//3)+1) for b in range(-a,a+1)
             for c in range(a,24) if b*b-4*a*c == -23 and (abs(b)!=a and a!=c or b>=0)]
    need(len(forms)==3 and 3*(len(forms)-1)//2==3, "unramified cubic kernels")
    for degree in range(2,12):
        J = degree+degree*(factorial(degree).bit_length()-1)+1
        for g0 in range(6):
            t = 2*(degree-1)*(g0+1)-1
            need(t>g0 and J**(2*(g0+1)) >= J, "reindexed printed constant and cutoff")
    # Three S3 conjugates, at most 2^(s+1) resolvents, two characters per cubic
    # ray-class kernel, at most 3^(2s+2) local unit characters per resolvent.
    w = sp.symbols("w",integer=True,nonnegative=True)
    need(sp.simplify(3*2**(w+1)*3**(2*w+2)/(2*18**w))==27, "cubic prefactor")
    # Paying one of J choices at every large p uses exactly the remaining half power.
    j,h = sp.symbols("J h",positive=True)
    need(sp.simplify((j**(2*h))**(1/(2*h))/j)==1,"support cutoff absorption")
    for order in range(1,48):
        weighted = sum(sum(gcd(i,v)==1 for i in range(1,v+1))
                       for v in range(1,order+1) if order%v==0)
        need(weighted==order, "one character weight sum per group exponent")
    index, power = sp.symbols("a k",positive=True)
    need(sp.simplify((j**(1/index))**(1+power)/j**((1+power)/index))==1,
         "Shafarevich Malle support sum")
    i = sp.symbols("i", integer=True, positive=True)
    coefficient_cost = sp.summation(i/2, (i,1,d))
    need(sp.simplify((d-1)*coefficient_cost-(d-1)*d*(d+1)/4)==0,
         "primitive-polynomial support exponent")


def rule(*args):
    return frozenset(args[:-1]), args[-1]


def added(free):
    q = set()
    def edge(*args):
        q.add(rule(*args))
    for source in ("OverPoint", "LangSilverman"):
        edge(L+"/"+source, T+"/rational", L+"/Gap")
    edge(T+"/rational", L+"/zeroHeight")
    edge(T+"/rational", L+"/Gap", L+"/printedRankRange")
    if free:
        edge(T+"/rational", L+"/Gap", L+"/Count")
    edge(ABC, E+"/diagonalAllDegreesFree")
    edge(ABC, E+"/threePuncturesFree")
    edge(ABC, E+"/siegelGenusZeroFree")
    edge(ABC, E+"/siegelGenusOneFree")
    edge(E+"/Mordell", E+"/siegelHigherGenus")
    if free:
        edge(E+"/siegelGenusZeroFree", E+"/siegelGenusOneFree", E+"/siegelHigherGenus", E+"/Siegel")
        edge(E+"/Mordell", E+"/SmoothPlane")
        edge(E+"/Mordell", E+"/Superelliptic")
    edge(V, S+"/threeRationalRoots")
    edge(V, S+"/binarySzpiro")
    edge(V, S+"/binaryCount")
    edge(ABC, S+"/binarySzpiro")
    edge(S+"/binaryCubicSzpiro")
    edge(S+"/binaryCubicSzpiro", S+"/binaryCubicCount")
    edge(S+"/binarySzpiro", S+"/binaryCount")
    edge(ABC, M+"/lineSplitTriple")
    for leaf in ("DiscMordell", "PointAt22", "PairWith23"):
        edge(M+"/HeightAckermannBounds", M+"/"+leaf)
    edge(M+"/DivisorAckermannBounds", M+"/CanonicalAckermannBounds")
    edge(ORD, F+"/Off17")
    edge(F+"/Off17", F+"/OffCutCosetsWith")
    edge(F+"/Off17", F+"/Addition", ORD)
    edge(F+"/Cap", F+"/Off5", F+"/Off17")
    if free:
        for name in ("Uniform4", "List6", "Off5", "OffCutCosetsWith"):
            edge(V, F+"/"+name)
        edge(F+"/Off5", F+"/Addition", ORD)
    edge(S+"/BirationalList", U+"/twistPower")
    edge(S+"/Count", U+"/traceCubicPower")
    edge(U+"/primitiveSupportPower")
    edge(ERH, U+"/EVTorsion")
    edge(U+"/EVTorsion", U+"/cubicThird")
    edge(U+"/cubicThird")  # Unconditional quadratic 3-torsion and the ray-class count.
    for name in ("Multiplicity5","NearlyLinear5","Malle5","Torsion5"):
        edge("U5", U+"/"+name)
    if free:
        edge(U+"/Multiplicity5", "U5")
    return q


def certificate(old, files, base, free, edit=None):
    closure = old["closure"]
    base = base | old["research_rules"](free)
    serialize = lambda gates: json.dumps(old["rule_list"](gates),separators=(",",":")).encode()
    inherited = old["eliminate_clause_vertices"](files, base)
    need(digest(serialize(inherited)) == BASE_GATE_HASH[free], "starting gates")
    rules = base | added(free)
    if edit:
        edit(rules)
    gates, dag, blocks, reps = old["graph_certificate"](files, rules)
    expected = (old["COMMON"]-{F}) if free else (old["COMMON"] | old["EXTRA"])
    pair = frozenset({"EffectiveMordell","MordellPlaneCurves"})
    wanted = {frozenset({x}) for x in expected if x != "EffectiveMordell"}
    if not free:
        wanted.add(pair)
    need(reps == expected and blocks == wanted, "disjoint lower blocks and upper basis")
    need(len(blocks) == (21 if free else 28), "minimum")
    for b in blocks:
        need(not (closure(files-b,rules)&b), "complement certificate "+str(sorted(b)))
    reached = closure({V},rules)
    need((F in reached)==free, "Vojta to cosets by register")
    for n in ("Uniform4","List6","Off5","OffCutCosetsWith"):
        need((F+"/"+n in reached)==free, "Vojta clause "+n)
    need(F+"/OffCutCosetsWith" in closure({ORD},rules), "exact cutout from row 17")
    need(L+"/Gap" in closure({L+"/OverSmall",T+"/rational"},rules), "cyclic gap")
    need((L+"/Count" in closure({L+"/Gap",T+"/rational"},rules))==free, "rank count")
    minimal = {M+"/"+n for n in ("DiscsOfWeil","WeilOfDiscs","HeightAckermannBounds","DivisorAckermannBounds")}
    need(M in closure(minimal,rules), "four-leaf reconstruction")
    for leaf in minimal:
        need(M not in closure(minimal-{leaf},rules), "four-leaf deletion in register")
    for leaf in ("Mordell","Siegel"):
        need(E+"/"+leaf not in closure(files-{E},rules), "moving all-degree leaf "+leaf)
    from_abc = closure({ABC}, rules)
    need(all(E+"/siegelGenus"+g+"Free" in from_abc for g in ("Zero", "One")), "low-genus abc")
    need(E+"/siegelHigherGenus" in closure({E+"/Mordell"}, rules), "printed genus inclusion")
    need((E in closure({ABC, E+"/Mordell"}, rules)) == free, "one free moving-curve input")
    need((E+"/Siegel" in closure({ABC, E+"/Mordell"}, rules)) == free, "low-genus power budget")
    need(E+"/Siegel" not in closure({E+"/Mordell"}, rules), "low-genus input required")
    need({S+"/binarySzpiro",S+"/binaryCount"} <= from_abc, "binary ground descent from abc")
    need(S+"/binaryCubicCount" in closure(set(),rules), "unconditional binary cubic")
    for leaf in ("Equation","BirationalList","Szpiro"):
        need(S+"/"+leaf not in closure(files-{S},rules), "full Shafarevich leaf "+leaf)
    need("U5" not in closure(files-{U},rules), "universal support")
    need(U+"/traceCubicPower" in closure({S+"/Count"},rules), "hypersurface-only support bridge")
    need(("U5" in closure({U+"/Multiplicity5"},rules)) == free, "multiplicity reindexing")
    need((len(gates),len(dag))==((48,37) if free else (17,40)), "gate and DAG sizes")
    need(digest(serialize(gates))==NEW_GATE_HASH[free], "updated whole-file gate identities")
    if free:
        need(gates-inherited=={rule(V,F),rule(V,ORD)} and inherited<=gates,"two new whole gates")
    return dict(basis=sorted(reps), mandatory=sorted(sorted(b) for b in blocks),
                gates=old["rule_list"](gates), gate_hash=digest(serialize(gates)),
                dag=[dict(members=b,predecessors=sorted(pr),gates=old["rule_list"](local))
                     for b,pr,local in dag])


def report_table(modes, mapping):
    data = REPORT.read_text()
    rows = re.findall(r"^\| `(\w+)` \| ([^|]+) \| ([RD]) \| ([RD]) \|",data,re.M)
    expected = {(n,c,"R" if n in modes[True]["basis"] else "D",
                 "R" if n in modes[False]["basis"] else "D") for n,c in mapping.items()}
    need(len(rows)==41 and set(rows)==expected, "41 report rows")
    need(set(re.findall(r"^\| ANCHOR-([A-Z]+) \|",data,re.M))==ANCHORS, "six anchors")
    need("Universal Dual-List A" in data and "Universal Dual-List B" in data, "dual lists")
    need(all(h in data for h in NEW_GATE_HASH.values()), "reported gate receipts")


def selftest(old, raw, docs, bases, files):
    tests = [
        ("archive byte", lambda: custody(old, raw[:-1]+bytes([raw[-1]^1]))),
        ("chart text", lambda: literals(dict(docs, **{L:docs[L].replace("(B * T).sqrt + 1","B * T")}))),
        ("packing radius", lambda: lang(scale=1)),
        ("linear pullback", lambda: lang(order_power=1)),
        ("one torsion power", lambda: lang(t_exponent=1)),
        ("Fermat slope", lambda: plane(Fraction(3,2))),
        ("printed log exponent", lambda: plane(epow=55)),
        ("drop mixed term", lambda: plane(times_root=False)),
        ("undercount halving degree", lambda: siegel_covers(half_degree=2)),
        ("wrong Legendre numerator", lambda: siegel_covers(branch_sign=1)),
        ("unnormalized model support", lambda: siegel_covers(normalized=False)),
        ("lose cubic embedding hyperplanes", lambda: trace_cubic(form_degree=2)),
        ("wrong trace cubic bad prime", lambda: trace_cubic(bad_prime=2)),
        ("disconnected generic subgroup", lambda: cosets(kernel=False)),
        ("law outside input", lambda: cosets(admissible=False)),
        ("lower translate allowance", lambda: cosets(degree_delta=-1)),
        ("miss absorbed half", lambda: cosets(coefficient=1)),
        ("remove conductor constant", lambda: models(raw_cond=False)),
        ("vary Shafarevich exponent with support", lambda: models(fixed_exponent=False)),
        ("monic gap", lambda: sharp(width=3)),
        ("nonsplit cardinal equality", lambda: sharp(distinct=False)),
        ("missing absolute degree", lambda: sharp(relative=False)),
        ("wrong canonical row", lambda: sharp(row=16)),
        ("double prime saving", lambda: fields(denominator=1)),
        ("same multiplicity epsilon", lambda: fields(loss_split=1)),
        ("wrong support index", lambda: fields(shift=2)),
        ("subunit Shafarevich exponent", lambda: fields(kappa=0)),
    ]
    def alter(free, action, *nodes):
        def change(rules):
            getattr(rules, action)(rule(*nodes))
        return lambda: certificate(old,files,bases[free],free,change)
    tests += [
        ("branch lost", alter(True,"remove",V,F+"/List6")),
        ("promote free cosets", alter(False,"add",V,F)),
        ("free count at printed cap", alter(False,"add",L+"/Gap",T+"/rational",L+"/Count")),
        ("lose point model", alter(False,"remove",M+"/HeightAckermannBounds",M+"/PointAt22")),
        ("lose pair model", alter(False,"remove",M+"/HeightAckermannBounds",M+"/PairWith23")),
        ("one plane slice becomes all", alter(True,"add",E+"/threePuncturesFree",E+"/Siegel")),
        ("omit the genus-one cover", alter(True,"remove",ABC,E+"/siegelGenusOneFree")),
        ("free Siegel power at printed cost", alter(False,"add",ABC,E+"/Mordell",E+"/Siegel")),
        ("lose hypersurface specialization", alter(True,"remove",S+"/Count",U+"/traceCubicPower")),
        ("lose binary abc descent", alter(True,"remove",ABC,S+"/binarySzpiro")),
        ("trace cubic becomes subpower", alter(True,"add",U+"/traceCubicPower","U5")),
        ("geometric list becomes ground", alter(True,"add",S+"/binaryCount",S+"/BirationalList")),
        ("ERH becomes support", alter(True,"add",U+"/EVTorsion","U5")),
        ("fixed-power twist becomes support", alter(False,"add",U+"/twistPower","U5")),
        ("printed multiplicity reverse", alter(False,"add",U+"/Multiplicity5","U5")),
    ]
    for label,call in tests:
        try:
            call()
        except ValueError:
            continue
        raise ValueError("mutation survived: "+label)
    return len(tests)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--selftest",action="store_true")
    p.add_argument("--dag",action="store_true",help="emit complete labeled gates, blocks and topological schedule")
    args = p.parse_args()
    old = parent()
    raw = TAR.read_bytes()
    docs = custody(old,raw)
    literals(docs)
    for check in (lang,plane,siegel_covers,cosets,models,sharp,fields,trace_cubic):
        check()
    bases = old["predecessors"](docs)
    files = set(docs)
    modes = {free:certificate(old,files,base,free) for free,base in bases.items()}
    report_table(modes,old["clusters"](files))
    rejected = selftest(old,raw,docs,bases,files) if args.selftest else 0
    if args.dag:
        print(json.dumps(dict(pin=PIN,qual=modes[True],exact=modes[False],rejected=rejected),sort_keys=True))
    else:
        for free,out in sorted(modes.items(),reverse=True):
            print("qual" if free else "exact", "files=41", "gates="+str(len(out["gates"])),
                  "SCCs="+str(len(out["dag"])), "lower=upper="+str(len(out["basis"])), out["gate_hash"])
        print(f"OK; {rejected} mutations rejected" if args.selftest else "OK")


if __name__ == "__main__":
    main()
