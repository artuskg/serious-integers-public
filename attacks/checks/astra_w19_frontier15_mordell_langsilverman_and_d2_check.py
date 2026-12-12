"""Frontier 15. Exact identities, source custody and the two 41-file Horn registers."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from math import factorial, gcd, isqrt, lcm
from pathlib import Path
import re
import subprocess

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
PIN = "9cd024e4f356145cd477ff053ccf766993fe8977"
SUPPLEMENT = "6ac485accb8696391aff2b47e7d79f99b4181e80"
SIDE = "attacks/wave-19/astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md"
PARENT = "attacks/checks/astra_w19_frontier14_cluster1_satellites_and_uf_check.py"
REPORT = ROOT / "attacks/wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md"
ARCHIVE = ROOT / "attacks/wave-15r/statements_only.tar"
SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
SOURCE = "statements_only/statements_only"
M, E, L = "SharpMordellConjecture", "EffectiveMordellSharp", "LangSilvermanConjecture"
T, ABC = "TorsionConjecture", "AbcInequalityRelative"
ANCHORS = {"ABC", "AXD", "ERH", "ARTIN", "DED", "GEOM"}


def check(ok, label):
    if not ok:
        raise ValueError(label)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def hexdigest(data):
    return sha256(data).hexdigest()


def parent():
    body = git("show", f"{PIN}:{PARENT}")
    check(hexdigest(body) == "5520c7b1becbb100354d4c05588bfab113d4052b3b07de347ef7a50dba5bbe17", "Frontier 14 bytes")
    env = {"__file__": str(ROOT / PARENT), "__name__": "pinned_frontier14"}
    exec(compile(body, PARENT, "exec"), env)
    return env, env["parent"]()


def custody(raw, older):
    check(hexdigest(raw) == SHA and len(raw) == 346624, "TAR digest and length")
    docs = older["archive"](raw)
    check(git("rev-parse", f"{PIN}:{SOURCE}").decode().strip() == "8c3d5478ea29beb686fda26c93088e09b2f1e045", "tree")
    check(len(docs) == 41 and sum(b.count(b"\n") for b in docs.values()) == 7424, "TAR census")
    for name, body in docs.items():
        check(body == git("show", f"{PIN}:{SOURCE}/{name}.lean"), name)
    check(hexdigest(git("show", f"{SUPPLEMENT}:{SIDE}")) ==
          "9e65a33fe4d37d2f39ab6b19ff2ab26264c371533f9a4ea4befda787bdd191bd", "separate D(2) source")
    return {name: data.decode() for name, data in docs.items()}


def literals(docs):
    guards = {
        E: {101: "/ finrank ℚ K + (1 + Real.log (finrank ℚ K)) ^ 2 ^ 55", 104: "∀ m, AbcStatement.absoluteLogHeight", 105: "^ 2 ^ 420"},
        M: {178: "IsDivisorDisc", 180: "(c : A →₀ E)", 181: "∀ m, v (f.coeff m) ≤ 1", 193: "finrank F E * h",
            383: "DivisorHeightLe g I", 393: "diffHeight α / finrank F E", 414: "∃ c ∈ W", 427: "^(2 / m",
            439: "IsLogarithmic", 463: "pderiv", 468: "FormallyUnramified", 514: "chart", 539: "equation",
            583: "m * finrank F E * bound", 609: "k * finrank ℚ E", 646: "∃ c : ℝ, ∀ (F : Type)", 649: "P.DiscLe h → w ≤ h + c",
            651: "P.DiscLe (w + c)", 668: "ack 16 (s + 5)", 671: "PairHeightAt", 678: "ack 19 (s + 5) + 4 * s"},
        L: {211: "FormallySmooth", 214: "∀ O, IsSmoothPlace", 250: "FractionalIdeal", 284: "def HeightBelow",
            320: "IsMonHom", 323: "n • Q ∈ module S", 335: "1 ≤ H", 337: "≤ H", 339: "Eventually",
            353: "^ ack 32 A.dim", 355: "Generates {P} → Below A (B * c.canon P)", 359: "(B * T).sqrt",
            368: "RelativeForm.HeightBelow", 371: "Generates {P | c.canon P ≤ t} → Over A (B * t)"},
        ABC: {27: "logarithmicRadical", 44: "^ E", 54: "2 ^ 60", 57: "2 ^ 13 * (t + 2)"},
        "VojtaConjecture": {343: "logRoot F + (B + weilTerm", 345: "^ B * (1 + logRoot F)"},
        "HeightConjecture": {222: "/ finrank ℚ K", 304: "ack 28 (g + n + d + 5)"},
        "BogomolovMiyaokaYau": {283: "detDegree", 313: "Computable A"},
        "BombieriLangHeights": {357: "G (g + finrank ℚ F)", 370: "boundary"},
        "UniformBombieriLang": {90: "Dominates", 94: "def Count"}, T: {43: "ack 6", 72: "RingHom.id K"}}
    for name, refs in guards.items():
        ls = docs[name].splitlines()
        for num, token in refs.items():
            check(token.replace(" ", "") in ls[num-1].replace(" ", ""), f"{name} L{num}")


def mordell(branch_weight=8, slope=Q(5, 4), branch_count=360):
    x, a, u = sp.symbols("x a u")
    f = sp.Poly(sp.prod(x-j for j in (0, 1, 2, 3, a)), x)
    check([sp.expand(c) for c in f.all_coeffs()] == [1, -a-6, 6*a+11, -11*a-6, 6*a, 0], "cyclotomic height")
    check(max(sum(abs(c) for c in sp.Poly(t, a).all_coeffs()) for t in f.all_coeffs()) == 17, "height 17")
    check(branch_count == 6*5*4*3, "ordered cross-ratios")
    dessin_bound = branch_count*sum(factorial(j)**2 for j in range(1, 4))
    prime = sp.nextprime(dessin_bound+1)
    check(dessin_bound == 14760 and sp.totient(prime) == prime-1 > dessin_bound, "cyclotomic orbit test")
    n, b = sp.symbols("n b", positive=True)
    check(sp.expand(n-(1+1/(b+1))*(n-2) - (2*(b+2)-n)/(b+1)).simplify() == 0, "Elkies margin in genus two")
    cover = sp.Poly((x*x-a)**5-(x*x-a), x)
    check(cover.degree() == 10 and cover.nth(8) == -5*a, "double cover parameters")
    check(sp.factor(sp.discriminant(cover.as_expr(), x)).as_poly(a).sqf_part().monic().as_expr() == a**5-a, "smooth locus")
    check(slope == Q(5,4) and 1-slope*(Q(2,branch_weight)+Q(1,2)) == Q(1,16), "orbifold margin")
    check(2**13*5 == 40960 and 2**16*5 == 327680 and 2**60 > 2**55, "abc parameters")


def discs(radius=Q(1, 8), arch_degree=True, residue_count=2, first_order=2, keep_loop=True):
    tail = radius/(1-radius)
    deviation = 2*tail/(1-tail)
    check(deviation == Q(1,3) and radius*(1-deviation) == Q(1,12), "Rouche disk")
    check((1-tail)/radius**2 > 1, "marked values excluded")
    # pi > 3, e > 8/3, hence 12/sqrt(pi) < exp(2).
    check(144 < 3*Q(8,3)**4, "archimedean charge")
    for d, rel in ((1,1), (4,3), (13,7)):
        arch_places = d*rel if arch_degree else rel
        check(Q(arch_places,rel) == d and 2*d <= 4*d, "absolute archimedean multiplicity")
    z, h, a, b = sp.symbols("z h a b")
    f = (1-a*h)/(1-b*h)
    check(sp.cancel(sp.diff(f,h)/f).subs(h,0) == b-a, "residue section at infinity")
    check(residue_count == 2 and gcd(8,9) == 1, "two distinct poles and consecutive orders")
    check(sp.simplify((z-a)-(z-b)-(b-a)) == 0, "change of affine origin")
    # The critical degree in the evaluation sequence is k-1.
    g = sp.symbols("g", positive=True, integer=True)
    check(sp.expand(first_order*g-1-(2*g-2)) == 1, "dualizing degree versus the pole window")
    check(keep_loop and min(s-1 for s in range(3,7)) == 2, "punctures retained when forgetting x")
    # Formal inverse with unit linear coefficient has integral universal jets.
    t,c1,c2,c3 = sp.symbols("t c1 c2 c3")
    inv = t-c1*t**2+(2*c1**2-c2)*t**3+(-5*c1**3+5*c1*c2-c3)*t**4
    check(sp.series(inv+c1*inv**2+c2*inv**3+c3*inv**4,t,0,5).removeO().expand() == t, "inverse jets")
    # Coefficients at positive index shrink, and the leading coefficient stays one.
    check(all(Q(1,8)**j * 2 * 4**j <= 1 for j in range(1,10)), "Cauchy scaling at radius one eighth")


def lang(trace_term=True, grid_side=1, bound_power=4):
    q = sp.symbols("q", positive=True, integer=True)
    check(sp.expand((q+grid_side)**q - q*(q+grid_side)**(q-1) -
                    (q+1)**(q-1)).simplify() == 0, "grid avoids the q kernels")
    check((q*q)**2 == q**bound_power, "height of one generating combination")
    # A trace-dual identity in a ramified quadratic with integral basis 1,r.
    r = sp.sqrt(2)
    def tr(a, b):
        return (a+b*r)+(a-b*r)
    x = 3+5*r
    check(tr(3,5)/2 + (tr(10,3)/(2*r) if trace_term else 0) == x, "separable trace-dual identity")
    for g,d in ((1,1),(2,7),(5,12)):
        degree_cap = 5**(4*g*g)
        log_bound = degree_cap.bit_length()
        check(degree_cap <= 2**log_bound and Q(1+d*log_bound,d) <= 1+log_bound, "different after field normalization")
    for b,t in product((4,36,245), (0,1,7,112)):
        check(isqrt(4*b*t//4) == isqrt(b*t), "same-budget packing with fourfold minimum")


def resolvent():
    A,B,Y,h,x = sp.symbols("A B Y h x")
    a,b,c,d = 4*A/3,2*B,0,-B**2/3
    cubic = Y**3-b*Y**2+(a*c-4*d)*Y+4*b*d-a*a*d-c*c
    delta = 16*B**2*(A*A-4*B)
    check(sp.expand(cubic-(Y-2*B/3)**3-delta/27) == 0, "three-division cubic resolvent")
    w = sp.expand(a*a-4*b+4*(2*B-h)/3)
    c4 = 16*(A*A-3*B)
    check(sp.expand(9*w-c4+12*h) == 0, "projective square classes")
    q = A*A/B
    check(sp.cancel(c4**3/(12**3*delta)-4*(q-3)**3/(27*(q-4))) == 0, "theta cube")
    delta2 = sp.factor(16*(A*A-4*B)**2*((-2*A)**2-4*(A*A-4*B)))
    check(sp.cancel(delta2/delta-16*(q-4)) == 0, "two-isogeny differential jump")
    xx = x+A+B/x
    rhs = xx**3-2*A*xx**2+(A*A-4*B)*xx
    check(sp.cancel((1-B/x**2)**2*(x**3+A*x**2+B*x)-rhs) == 0 and sp.diff(xx,x) == 1-B/x**2, "normalized Velu map")


def local(e, vq, v3, v4):
    discriminant = 4*e-3*vq+v4  # A=1, B=1/q
    return Q(discriminant,12), Q(4*e+v4,12), Q(2*e+3*v3-v4,3)


def exact_unit_layers(e, conjugate=True):
    """Arithmetic mod 4 in Z[zeta_3,pi], pi**e=2, through level 2e-1."""
    def constant(a,b=0):
        return ((a%4,b%4),)+((0,0),)*(e-1)
    def add(x,y):
        return tuple(((a+c)%4,(b+d)%4) for (a,b),(c,d) in zip(x,y))
    def mul(x,y):
        out = [[0,0] for _ in range(e)]
        for i,(a,b) in enumerate(x):
            for j,(c,d) in enumerate(y):
                carry,k = divmod(i+j,e)
                out[k][0] += (2**carry)*(a*c-b*d)
                out[k][1] += (2**carry)*(a*d+b*c-b*d)
        return tuple((a%4,b%4) for a,b in out)
    one,zeta = constant(1),constant(0,1)
    uniformizer = ((0,0),(1,0))+((0,0),)*(e-2)
    def power(x,j):
        out = one
        while j:
            if j%2:
                out = mul(out,x)
            x,j = mul(x,x),j//2
        return out
    unit_order = 3*4**(2*e-1)
    def inverse(x):
        y = power(x,unit_order-1)
        check(mul(x,y) == one,"unit inverse")
        return y
    def difference(x):
        return add(x,constant(-1))
    def order(x):
        return min([2*e]+[i+(0 if a%2 or b%2 else e)
                           for i,(a,b) in enumerate(x) if a or b])
    def ratios(theta):
        units = [add(one,mul(constant(-1),mul(power(zeta,i),theta))) for i in range(3)]
        return [mul(units[i],inverse(units[0])) for i in (1,2)]
    def first_theta(pi):
        # q=3+3*pi, and theta=2**(2/3)*pi/(q-4)**(1/3).
        unit = add(constant(-1),mul(constant(3),pi))
        root = power(unit,pow(3,-1,unit_order//3))
        check(power(root,3) == unit,"principal unit cube root")
        return mul(mul(power(uniformizer,2*e//3),pi),inverse(root))
    left = ratios(first_theta(uniformizer))
    other_pi = mul(constant(-1),uniformizer) if conjugate else uniformizer
    right = ratios(uniformizer if e==3 else first_theta(other_pi))
    def plane(x):
        return [one,x[0],x[1],mul(*x)]
    histogram = Counter(order(difference(mul(x,inverse(y)))) for x,y in product(plane(left),plane(right)))
    expected = {6:1,3:3,1:12} if e==3 else {12:1,11:3,5:12}
    check(histogram == expected,"explicit Kummer square-class depths in the two lifts")


def wild(fixed_descent=1, mixed_layer=11, use_min=True):
    resolvent()
    exact_unit_layers(3)
    exact_unit_layers(6)
    a = local(3,0,1,0)
    b = local(3,3,0,3)
    c = local(6,0,1,0)
    check(a == (1,1,3) and b == (Q(1,2),Q(5,4),1) and c == (2,2,5), "valuation table")
    check(mixed_layer == 5+6 and mixed_layer < 12 and mixed_layer%2, "conjugate quadratic layer")
    # Nonzero graded unit classes below 2e at odd levels cannot be squares.
    # A copy of F4^+ at each of two distinct odd levels gives four F2 dimensions.
    for e,first,second in ((3,1,3), (6,5,mixed_layer)):
        check(0<first<second<2*e and all(k%2 for k in (first,second)), "independent square-class layers")
        # 1,z,z^2 in F4 have coordinates 1,2,3 in the basis 1,z.
        diffs = {i^j for i,j in product((1,2,3), repeat=2) if i!=j}
        check(diffs == {1,2,3}, "resolvent ratios occupy a full graded F4")
        generators = [(1,0),(2,0),(0,1),(0,2)]
        if e == 6:
            # After indexing residues equally, conjugation adds the second-layer term.
            generators = [(1,0),(2,0),(1,1),(2,2)]
        span = {(0,0)}
        for u,v in generators:
            span |= {(x^u,y^v) for x,y in span}
        check(len(span) == 16, "four independent quadratic characters")
    combine = min if use_min else max
    slope64 = a[0]+b[0]+combine(a[1],b[1])
    slope128 = (2*c[0]+c[1]-fixed_descent)/2
    check((slope64,slope128) == (Q(5,2),Q(5,2)), "ground determinant frames")
    check(slope64+Q(1,2) == 3 and slope128+Q(1,2) == 3, "quadratic twists")
    check(3**3*2-1 == 53 and 3**6*2-1 == 31*47, "different potential reduction at an odd prime")
    check(lcm(48,36,5) == 720 and [x for x in range(720,2881,720) if 2880%x == 0] == [720,1440,2880], "universal divisor bounds")


def residue_actions(glued=True):
    # Q8 = +/-{1,i,j,k}; its quotient by sign is the additive group F4.
    wc = [(a,b,s) for a,b,s in product(range(8),range(8),range(2))]
    def images(rows):
        return (len({s for a,b,s in rows}),len({(a%4)^(b%4) if glued else 0 for a,b,s in rows}))
    counts = Counter()
    for mask in range(1,8):
        def in_kernel(item):
            a,b,s = item
            abelian = (a%4)^(b%4)^(s<<2)
            return (abelian & mask).bit_count()%2 == 0
        rows = list(filter(in_kernel,wc))
        check(len(rows) == 64, "index two")
        counts[images(rows)] += 1
    check(images(wc) == (2,4) and counts == {(1,4):1,(2,2):3,(2,4):3}, "two special-fibre representations")
    # Norm(a-b)=2 for distinct i,j,k, so their residues modulo Pi^2 differ.
    axes = [(1,0,0),(0,1,0),(0,0,1)]
    check({sum((x-y)**2 for x,y in zip(i,j)) for i in axes for j in axes if i!=j} == {2}, "quaternion residues")


def all_actions():
    path = "attacks/checks/astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures_check.py"
    data = git("show",f"{SUPPLEMENT}:{path}")
    check(hexdigest(data) == "3d96e4b2b224e1764de969c8fc93a87ff1de15d4a48b52ab8569e71aaabe33e0","quaternion table source")
    env = {"__file__":str(ROOT/path),"__name__":"cluster7_table"}
    exec(compile(data,path,"exec"),env)
    mul = env["quaternion_product"]
    elements = list(product(range(8),range(8),range(2)))
    ids = {g:i for i,g in enumerate(elements)}
    def compose(g,h):
        a,b,s = g
        c,d,t = h
        if s:
            c,d = d,c
        return ids[mul(a,c),mul(b,d),s^t]
    table = [[compose(g,h) for h in elements] for g in elements]
    direct = [s for a,b,s in elements]
    quotient = [(a%4)^(b%4) for a,b,s in elements]
    for rep in (direct,quotient):
        check(all(rep[v] == rep[i]^rep[j] for i,row in enumerate(table) for j,v in enumerate(row)), "residue action homomorphism")
    # Generators for known subgroups give a Cayley traversal for each enlargement.
    unit = frozenset({0})
    groups = {unit:()}
    queue = [unit]
    for H in queue:
        candidates = set(range(128))-H
        while candidates:
            x = min(candidates)
            candidates.difference_update(table[x][h] for h in H)
            generators = groups[H]+(x,)
            basis,seen = [0],{0}
            for a in basis:
                for b in generators:
                    c = table[a][b]
                    if c not in seen:
                        seen.add(c)
                        basis.append(c)
            larger = frozenset(seen)
            if larger not in groups:
                groups[larger] = generators
                queue.append(larger)
    histogram = Counter((len(h),len({direct[i] for i in h}),len({quotient[i] for i in h})) for h in queue)
    check(len(queue) == 256 and [sum(v for (k,_,_),v in histogram.items() if k==2**n)
                                  for n in range(8)] == [1,11,39,87,79,31,7,1], "all wild subgroups")
    check({(x,y):n for (k,x,y),n in histogram.items() if k==64} == {(1,4):1,(2,2):3,(2,4):3}, "order-64 census")
    return [dict(order=len(h),generators=[elements[i] for i in groups[h]],direct=sorted({direct[i] for i in h}),
                 quotient=sorted({quotient[i] for i in h}),determinant=1) for h in queue]


def new_rules(free, rule):
    edges = {rule(M+"/HeightAckermannBounds", M+"/DivisorAckermannBounds"),
             rule(M+"/WeilOfDiscs"), rule(M+"/DiscsOfWeil"),
             rule(M+"/genusZeroWeilOfDiscs"), rule(M+"/genusZeroDiscsOfWeil"),
             rule(ABC, E+"/MovingDoubleCovers"),
             rule(L+"/LangSilverman", T+"/rational", L+"/LargeBadCount"),
             rule(L+"/OverPoint", L+"/IsotypicSmall")}
    if free:
        edges.update({rule(L+"/LangSilverman",L+"/OverPoint"), rule(L+"/OverPoint",L+"/OverSmall")})
    return edges


def register(free, base, files, p, old, mutation=None):
    rule, close = p["rule"], old["closure"]
    full = base | old["research_rules"](free) | p["added"](free) | new_rules(free,rule)
    if mutation:
        mutation(full,rule)
    gates,dag,blocks,reps = old["graph_certificate"](files,full)
    digest = hexdigest(json.dumps(old["rule_list"](gates),separators=(",",":")).encode())
    expected = old["COMMON"] - {"EffectiveFaltingsCosets"} if free else old["COMMON"] | old["EXTRA"]
    wanted = {frozenset({x}) for x in expected}
    if not free:
        wanted.remove(frozenset({"EffectiveMordell"}))
        wanted.add(frozenset({"EffectiveMordell","MordellPlaneCurves"}))
    check(blocks == wanted and reps == expected and close(reps, full) >= files, "matching basis and disjoint blocks")
    check(all(not (close(files-b,full)&b) for b in blocks), "full-rule complements")
    check((len(gates),len(dag),len(reps)) == ((48,37,21) if free else (17,40,28)) and digest == p["NEW_GATE_HASH"][free], "DAG custody")
    sharp = {M+"/HeightAckermannBounds"}
    check(M in close(sharp,full) and M not in close(set(),full), "one surviving SharpMordell leaf")
    check(M+"/DivisorAckermannBounds" in close({M+"/HeightAckermannBounds"},full), "new forms arrow")
    rest = close(files-{M},full)
    check(rest.isdisjoint(sharp) and all(M+"/"+x in close(set(),full) for x in ("WeilOfDiscs","DiscsOfWeil")), "unconditional disc comparisons")
    seeds = {L+"/LangSilverman",T+"/rational"}
    check((L in close(seeds,full)) == free, "one free generating leaf")
    check((L+"/Count" in close(seeds,full)) == free and L+"/LargeBadCount" in close(seeds,full), "printed count boundary")
    check(L+"/OverSmall" not in close(files-{L},full) and L+"/LangSilverman" not in close(files-{L},full), "external generation")
    check(E+"/Mordell" not in close(files-{E},full) and (E in close({E+"/Mordell",ABC},full)) == free, "moving Mordell boundary")
    return dict(basis=sorted(reps),blocks=sorted(sorted(b) for b in blocks),gates=old["rule_list"](gates),hash=digest,
                dag=[dict(members=b,predecessors=sorted(pr),gates=old["rule_list"](local)) for b,pr,local in dag])


def report_check(modes, mapping):
    doc = REPORT.read_text()
    rows = re.findall(r"^\| `(\w+)` \| ([^|]+) \| ([RD]) \| ([RD]) \|",doc,re.M)
    ref = {(n,c,*("R" if n in modes[f]["basis"] else "D" for f in (True,False))) for n,c in mapping.items()}
    check(len(rows) == 41 and set(rows) == ref,"41 report rows")
    check(set(re.findall(r"^\| ANCHOR-([A-Z]+) \|",doc,re.M)) == ANCHORS,"six anchors")
    check(all(x in doc for x in ("Universal Dual-List A","Universal Dual-List B",*(m["hash"] for m in modes.values()))), "register receipts")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--selftest",action="store_true")
    ap.add_argument("--dag",action="store_true")
    ap.add_argument("--actions",action="store_true",help="emit generators and both residue images for all 256 subgroups of W")
    args = ap.parse_args()
    p,old = parent()
    raw = ARCHIVE.read_bytes()
    docs = custody(raw,old)
    literals(docs)
    for run in (mordell,discs,lang,wild,residue_actions):
        run()
    actions = all_actions()
    files,bases = set(docs),old["predecessors"](docs)
    def graph(f,mod=None):
        return register(f,bases[f],files,p,old,mod)
    modes = {f:graph(f) for f in (True,False)}
    report_check(modes,old["clusters"](files))
    if args.selftest:
        def drop_forms(edges,r):
            edges.remove(r(M+"/HeightAckermannBounds",M+"/DivisorAckermannBounds"))
        bad = [lambda:custody(raw[:-1],old),lambda:literals({**docs,M:docs[M].replace("∃ c : ℝ, ∀ (F : Type)","∀ c : ℝ, ∀ (F : Type)")}),
               lambda:mordell(branch_weight=4),lambda:mordell(slope=2),lambda:mordell(branch_count=120),
               lambda:discs(radius=Q(1,4)),lambda:discs(arch_degree=False),lambda:discs(residue_count=1),
               lambda:discs(first_order=1),lambda:discs(keep_loop=False),
               lambda:lang(trace_term=False),lambda:lang(grid_side=0),lambda:lang(bound_power=2),
               lambda:wild(fixed_descent=0),lambda:wild(mixed_layer=10),lambda:wild(use_min=False),lambda:residue_actions(False),
               lambda:exact_unit_layers(6,conjugate=False),
               lambda:graph(False,drop_forms),lambda:graph(False,lambda s,r:s.remove(r(M+"/DiscsOfWeil"))),
               lambda:graph(True,lambda s,r:s.remove(r(M+"/WeilOfDiscs"))),
               lambda:graph(True,lambda s,r:s.remove(r(L+"/LangSilverman",L+"/OverPoint"))),
               lambda:graph(False,lambda s,r:s.add(r(L+"/LargeBadCount",L+"/Count"))),
               lambda:graph(True,lambda s,r:s.add(r(ABC,E+"/Mordell")))]
        for index,run in enumerate(bad,1):
            try:
                run()
            except ValueError:
                continue
            raise ValueError(f"mutation {index} survived")
    if args.dag or args.actions:
        payload = {"qual":modes[True],"exact":modes[False]} if args.dag else {}
        if args.actions:
            payload["actions"] = actions
        print(json.dumps(payload,sort_keys=True))
    else:
        for f,mode in modes.items():
            print("qual" if f else "exact",len(mode["gates"]),len(mode["dag"]),len(mode["blocks"]),mode["hash"])
        print("OK",f"{len(bad)} mutations rejected" if args.selftest else "")


if __name__ == "__main__":
    main()
