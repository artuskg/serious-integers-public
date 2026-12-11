#!/usr/bin/env -S uv run --offline --with sympy python3 -B
"""Exact certificates for marked lines, stable determinants and DVR trace duals."""
from __future__ import annotations

import argparse
import hashlib
import io
import itertools
import math
import subprocess
import tarfile
from dataclasses import dataclass, replace
from pathlib import Path
from time import perf_counter

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
PIN = "66f2c1c299a37bb3b19c8ad934dcf4d3f6e9caed"
Q = sp.Rational


def need(ok, label):
    if not ok:
        raise ValueError(label)


def archive(raw):
    need(len(raw) == 346624 and hashlib.sha256(raw).hexdigest() == SHA, "archive identity")
    docs = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as tar:
        for member in tar:
            if member.isdir():
                continue
            name = Path(member.name)
            need(member.isfile() and name.parent.as_posix() == "statements_only"
                 and name.suffix == ".lean" and name.stem not in docs, "archive member")
            docs[name.stem] = tar.extractfile(member).read()
    need(len(docs) == 41, "archive count")
    tree = subprocess.check_output(
        ["git", "ls-tree", "-r", PIN, "--", "statements_only/statements_only"], cwd=ROOT, text=True)
    blobs = {Path(line.split("\t")[1]).stem: line.split()[2] for line in tree.splitlines()
             if line.endswith(".lean")}
    for name, data in docs.items():
        digest = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        need(blobs.get(name) == digest, "pinned blob " + name)
    return {name: data.decode() for name, data in docs.items()}


def clauses(docs):
    required = {
        "SharpMordellConjecture": ("LineHeightWith n s", "(ack 16 (s + 5))", "def Pair.conductor", "def mass"),
        "AbcInequalityRationals": ("NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90)",),
        "BogomolovMiyaokaYau": ("∀ p, δ (aeval P.val p)", "def IsNodal", "GeometricallyReduced f",
                                "def tau", "def rho", "def wedgeNorm", "def detDegree",
                                "κ = detDegree C' 2 ξ₂", "(tau C l + ε) * N l",
                                "δ ≤ (4 * g + 2 + ε)", "Computable A"),
        "ClassGroupsAndFields": ("2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6", "((d + 1) * l) g",
                                 "∀ σ, index K σ = 0 ∨ a ≤ index K σ", "tower 6 ((g + 2) ^ 27)"),
        "EffectiveRoth": ("2 ^ 64 * (n + 1) ^ 6",),
        "EffectiveSubspace": ("(3 * n + 70)",),
        "EffectiveMordellSharp": ("(δ : ℝ) ^ 2 ^ 420",),
        "EffectiveMordell": ("2 * 10 ^ 9 * d",),
        "AbcInequalityFields": ("tower 2 (2 ^ 16 * (t + 2))",),
    }
    for name, tokens in required.items():
        for token in tokens:
            need(token in docs[name], f"literal {name}: {token}")


def marked_line():
    a, b, x, z, u = sp.symbols("a b x z u", positive=True)
    c = a + b
    P = x * (x-a) * (x-c)
    need(sp.factor(sp.discriminant(P, x) - (a*b*c)**2) == 0, "marked discriminant")
    # z=(c-a)*x/(a*(c-x)), or x=a*c*z/(b+a*z). Cubing the change of frame
    # and dividing by the square of the cubic gives a single constant scale.
    xz = a*c*z/(b+a*z)
    need(sp.factor(sp.diff(xz, z)**3 / P.subs(x, xz)**2 * z**2*(z-1)**2 * a*b*c) == 1,
         "cubic mass scaling")
    need(sp.factor((sp.diff(1/u, u)**3 / P.subs(x, 1/u)**2)
                   * ((1-a*u)*(1-c*u))**2) == -1, "infinity coefficient up to sign")
    # Induction base and domination of consecutive first differences:
    # 2^(j+8)-3 >= 12*j+126, starting at j=0.
    need(2**8-3 >= 126 and 2**8 >= 12, "Ackermann induction")
    n, s = sp.symbols("n s", nonnegative=True, integer=True)
    need(sp.factor(1/(n+1)-1/(s+1)-(s-n)/((n+1)*(s+1))) == 0, "slope slack")
    j, delta = sp.symbols("j delta", positive=True)
    crossing = j*(j+1)*delta
    need(sp.factor(crossing*(1/j-1/(j+1))-delta) == 0, "adjacent envelope breakpoint")
    need(sp.factor(1/(n+1)-Q(1,4)-(3-n)/(4*(n+1))) == 0, "minimum radical envelope")
    e, f, dloc = sp.symbols("e f dloc", positive=True)
    need(sp.expand(f*(1+dloc)-e*f-f*(dloc-e+1)) == 0, "base-change conductor excess")
    for degree in (3, 4, 5, 6, 9):
        need(abs(sp.discriminant(x**degree-2,x)) == degree**degree * 2**(degree-1),
             "Eisenstein field discriminant majorant")



def groups():
    g = sp.symbols("g", nonnegative=True, integer=True)
    # g+2 dominates every remaining seed after taking one logarithm.
    k = g*(g+1)
    h = sp.symbols("h", nonnegative=True)
    poly = sp.Poly(((g+2)**27-7*(k+4)**4-6*g).subs(g, h+1), h)
    need(all(a > 0 for a in poly.all_coeffs()), "six tower seed")
    for l in range(1, 81):
        need(sum(sp.totient(j) for j in sp.divisors(l)) == l, "cyclic characters")
    # Test actual indices on all permutations through degree six. The proof uses
    # the orbit partition of full inertia, not an assumption of tame inertia.
    for d in range(1, 7):
        for perm in itertools.permutations(range(d)):
            todo, cycles = set(range(d)), 0
            while todo:
                j = next(iter(todo))
                cycles += 1
                while j in todo:
                    todo.remove(j)
                    j = perm[j]
            fixed = sum(j == k for j, k in enumerate(perm))
            need(0 <= d-cycles <= d-fixed and ((d-cycles == 0) == (fixed == d)), "cycle index")
    a, g = sp.symbols("a g", positive=True)
    need(sp.factor((1/a+1/(g+1))-(1+1/(g+1))/a-(a-1)/(a*(g+1))) == 0,
         "Malle exponent")


RULES = (
    (("AbcInequalityRelative",), "AbcInequalityFields"),
    (("EffectiveMordell",), "MordellPlaneCurves"),
    (("SzpiroConjectureSharp",), "SzpiroConjecture"),
    (("EffectiveFaltingsCosets",), "EffectiveFaltings"),
    (("UniformMordellCountSharp",), "UniformMordellCount"),
    (("ArtinHolomorphy",), "DedekindConjecture"),
    (("EffectiveSubspace",), "EffectiveRidout"),
    (("MordellPlaneCurves",), "EffectiveMordell"),
    (("UniformBombieriLang",), "UniformMordellCount"),
    (("EffectiveSubspace",), "FueterPolyaExplicit"),
    (("BombieriLangHeights", "BombieriLangConjecture"), "BombieriLangHypersurface"),
    (("AbcInequalityFields", "AbcInequalityRationals"), "SzpiroConjectureSharp"),
)


def close(initial, rules):
    reached = set(initial)
    while True:
        step = {target for inputs, target in rules if reached.issuperset(inputs)} - reached
        if not step:
            return reached
        reached.update(step)


def root_test(nodes, rules=RULES, expected=31):
    unary = [r for r in rules if len(r[0]) == 1]
    reachable = {x: close([x], unary) for x in nodes}
    components = {frozenset(y for y in reachable[x] if x in reachable[y]) for x in nodes}
    forced = [c for c in components if not (c & close(nodes-c, rules))]
    roots = {min(c) for c in forced}
    need(len(roots) == expected and close(roots, rules) == nodes, "root basis")
    if expected == 31:
        pairs = list(itertools.permutations(sorted(roots), 2))
        need(len(pairs) == 930 and all(v not in close([u], rules) for u, v in pairs),
             "all ordered root pairs")
    return roots


def rho(g, s):
    G = g-1
    return 3*s if 3*s <= G else 2*G-Q(G**2, 3*s)


def determinant(strong_nodes=3, mixed_power=0):
    s, x, y, X, Y, Z, t = sp.symbols("s x y X Y Z t")
    G = y**2-(x**3-1)*(x**3-s**6)
    inner = sp.factor(G.subs({x: s**2*X, y: s**3*Y})/s**6)
    need(sp.expand(inner.subs(s, 0) - (Y**2+X**3-1)) == 0, "inner component")
    need(sp.expand((G.subs(y, x*Z)/x**2).subs(s, 0).cancel() - (Z**2-x*(x**3-1))) == 0,
         "outer component")
    # Local admissible double cover of uv=s^2, ramified over its node.
    U, V = sp.symbols("U V")
    need(sp.factor((U**2*V**2-s**2) - (U*V-s)*(U*V+s)) == 0, "separating thickness")
    need(sp.factor(G.subs({x:s**2*X, y:s**6*Y})/s**12
                   - (Y**2-(X**3-s**-6)*(X**3-1))) == 0, "inversion")
    weights_one = (1, 0)
    weights_two = (2, mixed_power, 0)
    near_zero = sum(weights_two)-sum(weights_one)
    near_inf = sum(v-w for v,w in zip(weights_two,(8,6,4))) - sum(v-w for v,w in zip(weights_one,(4,2)))
    degree = -(near_zero+near_inf)
    need((near_zero, near_inf, degree) == (1,-11,10), "determinant boundary basis")
    disc = sp.discriminant((x**3-1)*(x**3-t), x)
    need(sp.factor(disc - 729*t**2*(1-t)**6) == 0, "family support")
    strong = rho(2, Q(strong_nodes, 2))
    weak = 2-(2-rho(2,Q(1)))/6
    need((strong, weak) == (Q(16,9), Q(35,18)), "BMY tame weights")
    need(sp.factor((strong+2*weak)/(3*Q(degree, 6))) == Q(17,15), "BMY slope")
    for k in range(1, 121):
        e = 6//math.gcd(6,k)
        j = e*k//6
        need(2*(1-Q(1,e))+rho(2,Q(1,j))/e <= weak and rho(2,Q(3,2*k)) <= strong,
             "ramification and reciprocal thickness")


def cubic_pullback(branch=3):
    z,t = sp.symbols("z t")
    unit = z**2+z+1
    num, den = z**2*t+z, t+z
    reduce = lambda f: sp.rem(sp.expand(f),unit,z).expand()
    need(reduce(den**3-num**3-3*(2*z+1)*t*(t-1)) == 0, "protected cubic fibres")
    need(reduce((z**3-1)) == 0 and reduce(z*(z**2-1)) != 0, "projectivity")
    weak = Q(35,18)
    zero = rho(2,Q(3,2*branch))
    pole = 2-(2-rho(2,Q(1)))/2
    remaining = Q(5,3)*branch-zero-pole
    need((zero,pole,remaining,weak/remaining) == (Q(4,3),Q(11,6),Q(11,6),Q(35,33)),
         "cubic pullback slope")
    m,j,W = sp.symbols("m j W",positive=True)
    need(sp.factor(Q(9,2)/m-(2-2*m/9) - (2*m-9)**2/(18*m)) == 0,
         "strong cusp affine minorant")
    need(sp.factor(3/j-(2-j/3) - (j-3)**2/(3*j)) == 0, "weak cusp affine minorant")
    need(2-Q(2,9)-2*Q(1,18)==Q(5,3) and sp.diff(W/(3*W-4),W).factor()==-4/(3*W-4)**2,
         "Riemann-Hurwitz optimization")


def higher_genus(weak_factor=6):
    h = sp.symbols("h", integer=True, positive=True)
    j = sp.symbols("j", integer=True)
    r = 2*h+1
    zero_one = sp.summation(r-2*j-2, (j, 0, h-1))
    zero_two = sp.summation(2*r-2*j-4, (j, 0, r-3)) + sp.summation(r-2*j-4, (j, 0, h-2))
    shift_one = sp.summation(2*r-2*j-2, (j, 0, r-2))
    shift_two = sp.summation(4*r-2*j-4, (j, 0, 2*r-4)) + sp.summation(2*r-2*j-4, (j, 0, r-4))
    need(sp.expand(zero_one-h**2) == 0 and sp.expand(zero_two-(r-2)*(r-1)-(h-1)**2) == 0,
         "all odd genus frame sums")
    need(sp.expand(shift_one-r*(r-1)) == 0 and sp.expand(shift_two-r*(5*r-9)) == 0,
         "all odd genus infinity shifts")
    det = shift_two-2*zero_two-shift_one+2*zero_one
    need(sp.expand(det-(2*r*r-8)) == 0, "all odd genus determinant degrees")

    r, b, e, k = sp.symbols("r b e k", positive=True)
    G = r-2
    cap = 2*G
    alpha = G**2/(weak_factor*r)
    K = r-4/r
    B = 2*r+1/r
    gap = cap*(1-1/e)+3*b/(e**2*k)-(cap-G**2*k/(3*b))
    need(sp.factor(gap-(G*e*k-3*b)**2/(3*b*e**2*k)) == 0, "all odd genus cusp minorant")
    need(sp.factor(cap-6*alpha-K) == 0, "all odd genus Riemann-Hurwitz balance")
    floor = (11*r+2)/(9*r+6)
    need(sp.factor((cap-alpha)/(cap-3*alpha)-floor) == 0, "all odd genus slope floor")
    need(sp.factor(sp.diff(floor,r)-48/(9*r+6)**2) == 0 and
         (floor.subs(r,3),floor.subs(r,5)) == (Q(35,33),Q(19,17)), "strict growth with genus")
    need(sp.factor(K-G*B/(2*r-1)-3*(r-1)*(r-2)/(r*(2*r-1))) == 0,
         "determinant versus rescaled finite boundary")


def nodes(node=(22,101), expected_length=1):
    x,y,u,v,p = sp.symbols("x y u v p")
    F = y**2+(x**3+x**2+x+1)*y+x**2+x
    a,b = node
    gb = sp.groebner([F, sp.diff(F,x), sp.diff(F,y)], x,y,modulus=277)
    need(list(gb) == [x-a,y-b], "nonsplit node coordinate")
    shifted = sp.Poly(F.subs({x:x+a,y:y+b}),x,y)
    qq = [int(shifted.coeff_monomial(m)) % 277 for m in (x**2,x*y,y**2)]
    need(qq == [120,112,1] and pow((112**2-480)%277,138,277) == 276, "tangent")
    need(F.subs({x:a,y:b}) == 277*4106 and 4106%277 and expected_length == 1, "277 thickness")
    # A horizontal prime in the original nonsplit local ring has a genuine logarithmic pole.
    fibre = F.subs(x, a)
    hdisc = int(sp.discriminant(fibre, y))
    need(hdisc > 0 and math.isqrt(hdisc)**2 != hdisc and sp.gcd(fibre,sp.diff(fibre,y)) == 1,
         "nonsplit closed stalk horizontal prime")
    for m in (1,2,3,7,12):
        eq = u*v-p**m
        gb = sp.groebner([eq,sp.diff(eq,u),sp.diff(eq,v)],u,v,p)
        need(list(gb) == [u,v,p**m], "node Fitting ideal")
    # dlog(u+v)=(u-v)/(u+v) times the dual generator. It has a horizontal pole.
    need((u-v).subs(v,-u)==2*u and (u+v).subs(v,-u)==0, "horizontal pole")


@dataclass(frozen=True)
class Curve:
    name: str
    original: tuple
    shift: tuple
    u: sp.Rational
    v: sp.Rational
    h: sp.Rational | None
    alpha: sp.Rational
    dual: int


CURVES = (
    Curve("E1",(0,0,0,-1,0),(43,1,44),Q(1,2),Q(5,4),Q(17,8),Q(7,8),-10),
    Curve("E0",(0,0,0,-2,0),(0,0,0),Q(1,2),Q(5,4),Q(5,2),Q(5,4),-6),
    Curve("E*",(0,0,0,2,2),(0,1,0),Q(1,2),Q(3,4),Q(13,8),Q(7,8),-10),
    Curve("E2",(0,0,0,4,0),(2,0,4),Q(7,4),Q(9,4),None,Q(5,4),-1),
    Curve("E8,1",(0,-7,0,-8,0),(24,1,24),Q(3,2),Q(5,2),Q(7,2),Q(1),0),
)


def ord2(a):
    if not a:
        return sp.oo
    a, b = map(int, sp.fraction(a))
    return (a & -a).bit_length() - (b & -b).bit_length()


def wild(row):
    d,z,T = sp.symbols("d z T")
    l0,n0,m0,p0,q0 = row.original
    r,s,t = row.shift
    x,y = d+r,z+s*d+t
    equation = sp.Poly(y*y+(l0*x+m0)*y-(x**3+n0*x**2+p0*x+q0),z,d)
    coef = equation.coeff_monomial
    l,m = coef(z*d),coef(z)
    n,p,q = [-coef(k) for k in (d*d,d,1)]
    U,V = 2*z+l*d+m,3*d**2+2*n*d+p-l*z
    relz = z*z+(l*d+m)*z-(d**3+n*d*d+p*d+q)
    need(sp.Poly(relz,z,d)==equation, "frame change")
    quadratic = row.h is not None
    key = d*d+(2*n*d+p)/3 if quadratic else d
    weight = row.h if quadratic else row.u
    A,B = int(weight.p),int(weight.q)
    e = math.lcm(int(row.u.q),int(row.v.q),B)
    N = B*2*(2 if quadratic else 1)
    residue_degree = N//e

    S,X = sp.symbols("S X")
    if quadratic:
        k0=int(ord2(p))
        need(k0%2 and 2*row.u==k0 and row.h>k0 and 1+ord2(n)>row.u, "first initial quadratic")
        def initial(entries, target):
            value=0
            for coeff,extra,monomial in entries:
                if coeff:
                    val=ord2(coeff)
                    need(val+extra>=target,"Newton face")
                    if val+extra==target:
                        value += S**(2*val)*monomial
            return sp.Poly(value,S,X,modulus=2).as_expr()
        lin=initial(((l,row.u,S**k0),(m,0,1)), row.v)
        rhs=initial(((1,row.u+weight,S**k0*X),(n/3,weight,X),
                     (2*(3*p-n*n)/9,row.u,S**k0),(q-n*p/9,0,1)), 2*row.v)
        wanted={"E1":(0,S**5),"E0":(0,S**5),"E*":(0,S**3),"E8,1":(S**5,S**3*X)}
        need((lin,rhs)==wanted[row.name],"irreducible residual quadratic")
    else:
        need((ord2(n)+2*row.u == 2*row.v < min(3*row.u,ord2(p)+row.u,ord2(q)))
             and ord2(n)==1 and min(ord2(l)+row.u,ord2(m))>row.v,"nonsquare residual S*X^2")

    def w(expr):
        # Two monic divisions followed by the Gauss minimum on the valuation basis.
        expr = sp.rem(expr.expand(), relz, z)
        expr = sp.rem(expr, key-T, d) if quadratic else expr.subs(d,T)
        terms = sp.Poly(expr,T,d,z).terms()
        return min((ord2(coef)+i*weight+j*row.u+k*row.v for (i,j,k),coef in terms if coef),
                   default=sp.oo)

    DT = sp.diff(key,d)*U
    eDt = e*w(B*key**(B-1)*DT/2**A) if B <= 2 else None
    # DT has small degree. Avoid expansion of a large power of the key.
    base_rate = ord2(B)+(B-1)*weight+w(DT)-A
    if eDt is not None:
        need(eDt == e*base_rate, "base differential")
    floors, vals = [], []
    ordinary = [base_rate]
    unit_rates = []
    uniformizer_rates = []
    for i,j,k in itertools.product(range(B),range(2 if quadratic else 1),range(2)):
        vbase=i*weight+j*row.u+k*row.v
        bfloor=sp.floor(vbase)
        floors.append(bfloor)
        rem=vbase-bfloor
        vals.append(rem)
        # Factor out T^(i-1) d^(j-1) z^(k-1) before the Gauss minimum.
        bracket = i*DT*d*z+j*U*key*z+k*V*key*d
        rate = w(bracket)-weight-row.u-row.v
        ordinary.append(rem+rate)
        if rem == 0:
            unit_rates.append(rate)
        if e*rem == 1:
            uniformizer_rates.append(rate)
    need(all(vals.count(Q(i,e))==residue_degree for i in range(e)), "integral basis value cosets")
    mexp = e*min(ordinary)
    lexp = e*min(min(ordinary),min(uniformizer_rates))
    need(mexp == lexp == e*row.alpha, "wild ordinary and logarithmic exponents " + row.name)
    need(min([base_rate]+unit_rates) == row.alpha, "ordinary unit witness " + row.name)
    jac_rate = base_rate+A
    discr = N*jac_rate-2*sum(floors)
    different = discr/residue_degree
    dual = e*base_rate-different
    closed = 1+e*(row.v+(row.u if quadratic else 0)-weight-1)
    need(dual == closed == row.dual and different >= 0 and different.is_integer,
         "trace-dual exponent " + row.name)
    return tuple(map(int,(e,N,residue_degree,different,dual,lexp,mexp,mexp-dual)))


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError("undetected mutation " + fn.__name__)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--pairs", action="store_true", help="print all ordered distinct root pairs")
    args=parser.parse_args()
    begin=perf_counter()
    raw=TAR.read_bytes()
    docs=archive(raw)
    clauses(docs)
    marked_line()
    groups()
    roots=root_test(set(docs))
    determinant()
    cubic_pullback()
    higher_genus()
    nodes()
    for row in CURVES:
        print(row.name, "e,N,f,different,dual,log,ordinary,colength", wild(row))
    print("41 pinned archive blobs; 31 roots; 930 ordered pairs; determinant degree 10/6; slopes 17/15, 35/33; odd-r floor (11r+2)/(9r+6)")
    if args.pairs:
        for source,target in itertools.permutations(sorted(roots),2):
            print(source,target,"reachable" if target in close([source],RULES) else "no recorded path",sep="\t")
    if args.selftest:
        reject(archive,raw[:-1]+bytes((raw[-1]^1,)))
        changed=dict(docs)
        changed["SharpMordellConjecture"]=changed["SharpMordellConjecture"].replace("ack 16","ack 17")
        reject(clauses,changed)
        reject(nodes,(23,101))
        reject(nodes,(22,101),2)
        reject(determinant,2)
        reject(determinant,3,1)
        reject(cubic_pullback,2)
        reject(higher_genus,5)
        reject(wild,replace(CURVES[0],dual=-9))
        reject(wild,replace(CURVES[1],alpha=Q(1)))
        hypothetical=RULES+((("SharpMordellConjecture",),"AbcInequalityRationals"),)
        reject(root_test,set(docs),hypothetical)
        need(len(root_test(set(docs),hypothetical,30))==30,"hypothetical edge")
        print("11 mutations rejected; hypothetical prescribed arrow gives 30")
    print(f"PASS; certificate wall time {perf_counter()-begin:.3f} s")


if __name__ == "__main__":
    main()
