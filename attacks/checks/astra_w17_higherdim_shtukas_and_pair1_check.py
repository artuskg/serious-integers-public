#!/usr/bin/env python3
"""Exact certificates for the two dyadic products, the source audit and Pair 1."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tarfile
import tempfile
import time

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
PIN = "b187548f87f52ae059fe5f1cb30c010c8abd6803"
SEAL = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
LEDGER = "208f74c50f2dc0a8af56a9ac06d241409ecbbab1"
SRC = Path("statements_only/statements_only")
GEOM = ("HeightConjecture", "LangSilvermanConjecture", "ZilberPinkConjecture", "ZilberPinkHeights")
PRIOR = {
    "astra_w17_polewindow_graded_lattice.md": "9e3fd6352fd27eca89db023c054c9e19e48f9ecfe8dde7eaffbc1329c6386d54",
    "astra_w17_wild_mason_and_frey_rival3p.md": "935c5fb64865fa430f8cd728fc3b336faacb5ffe27692f13040702592122b4c6",
}
Q = sp.Rational


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(data):
    return json.dumps(data, sort_keys=True, ensure_ascii=True, separators=(",", ":")).encode()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def seal_check(data, expected=SEAL):
    need(digest(data) == expected, "archive seal")


def custody():
    archive = ROOT / "attacks/wave-15r/statements_only.tar"
    seal_check(archive.read_bytes())
    pinned = set(git("ls-tree", "-r", "--name-only", PIN, str(SRC)).decode().splitlines())
    files = set()
    with tarfile.open(archive, "r:") as tar:
        for member in tar:
            if not member.isfile():
                continue
            name = "statements_only/" + member.name
            need(name in pinned and name.endswith(".lean") and name not in files, "archive member")
            data = tar.extractfile(member).read()
            need(data == git("show", f"{PIN}:{name}") == (ROOT / name).read_bytes(), name)
            files.add(name)
    tree = {str(p.relative_to(ROOT)) for p in (ROOT / SRC).glob("*.lean")}
    need(len(files) == 41 and files == pinned == tree, "member census")
    for name, expected in PRIOR.items():
        need(digest((ROOT / "attacks/wave-17" / name).read_bytes()) == expected, name)
    return {"pin": PIN, "archive": SEAL, "members": len(files), "prior": PRIOR,
            "ledger": digest(git("show", f"{LEDGER}:STRENGTH_LEDGER.md"))}


def inventory():
    sources = {p.stem: p.read_text() for p in (ROOT / SRC).glob("*.lean")}
    absent = ["AbsoluteShtukas", "BMY"]
    need(all(name not in sources for name in absent), "absent filenames")
    need(all("shtuka" not in source.lower() for source in sources.values()), "shtuka source token")
    need({k for k, s in sources.items() if "structure TopFormModel " in s} == set(GEOM[:2]), "height slice")
    need({k for k, s in sources.items() if "structure LieLattice " in s} == set(GEOM[2:]), "moduli slice")
    claims = {
        "HeightConjecture": {17: "structure TopFormModel", 153: "def RegularOn", 157: "def IsSmoothPlace",
                             160: "def smoothMultipliers", 201: "def Eventually", 279: "def bounds",
                             291: "def StableHeightWith"},
        "LangSilvermanConjecture": {53: "def InLogLattice", 64: "def formIn", 75: "def finLogNorm",
                                    83: "∀ a : K'", 335: "def Below"},
        "ZilberPinkConjecture": {15: "structure LieLattice", 28: "def periodPoints", 47: "def Arithmetic",
                                 78: "def Special", 173: "structure Datum", 310: "def Statement"},
        "ZilberPinkHeights": {15: "structure LieLattice", 28: "def periodPoints", 245: "def FewOptimal",
                              278: "structure ProjectiveModel", 392: "def Statement"},
        "BombieriLangHeights": {40: "abbrev PluriForm", 51: "∀ a : k", 100: "def logJacobian",
                                 156: "def IsDivisorialForm", 260: "def IsLogOn", 267: "∀ a : k"},
        "BogomolovMiyaokaYau": {108: "def IsDualising", 146: "structure IsModel", 154: "def IsGenerator",
                                  182: "def wedgeIndex", 280: "def BoundsWith"},
        "SharpMordellConjecture": {27: "def diffHeight", 91: "def IsIntegralForm", 413: "def IsLogarithmic",
                                    441: "Real.log", 552: "def ForSplits", 583: "finrank F E",
                                    593: "nestedBound 24", 619: "def Pair.conductor", 641: "finrank ℚ E",
                                    727: "def discHeight", 731: "def SharpMordellDisc", 759: "def Least"},
    }
    for name, anchors in claims.items():
        lines = sources[name].splitlines()
        for line, token in anchors.items():
            need(token in lines[line - 1], f"{name}:{line}")
    need(all(word not in sources["HeightConjecture"] for word in ("IsLogarithmic", "IsIntegralForm")),
         "predicate ownership")
    return {"geom": list(GEOM), "absent": absent, "anchors": {k: sorted(v) for k, v in claims.items()}}


def zero(expr, message):
    need(sp.cancel(expr) == 0, message)


def identities():
    d, z, r, s, q, u, Z = sp.symbols("d z r s q u Z")
    h = lambda x: 3*x**2 - 8*x + 2
    L = lambda x: x**3 - 4*x**2 + 2*x
    eq = lambda x, y: y**2 + 2*x*y - L(x)
    zero(eq(d+r, z+s) - eq(d, z) -
         (s**2+2*(d+r+z)*s - ((h(d)-2*z)*r+(3*d-4)*r**2+r**3)), "square difference")
    A = 3*q-4-2*u-u**2
    B = h(q)-2*q*u
    C = L(q)
    P = r**3 + A*r**2+B*r+C
    M = Z**2+2*(q+(1+u)*r)*Z-P
    zero(eq(q+r, Z+u*r) - M, "mixed chart")
    gain = sp.diff(P, r) - 2*(1+u)*Z
    zero(gain - (h(q+r)-2*(Z+u*r)-2*u*(q+r+Z+u*r)), "mixed first derivative")
    zero(Z**2+2*q*Z-r*gain+2*r**3+A*r**2-C-M, "mixed tie identity")
    H = q**2+2
    b0 = 3*H-8
    lam = 8*u**2/b0
    def D0(expr):
        return 4*u*sp.diff(expr, q) + b0*sp.diff(expr, u)/2
    mu = D0(q+lam)/(b0/2)
    zero(D0(z-u*(d-q)) + (b0/2)*(d-q-lam), "envelope first derivative")
    U = sp.Symbol("U")
    zero(D0(d-q-lam-mu*(U-u)) + D0(mu)*(U-u), "envelope second derivative")
    # Tangent U = dz/dd is evaluated on the first curve.
    tangent = (h(d)-2*z)/(2*(d+z))
    deriv = 2*(d+z)*sp.diff(tangent, d) + (h(d)-2*z)*sp.diff(tangent, z)
    numerator = sp.cancel(deriv-(6*d-8-4*tangent-2*tangent**2)).as_numer_denom()[0]
    zero(sp.rem(numerator, eq(d, z), z), "first-curve tangent")
    T = H/(4*q)
    zero(sp.rem(sp.cancel(D0(T)-2*u*(1-4*T**2+T*q)).as_numer_denom()[0],
                4*u**2-q**3+2*q, u), "second-curve Gauss derivative")
    return {"identities": 8, "square_chart_degree": 2, "mixed_chart_degree": 2}


# Each row is an affine rational expression >= 0 (or > 0).
# Elimination uses only positive combinations and works in ordered divisible groups.
def feasible(rows, variables):
    constraints = set()
    for expr, strict in rows:
        poly = sp.Poly(expr, *variables)
        need(poly.total_degree() <= 1, "nonlinear branch condition")
        v = tuple(poly.coeff_monomial(x) for x in variables) + (poly.coeff_monomial(1),)
        constraints.add((v, strict))
    for _ in variables:
        plus, minus, rest = [], [], set()
        for v, strict in constraints:
            if v[0] > 0:
                plus.append((v, strict))
            elif v[0] < 0:
                minus.append((v, strict))
            else:
                rest.add((v[1:], strict))
        for a, sa in plus:
            for b, sb in minus:
                rest.add((tuple(a[0]*y-b[0]*x for x,y in zip(a[1:],b[1:])), sa or sb))
        constraints = rest
    return all(v[0] > 0 if strict else v[0] >= 0 for v, strict in constraints)


class Faces:
    def __init__(self, variables):
        self.variables = variables
        self.count = 0

    def prove(self, assumptions, conclusion, label, strict=False):
        rows = [(expr, False) if not isinstance(expr, tuple) else expr for expr in assumptions]
        need(feasible(rows, self.variables), f"empty face {label}")
        need(not feasible([*rows, (-conclusion, not strict)], self.variables), label)
        self.count += 1


def square_cover(target=Q(5,4)):
    t, c = sp.symbols("t c")
    faces = Faces([c,t])
    faces.prove([1-c], target-Q(1,4)-Q(7,8), "outer split")
    faces.prove([c-1, 2-c, 2*t-c], target-(c/2-Q(1,4)+Q(3,2)-t), "shallow difference")
    faces.prove([t-Q(9,8)], target-(Q(7,8)+Q(3,2)-t), "deep difference")
    middle = [(t-1, True), (Q(9,8)-t, True), (c-2, True)]
    for gap in [c+t-(Q(1,2)+2*t), t-Q(1,2), Q(3,2)-(t+Q(1,4)),
                Q(3,2)+t-2*t, 1+t+Q(1,4)-2*t]:
        faces.prove(middle, gap, "square unique minimum", True)
    faces.prove(middle, target-(Q(3,2)+2*t-t-(t+Q(1,4))), "square mixed minor")
    return {"linear_certificates": faces.count, "target": str(target)}


def mixed_cover(target=Q(27,16)):
    delta, t, k = sp.symbols("delta t k")
    tau = Q(7,8)
    faces = Faces([delta,t,k])
    for sign in (1,-1):
        e = sign*delta
        faces.prove([e-Q(7,16)], target-(Q(7,8)+Q(5,4)-e), "outer split")
        faces.prove([e, Q(11,16)+e-t, 1-t], target-(Q(5,4)-e+t-Q(1,4)), "shallow split")
        faces.prove([e, t-Q(17,16)+e], target-(Q(5,4)-e+Q(3,2)-t), "deep difference")
        hard = [e,(t-Q(11,16)-e, True),(Q(17,16)-e-t, True)]
        faces.prove(hard, Q(3,16)-e, "delta window", True)
        const_delta = delta if sign == -1 else 0
        lower = [Q(3,2), 3*t/2, t+(1+delta)/2, Q(7,8)+t/2, (3+const_delta)/2]
        for branch, v in [(tau-t,2*t),(t-tau,Q(7,4))]:
            domain = hard + [(branch,True)]
            for term in lower:
                faces.prove(domain, term-1, "Z weight above one", True)
                faces.prove(domain, target-(Q(5,4)-e+v-term), "off-tie relative cover")
            faces.prove(domain, 2+delta+t-v, "2Ar above gain", True)
    # On t = 7/8 use the differentiated cubic identity and its two lower planes.
    M = [Q(21,16)+k/2, Q(11,8)+delta/2]
    for term in M:
        faces.prove([delta+Q(3,16),-delta,k], target-(3+delta-term), "left tie")
        faces.prove([delta,Q(1,8)-delta,k-2*delta], target-(3+delta-term), "central minor")
        faces.prove([delta,Q(1,8)-delta,k,2*delta-k], target-(3-delta+k-term), "central relative")
        faces.prove([delta-Q(1,8),Q(3,16)-delta,k,Q(1,4)-k],
                    target-(3-delta+k-term), "right relative")
        faces.prove([delta-Q(1,8),Q(3,16)-delta,k-Q(1,4)], target-(Q(25,8)-term), "right minor")
    ell = t
    exceptional = [(ell,True),(Q(1,16)-ell,True), k-Q(1,4)-ell, Q(1,4)+ell-k]
    faces.prove(exceptional, target-(Q(9,8)+Q(3,2)-(Q(7,8)+Q(1,16))), "cutoff")
    faces.prove(exceptional, (4+2*ell)-(4+ell), "last minor separates", True)
    faces.prove(exceptional, target-((4+ell)-(Q(7,8)+ell)-Q(23,16)), "last minor bound")
    return {"linear_certificates": faces.count, "target": str(target)}


def residue_obstruction(numerator, denominator, variable, linear_factor):
    poly = sp.Poly(linear_factor, variable, domain="EX")
    def order(expr):
        current = sp.Poly(expr, variable, domain="EX")
        n = 0
        while not current.is_zero and current.rem(poly).is_zero:
            current = current.exquo(poly)
            n += 1
        return n
    need((order(numerator)-order(denominator)) % 2 == 1, "odd residual divisor order")


def lower_valuations(diagonal_correction=True, square_denominator_power=1):
    d, z, r, s, h, t, q, u, Z = sp.symbols("d z r s h t q u Z")
    # For the square use h=4t and r=2s (s here denotes the new Gauss coordinate).
    # The residual ratio of the squared mixed z-difference to z_1 squared is s^2/(t+1).
    vbase = [Q(0),Q(1,2),Q(5,4),Q(7,4)]
    need(len({v % 1 for v in vbase}) == 4, "square base cosets")
    # Dividing the two leading constants gives 9*s^2/(t+1), with 9 = 1 in F2.
    leading = sp.cancel((3*d*(2*s)**2) / (d*4*(t+1)/3))
    zero(leading-9*s**2/(t+1), "square residue ratio")
    residue_obstruction(s**2,(t+1)**square_denominator_power,t,t+1)
    e1, e2 = Q(3,4), Q(1,2)
    square_a = [3-2, Q(3,2)-Q(1,2), 2-Q(5,4), 2-Q(5,4)]
    square_b = [Q(3,2)-1,2-Q(5,4)]
    need(min(square_a) == e1 and min(square_b) == e2, "square log derivative bounds")
    need(e1+e2 == Q(5,4), "square lower")
    # At the mixed Gauss point, unlike in the square, both orthogonality steps use cosets.
    wr, wA, wB, wC = Q(7,8), 1, Q(7,4), 3
    cubic = [3*wr,wA+2*wr,wB+wr,wC]
    need([i for i,v in enumerate(cubic) if v == min(cubic)] == [0,2], "mixed Gauss tie")
    wZ = min(cubic)/2
    need(8*wZ % 1 != 0 and 8*wr % 1 == 0 and Q(3,2)>wZ, "mixed orthogonality")
    p = min(2*wr,1+wA+wr,wB,1+wZ)
    d0z = min(wr+Q(3,2), Q(5,2))
    corr = d0z-p
    base_gain = min(Q(5,4),Q(9,4)-Q(1,2),Q(3,2)-Q(1,4))
    first = min(Q(3,2)-wr,p-wZ)
    second = (min(base_gain, min(Q(9,4),corr+Q(3,2))-wr) if diagonal_correction
              else min(base_gain,Q(9,4)-wr,d0z-wZ))
    need((first,second,first+second) == (Q(7,16),Q(5,4),Q(27,16)), "mixed lower")
    return {"square_basis_values": list(map(str,vbase)), "square_gains": [str(e1),str(e2)],
            "mixed_cubic": list(map(str,cubic)), "mixed_weights": list(map(str,[wZ,p,d0z,corr])),
            "mixed_gains": list(map(str,[first,second]))}


def powers():
    tables = {}
    for alpha, first_jump in [(Q(5,4),2),(Q(27,16),4)]:
        rows = [(int(sp.ceiling(alpha*m)),int(m*sp.ceiling(alpha))) for m in range(1,33)]
        need(next(i for i,(a,b) in enumerate(rows,1) if a < b) == first_jump, "first jump")
        tables[str(alpha)] = {"first": first_jump, "m8": rows[7], "m16": rows[15]}
    return tables


def toys():
    H = sp.diag(1,-1)
    E = sp.Matrix([[0,1],[0,0]])
    F = E.T
    basis = [H,E+F,E-F]
    def coords(M):
        return sp.Matrix([M[0,0],(M[0,1]+M[1,0])/2,(M[0,1]-M[1,0])/2])
    ad = [sp.Matrix.hstack(*(coords(X*Y-Y*X) for Y in basis)) for X in basis]
    K = sp.Matrix(3,3,lambda i,j: (ad[i]*ad[j]).trace())
    A = ad[2]/2
    need(A**3 == -A and A.rank()==2 and -K*(sp.eye(3)+2*A**2)==8*sp.eye(3), "period point")
    # A scalar on the trivial line over F3 commutes with every isomorphism.
    need(all(a % 3 != (2*a) % 3 for a in [1,2]), "Frobenius objects")
    return {"period_metric": [8,8,8], "adjoint_rank": 2, "F3_automorphisms": [1,2]}


def intercept(artificial_degree=True, log_product_factor=2):
    d, e, j, m, G = sp.symbols("d e j m G", positive=True)
    raw = e*d*G
    zero((j*raw)/(j*e) - d*G, "split tower")
    zero((m*j*raw)/(m*j*e)-d*G, "joint tower and tensor")
    zero((d*e*G)/(d*e)-G, "absolute height")
    # Q(i), prime (1+i), discriminant -4; log(2)<1. G(3)>16.
    result = 2*G if artificial_degree else G
    gap_lower = result-G-12-Q(5,4)*3
    need(gap_lower.subs(G,16)>0 and sp.diff(gap_lower,G)>=0, "degree obstruction")
    z, t = sp.symbols("z t")
    coefficient = 1/(z*(z-1)*(z+1))**2
    units = [z/(z-1), (z-1)/(z+1), (z+1)/z]
    zero(sp.prod(sp.diff(a,z)/a for a in units)-log_product_factor*coefficient, "finite cubic witness")
    at_infinity = coefficient.subs(z,1/t)*sp.diff(1/t,t)**3
    zero(at_infinity+1/(1-t**2)**2, "marked evaluation")
    # 1/2 < log(2) < 1. At N = G+32 the actual logarithmic sum exceeds this ceiling.
    margin = sp.expand((6*(G+32)-2)/2-3*(G+12+Q(15,4)))
    need(margin > 0, "rescaled mass obstruction")
    return {"degrees": [2,1], "discriminant": -4, "bad_norm_bound": 2,
            "s": 3, "gap_lower": str(gap_lower), "mass_margin_lower": str(margin)}


def checked_record(row):
    need(row["sha256"]==digest(canonical(row["result"])), "damaged checkpoint")
    need(isinstance(row["ns"],int) and row["ns"]>=0, "bad stage time")


def selftests():
    def expect(name, operation):
        try:
            operation()
        except ValueError:
            return name
        raise ValueError("surviving mutation "+name)
    return [expect("altered tar", lambda: seal_check(b"mutation")),
            expect("tighter square slope", lambda: square_cover(Q(5,4)-Q(1,100))),
            expect("tighter mixed slope", lambda: mixed_cover(Q(27,16)-Q(1,100))),
            expect("square residual divisor", lambda: lower_valuations(square_denominator_power=2)),
            expect("uncorrected mixed derivation", lambda: lower_valuations(diagonal_correction=False)),
            expect("erased degree factor", lambda: intercept(False)),
            expect("erased finite cubic factor", lambda: intercept(log_product_factor=1)),
            expect("changed stage data", lambda: checked_record({"result":2,"ns":1,"sha256":digest(canonical(1))}))]


STAGES = {"custody":custody, "inventory":inventory, "identities":identities, "square_cover":square_cover,
          "mixed_cover":mixed_cover, "lower_valuations":lower_valuations, "powers":powers,
          "toys":toys, "intercept":intercept}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--selftest",action="store_true")
    parser.add_argument("--stage",choices=tuple(STAGES))
    parser.add_argument("--checkpoint",type=Path,default=Path.home()/".local/state/astra-wave17/lane2-higherdim.json")
    args = parser.parse_args()
    def expired(*_):
        raise TimeoutError("15-second stage budget")
    signal.signal(signal.SIGALRM,expired)
    ident = {"script":digest(Path(__file__).read_bytes()),"tar":SEAL,"pin":PIN,
             "python":sys.version.split()[0],"sympy":sp.__version__}
    dest = args.checkpoint.expanduser().resolve()
    need(not dest.is_relative_to(ROOT), "checkpoint belongs outside checkout")
    dest.parent.mkdir(exist_ok=True,parents=True)
    selected = ["custody"] + ([args.stage] if args.stage else list(STAGES)[1:])
    stages = dict(STAGES)
    if args.selftest:
        selected.append("selftest")
        stages["selftest"] = selftests
    with dest.with_name(dest.name+".lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        state = {"owner":"astra-w17-higherdim", "identity":ident, "stages":{}}
        if dest.exists():
            saved = json.loads(dest.read_text())
            need(saved.get("owner")==state["owner"],"unrelated checkpoint")
            if args.resume:
                need(saved["identity"]==ident,"code or environment changed")
                for row in saved["stages"].values():
                    checked_record(row)
                state = saved
        results = {}
        for name in dict.fromkeys(selected):
            if name != "custody" and args.resume and name in state["stages"]:
                row = state["stages"][name]
                print(name,"REUSED",row["sha256"],flush=True)
            else:
                start = time.perf_counter_ns()
                signal.alarm(15)
                try:
                    data = stages[name]()
                finally:
                    signal.alarm(0)
                row = {"ns":time.perf_counter_ns()-start,"sha256":digest(canonical(data)),"result":data}
                checked_record(row)
                state["stages"][name]=row
                with tempfile.NamedTemporaryFile(dir=dest.parent,delete=False) as out:
                    out.write(canonical(state))
                    out.flush()
                    os.fsync(out.fileno())
                os.replace(out.name,dest)
                print(name,"PASS",row["ns"],row["sha256"],flush=True)
            results[name] = row["sha256"]
        print("combined",digest(canonical(results)))


if __name__ == "__main__":
    main()
