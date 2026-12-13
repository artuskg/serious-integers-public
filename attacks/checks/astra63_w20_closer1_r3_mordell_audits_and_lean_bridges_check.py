#!/usr/bin/env python3
"""Paper checks, read-only source custody and optional extraction of two Lean interfaces."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
from io import BytesIO
from itertools import combinations as choose, product, combinations_with_replacement as multisets, permutations
import json
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
import re
import tarfile
import uuid

ROOT = Path(__file__).resolve().parents[2]


def need(ok, tag):
    if not ok:
        raise ValueError(tag)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(v):
    return json.dumps(v, sort_keys=True, separators=(",", ":")).encode()


class Checks:
    def __init__(self):
        self.cases = 0
        self.killed = []
        self.observed = {}

    def case(self, ok, tag):
        need(ok, tag)
        self.cases += 1

    def reject(self, label, good, bad, accept):
        need(label not in self.killed and good != bad, label + " invalid variant")
        need(accept(good), label + " baseline")
        need(not accept(bad), label + " survived")
        self.killed.append(label)

    def finish(self):
        return dict(cases=self.cases, killed=self.killed, observed=self.observed)


def field_curve(p, a, b):
    points = [(x, y) for x in range(p) for y in range(p) if (y*y - x**3 - a*x - b) % p == 0]

    def neg(T):
        return None if T is None else (T[0], -T[1] % p)

    def plus(T, U, at=None):
        if T is None or U is None:
            return (T or U), 1
        x, y = T
        z, w = U
        if U == neg(T):
            return None, 1 if at is None else (at[0] - x) % p
        m = ((w-y)*pow(z-x, -1, p) if T != U else (3*x*x+a)*pow(2*y, -1, p)) % p
        r = (m*m-x-z) % p
        val = 1 if at is None else (at[1]-y-m*(at[0]-x))*pow(at[0]-r, -1, p) % p
        return (r, (m*(x-r)-y) % p), val

    def mul(k, T):
        U = None
        for _ in range(k):
            U = plus(U, T)[0]
        return U

    return points, plus, neg, mul



REPORT = "attacks/wave-20/astra63_w20_closer1_r3_mordell_audits_and_lean_bridges.md"
CHECKER = "attacks/checks/astra63_w20_closer1_r3_mordell_audits_and_lean_bridges_check.py"
INBOX = "wiki/inbox/20261213-063000_astra63-w20_closer1-r3-mordell-audits-lean_525d.md"
TAR = "attacks/wave-15r/statements_only.tar"
MANIFEST = "trusted_imports/MANIFEST.json"
OAI = "trusted_imports/openai_math_0a7d702b"
SI = "statements_only/statements_only"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
PINS = {
    TAR: "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8",
    MANIFEST: "723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92",
    "attacks/wave-20/astra63_w20_6subagent_quant_threshold_smasher.md":
        "20667d6498206436b0f647cee2ec29f276f1569dfaa729b63a8a88bdc80bf611",
    "attacks/wave-20/astra63_w20_6subagent_closure_pusher_s1_s6.md":
        "5f81a6535881dcf5eb1afa2bde37481465e0593a3eb3bfe01f0ac7b08b36e58d",
    "attacks/wave-20/astra63_w20_trusted_imports_closer3_analytic_ls_es_cg_zp.md":
        "4dc2c1ad6b27dc3a90a6f3b74abd83201d9b1de744403dc2a601ed22a91421bc",
    "attacks/wave-20/astra63_w20_trusted_imports_closer1_r2_row39_domino_and_gaps.md":
        "a73f9361fde37a23f86aea4ba3b0e5266bd5f5e86e59031653d721606c1ae6bd",
}
ROWS = {
    4: ("ArtinHolomorphy", 57, 60, "Differentiable ℂ f", "HasProd (fun v"),
    9: ("ClassGroupsAndFields", 137, 140, "1 + 1 / (g + 1)", "tower 6 ((g + 2) ^ 27)"),
    10: ("DedekindConjecture", 22, 24, "Differentiable ℂ g", "Quotient ∧ Compositum"),
    13: ("EffectiveMordell", 106, 121, "2 * 10 ^ 9 * d", "Arithmetic.SmoothCurve.PlaneGenus"),
    14: ("EffectiveMordellSharp", 121, 124, "^ 2 ^ 420", "^ 2 ^ 55", "2 * 10 ^ 8 * d", "4 * 10 ^ 15 * d"),
    19: ("ErdosSzemeredi", 60, 63, "< #(A + B)", "h ^ 4 * (n + 1) ^ 2"),
    21: ("FourTermEquation", 34, 37, "7 ≤ N → N ≠ 8", "HeightLe 29 N c x"),
    25: ("LangSilvermanConjecture", 376, 379, "ack 32 A.dim", "(B * T).sqrt + 1", "c.reg P"),
    26: ("MordellPlaneCurves", 67, 70, "max (absoluteLogHeight x)", "4 * 10 ^ 16 * finrank ℚ K"),
    27: ("PolynomialValues", 53, 56, "∀ T : Finset ℚ", "s < t", "¬ Irrational α", "BddBelow (Set.range"),
    31: ("SkolemPositivity", 201, 213, "0 < s →", "Computable₂ N", "IsCriticalClass 7 β Q"),
    32: ("SkolemProblem", 172, 181, "N k H ≤ m", "∀ m ≤ N k H", "^[7] (k.factorial + H + 490)"),
}
CHALLENGES = {
    "EffectiveABC": [("log_radical_bound",59,"η < 1 / 2","heightThreshold η")],
    "EffectiveVojta": [("coverage",1035,"P : Problem","∃ α u, P.Encoded α u"),
                       ("solve_correct",1042,"Partrec f","0 < C ∧ P.Solved α e C"),
                       ("prescribed_correct",1049,"0 < topologicalKrullDim P.X","∀ C : ℤ")],
    "TruncatedVojta": [("truncated_height_inequality",281,"FieldOfDefinition x","Module.finrank K P.F ≤ r")],
    "SharpHigherABC": [("sharp_higher_abc",50,"n = 2 → P = 1","C * cost u F")],
    "UnboundedVojta": [("relative_truncated_height_inequality",284,"Module.finrank F","C * cost u F")],
    "ExtendedRiemannHypothesis": [("extended_riemann_hypothesis",110,"[NumberField K]","ExtendedRiemannHypothesis K")],
    "HeckeArtin": [("exists_artinLFunction",102,"HasArtinEulerFactors","RegularOffCriticalLine L")],
}
BUCKETS = ("LOAD-BEARING PROVED", "CONDITIONAL / PARTIAL / NUMERIC",
           "HUNCHES & UNEXPLORED BRIDGES", "FAILED / REFUTED / NEGATIVE REGISTER",
           "DO-NOT-REDO & KILL CRITERIA")
FIELDS = ("proved", "open_assumptions", "hunches", "refuted", "do_not_redo", "gate_c_delta",
          "research_leverage", "audit_needed", "next_attack", "deliverables_sha256")
SLOTS = re.compile(rb'^    (report|verifier|inbox): "([^" ]+) ([a-f0-9]{64})"$', re.M)


def oid(kind, data):
    return hashlib.sha1(kind+b" "+str(len(data)).encode()+b"\0"+data).digest()


def sources(base):
    t = Checks()
    blobs = {name: (base/name).read_bytes() for name in PINS}
    for name, raw in blobs.items():
        need(sha(raw) == PINS[name], "wrong pin "+name)
    entries = {}
    with tarfile.open(fileobj=BytesIO(blobs[TAR]),mode="r:") as tf:
        for e in tf:
            if e.isdir() and e.name == "statements_only":
                continue
            m = re.fullmatch(r"statements_only/(\w+\.lean)",e.name)
            need(m and e.isfile() and m[1] not in entries, e.name)
            entries[m[1]] = tf.extractfile(e).read()
    tree = b""
    for name,data in sorted(entries.items()):
        need(data == (base/SI/name).read_bytes(), name)
        tree += b"100644 "+name.encode()+b"\0"+oid(b"blob",data)
    need(oid(b"tree",tree).hex() == TREE and len(entries) == 41, "archive tree")
    for row, (name, start, end, *tokens) in ROWS.items():
        need(sorted(entries)[row-1] == name+".lean", name)
        body = entries[name+".lean"].decode()
        lines = body.splitlines()
        need(lines[start-1].startswith("def Statement : Prop :=") and
             lines[end-1] == "theorem statement : Statement := sorry",name)
        for tok in tokens:
            t.reject("si."+name+"."+tok,body,body.replace(tok, "INVALID"),lambda s: tok in s)
    info = json.loads(blobs[MANIFEST])
    files = info["files"]
    need(len(files) == 106 and info["policy"] == "trusted_external_import","manifest")
    total = 0
    for name,spec in files.items():
        data = (base/"trusted_imports"/name).read_bytes()
        need(len(data) == spec["bytes"] and sha(data) == spec["sha256"],name)
        total += len(data)
    need(total == 922189 and (base/OAI/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.1",
         "manifest size or version")
    headers, names = {}, {}
    for mod,items in CHALLENGES.items():
        stem = base/OAI/"ComparatorChallenges"/mod
        js = json.loads(stem.with_suffix(".json").read_bytes())
        need(js["challenge_module"] == "ComparatorChallenges."+mod,mod)
        body = stem.with_suffix(".lean").read_text()
        headers[mod] = body
        for short,line,*guards in items:
            full, = [n for n in js["theorem_names"] if n.endswith("."+short)]
            names[short] = full
            sig = "\n".join(body.splitlines()[line-1:]).split(":= by",1)[0]
            need(sig.startswith("theorem "+short+" "),full)
            for tok in guards:
                t.reject("pin."+short+"."+tok, sig, sig.replace(tok,"INVALID"),lambda s: tok in s)
    t.observed["interfaces"] = names
    return t.finish(), {k[:-5]: v.decode() for k,v in entries.items()}, headers, names



def modular_rank(rows, p):
    a = [r[:] for r in rows]
    k, det = 0, 1
    for j in range(len(a[0])):
        h = next((i for i in range(k, len(a)) if a[i][j]), None)
        if h is None:
            det = 0
            continue
        if h != k:
            a[k], a[h] = a[h], a[k]
            det = -det
        b = a[k]
        det = det*b[j] % p
        inv = pow(b[j], -1, p)
        b = [(v*inv) % p for v in b[j:]]
        for i in range(k+1, len(a)):
            if (x := a[i][j]):
                a[i][j:] = [(v-x*w) % p for v, w in zip(a[i][j:], b)]
        k += 1
    return k, det % p


def elliptic():
    t = Checks()
    p, a, b = 197, 2, 19
    P, Q0 = (10, 60), (72, 80)
    pts, plus, neg, mul = field_curve(p, a, b)
    T = {(i, j): plus(mul(i, P), mul(j, Q0))[0] for i, j in product(range(7), repeat=2)}
    tor = set(T.values())
    t.case(len(pts) == 195 and len(tor) == 49 and (4*a**3+27*b*b) % p != 0, "curve and basis")
    for R in tor:
        t.case((R is None or R in pts) and mul(7, R) is None, "rational 7-torsion")
    sample = [S for S in pts if S not in tor and 0 < S[1] <= p//2][:10]

    def miller(R, S):
        # Addition chain 1,2,4,6,7. Check against the opposite-point norm divisor.
        U, f2 = plus(R, R, S)
        V, g4 = plus(U, U, S)
        W, g6 = plus(V, U, S)
        O, g7 = plus(W, R, S)
        need(O is None, "order")
        return (f2**3*g4*g6*g7) % p

    @lru_cache(None)
    def vectors(R):
        mat, norm = [], set()
        for S in sample:
            v, w = miller(R, S), miller(R, neg(S))
            norm.add(v*w*pow(S[0]-R[0], -7, p) % p)
            x, y = plus(S, neg(R))[0][0], plus(neg(S), neg(R))[0][0]
            mat.append([((v*v*(i+x)**7-w*w*(i+y)**7)*pow(2*S[1], -1, p)) % p for i in range(14)])
        t.case(len(norm) == 1 and 0 not in norm, "Miller norm")
        for j in range(6, len(mat)):
            l = [prod((sample[j][0]-Y[0])*pow(X[0]-Y[0], -1, p) for Y in sample[:6] if Y != X)
                 for X in sample[:6]]
            for i in range(14):
                t.case(sum(l[k]*mat[k][i] for k in range(6)) % p == mat[j][i], "odd interpolation")
        return list(zip(*mat[:6]))

    pairs = list(choose(range(6), 2))
    masks = []
    for last in pairs:
        terms = []
        for i, first in enumerate(pairs):
            order = first + last
            if len(set(order)) < 4:
                continue
            mid = tuple(sorted(set(range(6))-set(order)))
            order = first + mid + last
            sign = (-1)**sum(x > y for x, y in choose(order, 2))
            terms.append((i, pairs.index(mid), sign))
        masks.append(terms)

    @lru_cache(None)
    def wedges(R):
        B = vectors(R)
        return [[(B[u][i]*B[v][j]-B[u][j]*B[v][i])*pow(v-u, -1, p) % p for i, j in pairs]
                for u in range(7) for v in range(7, 14)]

    @lru_cache(None)
    def first_four(R, S):
        return [[sum(sign*x[i]*y[j] for i, j, sign in m) % p for m in masks]
                for x in wedges(R) for y in wedges(S)]

    def matrix(R, S, U):
        xy, z = first_four(R, S), wedges(U)
        return [[sum(l*r for l, r in zip(xy[(7*i+h)*49+(7*j+s)], z[7*k+w])) % p
                 for h, s, w in product(range(7), repeat=3)] for i, j, k in product(range(7), repeat=3)]

    def orbit(rep):
        out = set()
        for o, e, f, g in permutations(((0, 0), (1, 0), (0, 1), rep)):
            u, v, x, y, l, m = [(z[i]-o[i]) % 7 for z in (e, f, g) for i in (0, 1)]
            if (d := (u*y-v*x) % 7):
                out.add(((l*y-m*x)*pow(d,-1,7) % 7, (u*m-v*l)*pow(d,-1,7) % 7))
        return out

    reps = [(0, 2), (0, 3), (1, 1), (1, 2), (2, 2), (3, 6)]
    covered = set()
    for r in reps:
        t.case(not (covered & orbit(r)), "disjoint orbit")
        covered |= orbit(r)
    t.case(covered == set(T)-{(0,0), (0,1), (1,0)}, "noncollinear coverage")
    lines = []
    for k in (3, 4):
        lines.append({tuple(sorted((i*x+j) % 7 for x in (0,1,2,k)))
                      for i in range(1,7) for j in range(7)})
    t.case(not (lines[0] & lines[1]) and len(lines[0] | lines[1]) == 35, "line coverage")
    specs = [(Q0, T[r]) for r in reps]+[(T[2,0], T[k,0]) for k in (3, 4)]+[(Q0, neg(P))]
    records = []
    for index, (S, U) in enumerate(specs):
        M = matrix(P, S, U)
        for ij in range(0, 343, 17):
            h = (13*ij+19) % 343
            us = (ij//49, (ij//7)%7, ij%7)
            vs = (h//49+7, (h//7)%7+7, h%7+7)
            raw = [list(vectors(R)[i]) for R, u, v in zip((P, S, U), us, vs) for i in (u, v)]
            det = modular_rank(raw, p)[1]
            t.case((M[ij][h]*prod(v-u for u, v in zip(us, vs))-det) % p == 0, "6 by 6 determinant")
        rank, det = modular_rank(M, p)
        records.append([rank, det])
        if index < 8:
            bad = M[:-1]+[M[0]]
            t.reject("ell.duplicate." + str(index), rank, modular_rank(bad, p)[0], lambda v: v == 343)
    t.observed["ranks_and_determinants"] = records
    t.observed["orbits"] = [len(orbit(r)) for r in reps]+list(map(len, lines))
    t.reject("ell.antipodal", records[0][0], records[-1][0], lambda v: v == 343)
    t.reject("ell.level", Q0, mul(2, P), lambda R: R in pts and R not in [mul(i, P) for i in range(7)])
    t.case(records == [[343,154],[343,171],[343,42],[343,92],[343,193],[343,154],[343,182],[343,182],[252,0]],
           "second prime determinants")
    return t.finish()



def repeated():
    t = Checks()

    def wedge(u, v):
        return (u[0]*v[1]-u[1]*v[0])%7
    for s in range(2,7):
        def inv(x):
            return pow(x,-1,7)
        c = (1,0)
        b1 = (0,1)
        found = []
        for d,C in product(range(7),repeat=2):
            b2 = (-C,-s**3)
            terms = [(0,2,(d,0)), (0,3,c), (1,2,b1), (s,2,b2)]
            tests = []
            for x,z in ((0,c),(1,b1),(s,b2)):
                reg = tuple(sum(v[i]*inv(x-y)**k for y,k,v in terms if x != y) for i in range(2))
                der = tuple(sum(-k*v[i]*inv(x-y)**(k+1) for y,k,v in terms if x != y) for i in range(2))
                tests.append((z,reg,der))
            ok = all(wedge(z,der)==0 for z,_,der in tests)
            t.case(ok == ((2*d+3-2*C*inv(1-s)**3)%7 == 0 and (4*d+3+3*inv(s))%7 == 0), "regular derivative")
            if ok:
                rhs = [s-1, d+1-C*inv(1-s)**2, -d*s-1+C*inv(1-s)**2]
                residual = (rhs[2]+s**3*rhs[1]+C*rhs[0])%7
                t.case(residual == (10*inv(4)*(s-1)**3)%7 != 0, "Pluecker")
                found.append([d,C,residual])
                for x,y in product(range(7),repeat=2):
                    t.case(not all(wedge(z,(reg[0]+x,reg[1]+y))==0 for z,reg,_ in tests),"no regular values")
        t.case(len(found)==1,"derivative solution")
        t.observed["harmonic"+str(s)] = found[0]
    t.reject("harmonic.sign", -1, 1, lambda z: (2*5+3-z*(2*5+3*pow(2,-1,7)))%7==0)

    for p,a,b,R in ((197,2,19,(10,60)),(211,1,189,(2,58))):
        pts, plus, neg, mul = field_curve(p,a,b)
        sample = [S for S in pts if mul(7,S) is not None and 0<S[1]<=p//2][:8]
        need(len(set(P[0] for P in sample)) == 8, "interpolation")
        def column(S):
            u,h2 = plus(R,R,S)
            v,h3 = plus(u,R,S)
            w,h6 = plus(v,v,S)
            z,h7 = plus(w,R,S)
            need(z is None, "order 7")
            return ((h2*h3)**2*h6*h7)**2 % p, plus(S,neg(R))[0][0]
        coords = [(column(S),column(neg(S))) for S in sample]
        def odd_even(x):
            odd,even = [],[]
            for (A,l),(B,r) in coords:
                f,g = A*(x+l)**7,B*(x+r)**7
                odd.append((f-g)%p)
                even.append((f+g)%p)
            return odd[:6],even

        nodes = [S[0] for S in sample]
        def basis(x0):
            z = [1]
            for y in nodes:
                if y != x0:
                    z = [(u-y*v)*pow(x0-y,-1,p)%p for u,v in zip([0]+z,z+[0])]
            return z
        inv = [basis(x) for x in nodes]
        for x in nodes:
            t.case([sum(c*x**i for i,c in enumerate(poly))%p for poly in inv] ==
                   [int(x==y) for y in nodes],"inverse evaluation")
        mat = []
        for x,y in product(range(9),range(9,18)):
            X,Y = odd_even(x)[0],odd_even(y)[0]
            row = [((X[i]*Y[j]-X[j]*Y[i])*pow(x-y,-1,p)*x**u*y**v)%p
                   for i,j in choose(range(6),2) for u,v in product(range(3),repeat=2)]
            mat.append(row)
        sec = modular_rank(mat,p)[0]
        hankel = []
        for x in range(23):
            vals = odd_even(x)[1]
            c = [sum(v*poly[i] for v,poly in zip(vals,inv))*pow(comb(7,i),-1,p)%p for i in range(8)]
            minors = [modular_rank([[c[i+j] for j in cols] for i in range(3)],p)[1]
                      for cols in choose(range(6),3)]
            hankel.append(minors+[x*f%p for f in minors])
        tr = modular_rank(hankel,p)[0]
        t.observed["repeat"+str(p)] = [sec,tr]
        t.reject("secant."+str(p),sec,modular_rank([row[::9] for row in mat],p)[0],lambda n: n==81)
        t.reject("trace."+str(p),tr,modular_rank([row[:20] for row in hankel],p)[0],lambda n: n==23)
    return t.finish()



def mordell():
    t = Checks()
    # Cubic with quadratic term. Binary coefficients in descending powers of a.
    def resultant(G, U):
        M = [([0]*j+list(F)+[0]*(5-j-len(F))) for F, k in ((G, 2), (U, 3)) for j in range(k)]
        return sum((-1)**sum(x > y for x,y in choose(perm,2))*prod(M[i][j] for i,j in enumerate(perm))
                   for perm in permutations(range(5)))

    def val(G, a, b):
        return sum(v*a**(len(G)-i-1)*b**i for i,v in enumerate(G))

    good = 0
    for G in [(1,0,0,-2), (0,1,-1,0), (1,0,-1,0), (1,0,0,2), (1,1,-7,5), (1,-6,12,-10)]:
        for U in [(1,0,0),(1,1,1),(0,0,1),(3,0,-2)]:
            res = abs(resultant(G,U))
            if not res:
                continue
            good += 1
            B = max(map(abs,G+U))
            t.case(res <= 120*B**5, "resultant cost")
            for a,b in product(range(-65,66),range(66)):
                if gcd(a,b) != 1:
                    continue
                x,y = val(G,a,b),val(U,a,b)
                if x*y == 0:
                    continue
                R = Q(-y,x)
                P = (R*a,R*b)
                M = max(abs(a),abs(b))
                sign = -1 if a*b >= 0 else 1
                t.case(any(abs(b-i*a) >= M and val(G,1,i) for i in range(sign,5*sign,sign)), "primitive shear")
                t.case((res % gcd(x,y) == 0 and abs(x) == R.denominator*gcd(x,y)
                        and max(z.denominator for z in P) <= R.denominator
                        and gcd(R.denominator, gcd(a,b)) == 1
                        and R.denominator == P[0].denominator*P[1].denominator//gcd(P[0].denominator,P[1].denominator)
                        and x*R**3+y*R**2 == 0), "primitive slope")
    t.observed["cubic_pairs"] = good
    t.case(Q(3)-Q(24321,10000)-Q(1,2) > Q(1,15), "height saving")
    # Use 10^107*32^2*2000^12 < exp(350) via e>2718/1000. Same controls for translation.
    for a, b in [(10**107*32**2*2000**12,350), (120*30**5,22), (80,5), (120,5)]:
        t.case(a*1000**b < 2718**b, "log cap")
    for h,r,s in product(range(0,2501,125),range(10),range(11)):
        J = 3**12
        L = 310*h+137
        t.case(60*(17*L+355+J*(r+s+100*h+44))+L+3+50*h+22 <= J*3**12*(1+h+r+s), "shift budget")
    t.reject("mordell.v", 24321, 25000, lambda v: 3*10000-v-5000 > 0)
    t.reject("mordell.loss", 5000, 5679, lambda v: 5679-v > 0)
    t.reject("mordell.shear", 4, 3, lambda k: any(val((6,-11,6,-1),1,i) for i in range(1,k+1)))
    t.reject("mordell.primitive", (1,2), (2,4), lambda v: gcd(*v)==1)
    t.reject("mordell.resultant", (1,0,1), (0,1,0), lambda v: resultant((1,0,-1,0),v) != 0)
    t.reject("mordell.slack", 12, 6, lambda k: 3**k >= 60*100)
    def radical(n):
        r = 1
        i = 2
        while i*i <= n:
            if not n%i:
                r *= i
                while not n%i:
                    n //= i
            i += 1
        return r*n

    for a,b in product(range(-240,241), range(1,241)):
        if not a or a == b or gcd(a,b) != 1:
            continue
        x = Q(a,b)
        y = x+1/(x*(x-1))
        f = abs(a*b*(a-b))
        t.case(radical(f) == radical(x.denominator*y.denominator), "S support")
        if min(abs(a),b,abs(a-b)) == 1:
            # Consecutive powerful terms (allow only perfect powers here).
            c = max(abs(a),b,abs(a-b))
            small = [v for v in range(2,17) for k in range(2,10) if v**k in (c,c-1)]
            if small and c >= 3 and all(any(v**k == x0 for v in small for k in range(2,10))
                                         for x0 in (c-1,c)):
                t.case(c==9, "consecutive powers")
    return t.finish()


def covariants():
    t = Checks()
    for a,b,c,d in product(range(-3,4),repeat=4):
        D = b*b*c*c - 4*a*c**3 - 4*b**3*d + 18*a*b*c*d - 27*a*a*d*d
        if not D:
            continue
        A,B,C = b*b-3*a*c,b*c-9*a*d,c*c-3*b*d
        for x,y in [(1,0),(0,1),(1,1),(-1,2),(3,-2),(-4,-1),(5,8),(7,-9)]:
            F = a*x**3 + b*x*x*y + c*x*y*y + d*y**3
            H = A*x*x+B*x*y+C*y*y
            G = ((3*a*x*x+2*b*x*y+c*y*y)*(B*x+2*C*y)
                 -(b*x*x+2*c*x*y+3*d*y*y)*(2*A*x+B*y))
            t.case(4*H**3==G*G+27*D*F*F and D%gcd(F,H)==0
                   and 108*D**3%gcd(4*H**3,27*D*F**2)==0,"primitive Hessian")
    for p in (5,7,11,13,17,19,23,29,31,37,41):
        D = p*(8-207*p-108*p*p)
        H = 3*p*(3*p+2)
        w = gcd(4*H**3,27*D*(2*p)**2)
        t.case(w//gcd(w,D**3)==108 and gcd(D,6)==1 and gcd(2*p,H)==p,"sharpness")
        if p == 5:
            t.case((D,H,w)==(-18635,255,13500),"sharp tuple")
            for i in (1,2,3,4,6,9,12,18,27,36,54):
                t.reject("gcd.factor."+str(i),108,i,lambda z: z*D**3%w==0)
            t.reject("gcd.power",3,2,lambda z: 108*D**z%w==0)
    for u in range(1,18):
        W = 384000*u+1
        b = 2**64*u**6*((3*u).bit_length()+1)**5
        t.case(Q(1,u)-6*Q(64000,W)==Q(1,u*W) and b>46*u*W, "positive slack")
        if u<=2:
            t.reject("witt.zero."+str(u),W,W-1,lambda x: Q(1,u)>6*Q(64000,x))
        for D in (-3,3,69):
            m = abs(D)
            threshold = 1024*m*(2**20*m)**(2*u)
            for N in [threshold-1,threshold,threshold+1]:
                t.case((N>=threshold)==((1024*N)**(2*u)*(1024*m)**(2*u+1) <= N**(2*u+1)),
                       "Pade slope threshold")
    return t.finish()


def pade():
    t = Checks()
    def binoms(a,k):
        res = [Q(1)]
        for i in range(k):
            res.append(res[-1]*(a-i)/(i+1))
        return res

    def product_polys(a,b):
        return [sum((a[i]*b[k-i] for i in range(len(a)) if 0<=k-i<len(b)),Q(0))
                for k in range(len(a)+len(b)-1)]
    one = Q(1,3)
    w = [a*(-1)**i for i,a in enumerate(binoms(one,60))]
    for k in range(27):
        P,U = [[n*comb(2*k-j,k)*(-1)**j for j,n in enumerate(binoms(k+x,k))] for x in (one,-one)]
        conv = product_polys(U,w)
        for j in range(2*k+2):
            t.case((conv[j] == (P[j] if j<=k else 0)) == (j<=2*k), "Pade order")
        for j in range(k+1):
            t.case(P[j]==(-1)**j*sum(U[i]*comb(k-i,j-i) for i in range(j+1)), "reciprocity")
        t.case(all((v*3**(k+k//2)).denominator==1 for v in P+U)
               and all(sum(map(abs,x))<=2**(3*k+1) for x in (P,U)), "denominators and mass")
        if k:
            det = [x-y for x,y in zip(product_polys(P,V),product_polys(U,R))]
            t.case(det[-1] != 0 and not any(det[:-1]),"adjacent determinant")
        R,V = P,U
    for D,k,N in [(-3,21,7584500886896712466919522804136041619844),
                  (3,21,18329752835483551713833919801960494691235),
                  (69,111,97698291544050361956436460754780702060151)]:
        p = k*2**128+1
        t.case(pow(5,(p-1)//2,p)==p-1 and p<2**256 and
               1024*abs(D)*(2**20*abs(D))**4<p<N<3*p*p and
               N%3 and (N*N-D)%p==0 and (N*N-D)%(p*p)!=0,"Eisenstein lift")
    for M in range(4,101):
        for g in range(2,1+(M-1)*(M-2)//2):
            gp = 3*g-1
            t.case(2*gp-2 == 3*(2*g-2)+2 and 9*gp <= 2*M**4, "cover genus")
        t.case(2*M**74 < M**100 and 6*3**12*(10**4*310+45) < 3**36, "absorption")
    t.reject("cover.mark",Q(2,3),Q(1,3),lambda v: 3*(2*v-v*v)==Q(8,3))
    t.reject("cover.Hodge",Q(9,2),Q(4),lambda v: v*8>=36)
    return t.finish()


def contact():
    t = Checks()
    # Enumerate centered orders by starting from actual leading and trailing support intervals.
    alive = []
    for r in (1,2):
        for i,M in multisets(range(5),2):
            for j,N in multisets(range(5),2):
                for h,K in multisets(range(r,5),2):
                    if h < min(i,j) or (i != j and h != min(i,j)):
                        continue
                    if K > max(M,N) or (M != N and K != max(M,N)) or i == j == M == N:
                        continue
                    for s0,sd in multisets(range(3-r),2):
                        if K-h > sd-s0:
                            continue
                        out = 2*(M+N)-3*K-r-1-sd
                        if M != N:
                            infinity = out == 0
                        elif M == K:
                            infinity = out >= 1
                        else:
                            infinity = out == M-K
                        if not infinity:
                            continue
                        w = r+1+s0+3*h-2*(i+j)
                        if i != j:
                            survives = w == 0
                        elif i == h:
                            survives = w > 0
                        elif h-i == r:
                            survives = w > r
                        else:
                            survives = w == h-i
                        t.case(not survives or i == j == h-r >= 2 and h >= 3, "orientation")
                        if survives:
                            alive.append([r,i,h,M,N,K,s0,sd])
    t.observed["centered"] = alive
    t.case(set(tuple(row[:3]) for row in alive) == {(1,2,3),(1,3,4),(2,2,4)}, "centered triples")
    # Exact Wronskian initial coefficient on T^-1 and T^(k-2a).
    tests = [(a,b,k,s) for a,b,k,s in product(range(5),range(5),range(9),range(2)) if a!=b]

    def direct(a,b,k,s):
        j = k-2*a
        return j != -1 and ((j+1)%7 == 0 or j-2 == 3*b-4*a+s)

    for a,b,k,s in tests:
        if a<b and direct(a,b,k,s):
            t.case(k>=5 and (b-a<2 or k>=6), "matching cost")
            t.case((k-2*a < -1-a or k-2*a > 4-a), "size four")
    for i,mut in enumerate([(2,2,1,7,True),(3,1,1,7,True),(3,2,-1,7,True),
                            (3,2,1,5,True),(3,2,1,7,False)]):
        def obeys(par):
            A,B,C,p,res = par
            return all(direct(a,b,k,s) == ((not res or k != 2*a-1) and
                        (k == A*b-B*a+2+C*s or (k+1-2*a)%p == 0)) for a,b,k,s in tests)
        t.reject("contact.order."+str(i),(3,2,1,7,True),mut,obeys)
    for a,b,sa,sb in product((1,2),(1,2),(0,1),(0,1)):
        for j,k in product(range(1,b+1),range(1,a+1)):
            t.case(j+a+1 < 7 and k+b+1 < 7, "no resonance")
            if j == a+sa and k == b+sb:
                t.case(a==b==j==k and not sa and not sb, "last 2+2")
    for f,g in product(range(7),repeat=2):
        def H(z):
            return z**6 + 3*z**4 + 5*z*z
        t.case((H(f)-H(g)-(f*f-g*g)*((f*f+1)**2+(f*f+1)*(g*g+1)+(g*g+1)**2+2))%7 == 0, "cubic factor")
        t.case((6*f**5+12*f**3+10*f-(f+4)**6+(f-4)**6)%7 == 0, "H prime")
    return t.finish()


def positivity():
    t = Checks()
    pts = [(Q(1-i*i,1+i*i),Q(2*i,1+i*i)) for i in range(-9,10)]+[(Q(-1),Q(0))]
    for a,b,c in product(range(1,4),repeat=3):
        A,B,C = 2*a*b,2*a*c,2*b*c
        d = a*a+b*b+c*c
        S = d+A+B+C
        for (x,y),(u,v) in product(pts,repeat=2):
            X,Y,Z = A*x,B*u,C*(x*u+y*v)
            p,q,r = -A*y,-B*v,-C*(y*u-x*v)
            f = (a+b*x+c*u)**2+(b*y+c*v)**2
            t.case(f==d+X+Y+Z and (p+r)**2 <= 2*S*f and (q-r)**2 <= 2*S*f, "rank two gradient")
            dp,dq = A*A-r*r,B*B-r*r
            R = ((d+Z)**2-dp-dq)**2-4*dp*dq
            t.case(R**2 <= 2**20*S**7*f, "resolvent bound")
            t.case(r*r+Z*Z == C*C and (R == 0 if f == 0 else True), "tangency")
    for lp,lq in product(range(1,9), repeat=2):
        for n in range(max(lp,lq),10):
            # Inspect the five coefficients by interpolation. Leading cancellation is allowed.
            d = 5
            values = []
            for x in range(5):
                p,q = [Q(4*n*n-k*k*(4-x*x), n*n) for k in (lp,lq)]
                values.append(((d+x)**2-p-q)**2-4*p*q)
            t.case(any(values), "resolvent nonzero")
    for k in range(2,10):
        F = factorial(k)
        for H in [1,2,3,4,10,100,F,F*F,10**10,10**100,2**1024]:
            b = F+H+490
            t.case(1000*(10000*(F+1)**4+10*(F+1)*(2+H.bit_length())) < b**9, "sign budget")
        t.case(8*F**2 <= (2*F)**(F+1), "torsion")
    # 0th through 4th coefficient in ascending order, forward convention.
    def gm(V,W):
        a,b = V
        c,d = W
        return a*c-b*d,a*d+b*c
    powers = [(1,0)]
    for i in range(180):
        powers.append(gm(powers[-1],(3,4)))
    coeff = (-125,180,-66,12)
    for shift in range(1,96):
        a,b = powers[shift]
        U = [2*5**(n+shift)-2*(x*a+y*b)-1 for n,(x,y) in enumerate(powers)]
        t.case([i for i,v in enumerate(U) if v<0]==[shift] and U[shift]==-1, "late hit")
        t.case(5*(1+max(map(abs,U[:2])))>=5**shift, "height dependence")
        for i in range(len(U)-4):
            t.case(U[i+4]==sum(z*w for z,w in zip(coeff,U[i:i+4])), "forward recurrence")
    for i in range(4):
        bad = tuple(x*(-1 if j==i else 1) for j,x in enumerate(coeff))
        t.reject("sign.coeff."+str(i),coeff,bad,lambda c: U[4]==sum(z*w for z,w in zip(c,U)))
    return t.finish()


def analytic():
    t = Checks()

    def delta(v, u):
        return (v[0]-v[2])**2+(v[1]-v[3])**2-((u[0]-u[2])**2+(u[1]-u[3])**2)

    def discr(a, b):
        x = delta(a, b)
        return x >= 0 and x*x >= (a[0]-a[2]-b[0]+b[2])**2+(a[1]-a[3]-b[1]+b[3])**2

    def det(v):
        return sum(i*k for i, k in enumerate(v)) % 4

    eq = bad = 0
    for n in range(1, 34, 2):
        by = {}
        for r in range(n+1):
            for i, j in product(range(r+1), range(n-r+1)):
                a = (i, j, r-i, n-r-j)
                by.setdefault((r, det(a)), []).append(a)
        for members in by.values():
            zz = (0,)*4
            base, = [x for x in members if delta(x, zz) == 1]
            for a in members:
                t.case(discr(a, base) and (delta(a, base) >= 4 or a == base), "quadratic descent")
                eq += a == base
                bad += a != base
    t.observed["trace"] = [eq, bad]
    for j in range(4):
        pos, neg = tuple(int(i == j) for i in range(4)), tuple(int(i == (j+2)%4) for i in range(4))
        t.reject("ana.sign."+str(j), pos, neg, lambda u: discr(u, pos))
    target = [0,0,1,2,3,4]
    good = []
    for a in multisets(range(5), 4):
        if sum(a) % 5 == 0:
            w = sorted((i+j) % 5 for i,j in choose(a, 2))
            t.case((w == target) == (a == (1,2,3,4)), "exterior square")
            if w == target:
                good.append(a)
    t.case(len(good) == 1, "unique spectrum")
    for a in [(0,0,2,3), (0,0,1,4), (1,1,4,4), (0,1,2,2)]:
        t.reject("ana.wedge."+str(a), good[0], a, lambda u: sorted((i+j)%5 for i,j in choose(u,2)) == target)
    # Symplectic cases. Enumerate all subgroups up to order 7 of SL2(3).
    I = (1,0,0,1)
    mats = [v for v in product(range(3), repeat=4) if (v[0]*v[3]-v[1]*v[2])%3 == 1]

    def mul(A, B):
        return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j]) % 3 for i,j in product(range(2),repeat=2))

    active = set()
    for k in range(2, 8):
        for seq in choose([x for x in mats if x != I], k-1):
            S = {I, *seq}
            if not all(mul(A, B) in S for A, B in product(S, repeat=2)):
                continue
            irr = not any(all((x*(c*x+d*y)-y*(a*x+b*y))%3 == 0 for a,b,c,d in S)
                          for x,y in [(0,1),(1,0),(1,1),(1,2)])
            t.case(not irr or (k == 4 and any(mul(A,A) != I for A in S)), "SL2(3) irreducible")
            if irr:
                active.add(frozenset(S))
    t.case(len(active) == 3, "C4 subgroups")
    t.observed["SL2_3"] = len(active)
    return t.finish()


def discrepancy():
    t = Checks()
    # h=floor(n/8) at every residue. The argument only claims this in large n.
    for n in range(32, 5000):
        h = n//8
        t.case(64*(h*n*n-n*h*(h+1)) >= n**3, "jet length")
        t.case(5*n*n+1-2*n > 2*n*n and 2*n+1 > 2*n, "common component")
    for a,b in product(range(1, 129), repeat=2):
        t.case((a+b)**2 >= 4*a*b and a+b <= 2*max(a,b), "parallelogram")
    n = 256
    t.reject("ls.jet", n//8, n, lambda h: 64*(h*n*n-n*h*(h+1)) >= n**3)
    t.reject("ls.truncation", 5, 2, lambda k: k*n*n+1-2*n > 2*n*n)
    t.reject("ls.component", 2*n+1, 2*n, lambda k: k > 2*n)
    t.reject("ls.kernel", 2*n+1, 2*n, lambda p: all(i%p for i in range(1,2*n+1)))
    t.reject("ls.order", 1000, 48, lambda k: 8*(2**8)**2*(2**32) < 2**k)
    # At Q residue char >3 enumerate all choices of nontrivial fractional denominator.
    for v in range(1,201):
        for e in (2,3):
            for f in range(1,7):
                t.case((v*f % e == 0) == (f % (e//gcd(v,e)) == 0), "tame root quotient")
    # For u>=2^16, G>X/u. Divide both height comparisons by X.
    for s in range(16, 97):
        u = 2**s
        n = u**8
        N = u**32
        # log n <= 8s and log N <= 32s. X>=1, X+<2X.
        t.case(Q(n,64*u) > Q(100*n**5,u**1000)+10**6*(2+8*s), "determinant contradiction")
        t.case(Q(N-1,4*N*u*n) > Q(8*(8*n*n*N)**2,u**1000)+Q(16*s+4,N), "local contradiction")
        t.case((4*n)*(2*n)*N < u**1000, "order survives")
    return t.finish()


def quartic_cube():
    t = Checks()
    # Exponents of dyadic lengths and T. Check cancellation before putting any weight >= 1.
    largest = 0
    for z in range(9):
        for a in range(-10-z, 3):
            for b in range(-a,5-a):
                if b < a:
                    continue
                for c in range(-10-z, 2):
                    for d in range(c, 11+z+a):
                        for e in range(max(d,-c-d),5-c-d):
                            w = [6+z+x+y+y2 for x in (a,b) for y,y2 in multisets([c,d,e],2)]
                            if min(w[6], w[2], w[3]) < 0:
                                continue
                            loss = -sum(min(i,0) for i in w)
                            t.case(min(w[2:]) >= 0 and loss <= b-a+e-d and
                                   sum(w) == 12*(6+z)+6*(a+b)+8*(c+d+e), "quartic box")
                            largest = max(largest,loss)
    t.observed["largest_loss_bits"] = largest
    # Ordered powers exact including the dyadic and embedding multipliers.
    t.case(4*4*100**5*17**12*64**12*64**6*128**8 < 2**400, "absolute constant")
    def debt(a,b,c,d,e,z):
        return -sum(min(0,6+z+x+y+w) for x in (a,b) for y,w in multisets((c,d,e),2))
    # Both small weights are lost in this legal ordered unimodular cusp.
    a,b,c,d,e,z = -6,6,-6,0,6,0
    loss = debt(a,b,c,d,e,z)
    t.reject("quartic.dropPencil", b-a+e-d, e-d, lambda v: loss <= v)
    t.reject("quartic.dropVariables", b-a+e-d, b-a, lambda v: loss <= v)
    # Independent modular decoding on the actual dyadic windows of the 16-term progression.
    AP = [2236133941+223092870*i for i in range(16)]
    for p in AP:
        t.case(all(p % d for d in range(2,isqrt(p)+1)), "prime")
    hits = []
    for start in (2, 3):
        A = AP[start:start+13]
        t.case(max(A) < 2*min(A), "dyadic")
        for h,l in ((2,1),(2,2),(3,2),(4,2)):
            m = len(A)-h*l
            X = [prod(S) for S in choose(A[:m],m//2)]
            mods = [prod(A[m+i*l:m+(i+1)*l]) for i in range(h)]
            Y = [[x*prod(mods)//k for x in X] for k in mods]
            sep = [len({x%k for x in X}) for k in mods]
            hist = Counter(map(sum,product(*Y)))
            energy = sum(u*u for u in hist.values())
            t.case((min(sep) == len(X)) == (l == 2), "decoding")
            t.case((len(hist),energy) == ((213222,213888) if l == 1 else (len(X)**h,)*2), "sum energy")
            hits.append([len(hist),energy])
            if l == 2:
                for i, k in enumerate(mods):
                    t.reject(f"ap.suffix.{start}.{h}.{i}", Y[i], Y[(i+1)%h],
                             lambda T: len({z%k for z in T}) == len(T))
    t.observed["histograms"] = hits
    for r in range(2,1600):
        k = isqrt(r-1)+1
        b = (2*r).bit_length()
        # If T_k > 3 then T_b(T_k) >= 2^b > r.
        t.case(2*k*k > 2*(r-1) and 2**b > r, "Chebyshev separation")
    return t.finish()


def strengthen():
    t = Checks()
    for g in range(1,1001):
        # Even the symbolic lower bound 2^30 for the fixed tower T suffices for these checks.
        t.case(2684354560*g**10 <= 1000*(2**30)*g**10 and 2*g*g <= 1000*g*g, "CM repair")
        t.case((g+1)**10 <= 2**10*g**10, "level-five induction")
    t.case(Q(2684354560,100000*2**8)==Q(65536,625)>1,"CM obstruction")
    t.reject("cm.isogeny",50000,50001,lambda g: 2*g*g<=100000*g)
    t.reject("cm.witt",3072000,3071999,lambda n: n>=64000*48)
    t.reject("cm.margin",Q(7,48),Q(8,48),lambda x: x<=Q(47,48)-Q(1,3)-Q(1,2))
    for x,y,z in product(range(25),repeat=3):
        m = min(x,y+z,2*y)
        t.case(2*(m+max(0,m-y)) <= x+2*y+2*z,"full shear loss")
    for r in (Q(708,1000),Q(29,41)):
        t.case(2*r*r>1 and 4*56*37**12*2**164*16*4/(1-r)<2**243, "primitive series")
        t.case(32*(r*(1+r)/(1-r)**3+6*r/(1-r)**2+8/(1-r))<4096,"imprimitive series")
    t.reject("quartic.all_shears",12,10,lambda n: 2*(4+2)<=n)
    for a in range(1,80):
        k = isqrt(2*(a+1)-1)+1
        all_terms = []
        for i in range(a):
            x = 1-Q(2*(a-i),a)
            y,z = Q(1),x
            for _ in range(1,k):
                y,z = z,2*x*z-y
            val = (a*(1-z)/(2*k*k*(a-i)))**2
            t.case(0<=val<=Q(a*a,k**4*(a-i)**2),"Fejer point")
            all_terms.append(val)
        t.case(sum(all_terms)<1,"Fejer sum")
    for j in (20,21):
        t.case(prod(j-i for i in (0,11,13))==prod(j-i for i in (5,6,14)),"two-tail collision")
    for n in range(-9,10):
        t.case(((6+n)**2-2*(3+Q(n*n,4)))**2-4*(3+Q(n*n,4))**2==12*(n+6)**2*(n+2),
               "leading cancellation")
        t.case((n*n-2*Q(n*n,4))**2==4*Q(n*n,4)**2,"zero mean control")
    # Enumerate generated subgroups, rather than guessing a presentation.
    def subgroups(G,one,mul):
        seen = {frozenset([one])}
        queue = list(seen)
        for H in queue:
            for x in G:
                if x in H:
                    continue
                U = set(H)
                front = list(H)
                for a in front:
                    for b in (*H,x):
                        c = mul(a,b)
                        if c not in U:
                            U.add(c)
                            front.append(c)
                U = frozenset(U)
                if U not in seen:
                    seen.add(U)
                    queue.append(U)
        return queue
    SL = [v for v in product(range(3),repeat=4) if (v[0]*v[3]-v[1]*v[2])%3==1]
    def mul(A,B):
        return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%3 for i,j in product(range(2),repeat=2))
    one = (1,0,0,1)
    irreducible = []
    for G in subgroups(SL,one,mul):
        if not any(all((x*(c*x+d*y)-y*(a*x+b*y))%3==0 for a,b,c,d in G)
                   for x,y in ((0,1),(1,0),(1,1),(1,2))):
            irreducible.append(G)
    t.case(Counter(map(len,irreducible))=={4:3,8:1,24:1},"SL2(3) census")
    eight, = [G for G in irreducible if len(G)==8]
    for M in eight-{one}:
        for x,y,s in product(range(3),repeat=3):
            a,b,c,d = M
            fixed = [(u,v) for u,v in product(range(3),repeat=2)
                     if (a*u+b*v+x-u)%3==0 and (c*u+d*v+y-v)%3==0]
            A,B,C=0,0,0
            for _ in range(4):
                h,j=a*A+b*B,c*A+d*B
                A,B,C=(x+h)%3,(y+j)%3,(s+C+2*(x*j-y*h))%3
            t.case(len(fixed)==1 and A==B==0,"Heisenberg affine power")
    S = list(permutations(range(3)))
    def compose(v,w):
        return tuple(v[i] for i in w)
    def both(v,w):
        return tuple(compose(a,b) for a,b in zip(v,w))
    groups = subgroups(list(product(S,repeat=2)),(S[0],S[0]),both)
    active = Counter()
    for G in groups:
        if len(G)<=9 and all(len({z[i][0] for z in G})==3 for i in range(2)):
            diagonal = any(all(compose(w,a)==compose(b,w) for a,b in G) for w in S)
            active[len(G),diagonal]+=1
    t.case(active=={(3,True):2,(6,True):6,(9,False):1},"binary planes")
    t.observed["joint_images"]=sorted((n,d,c) for (n,d),c in active.items())
    return t.finish()


GROUPS = {
    strengthen: (21100,4,"bfa54b2ceb145eeb7961e8d01fcd2e5ccbe8649079fd01955d5f477dbd38f2c4"),
    covariants: (18358,14,"9573e05209e3dc6e385c673f990fa9411e21b032ad4f60cec4203207d16d19e2"),
    pade: (162889,2,"00b1005977b0922ef1875437c571e6a60aceac7c17454e4e631a4e807930448c"),
    mordell: (292231,6,"ba24f4b33109c081ac093dc7a1a6bf46748d8780bc2e4a78c7ef9b0bcdacaca4"),
    elliptic: (932,10,"29b8cd1a88e77d35dc292b6fbb6079966d6489d618f57e109e7e71fee2905cab"),
    repeated: (516,5,"12997cc174cf0e5db49f9a97ef896cf626723bf20646322269d2ff230ddd2124"),
    contact: (212,5,"5c9560f257f54652fe1e44e444da93d5649f51e8c1b7ca79afdf1c21ed650722"),
    positivity: (49769,4,"74432782f843fd7f8a5b0d1302678ca61da27b53c7f1d472ad275c399777790b"),
    analytic: (34912,8,"306be887a9e985de637951f0c445da0eaa9b40b591e800bc7cb7ee195688c246"),
    discrepancy: (28963,5,"8e99bf0cf67429046c4d0113d87666fe8ba8fdc47d3013c53ebb3e31ca209ed7"),
    quartic_cube: (144166,20,"c9c77e062109b472141ffee833682e6025869b43dbb6ef81a29661984c6bd57b"),
}


def check_record(rec,spec,name):
    need((rec["cases"],len(rec["killed"]),sha(encode(rec))) == spec, name+" corrupted receipt")


def exercise(fn, work, key):
    label = fn.__name__
    if work:
        dst = work/key/label
        dst.mkdir(parents=True,exist_ok=True)
        for path in sorted(dst.glob("*.json")):
            try:
                row = json.loads(path.read_bytes())
            except (ValueError,UnicodeError):
                continue  # Keep a partial write and look for a complete immutable attempt.
            need(row["key"] == key and row["label"] == label, "misfiled checkpoint")
            check_record(row["result"],GROUPS[fn],label)
            return row["result"],True
    out = fn()
    check_record(out,GROUPS[fn],label)
    if work:
        with (dst/(str(uuid.uuid4())+".json")).open("xb") as fp:
            fp.write(encode(dict(label=label,key=key,result=out))+b"\n")
    return out,False


def zero_seal(data):
    def zero(m):
        return m[0] if m[1]==b"verifier" else m[0].replace(m[3],b"0"*64)
    return sha(SLOTS.sub(zero,data))


def custody(report,names):
    t = Checks()
    docs = {name:(ROOT/name).read_bytes() for name in (REPORT,CHECKER,INBOX)}
    need(report.encode() == docs[REPORT] and docs[CHECKER] == Path(__file__).read_bytes(), "executable match")
    expected = [("report",REPORT,zero_seal(docs[REPORT])),("verifier",CHECKER,sha(docs[CHECKER])),
                ("inbox",INBOX,zero_seal(docs[INBOX]))]
    records = []
    for name in (REPORT,INBOX):
        data = docs[name]
        slots = [tuple(i.decode() for i in m) for m in SLOTS.findall(data)]
        need(slots == expected, "wrong digest slots "+name)
        body = data.decode()
        need(body.count("completion_record:\n")==1 and body.endswith("\n"), "YAML structure")
        records.append(body.split("completion_record:\n",1)[1])
        need(re.findall(r"^  ([a-z0-9_]+):", records[-1], re.M)==list(FIELDS),"YAML field order")
        need(re.findall(r"^## (.+)$",body,re.M)==list(BUCKETS),"bucket separation")
        for dep in names.values():
            need("[trusted_external_import | openai/math@0a7d702b | "+dep+"]" in body,dep)
        for tok in ("1/6","3/41","0/6","0/41"):
            need(tok in body, "gate "+tok)
    need(records[0]==records[1],"records differ")
    need(re.search(r"_525d\.md$",INBOX) and all(x.startswith("../../") for x in
         re.findall(r'^  - "(.*?)"$',docs[INBOX].decode().split("---\n")[1],re.M)), "inbox links")
    for name,body in docs.items():
        need(body.endswith(b"\n") and not re.search(rb"[ \t]+$",body,re.M),"whitespace "+name)
        t.reject("digest."+name,body,body+b"extra\n",lambda x: sha(x)==sha(body))
    t.observed["literal"] = {name:sha(data) for name,data in docs.items()}
    t.observed["normalized"] = [list(x) for x in expected]
    return t.finish()


BLUEPRINTS = {
    "SkolemPositivity": (
        "225086cbce76fa4d593823c0b32f42f99fc1ec3e32cdb3f7ec9156a0827e1da9",
        "Solver Test tame Multiplicities Flat Separation signOfSeparation Dominance dichotomy "
        "Grid TailCriterion gridOfTail Scans windows close fromTrusted",
        "recurrenceCharPoly torsionBound expPolySum skolemPeriod listRecurrence IsRecurrence IsClassForm "
        "IsRecList dominantIndices dominantPart dominantDegree dominantLead dominantCount IsStableClass "
        "IsOscillatingClass IsTameClass ClassesSatisfy ClassFormExists ClassFormCount SignThresholdEffective "
        "ClassDichotomyWith ClassDichotomyEffective PositivityDecisionOn UltimatePositivityDecisionOn "
        "PositivityStableOrOscillating PositivitySimpleDominant PositivityOrderFive simpleListDominant Statement",
        "sepFrom domFrom forms mult flat top scan"),
    "PolynomialValues": (
        "998e33866988e78f5bd7c4aa855e96c80c88aa81cceb8c78a031af1e2f0b72f2",
        "Solver Coverage Bounds bounds SampleBound few RealForm value cone scale Rays Affine scale_mem "
        "lower Deficit degree wedge natValue embed Angles Slope wedgeDegree close fromTrusted",
        "BinaryPolynomial evaluation integerEvaluation FewIfBelow sector DegreeTwo Statement",
        "countFrom gapFrom rays aff angles slope")
}


def decls(body):
    return re.findall(r"^(?:abbrev|def|theorem) (\w+)",body,re.M)


def adapter(name, src, si, headers, names):
    digest,local,used,args = BLUEPRINTS[name]
    lines = src.splitlines()
    ev = headers["EffectiveVojta"]
    body = re.sub(r"^--.*$","",src,flags=re.M)
    if lines[:2] != ["import statements_only."+name,"import ComparatorChallenges.EffectiveVojta"]:
        return False
    if (re.search(r"\b(statement|axiom|sorry|sorryAx|admit|opaque|unsafe|native_decide|run_cmd|extern)\b",body)
        or decls(body) != local.split() or body.count(name+".Statement :=")!=2
        or "namespace "+name+"Bridge" not in body):
        return False
    # These two SI files use explicit namespace closures. Anonymous ends close sections.
    ns = []
    archive = {}
    for line in si[name].splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        if line.startswith("end "):
            if not ns or ns.pop()!=line.split()[1]:
                return False
        for d in decls(line):
            archive[d] = ".".join(ns)
    found = {d for d in archive if re.search(r"\b"+d+r"\b",body)}
    if found!=set(used.split()) or ns:
        return False
    if any("open "+archive[d]+"\n" not in body and archive[d]+"."+d not in body for d in found):
        return False
    # Check all ten leaves and both wrappers of the nested target against its own namespace.
    for d in re.findall(r"Arithmetic(?:\.[A-Za-z_]+)+",si[name].split("def Statement : Prop :=")[1]):
        if name+"."+d.rsplit(".",1)[0] != archive.get(d.rsplit(".",1)[1]):
            return False
    if name=="SkolemPositivity":
        if si[name].split("def Statement : Prop :=")[1].count("∧")!=9:
            return False
        endpoints = ("solve_correct",)
    else:
        if ("  FewValues ∧ Sectors" not in si[name] or
            "Arithmetic.Deduction.AnySector.DegreeTwo ∧ Arithmetic.Deduction.SectorPacking.SectorPacking"
            not in si[name] or "  Arithmetic.Deduction.BinaryValues.FewIfBelow" not in si[name]):
            return False
        endpoints = ("coverage","solve_correct")
    # No transliteration of the EV solver type. Compare the complete binder expression.
    sig = ev.partition("theorem solve_correct :\n")[2].partition(" := by")[0]
    if not sig or body.partition("def Solver : Prop :=\n")[2].partition("\n\n")[0] != sig:
        return False
    if "coverage" in endpoints:
        cov = ev.partition("theorem coverage ")[2].partition(" := by")[0]
        if "def Coverage : Prop := ∀ P : Problem, ∃ α u, P.Encoded α u" not in body:
            return False
        if cov != "(P : Problem) : ∃ α u, P.Encoded α u":
            return False
    if any(fragment not in ev for fragment in (
            "namespace OAI.NumberTheory.EffectiveVojta.Solvers","abbrev Input :=", "abbrev Cut :=",
            "structure Problem where","  K : Type","  X : Scheme.{0}","def Problem.Encoded ",
            "def Problem.Solved ", "def Problem.Correct ", "def Problem.exception ",
            "IsClosed Z ∧ Z ≠ Set.univ ∧ P.Correct Z C","set_option synthInstance.maxSize 1000")):
        return False
    tail = body.partition("theorem fromTrusted")[2]
    if args not in tail or not all("("+v+" :" in tail for v in args.split()):
        return False
    for ep in endpoints:
        f = names[ep]
        ascr = "Solver" if ep=="solve_correct" else "Coverage"
        if tail.count("("+f+" : "+ascr+")")!=1 or body.count(f)!=1:
            return False
        if "-- [trusted_external_import | openai/math@0a7d702b | "+f+"]" not in src:
            return False
    # Qualifier/notation evidence only for Mathlib. Tactics and instances require elaboration.
    combined = si["PolynomialValues"]+si["SkolemPositivity"]+ev
    for atom in ("Filter.atTop","Finset.univ","Function.Injective","Set.BijOn","Set.range","Set.univ",
                 "Nat.cast","Real.log","Real.sqrt","Computable₂","Computable","List","Finset",
                 "Partrec","IsClosed",".Separable",".natDegree",".totalDegree",".factorial",".get"):
        if atom in body and atom not in combined:
            return False
    if name=="PolynomialValues" and ("open MvPolynomial in\ndef decodePoly" not in ev
        or "C (dec p.2)" not in ev or "open MvPolynomial" not in si[name] or
        ".toNat" not in headers["TruncatedVojta"]):
        return False
    # Seal every token, including all local binders, syntax, core projections and tactic arguments.
    return sha(src.encode())==digest


def check_lean(report,si,headers,names):
    t = Checks()
    fence = chr(96)*3
    blocks = re.findall("^"+fence+"lean\n(.*?)^"+fence+"$",report,re.M|re.S)
    need(len(blocks)==2, "two lean blocks")
    out = {}
    for name,src in zip(BLUEPRINTS,blocks):
        def accept(s):
            return adapter(name,s,si,headers,names)
        t.case(accept(src),name+" interface")
        for tok in BLUEPRINTS[name][2].split():
            t.reject(name+".identifier."+tok,src,re.sub(r"\b"+tok+r"\b","UnknownIdentifier",src),accept)
        for tok in BLUEPRINTS[name][3].split():
            # Break the trusted instantiation at precisely one application site.
            pos = src.rindex(tok)
            t.reject(name+".apply."+tok,src,src[:pos]+"unknownProof"+src[pos+len(tok):],accept)
        for tok in ("import ComparatorChallenges.EffectiveVojta","Partrec f","0 < C","Problem)","P.Solved",
                    "theorem fromTrusted","trusted_external_import","Solvers.solve_correct"):
            t.reject(name+".solver."+tok,src,src.replace(tok,"MUTANT"),accept)
        for bad in ("sorry",name+".statement","admit","sorryAx"):
            t.reject(name+".proof."+bad,src,src.partition("  close (OAI")[0]+"  "+bad+"\n",accept)
        out[name+"Bridge.lean"]=src
        t.observed[name] = [sha(src.encode()),len(src.splitlines()),len(BLUEPRINTS[name][2].split())]
    return t.finish(),out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,default=ROOT,help="repository root holding the immutable inputs")
    parser.add_argument("--work",type=Path,help="optional checkpoint directory")
    parser.add_argument("--extract",type=Path,help="new destination directory for the two conditional Lean texts")
    parser.add_argument("--emit",action="store_true",help="show every rejected mutation")
    args = parser.parse_args()
    result,si,headers,names = sources(args.source)
    report = (ROOT/REPORT).read_text()
    interface,files = check_lean(report,si,headers,names)
    bundle = custody(report,names)
    key = sha(encode([PINS,TREE,bundle["observed"],interface["observed"]]))
    results = dict(sources=result,interface=interface,bundle=bundle)
    resumed = []
    for fn in GROUPS:
        row,old = exercise(fn,args.work,key)
        results[fn.__name__]=row
        if old:
            resumed.append(fn.__name__)
    cases = sum(v["cases"] for v in results.values())
    killed = [x for v in results.values() for x in v["killed"]]
    need(len(set(killed))==len(killed)==208 and cases==754050, "aggregate counts")
    for file in (REPORT,INBOX):
        body = (ROOT/file).read_text()
        need("208/208" in body and "754,050" in body,"advertised totals")
    for k,v in results.items():
        print(k,v["cases"],len(v["killed"]),json.dumps(v["observed"],sort_keys=True))
        if args.emit:
            for mutation in v["killed"]:
                print("REJECT",k,mutation)
    if args.extract:
        args.extract.mkdir(parents=True,exist_ok=False)
        for name,src in files.items():
            dest = args.extract/name
            with dest.open("xb") as fp:
                fp.write(src.encode())
            need(dest.read_bytes()==src.encode(),name)
    print(json.dumps(dict(cases=cases,mutations=len(killed),survivors=0,key=key,ledger=sha(encode(results)),
                         resumed=resumed,lean_executed=False,gate_c_delta=0,gate_d_delta=0),sort_keys=True))


if __name__=="__main__":
    main()
