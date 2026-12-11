#!/usr/bin/env python3
"""Wave 17 lane 2. Exact trace differents, local charts and integral Hecke tests.

uv run --offline --with sympy python3 -B attacks/checks/astra_w17_wild_mason_and_frey_rival3p_check.py
Options include --stage NAME, --checkpoint PATH, --resume and --selftest.
The default checkpoint lives in the user's state directory. No network calls.
"""
import argparse
import ast
import fcntl
import hashlib
import itertools
import json
import math
import os
import re
import signal
import subprocess
import sys
import tarfile
import time
from collections import deque
from fractions import Fraction as Fr
from pathlib import Path

sys.dont_write_bytecode = True
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.rings import ring

ROOT = Path(__file__).resolve().parents[2]
CHECKS = Path(__file__).resolve().parent
PIN = "1782802122af0feebd8320104fc641a488bc0501"
SEAL = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
INPUTS = ["front2_fable_check.py", "fable_audit_w12_p04_p16_check.py",
          "webui_audit_w4_01_02_carbon_check.py", "webui_audit_w6_01_04_carbon_check.py"]
t = sp.Symbol("t")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def custody():
    need(sha(TAR.read_bytes()) == SEAL, "archive seal")
    with tarfile.open(TAR, "r:") as tar:
        files = [m for m in tar if m.isfile()]
        paths = [f"statements_only/{m.name}" for m in files]
        need(len(set(paths)) == len(files) == 41, "archive census")
        tracked = git("ls-tree", "-r", "--name-only", PIN, "statements_only").decode().splitlines()
        need(set(paths) == {p for p in tracked if p.endswith(".lean")}, "pin census")
        for m, path in zip(files, paths):
            need(tar.extractfile(m).read() == (ROOT / path).read_bytes() ==
                 git("show", f"{PIN}:{path}"), f"source mismatch {m.name}")
    for name in INPUTS:
        path = CHECKS / name
        need(path.read_bytes() == git("show", f"{PIN}:{path.relative_to(ROOT)}"), name)
    return dict(pin=PIN, archive=SEAL, members=len(files))


def trace_different(relation, R):
    """For a monic relation with ascending lower coefficients, express Tr as h times
    the top-coordinate functional, using multiplication tables over the base ring."""
    n = len(relation)
    powers = [[R.one] + [R.zero] * (n - 1)]
    for _ in range(2 * n - 2):
        v = powers[-1]
        powers.append([a - v[-1] * b for a, b in zip([R.zero] + v[:-1], relation)])
    traces = [sum((powers[i + j][j] for j in range(n)), R.zero) for i in range(n)]
    h = [R.zero] * n
    for i, tr in enumerate(traces):
        j = n - 1 - i
        h[j] = tr - sum((h[k] * powers[k + i][-1] for k in range(j + 1, n)), R.zero)
    need(all(sum((h[k] * powers[k + i][-1] for k in range(n)), R.zero) == traces[i]
             for i in range(n)), "trace pairing")
    return h


def trial_factors(poly):
    """Trial division by monic candidates. No squarefree or power-root routine."""
    p = int(poly.get_modulus())
    rem = [int(c) % p for c in reversed(poly.monic().all_coeffs())]
    factors = {}
    for degree in range(1, len(rem) // 2 + 1):
        if 2 * degree > len(rem) - 1:
            break
        for cs in itertools.product(range(p), repeat=degree):
            if 2 * degree > len(rem) - 1:
                break
            divisor = list(cs) + [1]
            exponent = 0
            while len(rem) > degree:
                work = rem.copy()
                quotient = [0] * (len(rem) - degree)
                for i in reversed(range(len(quotient))):
                    coeff = work[i + degree]
                    quotient[i] = coeff
                    if coeff:
                        for j, d in enumerate(cs):
                            work[i + j] = (work[i + j] - coeff * d) % p
                if any(work[:degree]):
                    break
                exponent += 1
                rem = quotient
            if exponent:
                factors[tuple(divisor)] = exponent
    if len(rem) > 1:
        key = tuple(rem)
        factors[key] = factors.get(key, 0) + 1
    return factors


GS = (t - 1, t, t**2 + 1, t * (t + 1), t**3 + t + 1, t**4 + 1)
H2_GOLD = {
    3: (t, 1, t**2, 1, t, t**4),
    5: (t, 1, t**2, t-2, t**3+2*t, t**4),
    7: (t, 1, t**2, t-3, t**3-2*t, t**4),
}


def h2_case(p, g, expected=None):
    P = lambda expr: sp.Poly(expr, t, modulus=p)
    F = P(t**p * g)
    need(not F.is_zero, "constant map: g reduces to zero")
    n = F.degree()
    R, s = ring("s", sp.GF(p))
    coeff = [R(int(F.nth(i))) for i in range(n + 1)]
    inverse_lead = pow(int(F.LC()), -1, p)
    relation = [c*inverse_lead for c in coeff[:-1]]
    relation[0] -= s*inverse_lead
    h = trace_different(relation, R)
    if not any(h):
        need(expected is None or expected == "inseparable", "zero trace pairing")
        return {"g": str(g), "separable": False}
    need(expected != "inseparable", "unexpected separability")
    affine = P(sum(pol.as_expr().subs(sp.Symbol("s"), F.as_expr()) * t**i
                   for i, pol in enumerate(h))).monic()
    # At infinity u=1/t, y=1/F. The monic Eisenstein relation is
    # u^n - y times the reverse of F. The local basis has distinct values mod n.
    reciprocal = [-s * coeff[n - i] for i in range(n)]
    dual_inf = trace_different(reciprocal, R)
    dinf = min(n * min(power[0] for power in pol) + i
               for i, pol in enumerate(dual_inf) if pol)
    branch = {**trial_factors(F), **trial_factors(F + P(1))}
    different = trial_factors(affine)
    excess = {q: different.get(q, 0) - (e - 1) for q, e in branch.items()}
    need(all(w >= int(e % p == 0) and (w == 0) == (e % p != 0)
             for q, e in branch.items() for w in [excess[q]]), "wild support")
    outside = {q: d for q, d in different.items() if q not in branch}
    size = 1 + sum(len(q) - 1 for q in branch)
    swinf = dinf - (n - 1)
    need((swinf > 0) == (n % p == 0) and swinf >= 0, "infinite wild different")
    sw = swinf + sum((len(q) - 1) * w for q, w in excess.items())
    out = sum((len(q) - 1) * w for q, w in outside.items())
    radical = sp.prod(P(sum(c * t**i for i, c in enumerate(q))) for q in branch)
    numerator = (affine * radical).exquo(F * (F + P(1))).monic()
    fact = {q: w for q, w in (excess | outside).items() if w}
    need(trial_factors(numerator) == fact and n == size - 2 - sw - out, "log divisor")
    need(affine.degree() + dinf == 2*n-2 and numerator.degree()+swinf == size-2-n,
         "ordinary and logarithmic different degrees")
    if expected is not None:
        need(numerator == P(expected).monic(), "independent affine divisor")
    return dict(g=str(g), separable=True, n=n, size=size, sw=sw, sw0=excess[(0, 1)],
                swinf=swinf, out=out, div_poly=str(numerator.as_expr()),
                finite_divisor=[[list(q),w] for q,w in sorted(fact.items())],
                principal_inf=-numerator.degree())


def h2(p):
    # Regression expectations are monic. The reciprocal trace chart checks infinity.
    gold = H2_GOLD[p]
    return [h2_case(p, g, want) for g, want in zip(GS, gold, strict=True)] + [
        h2_case(p, 1, "inseparable")]


def v2(n):
    n = abs(int(n))
    need(n != 0, "valuation of zero")
    return (n & -n).bit_length() - 1


def orient(a, b):
    if a % 2 == 0:
        return a, b
    if b % 2 == 0:
        return -b, -a
    return a + b, -b


def additive_data(k, B):
    if k == 1:
        return "III", 6, 5, Fr(7, 8)
    if k == 2:
        return ("I1*", 8, 3, Fr(3, 4)) if B % 4 == 1 else ("I0*", 8, 4, Fr(5, 6))
    need(k == 3, "additive table scope")
    return ("III*", 10, 3, Fr(1)) if B % 4 == 1 else ("I2*", 10, 4, Fr(1))


def local_models():
    from fable_audit_w12_p04_p16_check import tate
    import front2_fable_check as wave1
    counts = {}
    for a in range(1, 65):
        for b in range(1, 65):
            if math.gcd(a, b) > 1:
                continue
            A, B = orient(a, b)
            k = v2(A)
            rec = tate((0, b - a, 0, -a * b, 0), 2)
            if k <= 3:
                symbol, n, f, _ = additive_data(k, B)
            elif B % 4 == 1:
                n = 2 * k - 8
                symbol, f = f"I{n}", int(n > 0)
            else:
                n, symbol, f = 4 + 2 * k, f"I{2*k-4}*", 4
            need((rec["symbol"], rec["n"], rec["f"]) == (symbol, n, f), "Tate cell")
            counts[symbol] = counts.get(symbol, 0) + 1
    rows = []
    for a, b, c in wave1.FREY_TRIPLES + wave1.DEEP_TRIPLES + wave1.BALANCED_DEEP:
        A, B, _ = wave1.frey(a, b, c)
        M = wave1.frey_minimal(A, B)
        N, disc = wave1.frey_conductor(A, B)
        rec = tate(M, 2)
        e = 2 * v2(a * b * c) - 8
        need(M == (1, (B - A - 1)//4, 0, -A*B//16, 0) and
             disc * 256 == (a*b*c)**2 and wave1.w_invariants(*M)[2] == disc and
             (rec["symbol"], rec["f"], rec["n"]) == (f"I{e}", int(e > 0), e),
             "normalized Wave 1")
        rows.append([a, b, c, M[1], M[3], e, int(N)])
    need(len(rows) == 29, "Wave 1 count")
    return dict(literal_census=counts, wave1=rows)


def charts():
    T, Q, a, z, x, D, C = sp.symbols("T Q a z x D C")
    r, h = T**2 - 2*a, 3*T**2 - 2*a
    s = z + r + 2*T
    d = a - Q
    quartic = T**4 - 4*Q*T**2 + 4*a**2
    need(sp.expand(s**2 - quartic - (z**2 + (2*r + 4*T)*z +
                   4*T*r + 4*(1-d)*T**2)) == 0, "translated quartic")
    need(sp.expand(2*T**3 - 4*Q*T - (2*T+2)*s -
                   (-2*h + 4*(d-1)*T - 2*(T+1)*z)) == 0, "quartic vector field")
    H, J = x - D/x, x + D/x
    need(sp.expand(J**2 - H**2 - 4*D) == 0 and
         sp.expand((x**2 - (T**2-C)*x - D).subs(T**2, C+H)) == 0, "torus chart")
    # Prove the interval maxima with exact affine endpoints and slopes.
    b = sp.Symbol("b")
    cap = sp.Rational(7, 8)
    for f, left, right in [(b/2-sp.Rational(1,4), 1, 2),
                           (b-sp.Rational(5,4), 2, sp.Rational(17,8))]:
        need(max(f.subs(b, left), f.subs(b, right)) <= cap, "quartic cover")
    need(3-sp.Rational(17,8) == cap and sp.Rational(9,4)*2 == sp.Rational(9,2),
         "quartic Gauss crossing")
    for f, target in [(b+sp.Rational(1,2), Fr(3,4)), (2*b+sp.Rational(1,2), Fr(5,6))]:
        root, = sp.solve(1-b-f, b)
        need(0 < root < sp.Rational(1,2) and f.subs(b,root) == target, "torus crossing")
    # Residue equations in the two critical quadratic towers (all tests are symbolic).
    need(sp.cancel((64*T*(-4*a/3)/h**4)/(256*T/h**4)) == -a/3, "second residue")
    u, L = sp.symbols("u L")
    need(sp.expand((1+2*u)**2 - 1 - 4*(u*u+u)) == 0, "Artin-Schreier residue")
    need(sp.expand((1+L)**2 - D - (L**2+2*L+1-D)) == 0, "cluster translate")
    # Rates on the valuation bases used for the lower bound. A residual simple
    # pole rules out a square (or an Artin-Schreier coboundary at k=3).
    vt, vh, vz = Fr(1,2), Fr(17,8), Fr(9,4)
    vs = min(2, 1+vt, vz)
    rates = [vs-vt, 1+vt+vs-vh, min(1+vh, Fr(9,2), 1+vz)-vz]
    need(rates == [1, Fr(7,8), Fr(7,8)], "quartic lower basis")
    for beta, vc in [(Fr(1,4),2),(Fr(1,6),1)]:
        vj = 1+2*beta
        vw = Fr(min(vj,vc))/2
        need(vw == 3*beta and 2*vw < 1+vw and
             1-beta == vj-vw, "quadratic residue and both lower rates")
    need(2*Fr(3,2) == 3 < 2+Fr(3,2) and
         2 < 1+3-Fr(3,2), "ramified quadratic over Artin-Schreier residue")
    need(2*(1+Fr(1,2)-Fr(3,2)) == 0 and 1 < Fr(3,2),
         "quadratic residue over x-Gauss")
    return {"k1":[[17,8],[9,4],[7,8]], "k2":[[1,4],[1,6]],
            "k3_lower":["v(H)=2","v(x)=3/2"], "upper":["T,h,z","x,t,t-1,x/2-1","three roots"]}


def lattices():
    X,Y,a1,a2,a3,a4 = sp.symbols("X Y a1 a2 a3 a4")
    dx = 2*Y+a1*X+a3
    dy = 3*X**2+2*a2*X+a4-a1*Y
    def delta(f):
        return sp.diff(f,X)*dx + sp.diff(f,Y)*dy
    need(sp.expand(delta(dx)-a1*dx-2*dy) == 0, "first ordinary witness")
    need(sp.expand(delta(dy)+a1*dy-(6*X+2*a2)*dx) == 0, "second ordinary witness")
    for m in range(33):
        poles = [2*i for i in range(m//2+1)] + [2*i+3 for i in range((m-3)//2+1)]
        need(sorted(poles) == [i for i in range(m+1) if i != 1], "pointed basis")
    for a,b in [(7,8),(3,4),(5,6),(1,1)]:
        first = [math.ceil(Fr(m*a,b)) for m in range(2*b+1)]
        need(all(e*b >= m*a > (e-1)*b for m,e in enumerate(first)), "sharp integral thresholds")
    return {"ordinary_rates":"a1+2R,-a1+(6X+2a2)/R", "marked_poles":"0,2,...,m",
            "scalar_periods":[8,4,6,1]}


def tree():
    from webui_audit_w6_01_04_carbon_check import velu_two_isogenies_q, weierstrass_invariants
    out = []
    for k in range(3, 10):
        A = 2**k
        F = tuple(map(Fr, (1, A*A//4, 0, A*A//16, 0)))
        G = tuple(map(Fr, (1, -A*A//8, 0, A**4//256, 0)))
        inv = weierstrass_invariants
        need(inv(F)[5] == Fr(A**4*(A*A-1)**2,256) and
             inv(G)[5] == -Fr(A**8*(A*A-1),2**16), "minimal discriminants")
        gb2, gb4, *_ = inv(G)
        need(gb2**2 - 32*gb4 == 1-A*A < 0, "upper leaf")
        need((1-A*A) % 8 == 1 and (A-1)**2 < A*A-1 < A*A, "global versus local leaf")
        queue, seen = deque([F]), {}
        while queue:
            model = queue.popleft()
            j = inv(model)[-1]
            if j in seen:
                continue
            adj = velu_two_isogenies_q(model)
            seen[j] = [inv(target)[-1] for target in adj]
            queue.extend(adj)
            need(len(seen) <= 8, "unexpected tree")
        e = {j: v2(j.denominator)-v2(j.numerator) for j in seen}
        need(all(j in seen[j1] and (e[j1]==2*e[j] or 2*e[j1]==e[j])
                 for j, adj in seen.items() for j1 in adj), "dual and Tate edge")
        wanted = [k-2]*2 + [2*(k-2)]*2 + [4*(k-2),8*(k-2)]
        if k % 2 == 0:
            wanted.extend([(k-2)//2]*2)
        need(sorted(e.values()) == sorted(wanted) and seen[inv(G)[-1]] == [inv(F)[-1]],
             "complete rational tree")
        out.append([k, sorted(e.values())])
    return out


def modular_degree(a, b, N):
    import front2_fable_check as w
    ms = w.modsym(N)
    n = int(2*ms.genus)
    stacks = [sp.zeros(0, n), sp.zeros(0, n)]
    primes = []
    for p in sp.primerange(3, 2*int(w.psi(N))+2):
        if N % p == 0:
            continue
        primes.append(p)
        cols = ms.hecke(p)
        ap = w.ap_weierstrass((0,b-a,0,-a*b,0),p)
        op = sp.Matrix(n, n, lambda i,j: cols[j].get(i,0)) - ap*sp.eye(n)
        stacks = [stack.col_join(T) for stack,T in zip(stacks,(op,op.T))]
        kernels = [stack.nullspace() for stack in stacks]
        if all(len(K) == 2 for K in kernels):
            break
    bases = []
    for K in kernels:
        need(len(K) == 2, "Hecke cut did not isolate newform")
        cols = []
        for col in K:
            den = sp.ilcm(*[e.q for e in col])
            cols.append({i:int(v*den) for i,v in enumerate(col) if v})
        v, w_, _ = w.saturate2(*cols)
        basis = sp.Matrix(n, 2, lambda i,j: (v,w_)[j].get(i,0))
        need(math.gcd(*(int(basis[i,0]*basis[j,1]-basis[i,1]*basis[j,0])
                        for i,j in itertools.combinations(range(n),2))) == 1, "primitive basis")
        bases.append(basis)
    M = bases[1].T * bases[0]
    m = math.gcd(*map(int,M))
    need(abs(M.det()) == m*m, "polarization index")
    return [a,b,N,primes,list(map(int,M)),m]


def collisions():
    import front2_fable_check as w
    from fable_audit_w12_p04_p16_check import tate
    cases = [(1,1,32,1),(2,1,96,4),(1,3,24,1),(4,1,40,2),(8,1,24,1),(1,7,56,2),
             (3,1,48,2),(1,4,80,4),(1,8,48,2),(7,1,112,4)]
    rows = []
    for a,b,N,m in cases:
        data = tate((0,b-a,0,-a*b,0), 2)
        need(2**data["f"] * w.rad((a*b*(a+b)) >> v2(a*b*(a+b))) == N, "wild conductor")
        row = modular_degree(a,b,N)
        need(row[-1] == m, "additive modular degree")
        rows.append(row)
    X = sp.Symbol("X")
    need(sp.expand((X*(X**2-10*X+9)).subs(X,X+1)-X*(X+1)*(X-8)) == 0, "level 24 isogeny")
    return rows


def brandt():
    import front2_fable_check as w
    path = CHECKS / INPUTS[2]
    assign, = [n for n in ast.parse(path.read_text()).body if isinstance(n,ast.Assign) and
               isinstance(n.targets[0],ast.Name) and n.targets[0].id == "EXPECTED_W4_01_BRANDT"]
    table = ast.literal_eval(assign.value)
    rows = []
    for k in range(3,10):
        N,V,c,U,_,g,_,_,m,_ = table[(f"k={k}",2)]
        need(N == 2*w.rad(2**(2*k)-1) and m*g*g == c*U and
             (k-2)*U <= 128*m and m <= 8*(k-2)*U, "global comparison")
        rows.append([k,N,V,c,U,g,m,v2(m)])
    pairs = []
    for suffix,triple in [("o",(1507,32,1539)),("r",(11,2592,2603))]:
        A,B,_ = w.frey(*triple)
        M = w.frey_minimal(A,B)
        N,V,c,U,_,g,_,_,m,_ = table[(f"171798{suffix}",2)]
        need(w.frey_conductor(A,B)[0] == N and v2(w.w_invariants(*M)[2]) == 2 and
             w.ap_weierstrass(M,2) == -1 and (c,g,V) == (4,1,11040) and c*U == m, "matched pair")
        pairs.append([U,m,v2(U),v2(m)])
    need(pairs[0][2] != pairs[1][2], "dyadic eigenline separation")
    return {"W4_rows":rows, "matched":pairs}


def brandt_line(label):
    """Recover a primitive Brandt eigenvector with a finite-field rank certificate."""
    import front2_fable_check as w
    from webui_audit_w6_01_04_carbon_check import PureHurwitzBrandt, apply_dests_int, nullvec_1d_mod_prime
    if isinstance(label,int):
        a = 2**label
        triple = (a*a-1,1,a*a)
    else:
        triple = {"o":(1507,32,1539),"r":(11,2592,2603)}[label]
    A,B,_ = w.frey(*triple)
    model = w.frey_minimal(A,B)
    N,_ = w.frey_conductor(A,B)
    bm = PureHurwitzBrandt(N//2)
    bad = [2,*bm.qs]
    actions = [(w.ap_weierstrass(model,p)*(1 if p == 2 else -1),bm.atkin_lehner_perm(p))
               for p in bad]
    orbits, visited = [], set()
    for root in range(bm.V):
        if root in visited:
            continue
        signs = {root:1}
        todo = [root]
        conflict = False
        while todo:
            u = todo.pop()
            for eps,perm in actions:
                v,sgn = perm[u],eps*signs[u]
                if v in signs:
                    conflict |= signs[v] != sgn
                else:
                    signs[v] = sgn
                    todo.append(v)
        visited.update(signs)
        if not conflict:
            orbits.append(signs)
    index = {u:(j,s) for j,orb in enumerate(orbits) for u,s in orb.items()}
    r = len(orbits)
    P = 1000003
    M = [[0]*r for _ in range(r)]
    good = [int(q) for q in sp.primerange(3,60) if N%q][:5]
    for power,p in enumerate(good,1):
        c = pow(104729,power,P)
        adj = bm.hecke_col_dests(p)
        ap = w.ap_weierstrass(model,p)
        for i,orb in enumerate(orbits):
            v = next(iter(orb))
            M[i][i] -= c*ap
            for u in adj[v]:
                if u in index:
                    j,sgn = index[u]
                    M[i][j] += c*sgn*bm.w[u]*pow(bm.w[v],-1,P)
    sol = nullvec_1d_mod_prime(M,P)
    nu = [0]*bm.V
    for u,(j,sgn) in index.items():
        nu[u] = sgn*sol[j]
    need(sum(nu) == 0 and math.gcd(*nu) == 1, "primitive degree-zero eigenvector")
    for p in good+bad:
        al = w.ap_weierstrass(model,p)
        need(apply_dests_int(bm.hecke_col_dests(p),nu) == [al*x for x in nu], "full Hecke action")
    weighted = [weight*x for weight,x in zip(bm.w,nu)]
    U = sum(a*b for a,b in zip(nu,weighted))
    g = math.gcd(*(x-weighted[0] for x in weighted))
    record = brandt()
    if isinstance(label,int):
        row = record["W4_rows"][label-3]
        need((N,bm.V,U,g) == (row[1],row[2],row[4],row[5]), "recorded dyadic eigenline")
    else:
        need(U == record["matched"][int(label == "r")][0] and (bm.V,g)==(11040,1),
             "matched eigenline")
    return dict(level=N, vertices=bm.V, good=good, signed_dimension=r, rank=r-1,
                norm=U, pairing_content=g, vector_sha=sha(canonical(nu)))


def hecke510(cutoff):
    """Embed the matrix algebra faithfully in its rational and real quadratic fields.
    Compute the actual Z-subring there by iterated column Hermite normal form."""
    from webui_audit_w6_01_04_carbon_check import PureHurwitzBrandt, ap_dyadic_frey
    bm = PureHurwitzBrandt(255)
    n = bm.V - 1
    Bs = {}
    for q in sp.primerange(7, max(38, cutoff+1)):
        if 510 % q:
            M = sp.Matrix(bm.good_hecke_dense(q))
            Bs[q] = M[1:,1:] - M[1:,:1]*sp.ones(1,n)
    # One element separates the systems of eigencharacters; check this on every block.
    sep = {q:i for q,i in zip((7,11,13,19,23,29,31,37),(1,3,7,17,31,43,61,89))}
    H = sum((coef*Bs[q] for q,coef in sep.items()),sp.zeros(n))
    ev = sum(coef*ap_dyadic_frey(4,q) for q,coef in sep.items())
    blocks = []
    allV = []
    gens = {q:[] for q in Bs if q <= cutoff}
    target, unit = [], []
    for f, mult in H.charpoly().as_poly().factor_list()[1]:
        coeff = f.all_coeffs()
        d = f.degree()
        need(d in (1,2), "Hecke field degree")
        S = H + coeff[1]*sp.eye(n)
        if d == 2:
            S = S*H + coeff[2]*sp.eye(n)
        V = sp.Matrix.hstack(*S.nullspace())
        need(V.cols == mult*d, "semisimple spectral block")
        allV.append(V)
        idx = next(i for i in range(n) if V[i,0])
        selected = d == 1 and -coeff[1] == ev
        if selected:
            need(V.cols == 1, "multiplicity of Frey line")
            # X uses e_i-e_0, hence Gram I+11^T. Orthogonal projection.
            form = sp.eye(n) + sp.ones(n,n)
            projector = V * (V.T*form) / (V.T*form*V)[0]
            end_den = math.lcm(*(int(e.q) for e in projector))
            need(end_den == 8 and projector*projector == projector, "endomorphism denominator")
        if d == 1:
            unit.append(1)
            target.append(int(selected))
            for q in gens:
                W = Bs[q]*V
                a = W[idx,0]/V[idx,0]
                need(a.is_Integer and W == a*V, "rational character")
                gens[q].append(sp.Matrix([[a]]))
            continue
        # theta=(1+sqrt(D))/2 for D=1 mod 4; otherwise theta=sqrt(D).
        disc = int(coeff[1]**2-4*coeff[2])
        D = math.prod(p for p,e in sp.factorint(disc).items() if e % 2)
        scale = math.isqrt(disc//D)
        sqrtV = (2*H*V + coeff[1]*V)/scale
        TV = (V+sqrtV)/2 if D % 4 == 1 else sqrtV
        tr, norm = (1,(1-D)//4) if D % 4 == 1 else (0,-D)
        C = V[:,0].row_join(TV[:,0])
        inds = C.T.rref()[1]
        inv = C[list(inds),:].inv()
        unit.extend([1,0])
        target.extend([0,0])
        for q in gens:
            W = Bs[q]*V
            a,b = inv * W[list(inds),0]
            need(a.is_Integer and b.is_Integer and W == a*V+b*TV, "quadratic character")
            gens[q].append(sp.Matrix([[a,-norm*b],[b,a+tr*b]]))
        blocks.append(D)
    need(sp.Matrix.hstack(*allV).rank() == n and sum(target) == 1, "faithful product")
    generators = [sp.diag(*blocks_) for blocks_ in gens.values()]
    L = sp.Matrix(unit)
    while True:
        candidates = sp.Matrix.hstack(L, *(g*L for g in generators))
        # A multiple of the determinant speeds HNF after full rank is reached.
        det = abs(L.det()) if L.is_square else None
        enlarged = hermite_normal_form(candidates, D=det)
        if enlarged == L:
            break
        L = enlarged
    coords, free = L.gauss_jordan_solve(sp.Matrix(target))
    need(free.rows == 0 and L*coords == sp.Matrix(target), "exact Hecke membership")
    denom = math.lcm(*(int(c.q) for c in coords))
    need(denom == {13:64,19:32,37:16,73:16}[cutoff], "Hecke denominator")
    return dict(cutoff=cutoff, end=end_den, order=denom, rank=L.cols, quadratic=blocks)


def selftests():
    def reject(name, run):
        try:
            run()
        except ValueError:
            return name
        raise AssertionError(f"mutation survived: {name}")
    out = [reject("erase finite Swan", lambda: h2_case(3,t-1,1)),
           reject("admit inseparable control", lambda: h2_case(5,1,t)),
           reject("discard outside point", lambda: h2_case(7,t*(t+1),1))]
    wild = h2_case(3,t**3+t+1)
    out.append(reject("erase infinity excess", lambda: need(
        wild["size"]-2-wild["sw"]+wild["swinf"]-wild["out"] == wild["n"], "infinity")))
    out.append(reject("III slope 3/4",lambda: need(Fr(3,4) >= Fr(17,8)-Fr(5,4), "lower")))
    out.append(reject("grade eight is the eighth tensor power", lambda: need(
        math.ceil(8*additive_data(1,1)[3]) == 8*math.ceil(additive_data(1,1)[3]), "rounding")))
    out.append(reject("level 14 dyadic root", lambda: need(2*3*7 == 14, "conductor")))
    out.append(reject("local modular degree", lambda: need(
        modular_degree(1,3,24)[-1] == modular_degree(4,1,40)[-1], "collision")))
    out.append(reject("identify End and Hecke order", lambda: need(hecke510(13)["order"] == 8, "order")))
    damaged = {"data":{"denominator":63}, "sha":sha(canonical({"denominator":64}))}
    out.append(reject("corrupt checkpoint record",lambda: verify_record(damaged)))
    return out


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(",",":"), ensure_ascii=True).encode()


def verify_record(rec):
    need(sha(canonical(rec["data"])) == rec["sha"], "checkpoint record digest")


def wave1_degrees():
    """Small levels from integral homology, larger degrees from the pinned exact table."""
    import front2_fable_check as w
    source = git("show",f"{PIN}:attacks/wave-01/front2_fable.md").decode()
    recorded = {}
    for line in source.splitlines():
        if not line.startswith("| $("):
            continue
        cells = [s.strip().strip("$") for s in line.strip("|").split("|")]
        if len(cells) != 10 or not re.fullmatch(r"\([0-9, ]+\)",cells[0]):
            continue
        a,b,c = map(int,cells[0][1:-1].split(","))
        value = 1
        for factor in cells[4].split(r"\cdot"):
            base,_,power = factor.partition("^")
            value *= int(base)**int(power.strip("{}") or "1")
        recorded[(min(a,b),max(a,b),c)] = (int(cells[2]),value)
    rows = []
    for a,b,c in w.FREY_TRIPLES+w.DEEP_TRIPLES+w.BALANCED_DEEP:
        A,B,_ = w.frey(a,b,c)
        N,_ = w.frey_conductor(A,B)
        key = (min(a,b),max(a,b),c)
        if N <= 330:
            m = w.eigen_data(N,w.frey_minimal(A,B))["degree"]
            if key in recorded:
                need((N,m) == recorded[key], "Wave 1 degree overlap")
            method = "Manin"
        else:
            level,m = recorded[key]
            need(N == level, "pinned Wave 1 degree")
            method = "W1 table"
        rows.append([a,b,c,m,v2(m),method])
    return rows


STAGES = {"custody":custody, **{f"h2_{p}":lambda p=p:h2(p) for p in (3,5,7)},
          "models":local_models, "wave1":wave1_degrees, "charts":charts, "lattices":lattices, "tree":tree, "degrees":collisions,
          "brandt":brandt, **{f"line_{k}":lambda k=k:brandt_line(k) for k in (*range(3,10),"o","r")},
          **{f"hecke_{c}":lambda c=c:hecke510(c) for c in (13,19,37,73)}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=["all",*STAGES], default="all")
    parser.add_argument("--checkpoint",type=Path,default=Path.home()/".local/state/astra-wave17/lane2.json")
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--selftest",action="store_true")
    parser.add_argument("--h2-case",nargs=2,metavar=("P","COEFFS"),
                        help="evaluate a fresh H2 input, with g coefficients constant term first")
    args = parser.parse_args()
    need(not sys.flags.optimize, "run without optimized assertions")
    def timeout(signum, frame):
        raise TimeoutError("15-second stage budget")
    signal.signal(signal.SIGALRM,timeout)
    cp = args.checkpoint.resolve()
    need(cp.suffix == ".json", "checkpoint must be a JSON file")
    # Serialize stage/resume writers. Refuse unrelated files and tracked destinations.
    need(not cp.is_relative_to(ROOT) or
         subprocess.run(["git","ls-files","--error-unmatch","--",str(cp.resolve().relative_to(ROOT))],
                        cwd=ROOT,capture_output=True).returncode != 0, "tracked checkpoint")
    cp.parent.mkdir(parents=True,exist_ok=True)
    lock = os.open(cp.parent, os.O_RDONLY)
    fcntl.flock(lock,fcntl.LOCK_EX)
    ident = dict(script=sha(Path(__file__).read_bytes()), pin=PIN, seal=SEAL,
                 sympy=sp.__version__,python=sys.version.split()[0])
    state = {"identity":ident,"stages":{}}
    # Reopen custody even when reusing every mathematical stage.
    start = time.perf_counter_ns()
    signal.alarm(15)
    try:
        fresh = custody()
    finally:
        signal.alarm(0)
    custody_ns = time.perf_counter_ns()-start
    if cp.exists():
        loaded = json.loads(cp.read_text())
        need(isinstance(loaded.get("stages"),dict) and loaded.get("identity",{}).get("seal") == SEAL,
             "unrelated checkpoint")
        if args.resume:
            need(loaded["identity"] == ident, "input identity changed")
            for rec in loaded["stages"].values():
                verify_record(rec)
            state = loaded
    stages = dict(STAGES) if args.stage == "all" else {args.stage:STAGES[args.stage]}
    draw = None
    if args.h2_case:
        p = int(args.h2_case[0])
        need(p in (3,5,7), "H2 characteristic")
        cs = [int(v)%p for v in args.h2_case[1].split(",")]
        need(1 <= len(cs) <= 5 and any(cs), "H2 g must be nonzero and have degree at most four")
        while not cs[-1]:
            cs.pop()
        g = sum(c*t**i for i,c in enumerate(cs))
        draw = f"draw_{p}_" + "-".join(map(str,cs))
        stages = {draw:lambda:h2_case(p,g)}
    if args.selftest:
        stages["selftest"] = selftests
    for name, run in stages.items():
        if args.resume and name in state["stages"] and name != "custody":
            print(f"{name} RESUMED {state['stages'][name]['sha']}")
            if name == draw:
                print(canonical(state["stages"][name]["data"]).decode())
            continue
        start = time.perf_counter_ns()
        signal.alarm(15)
        try:
            data = fresh if name == "custody" else run()
        finally:
            signal.alarm(0)
        elapsed = custody_ns if name == "custody" else time.perf_counter_ns()-start
        rec = {"data":data,"sha":sha(canonical(data)),"ns":elapsed}
        state["stages"][name] = rec
        staged = cp.with_name(f"{cp.name}.{os.getpid()}.pending")
        with staged.open("x") as f:
            json.dump(state,f,sort_keys=True)
            f.flush()
            os.fsync(f.fileno())
        staged.replace(cp)
        print(f"{name} PASS {elapsed} ns {rec['sha']}",flush=True)
        if name == draw:
            print(canonical(data).decode())
    print("RESULT", sha(canonical({k:r["sha"] for k,r in sorted(state["stages"].items())})))
    os.close(lock)


if __name__ == "__main__":
    main()
