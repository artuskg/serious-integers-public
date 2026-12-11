#!/usr/bin/env python3
"""Reconstruct Frey models, modular symbols, primitive Fourier orders and periods.

Use uv run --offline --with sympy python3 -B FILE --selftest. PARI/GP 2.17+
is required. Set PARI_GP, pass --gp, put gp on PATH, or use a micromamba env.
An optional --checkpoint DIR reuses completed, versioned primitive q-expansions.
No elliptic curve database, external service or precomputed label is used.
"""

import argparse
import hashlib
import json
import math
import os
import shutil
import subprocess
import tarfile
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge_check as w17
import mpmath as mp
import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
PIN = "0d94629e85b393e7431e94fbc30f856ea9bf2246"
TAR = "attacks/wave-15r/statements_only.tar"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
HELPER = "attacks/checks/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge_check.py"
SMOOTH = [
    (1, 2400),
    (3, 125),
    (625, 2048),
    (1, 512),
    (5, 1024),
    (1, 80),
    (13, 243),
    (1, 288),
    (49, 576),
    (169, 343),
    (32, 49),
    (25, 704),
    (1, 63),
    (32, 343),
    (1, 624),
]
ADDITIVE = [(1, 4374), (1, 242), (1, 8)]
CONTROLS = [
    (5, 27),
    (1, 224),
    (32, 243),
    (9, 16),
    (17, 64),
    (1, 48),
    (81, 544),
    (81, 175),
]
CONFIG = {}
mp.mp.dps = 60


def insist(condition, why):
    if not condition:
        raise ValueError(why)


def blob(path):
    return subprocess.check_output(["git", "show", f"{PIN}:{path}"], cwd=ROOT)


def custody():
    data = (ROOT / TAR).read_bytes()
    insist(
        hashlib.sha256(data).hexdigest() == TAR_SHA and len(data) == 346624,
        "archive digest",
    )
    with tarfile.open(ROOT / TAR) as source:
        members = [item for item in source if item.isfile()]
        insist(
            len(members) == 41 and len({m.name for m in members}) == 41,
            "archive inventory",
        )
        for member in members:
            name = f"statements_only/statements_only/{Path(member.name).name}"
            insist(
                source.extractfile(member).read()
                == blob(name)
                == (ROOT / name).read_bytes(),
                f"archive member {member.name}",
            )
    insist((ROOT / HELPER).read_bytes() == blob(HELPER), "pinned Brandt implementation")


def executable(explicit):
    if explicit or os.getenv("PARI_GP"):
        return explicit or os.environ["PARI_GP"]
    found = shutil.which("gp")
    if found:
        return found
    if shutil.which("micromamba"):
        envs = json.loads(
            subprocess.check_output(["micromamba", "env", "list", "--json"])
        )
        for env in sorted(envs["envs"]):
            path = Path(env) / "bin" / "gp"
            if path.is_file():
                return str(path)
    raise RuntimeError("PARI/GP is required; pass --gp or set PARI_GP")


def gp(program):
    # GP can recover from top-level errors and still exit successfully.
    run = subprocess.run(
        [CONFIG["gp"], "-fq", "-s", "96M"],
        text=True,
        check=False,
        capture_output=True,
        input="default(parisizemax,2500000000);\ndefault(nbthreads,1);\ndefault(threadsizemax,256000000);\ndefault(realprecision,68);\n"
        + program
        + "\nquit;\n",
    )
    errors = [
        s
        for s in run.stderr.splitlines()
        if s.strip()
        and "Warning:" not in s
        and not s.strip().startswith("increasing stack size to ")
    ]
    if run.returncode or errors:
        raise ArithmeticError("PARI calculation failed: " + "\n".join(errors)[-1600:])
    return json.loads(run.stdout.strip())


def divisors(n):
    return list(map(int, sp.divisors(n)))


def primes(n):
    return list(map(int, sp.factorint(n)))


def sturm(n):
    return int(n * math.prod(Fraction(p + 1, p) for p in primes(n)) // 6)


def raw_equation(a, b):
    c = a + b
    for x, y in (
        (a, b),
        (b, a),
        (-a, c),
        (c, -a),
        (-b, c),
        (c, -b),
        (-c, a),
        (a, -c),
        (-c, b),
        (b, -c),
        (-a, -b),
        (-b, -a),
    ):
        if y % 2 == 0 and x % 4 == 3:
            return [0, y - x, 0, -x * y, 0]
    raise ValueError("no oriented Frey equation")


def invariants(W):
    a1, a2, a3, a4, a6 = W
    b2, b4, b6 = a1 * a1 + 4 * a2, a1 * a3 + 2 * a4, a3 * a3 + 4 * a6
    b8 = (b2 * b6 - b4 * b4) // 4
    return (
        b2 * b2 - 24 * b4,
        -(b2**3) + 36 * b2 * b4 - 216 * b6,
        -b2 * b2 * b8 - 8 * b4**3 - 27 * b6 * b6 + 9 * b2 * b4 * b6,
    )


def valuation(n, p):
    n = abs(int(n))
    insist(n > 0, "valuation at zero")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def drop(W):
    c4, _, D = invariants(W)
    return math.gcd(abs(D), abs(c4) ** 3)


def infer_conductor(a, b, geo):
    c = a + b
    assert 0 < a < b and math.gcd(a, b) == 1
    rad = math.prod(primes(a * b * c))
    k = valuation(a * b * c, 2)
    W, _O, change, local, _, _, _, _, _, _ = geo
    raw = raw_equation(a, b)
    c4, c6, D = invariants(W)
    insist(
        invariants(raw)
        == (c4 * change[0] ** 4, c6 * change[0] ** 6, D * change[0] ** 12),
        "minimal change of variables",
    )
    insist(16 * (a * b * c) ** 2 == D * change[0] ** 12, "Frey discriminant")
    u, r, s, t = change
    A1, A2, A3, A4, A6 = raw
    transformed = [
        A1 + 2 * s,
        A2 - s * A1 + 3 * r - s * s,
        A3 + r * A1 + 2 * t,
        A4 - s * A3 + 2 * r * A2 - (t + r * s) * A1 + 3 * r * r - 2 * s * t,
        A6 + r * A4 + r * r * A2 + r**3 - t * A3 - r * t * A1 - t * t,
    ]
    insist(
        transformed == [z * u**i for z, i in zip(W, (1, 2, 3, 4, 6))], "model identity"
    )
    N = math.prod(p**f for p, f, kod, cp in local)
    if k >= 4:
        insist(
            u == 2 and D == (a * b * c) ** 2 // 256 and math.gcd(c4, D) == 1,
            "semistable model",
        )
        insist(N == rad // (2 if k == 4 else 1), "squarefree level")
        for p, f, kod, cp in local:
            n = valuation(D, p)
            expected = n if w17.ap_weierstrass(W, p) == 1 else math.gcd(n, 2)
            insist((f, kod, cp) == (1, n + 4, expected), "Tate components")
    else:
        # These three rows have a p-minimal raw model at 2 and additive reduction.
        indicated = {(1, 4374): (5, 3), (1, 242): (5, 3), (1, 8): (3, -3)}
        insist(u == 1 and tuple(local[0][1:3]) == indicated[a, b], "dyadic Tate type")
        insist(N == rad // 2 * 2 ** indicated[a, b][0], "additive level")
    return N, rad


GEOMETRY = r"""
geometry(W) = {
  my(raw=ellinit(W), change, E=ellminimalmodel(raw,&change), G=ellglobalred(E));
  my(N=G[1],P=G[4][,1],loc=vector(#P,i,[P[i],G[4][i,2],G[5][i][2],G[5][i][4]]));
  my(iso=ellisomat(E,,1), curves,smith,ms);[curves,smith]=ellweilcurve(iso,&ms);
  my(ids=select(i->smith[i][1]==smith[i][2],[1..#smith]));
  if(#ids!=1,error("ambiguous optimal quotient"));
  my(i=ids[1], O=curves[i], L=mslattice(ms[1],ms[2][i][3]), C=mspetersson(ms[1],L));
  my(m=abs(C[1,2]), man=smith[i][1]);
  if(C+C~!=0 || m!=ellmoddegree(O)*man^2,error("intersection degree"));
  my(S=lfunsympow(O,2), U=1);
  for(k=1,#P,if(G[4][k,2]>1,U*=subst(lfuneuler(S,P[k]),'x,1/P[k]^2)));
  my(w=ellperiods(O),tau=w[1]/w[2], cert=vector(#smith,j,[curves[j][1..5],apply(z->Str(z),smith[j]),iso[2][1,j]]));
  [E[1..5],O[1..5],change,loc,cert,m,man,Str(U),
   [Str(O.area),Str(real(tau)),Str(imag(tau)),Str(lfun(S,2)),Str(E.area)],
   [#L[,1],vecextract(ellan(E,mfsturm([N,2])),[1..mfsturm([N,2])])]]
};
"""


def geometry(a, b):
    return gp(GEOMETRY + f"\nprint(geometry({raw_equation(a, b)}));")


ORBIT_CODE = r"""
orbits(d,b) = {
  my(S=mfinit([d,2],0),k=mfdim(S));if(!k,return([]));
  my(F,H);[F,H]=mfsplit(S);my(M=mfcoefs(S,b)[2..b+1,]*F);
  vector(#H,i,my(h=H[i],deg=poldegree(h),v=M[,i]);
    my(rows=vector(deg,j,my(w=vector(b,n,polcoef(lift(v[n]),j-1)),den=denominator(w));[den,den*w]));
    [Vecrev(Vec(h)),rows])
};
"""


@lru_cache(None)
def orbits(d):
    limit = CONFIG["bounds"][d]
    key = hashlib.sha256(
        (ORBIT_CODE + str(CONFIG["version"]) + str((d, limit))).encode()
    ).hexdigest()
    cache = CONFIG.get("cache")
    path = cache / f"{d}-{key[:16]}.json" if cache else None
    if path and path.exists():
        wrapped = json.loads(path.read_text())
        data = wrapped["data"]
        insist(
            hashlib.sha256(json.dumps(data).encode()).hexdigest() == wrapped["sha"],
            "checkpoint digest",
        )
    else:
        data = gp(ORBIT_CODE + f"\nprint(orbits({d},{limit}));")
        if path:
            content = {
                "sha": hashlib.sha256(json.dumps(data).encode()).hexdigest(),
                "data": data,
            }
            staging = path.with_suffix(f".{os.getpid()}.partial")
            staging.write_text(json.dumps(content))
            staging.replace(path)
    output = []
    for poly, rows in data:
        k = len(poly) - 1
        assert (
            len(rows) == k and poly[-1] == 1 and all(len(w) == limit for _, w in rows)
        )
        # Newton sums of the first k powers of a root.
        traces = [k]
        for j in range(1, k):
            traces.append(
                -j * poly[k - j] - sum(poly[k - i] * traces[j - i] for i in range(1, j))
            )
        trace = tuple(
            sum(Fraction(z * w[n], den) for z, (den, w) in zip(traces, rows))
            for n in range(sturm(d))
        )
        insist(all(x.denominator == 1 for x in trace), "integral Galois traces")
        output.append((tuple(poly), rows, tuple(map(int, trace))))
    output.sort(key=lambda o: (len(o[0]), o[2]))
    insist(
        len({(len(p), t) for p, r, t in output}) == len(output),
        "separating orbit identifiers",
    )
    return output


def root_residue(poly, rows, tests, ell):
    # Each test (n,t) asks whether a_n equals integer t. All are tested at the SAME prime.
    if not tests:
        return True
    if len(poly) == 2:
        den, v = rows[0]
        return all((v[n - 1] // den - t) % ell == 0 for n, t in tests)

    def elt(n, t):
        cs = [Fraction(v[n - 1], den) for den, v in rows]
        cs[0] -= t
        return cs

    values = []
    for n, t in tests:
        cs = elt(n, t)
        if not any(cs[1:]):
            if cs[0].denominator != 1 or int(cs[0]) % ell:
                return False
        else:
            values.append("Polrev([" + ",".join(map(str, cs)) + "],y)")
    if not values:
        return True
    return bool(
        gp(
            "f=Polrev("
            + str(list(poly))
            + ",y);K=nfinit(f);"
            + f"P=idealprimedec(K,{ell});elts=["
            + ",".join(values)
            + "];"
            + "print(sum(i=1,#P,my(pr=nfmodprinit(K,P[i]));"
            "vecprod(apply(z->nfmodpr(K,z,pr)==0,elts)))>0);"
        )
    )


def partners(N, coeffs, ell):
    same = []
    lower = []
    for d in divisors(N):
        for index, (poly, rows, _) in enumerate(orbits(d), 1):
            if d == N and len(poly) == 2 and rows[0][1][: len(coeffs)] == coeffs:
                continue
            tests = [
                (p, coeffs[p - 1]) for p in sp.primerange(2, len(coeffs) + 1) if N % p
            ]
            impossible = False
            for p in primes(N):
                n = valuation(N, p)
                t = valuation(d, p)
                eigen = coeffs[p - 1] if p <= len(coeffs) else None
                if eigen is None:
                    # At tiny levels the sole missing bad prime is larger than Sturm.
                    eigen = CONFIG["bad"][p]
                if n == t:
                    if p > len(rows[0][1]):
                        # Matching coefficients through Sturm suffice at equal local exponent.
                        continue
                    tests.append((p, eigen))
                elif t:
                    if eigen % ell:
                        tests.append((p, eigen))
                elif n == 1 or eigen % ell:
                    if eigen % ell:
                        tests.append((p, (eigen + p * pow(eigen, -1, ell)) % ell))
                    elif p % ell:
                        impossible = True
            if not impossible and root_residue(poly, rows, tests, ell):
                (same if d == N else lower).append(f"{d}/{index}")
    return same, lower


def column_order(matrix, target, newrank, level, degree):
    def gp_matrix(rows):
        return "Mat([" + ",".join(str(row) for row in rows) + "]~)"

    # Standard integral Hecke/Fourier pairing. ARS gives every good valuation of r.
    program = (
        "M="
        + gp_matrix(matrix)
        + ";v=vectorv(matsize(M)[1],i,i=="
        + str(target + 1)
        + ");"
    )
    program += f"k={newrank};H=mathnf(M[1..k,]);rn=denominator(matsolve(H,v[1..k]));"
    if level <= 390:
        program += "F=mathnf(M);r=denominator(matsolve(F,v));print([rn,r]);"
    else:
        # ARS restricts the support. Compute the actual HNF at every candidate
        # prime, including all odd ones, independently of the cup-product depth.
        support = sorted(
            set(primes(degree)) | {p for p in primes(level) if level % (p * p) == 0}
        )
        moduli = [p ** (valuation(degree, p) + 3) for p in support]
        program += (
            f"P={support};moduli={moduli};r=1;"
            "for(k=1,#P,p=P[k];D=moduli[k];F=mathnfmodid(M,D);"
            "while(1,H=mathnfmodid(M,p*D);if(F==H,break);D*=p;F=H);"
            "z=v;forstep(i=#z,1,-1,z[i]/=F[i,i];for(j=1,i-1,z[j]-=F[j,i]*z[i]));"
            "r*=denominator(z));print([rn,r]);"
        )
    rn, r = gp(program)
    insist(
        r % rn == 0
        and r % degree == 0
        and all(level % (p * p) == 0 for p in primes(r // degree)),
        "Fourier order and ARS",
    )
    return r, rn


def fourier(N, geo):
    B = sturm(N)
    cf = geo[-1][1]
    insist(len(cf) == B, "Sturm length")
    matrix = []
    target = None
    newrank = 0
    for d in [N] + [d for d in divisors(N) if d < N]:
        for index, (poly, rows, tr) in enumerate(orbits(d), 1):
            if d == N and len(rows) == 1 and rows[0][1][:B] == cf:
                insist(
                    target is None and rows[0][0] == 1, "rational line identification"
                )
                target = len(matrix)
                orbit = f"{N}/{index}"
            for den, v in rows:
                for t in divisors(N // d):
                    matrix.append(
                        [v[n // t - 1] if n % t == 0 else 0 for n in range(1, B + 1)]
                    )
        if d == N:
            newrank = len(matrix)
    genus = int(w17.genus_X0(N)[0])
    insist(
        target is not None and len(matrix) == genus, "complete primitive-old dimension"
    )
    degree = geo[5]
    r, rn = column_order(matrix, target, newrank, N, degree)
    CONFIG["bad"] = {p: w17.ap_weierstrass(geo[0], p) for p in primes(N)}
    witness = {p: partners(N, cf, p) for p in primes(degree) if p > 2}
    for p, (same, low) in witness.items():
        insist(bool(same) == (rn % p == 0), "new congruence support")
        insist(r // rn % p != 0 or low, "old congruence support")
    return r, rn, orbit, witness, genus, newrank


def period_bridge(a, b, N, geo):
    W, O, change, _local, cl, m, cF, localL, approx, _ = geo
    A, x, y, L, AF = map(mp.mpf, approx)
    localL = Fraction(localL)
    insist(cl[0][0] == W and cl[0][2] == 1, "first isogeny representative")
    ratio = math.prod(map(Fraction, cl[0][1])) / (cF * cF)
    areaF = (
        4
        * change[0] ** 2
        * mp.ellipk(mp.mpf(a) / (a + b))
        * mp.ellipk(mp.mpf(b) / (a + b))
        / (a + b)
    )
    areaO = areaF * ratio.numerator / ratio.denominator
    q = mp.exp(2 * mp.pi * mp.j * mp.mpc(x, y))
    deltaMod = q * mp.qp(q, q) ** 24
    arc = mp.log((2 * mp.pi) ** 2 * y * abs(deltaMod) ** (mp.mpf(1) / 6))
    D = abs(invariants(O)[2])
    J = drop(O)
    h = -mp.log(A) / 2 - mp.log(J) / 12
    etaH = (mp.log(D) - mp.log(J)) / 12 - arc / 2
    bridge = m * A * 2 * mp.pi * localL.numerator / (cF * cF * N * localL.denominator)
    # Independently evaluated symmetric square, Frey AGM with isogeny index,
    # and modular discriminant q-product with the optimal normalized period ratio.
    insist(
        max(
            abs(mp.log(AF / areaF)),
            abs(mp.log(A / areaO)),
            abs(h - etaH),
            abs(mp.log(bridge / L)),
            abs(
                mp.log(m)
                - (
                    2 * h
                    + mp.log(J) / 6
                    + mp.log(cF * cF * N * L / (2 * mp.pi))
                    - mp.log(localL.numerator)
                    + mp.log(localL.denominator)
                )
            ),
        )
        < mp.mpf("1e-46"),
        "independent archimedean bridge",
    )
    return [
        mp.nstr(z, 16) for z in (A, L, h, -mp.log(AF) / 2 - mp.log(drop(W)) / 12)
    ], J


def absolute_new(N, W, rank):
    """Pair the primitive Frey symbol with the saturated absolute trace kernel."""
    import heapq

    high = w17.modsym(N)
    matrices = []

    def path_value(lift):
        a, b, c, d = lift
        j = len(matrices)
        matrices.append(
            "["
            + (
                ",".join(
                    "oo" if den == 0 else str(Fraction(num, den))
                    for num, den in ((b, d), (a, c))
                )
            )
            + "]"
        )
        return {j: 1}

    cycles = []
    memo = {}
    for g in high.hgens:
        edges = [high._on_gen(h, path_value, memo) for h in [g, *high.treecomb[g]]]
        cycles.append(
            w17.vec_comb(edges, [1, *(-i for i in high.treecomb[g].values())])
        )
    program = (
        "E=ellinit("
        + str(W)
        + ");[M,x]=msfromell(E);F=mslattice(M,x[3]);"
        + "P=["
        + ",".join(matrices)
        + "];print(vector(#P,i,apply(z->Str(z),mseval(M,F,P[i]))));"
    )
    values = [[Fraction(x) for x in row] for row in gp(program)]
    Q = [
        [sum(v * values[i][j] for i, v in cycle.items()) for cycle in cycles]
        for j in range(2)
    ]
    assert all(v.denominator == 1 for row in Q for v in row)
    Q = [{i: int(v) for i, v in enumerate(row) if v} for row in Q]
    n = len(cycles)
    assert w17.smith_pair(w17.from_rows(Q, n)) == (1, 1)
    eq = [row for _, _, block in w17.degeneracy_blocks(high) for row in block if row]
    nr = len(eq)
    eq += Q
    inc = [set() for _ in range(n)]
    for i, row in enumerate(eq):
        for j in row:
            inc[j].add(i)
    todo = [(len(row), i) for i, row in enumerate(eq[:nr])]
    heapq.heapify(todo)
    left = set(range(n))
    while todo:
        size, i = heapq.heappop(todo)
        row = eq[i]
        if not row or size != len(row):
            continue
        g = math.gcd(*row.values())
        if g > 1:
            row = {j: v // g for j, v in row.items()}
            eq[i] = row
        candidates = [j for j, v in row.items() if abs(v) == 1]
        if not candidates or size > 50:
            continue
        j = min(candidates, key=lambda t: (len(inc[t]), t))
        left.remove(j)
        coeff = row[j]
        for k in list(inc[j] - {i}):
            rhs = eq[k]
            scale = -rhs[j] * coeff
            for col, v in row.items():
                new = rhs.get(col, 0) + scale * v
                if new:
                    if col not in rhs:
                        inc[col].add(k)
                    rhs[col] = new
                elif col in rhs:
                    del rhs[col]
                    inc[col].remove(k)
            if k < nr and rhs:
                heapq.heappush(todo, (len(rhs), k))
        for col in row:
            inc[col].remove(i)
        eq[i] = {}
    cols = sorted(left)
    rem = sorted((r for r in eq[:nr] if r), key=len)

    def matrix(rows):
        return (
            "Mat([" + ",".join(str([r.get(j, 0) for j in cols]) for r in rows) + "]~)"
        )

    # matker returns a rational chart. The HNF of its transposed rows dualizes
    # to the primitive integral kernel, without an LLL basis transition.
    if rem:
        program = (
            "T=" + matrix(rem) + ";B=matker(T);B*=denominator(B);H=mathnf(B~);"
            'K=B/(H~);if(denominator(K)!=1 || T*K!=0,error("saturation"));'
        )
    else:
        program = f"K=matid({len(cols)});"
    result = gp(
        program + "Q=" + matrix(eq[nr:]) + ";print([matsize(K)[2],Vec(matsnf(Q*K))]);"
    )
    assert result[0] == 2 * rank
    return list(reversed(result[1]))


def certify_optimal(geo):
    """Isolate c4 and c6 of the modular period lattice in rigorous intervals."""
    iv = mp.iv
    iv.dps = 62
    program = r"""
certpaths(E) = {
  my(N=ellglobalred(E)[1],[M,x]=msfromell(E),F=mslattice(M,x[3]));
  my(first=[],V=List(),D=N);
  while(#V<2,
    for(d=1,D,if(gcd(d,D)>1,next);
      my(a=lift(1/Mod(d,D)),v=mseval(M,F,[oo,a/D]));
      if(v==[0,0],next);
      if(!#V,first=v;listput(V,[D,a,d,Vec(v)]),
        if(first[1]*v[2]!=first[2]*v[1],listput(V,[D,a,d,Vec(v)]);break)));
    D+=N);
  [Vec(V),ellan(E,18*vecmax(apply(s->s[1],Vec(V))))]
};
"""
    paths, an = gp(program + f"\nprint(certpaths(ellinit({geo[0]})));")

    def asinterval(value):
        return iv.mpf(int(value))

    def compute_integral(D, A, d):
        base = iv.exp(-2 * iv.pi)
        root = iv.exp(-2 * iv.pi / D)
        B = len(an)
        total = iv.mpc(0)
        turn = 2 * iv.pi / D
        for r in range(1, D + 1):
            coeff = iv.mpf(0)
            for n in reversed(range(r, B + 1, D)):
                coeff = coeff * base + asinterval(an[n - 1]) / n
            if not coeff:
                continue
            z1 = iv.exp(iv.j * (turn * (A * r % D)))
            z2 = iv.exp(iv.j * (turn * ((-d * r) % D)))
            total += (z1 - z2) * coeff * (root**r)
        tail = 4 * root ** (B + 1) / (1 - root)
        radius = iv.mpf([-1, 1]) * tail
        return total + iv.mpc(radius, radius)

    z = [compute_integral(*s[:3]) for s in paths]
    (h, k), (j, l) = [s[3] for s in paths]
    det = h * l - k * j
    assert det
    v = (l * z[0] - k * z[1]) / det
    w = (-j * z[0] + h * z[1]) / det
    if (v / w).imag < 0:
        v = -v
    for _ in range(100):
        n = int(mp.nint(float((v / w).real.mid)))
        v -= n * w
        if float(abs(v / w).mid) >= 0.9999:
            break
        v, w = -w, v
    tau = v / w
    insist(tau.imag > 0.80, "reduced modular period shape")
    q = iv.exp(2 * iv.pi * iv.j * tau)
    rho = abs(q)

    def eisenstein(power, normal):
        out = iv.mpc(0)
        B = 40
        for n in range(B, 0, -1):
            out = (out + int(sp.divisor_sigma(n, power))) * q
        tail = (
            2
            * (B + 1) ** power
            * rho ** (B + 1)
            / (1 - rho * (1 + iv.mpf(1) / (B + 1)) ** power)
        )
        err = tail * iv.mpf([-1, 1])
        return 1 + normal * (out + iv.mpc(err, err))

    exact = []
    for weight, constant in ((4, 240), (6, -504)):
        inv = (2 * iv.pi / w) ** weight * eisenstein(weight - 1, constant)
        n = int(mp.nint(float(inv.real.mid)))
        insist(
            n in inv.real and abs(inv.real - n) < iv.mpf("1e-12") and 0 in inv.imag,
            "integral modular period invariant",
        )
        exact.append(n)
    matches = []
    for model, _, _ in geo[4]:
        c4, c6, _ = invariants(model)
        if c4 == 0 or exact[0] % c4:
            continue
        root, is_fourth = sp.integer_nthroot(exact[0] // c4, 4)
        if is_fourth and root > 0 and c6 * root**6 == exact[1]:
            matches.append((model, root))
    insist(matches == [(geo[1], geo[6])], "unique optimal model and Manin constant")
    return exact


def classical_and_brandt(a, b, geo):
    N, R = infer_conductor(a, b, geo)
    W, O, _, _, _, m, cF, _, _, _ = geo
    r, rn, f, partners_, g, gn = fourier(N, geo)
    if N % 2 == 0 and N % 4 != 0:
        (U, g0, h, c2), brand, _, _ = w17.brandt_new(N, W, m)
        insist(
            c2 == valuation(invariants(O)[2], 2) and math.prod(brand) == m,
            "optimal monodromy",
        )
        cert = [U, g0, h, c2]
    else:
        brand = None
        cert = None
    hom = absolute_new(N, W, gn)
    if sp.mobius(N) != 0:
        D = abs(invariants(W)[2])
        all_bad = primes(N)
        indices = [(r // rn, all_bad), (hom[0], all_bad)]
        if brand:
            indices.append((brand[1], [p for p in all_bad if p != 2]))
            insist(brand[0] <= 8 * valuation(D, 2), "component correction bound")
        for u, removed in indices:
            for ell in primes(u):
                defect = 5 if ell == 2 else int(ell == 3)
                bound = sum(defect + valuation(valuation(D, p), ell) for p in removed)
                insist(valuation(u, ell) <= bound, "collective old/new divisibility")
        insist(cF == 1, "semistable Manin constant")
    insist(
        m % hom[1] == 0 and hom[1] % hom[0] == 0 and rn % (m // hom[0]) == 0,
        "absolute Smith filtration",
    )
    exact = certify_optimal(geo)
    values, J = period_bridge(a, b, N, geo)
    return {
        "a": a,
        "b": b,
        "c": a + b,
        "N": N,
        "R": R,
        "q": math.log(a + b) / math.log(R),
        "m": m,
        "r": r,
        "u": r // rn,
        "new": rn,
        "hom": hom,
        "modular_invariants": exact,
        "brandt": brand,
        "cert": cert,
        "orbit": f,
        "partners": partners_,
        "g": g,
        "gnew": gn,
        "W": W,
        "O": O,
        "D": invariants(W)[2],
        "Dopt": invariants(O)[2],
        "J": J,
        "local": geo[3],
        "cls": geo[4],
        "area": values[0],
        "L": values[1],
        "h": values[2],
        "hF": values[3],
        "euler": geo[7],
        "man": cF,
    }


def tables(rows):
    census = sorted(rows[: len(SMOOTH) + len(ADDITIVE)], key=lambda r: -r["q"])
    control = rows[len(census) :]

    def table(header, lines):
        return "\n".join(
            [
                "| " + " | ".join(header) + " |",
                "|" + "|".join("---" for _ in header) + "|",
                *["| " + " | ".join(map(str, line)) + " |" for line in lines],
            ]
        )

    def abc(r):
        return f"{r['a']}+{r['b']}={r['c']}"

    def mult(ns):
        return " × ".join(map(str, ns))

    def odd(n):
        return n // (n & -n)

    def degree(r):
        n = r["m"]
        return f"{n} (2^{valuation(n, 2)} × {odd(n)})"

    def hom(r):
        s, t = r["hom"]
        return f"({s},{t}) × {r['m'] // s}"

    def model(W):
        return "[" + ",".join(map(str, W)) + "]"

    main = table(
        [
            "Triple",
            "Quality",
            "R",
            "N",
            "Frey orbit",
            "m (primary split)",
            "r",
            "F old × new",
            "H (s,t) × new",
            "B comp × old × new",
        ],
        [
            (
                abc(r),
                f"{r['q']:.6f}",
                r["R"],
                r["N"],
                r["orbit"],
                degree(r),
                r["r"],
                mult([r["u"], r["new"]]),
                hom(r),
                mult(r["brandt"]) if r["brandt"] else "—",
            )
            for r in census
        ],
    )
    odds = table(
        [
            "Triple",
            "Fourier odd (old, new)",
            "Homology odd (old, new)",
            "Brandt odd (comp, old, new)",
        ],
        [
            (
                abc(r),
                mult(map(odd, (r["u"], r["new"]))),
                mult(map(odd, (r["hom"][0], r["m"] // r["hom"][0]))),
                mult(map(odd, r["brandt"])) if r["brandt"] else "—",
            )
            for r in census
        ],
    )
    models = table(
        [
            "Triple",
            "Minimal Frey model",
            "Minimal optimal model",
            "degree / class size",
            "g / new dimension",
        ],
        [
            (
                abc(r),
                model(r["W"]),
                model(r["O"]),
                f"{next(c[2] for c in r['cls'] if c[0] == r['O'])} / {len(r['cls'])}",
                f"{r['g']} / {r['gnew']}",
            )
            for r in census
        ],
    )
    heights = table(
        ["Triple", "A(O)", "L(1, Sym² f)", "J(O)", "H(O)/12", "H(F)/12"],
        [(abc(r), r["area"], r["L"], r["J"], r["h"], r["hF"]) for r in census],
    )
    witnesses = [
        (r, p, s, l)
        for r in census
        for p, (s, l) in sorted(r["partners"].items(), key=lambda item: int(item[0]))
    ]
    partners_table = table(
        ["Triple", "Prime", "Other new orbits", "Lower primitive orbits"],
        [
            (abc(r), p, ", ".join(s) or "—", ", ".join(l) or "—")
            for r, p, s, l in witnesses
        ],
    )
    ids = {name for _, _, s, l in witnesses for name in s + l}
    fingerprints = []
    for name in sorted(ids, key=lambda s: tuple(map(int, s.split("/")))):
        D, k = map(int, name.split("/"))
        forms = orbits(D)
        poly, _, tr = forms[k - 1]
        j = next(
            i
            for i in range(1, len(tr) + 1)
            if all(
                index == k or entry[2][:i] != tr[:i]
                for index, entry in enumerate(forms, 1)
            )
        )
        fingerprints.append((name, len(poly) - 1, ", ".join(map(str, tr[:j]))))
    components = table(["Partner", "Degree", "Traces beginning at a₁"], fingerprints)
    controls = table(
        [
            "Additional triple",
            "Quality",
            "N",
            "Orbit",
            "m (primary split)",
            "F old × new",
            "A(O)",
            "L(1, Sym² f)",
        ],
        [
            (
                abc(r),
                f"{r['q']:.6f}",
                r["N"],
                r["orbit"],
                degree(r),
                mult([r["u"], r["new"]]),
                r["area"],
                r["L"],
            )
            for r in control
        ],
    )
    return {
        "CENSUS_TABLE": main,
        "ODD_TABLE": odds,
        "MODEL_TABLE": models,
        "HEIGHT_TABLE": heights,
        "PARTNER_TABLE": partners_table,
        "FINGER_TABLE": components,
        "CONTROL_TABLE": controls,
    }


def check_selection():
    bound = 5000
    r = [1] * (bound + 1)
    for p in sp.primerange(2, bound + 1):
        for j in range(p, bound + 1, p):
            r[j] *= p
    exact = []
    for c in range(3, bound + 1):
        for a in range(1, (c + 1) // 2):
            b = c - a
            R = r[a] * r[b] * r[c]
            if R > 780 or R >= c or math.gcd(a, b) != 1:
                continue
            product = a * b * c
            two = product & -product
            if two >= 16 and R // (2 if two == 16 else 1) <= 390 and c**20 > R**21:
                exact.append((a, b))
    insist(
        set(exact) == set(SMOOTH) and len(exact) == 15,
        "exhaustive semistable selection",
    )


def compare_published(rows):
    report = (
        ROOT / "attacks/wave-19/astra_w19_z5_high_quality_abc_congruence_anatomy.md"
    ).read_text()
    for name, t in tables(rows).items():
        insist(report.count(t) == 1, f"published table {name}")


def structural_controls(rows):
    by = {(r["a"], r["b"]): r for r in rows}
    for triple, ratio in [((81, 544), 8), ((32, 49), 4)]:
        r = by[triple]
        n = valuation(r["D"], 2)
        insist(
            valuation(r["Dopt"], 2) == ratio * n and w17.ap_weierstrass(r["O"], 2) == 1,
            "sharp split component comparison",
        )
    r = by[81, 175]
    insist(
        math.prod(z[3] for z in r["local"])
        == 512
        > sp.divisor_count(81 * 175 * 256**2)
        == 510,
        "literal divisor count",
    )
    r = by[3, 125]
    insist(
        math.prod(z[3] for z in r["local"]) == 8
        and math.prod(valuation(r["D"], z[0]) for z in r["local"]) == 72,
        "nonsplit Tamagawa",
    )
    twist = gp(
        "E=ellinit([0,-1,1,-10,-20]);T=ellminimalmodel(elltwist(E,5));"
        "S=lfunsympow(T,2);print([ellglobalred(T)[1],Str(subst(lfuneuler(S,5),x,1/25)),"
        "Str(ellmoddegree(T)*T.area*2*Pi/275),Str(lfun(S,2))]);"
    )
    insist(
        twist[:2] == [275, "25/28"]
        and abs(mp.mpf(twist[2]) * 25 / 28 - mp.mpf(twist[3])) < mp.mpf("1e-50"),
        "nontrivial primitive Euler factor",
    )
    plus = gp("E=ellinit([0,7,0,-8,0]);print(ellglobalred(E)[1]);")
    insist(plus == 48 and by[1, 8]["N"] == 24, "signed additive twist")
    # A saturated joint kernel can have index four even when each individual
    # lower divisor has index one. The Frey optimal class here equals the
    # pinned level-510 dyadic class.
    r = by[81, 544]
    M = 255
    B = w17.brandt(M)
    perms = w17.permutations(M)
    _, _, K, v = w17.brandt_new(510, r["W"], r["m"])
    beta = v.T * sp.diag(*B.w)
    g = math.gcd(*(int(z - beta[0]) for z in beta))
    for D in divisors(M)[:-1]:
        if D == 1:
            traces = [[0] * B.V]
        else:
            traces = w17.trace_maps(B, perms, D)
        rows_ = [
            {j: 1 for j, x in enumerate(phi) if x == i}
            for phi in traces
            for i in set(phi)
        ]
        Z = w17.integral_kernel(
            w17.from_rows([dict.fromkeys(range(B.V), 1), *rows_], B.V)
        )
        insist(math.gcd(*map(int, beta * Z)) == g, "single-divisor gluing at 510")
    insist(math.gcd(*map(int, beta * K)) == 4 * g, "joint gluing at 510")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--gp")
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    custody()
    CONFIG["gp"] = executable(args.gp)
    CONFIG["version"] = gp("print(Vec(version()));")
    insist(tuple(CONFIG["version"]) >= (2, 17), "PARI/GP 2.17 or later")
    CONFIG["cache"] = args.checkpoint
    if args.checkpoint:
        args.checkpoint.mkdir(exist_ok=True, parents=True)
    triples = SMOOTH + ADDITIVE + CONTROLS
    geos = {t: geometry(*t) for t in triples}
    levels = {infer_conductor(*t, G)[0] for t, G in geos.items()}
    CONFIG["bounds"] = {
        d: max(max([sturm(n), *primes(n)]) for n in levels if n % d == 0)
        for n in levels
        for d in divisors(n)
    }
    if args.checkpoint:
        (args.checkpoint / "geometry.json").write_text(json.dumps(list(geos.items())))
    results = []
    for t, G in geos.items():
        row = classical_and_brandt(*t, G)
        results.append(row)
        if args.checkpoint:
            (args.checkpoint / "rows.json").write_text(json.dumps(results, indent=1))
        if args.details:
            print(json.dumps(row, separators=(",", ":")), flush=True)
    if args.selftest:
        selftest(results, geos)
    print(
        f"PASS: {len(SMOOTH) + len(ADDITIVE)} census curves, {len(CONTROLS)} controls, "
        "41 archive members, exact modular symbols, Sturm lattices and independent periods."
    )


def selftest(rows, geos):
    insist(
        {(r["a"], r["b"]) for r in rows} == set(SMOOTH + ADDITIVE + CONTROLS),
        "census coverage",
    )
    for r in rows[: len(SMOOTH) + len(ADDITIVE)]:
        insist((r["a"] + r["b"]) ** 20 > r["R"] ** 21, "exact quality threshold")
    assert math.prod(primes(131070)) == 131070 and len(primes(131070)) == 5
    check_selection()
    structural_controls(rows)
    compare_published(rows)
    mutation_tests(rows, geos)


def mutation_tests(rows, geos):
    import copy

    def fails(call, *args):
        try:
            call(*args)
        except (ArithmeticError, AssertionError, ValueError):
            return
        raise AssertionError("mutation escaped")

    for what in (
        "area",
        "L",
        "period",
        "degree",
        "local",
        "Manin",
        "wrong optimal discriminant",
    ):
        a, b = 1, 4374
        G = copy.deepcopy(geos[a, b])
        if what == "degree":
            G[5] *= 2
        elif what == "Manin":
            G[6] *= 2
        elif what == "local":
            G[7] = "2"
        elif what == "wrong optimal discriminant":
            G[1][4] += 1
        else:
            G[8][{"area": 0, "L": 3, "period": 2}[what]] = "1.2345"
        fails(period_bridge, a, b, 3360, G)
    for field in ("u", "new", "m", "r", "hom", "brandt", "partners", "O"):
        altered = copy.deepcopy(rows)
        row = next(t for t in altered if (t["a"], t["b"]) == (1, 512))
        if field in ("u", "new", "m", "r"):
            row[field] *= 2
        elif field == "partners":
            row[field][5][1].clear()
        elif field == "O":
            row[field] = list(row["W"])
        else:
            row[field] = list(row[field])
            row[field][0] += 1
        fails(compare_published, altered)
    G = copy.deepcopy(geos[1, 80])
    G[3].append([2, 1, 6, 2])
    fails(infer_conductor, 1, 80, G)
    G = copy.deepcopy(geos[1, 8])
    G[0][1] += 1
    fails(infer_conductor, 1, 8, G)


if __name__ == "__main__":
    main()
