#!/usr/bin/env python3
"""Finite hostile tests for R4 section 1.2. Python 3.10+, no network or repository required.

python3 -B this_file.py --selftest             # standard library
python3 -B this_file.py --full --selftest      # python-flint 0.9.0 and gp 2.15
Optional --checkpoint DIR keeps versioned, hash-checked results for costly matrices.
The transcript is JSON lines. Ball outputs include outward rounding. A matrix fixture
never claims the auxiliary prime is maximal in the paper's astronomical interval.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import subprocess
from dataclasses import dataclass, replace
from fractions import Fraction as F
from itertools import product
from pathlib import Path

# Signed fundamental discriminant, auxiliary prime, number of derivative orders.
# The final block uses S=floor(M/64), still below the paper's interval.
CASES = [
    (-4, 11, 3), (-4, 19, 3), (-3, 17, 6), (-7, 19, 5), (-8, 23, 4),
    (-11, 29, 5), (-15, 29, 4), (-20, 19, 6), (-23, 19, 7), (-24, 17, 6),
    (-31, 29, 5), (-163, 59, 4), (-427, 29, 5), (-10007, 29, 6),
    (-1000003, 23, 5), (-10000019, 31, 4), (-100000007, 29, 4),
    (-1000000007, 23, 5), (5, 23, 5), (8, 19, 6), (12, 19, 4),
    (13, 31, 5), (17, 23, 4), (29, 19, 6), (10009, 31, 5),
    (-4, 131, 2), (-3, 131, 2), (8, 131, 2), (-11, 193, 3),
]


def require(flag, msg):
    if not flag:
        raise AssertionError(msg)


def emit(kind, result):
    print(json.dumps({kind: result}, sort_keys=True, separators=(",", ":")), flush=True)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def ihash(n):
    return sha(abs(n).to_bytes((abs(n).bit_length()+7)//8, "big"))


def isprime(p):
    return p >= 2 and all(p % i for i in range(2, math.isqrt(p)+1))


def radicand(D):
    d = D if D % 4 else D//4
    require(abs(D) >= 3 and (D % 4 == 1 or (D % 4 == 0 and d % 4 in (2, 3)))
            and all(d % (i*i) for i in range(2, math.isqrt(abs(d))+1)), "fundamental")
    return d


def symbol(D, p):
    if p == 2:
        return 0 if D % 2 == 0 else 1 if D % 8 in (1, 7) else -1
    t = pow(D, (p-1)//2, p)
    return -1 if t == p-1 else t


def times(x, y, d, mod=0):
    a, b = x
    c, e = y
    u, v = a*c+d*b*e, a*e+b*c
    return (u % mod, v % mod) if mod else (u, v)


def power(x, n, d, mod):
    y = (1, 0)
    while n:
        if n & 1:
            y = times(y, x, d, mod)
        x = times(x, x, d, mod)
        n //= 2
    return y


def build(D, M, S, *, order="j", jet="ordinary", wsign=-1, side=None):
    d = radicand(D)
    m = side or math.isqrt(M-1)+1
    groups = {}
    for u, v in product(range(m), range(1, m)):
        zp, wp = [(1, 0)], [(1, 0)]
        for _ in range(M-1):
            zp.append(times(zp[-1], (u, v), d))
        for _ in range(S-1):
            wp.append(times(wp[-1], (u, wsign*v), d))
        for j in range(S):
            vals = []
            for r in range(M):
                if r < j:
                    vals.extend([(0, 0)] * S)
                    continue
                f = math.perm(r, j)
                if jet == "hasse":
                    f = math.comb(r, j)
                elif jet == "power":
                    f = r**j
                for w in wp:
                    a, b = times(zp[r-j], w, d)
                    vals.append((a*f, b*f))
            groups[(j, u, v) if order == "j" else (u, v, j)] = tuple(zip(*vals))
    return [list(r) for k in sorted(groups) for r in groups[k]]


def pivots(rows, p):
    # First-nonzero row swaps, matching the C10 choice. No copied verifier code.
    mat = [[v % p for v in row] for row in rows]
    ids = list(range(len(mat)))
    h = 0
    for c in range(len(rows[0])):
        pick = next((i for i in range(h, len(mat)) if mat[i][c]), None)
        if pick is None:
            continue
        ids[h], ids[pick] = ids[pick], ids[h]
        mat[h], mat[pick] = mat[pick], mat[h]
        inv = pow(mat[h][c], -1, p)
        for i in range(h+1, len(mat)):
            if mat[i][c]:
                f = mat[i][c]*inv % p
                for j in range(c, len(mat[i])):
                    mat[i][j] = (mat[i][j]-f*mat[h][j]) % p
        h += 1
    return sorted(ids[:h])


def det_z(a):
    a = [row[:] for row in a]
    sign = last = 1
    n = len(a)
    for k in range(n-1):
        i = next((i for i in range(k, n) if a[i][k]), None)
        if i is None:
            return 0
        if i != k:
            sign = -sign
            a[k], a[i] = a[i], a[k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                v, e = divmod(a[k][k]*a[i][j]-a[k][j]*a[i][k], last)
                require(not e, "Bareiss exactness")
                a[i][j] = v
        last = a[k][k]
    return sign*a[-1][-1]


def valuation(D, p):
    require(D != 0, "zero minor")
    v = 0
    while D % p == 0:
        D //= p
        v += 1
    return v


def exponent(M, S, p):
    # Count cells with k >= i, then use power sums.
    h = min((M-1)//p, S-1)
    return h*M*S-(M+p*S)*h*(h+1)//2+p*h*(h+1)*(2*h+1)//6


def transform(M, S, p, fault=""):
    for r, s in product(range(M), range(S)):
        k = min(r//p, S-1-s)
        if fault == "no-s-cap":
            k = r//p
        if fault == "ceiling":
            k = min((r+p-1)//p, S-1-s)
        if fault == "wrap":
            k = min(r//p, S-s)
        entries = []
        for i in range(k+1):
            a = r-(p+(fault == "shift"))*i
            b = s+i if fault != "fixed-w" else s
            c = (-1)**i*math.comb(k, i)
            if fault == "plus":
                c = abs(c)
            if fault == "omit-binomial":
                c = (-1)**i
            if fault == "scale" and i == 0 and k:
                c *= p
            if fault == "denominator" and i == 1:
                c = F(c, p)
            if fault == "backwards" and i:
                a = r+1
            require(0 <= a < M and 0 <= b < S, "outside rectangle")
            require(isinstance(c, int), "denominator")
            require((a == r and b == s and c == 1) if not i else a < r, "unitriangular")
            entries.append((a*S+b, c))
        yield k, entries


def transformed(rows, M, S, p, *, fault="", reconstruct=False):
    cols = list(zip(*rows))
    total = bad = 0
    new = []
    for k, entries in transform(M, S, p, fault):
        total += k
        if not k:
            if reconstruct:
                new.append(cols[entries[0][0]])
            continue
        v = list(cols[entries[0][0]])
        for ci, coeff in entries[1:]:
            v = [x+coeff*y for x, y in zip(v, cols[ci])]
        div = p**(k+(fault == "extra-p"))
        bad += int(any(x % div for x in v))
        if reconstruct:
            new.append(v)
    require(total == exponent(M, S, p), "floor mass")
    return total, bad, list(map(list, zip(*new))) if reconstruct else None


def arch(rows, selected, D, M, S, det, base=4):
    n = M*S
    bounds = [M**(2*S)*(base*M*abs(D))**(r+s)
              for r, s in product(range(M), range(S))]
    for col, b in zip(zip(*rows), bounds):
        require(max(map(abs, col))**2 <= b, "entry envelope")
    h2 = math.prod(sum(x*x for x in c) for c in zip(*selected))
    paper = n**n * M**(2*S*n) * (base*M*abs(D))**(n*(M+S-2)//2)
    require(0 < det**2 <= h2 <= paper, "Hadamard")
    return h2, paper


def matrix_case(D, M, S, full):
    require(isprime(M) and symbol(D, M) == -1 and 1 <= S < M, "auxiliary")
    rows = build(D, M, S, order="uv" if (D, M) == (-4, 11) else "j")
    n = M*S
    if full:
        from flint import arb, ctx, fmpz_mat, nmod_mat
        ctx.prec = 160
        modmat = nmod_mat([[x % M for x in row] for row in rows], M)
        rref, rank = modmat.transpose().rref()
        require(rank == modmat.rank() == n, "FLINT rank")
        idx = [next(j for j in range(i, len(rows)) if rref[i, j]) for i in range(n)]
        if n <= 57:
            idx = pivots(rows, M)
        det_fn = lambda a: int(fmpz_mat(a).det())
    else:
        idx = pivots(rows, M)
        det_fn = det_z
    require(len(set(idx)) == n, "rank")
    sub = [rows[i] for i in idx]
    det = det_fn(sub)
    require(det % M != 0, "unit minor")
    if full and n <= 57:
        require(det_z(sub) == det, "independent Bareiss")
    h2, paper = arch(rows, sub, D, M, S, det)
    pv, count = {}, 0
    for p in range(3, M+1, 2):
        if not isprime(p):
            continue
        chi = symbol(D, p)
        v = valuation(abs(det), p)
        recon = n <= 57
        bound, bad, mat = transformed(rows, M, S, p, reconstruct=recon)
        if recon:
            require(det_fn([mat[i] for i in idx]) == det, "fixed determinant")
        if chi == -1:
            require(not bad and v >= bound, "inert valuation")
            count += sum(min(r//p, S-1-s) > 0 for r, s in product(range(M), range(S)))
        elif chi == 1 and p < M:
            require(bad, "missing split witness")
        pv[p] = [chi, v, bound, bad]
    if (D, M, S) == (-4, 19, 3):
        require([pv[p][1:3] for p in (3, 7, 11)] == [[79,45], [30,29], [16,16]]
                and 10**280 <= abs(det) < 10**281, "C10")
    if (D, M, S) == (-4, 11, 3):
        require([pv[p][2] for p in (3, 7)] == [21, 8], "R4")
    result = dict(D=D, M=M, S=S, n=n, rows=len(rows), rank=len(idx), bits=det.bit_length(),
                  detAbsSHA=ihash(det), H2SHA=ihash(h2), nontrivial_inert_columns=count,
                  vp2=valuation(abs(det), 2), primes=pv)
    if full:
        ld, lh = arb(abs(det)).log(), arb(h2).log()/2
        require(ld < lh and lh <= arb(paper).log()/2, "log balls")
        result.update(logD=ld.str(14), logH=lh.str(14), logD_over_logH=(ld/lh).str(12),
                      log10D=(ld/arb(10).log()).str(13))
    return result


def cached_matrix(case, root):
    if root is None:
        return matrix_case(*case, True)
    root.mkdir(parents=True, exist_ok=True)
    import inspect
    import flint
    body = "".join(inspect.getsource(f) for f in
                   (require, sha, ihash, isprime, radicand, symbol, times, build, pivots, det_z,
                    valuation, exponent, transform, transformed, arch, matrix_case))
    ver = sha((body+flint.__version__+flint.__FLINT_VERSION__).encode())[:20]
    path = root / ("matrix-"+"-".join(map(str, case))+"-"+ver+".json")
    if path.exists():
        data, digest = json.loads(path.read_text())
        require(sha(json.dumps(data, sort_keys=True).encode()) == digest and
                tuple(data[k] for k in ("D", "M", "S")) == case, "checkpoint integrity")
        return data
    result = matrix_case(*case, True)
    data = json.loads(json.dumps(result))
    payload = json.dumps([data, sha(json.dumps(data, sort_keys=True).encode())])
    # A partial file has a unique name and never masks a completed case.
    import uuid
    part = path.with_suffix("."+uuid.uuid4().hex+".partial")
    part.write_text(payload+"\n")
    part.rename(path)
    return data


def log_interval(z, count=32):
    # 2 atanh(w), geometric tail. Used only at z=2,3.
    w = F(z-1, z+1)
    a = 2*sum(w**(2*i+1)/(2*i+1) for i in range(count))
    return a, a+2*w**(2*count+1)/((2*count+1)*(1-w*w))


@dataclass(frozen=True)
class Budget:
    qmin: int = 3
    lo: int = 24
    hi: int = 200
    divisor: int = 64
    good: F = F(99, 100)
    ceiling: int = 112
    inert: int = 120
    split: int = 40
    ap: int = 2
    lower: int = 1000
    hfactor: int = 8000
    U: int = 1024


def budgets(b=Budget()):
    # Universal endpoint certificate: ALL q>=3, not a floating grid.
    require(b.qmin == 3, "small conductor")
    a, a1 = log_interval(3)
    _, c = log_interval(2)
    y = b.qmin**b.lo
    require(y >= 2*b.divisor and b.lo > 2 and b.hi > b.lo, "scale")
    require(1-F(2*b.divisor, y) >= b.good, "s count")
    arch_hi = (F(4*b.hi, y)+F(2*b.hi, b.divisor)
               +(1+F(1, b.divisor))*(F(1+b.hi, 2)+c/a))
    inert_lo = b.good*((1-F(1, y))*b.inert-6/a)
    require(arch_hi < b.ceiling, "arch cutoff")
    require(inert_lo > b.ceiling, "floor error")
    split_lo = b.hi-b.lo-b.inert-8/a
    require(split_lo >= b.split, "split mass")
    require(b.ap <= 2 and F(b.ap*b.split, b.hi) >= F(2, 5), "split weight")
    require(b.lo % 2 == 0, "error exponent")
    error = F(20, b.qmin**(b.lo//2-1))
    Llog = (F(2, 5)-error)/(b.hi-b.lo)
    require(Llog > F(1, b.lower), "L bound")
    require(b.hfactor >= 8*b.lower, "class units and pi")
    require(b.hfactor**4 < b.U**6, "U bound")
    require(F(70, 3**11) < Llog and F(1, 501) < F(1, 500), "zero disk")
    require((F(1, 10)+F(1, 48))*F(33, 4) < 1
            and (F(7, 3)*F(147, 4)+2)/48 < 2, "nonreal disk")
    def outward(x, up):
        z = x*10**12
        return (math.ceil(z) if up else math.floor(z))
    return dict(unit="1e-12", arch_upper=outward(arch_hi, True),
                floor_lower=outward(inert_lo, False), floor_slack=outward(inert_lo-b.ceiling, False),
                slack_log=outward((inert_lo-b.ceiling)*a, False),
                split_lower=outward(split_lo, False), Llog_lower=outward(Llog, False),
                error_upper=outward(error, True), min_size_gt=y*(y//b.divisor),
                log3_upper=outward(a1, True), U_slack=b.U**6-b.hfactor**4)


def samples(full):
    qs = sorted(set(range(3, 257)) | {10**k+i for k in range(1, 101)
                                     for i in (-1, 0, 1) if 3 <= 10**k+i <= 10**100})
    if full:
        from flint import arb, ctx
        ctx.prec = 160
    cnt = 0
    for q in qs:
        y, x = q**24, q**200
        for M in (y+1, y+63, y*2-1, q**112, x-1, x):
            S, m = M//64, math.isqrt(M-1)+1
            n = M*S
            require((m-1)**2 < M <= m*m and 2*m < M and 2*m*(m-1) > M, "grid")
            require(S < M and 100*(S-M//y) >= 99*S, "s strip")
            # Integer surrogate M, not claimed prime. Worst case floor loss.
            p = y+1
            e = exponent(M, S, p)
            require(200*p*e >= 99*S*M*(M-1-2*p), "exponent lower")
            if full:
                logq = arb(q).log()
                A = (2*arb(n).log()/M+2*arb(S)*arb(M).log()/M
                     +(1+arb(S)/M)*arb(4*M*q).log()/2)
                B = arb(99)/100*((1-arb(1)/M)*120*logq-6)
                require(A < 112*logq < B and 56*logq-8 > 40*logq, "ball check")
            cnt += 1
    return dict(q_count=len(qs), M_count=cnt, q_min=qs[0], q_max=qs[-1], arb=full)


def pari(fields):
    # Exact independent count of reduced positive primitive forms for D<0.
    # Test every odd symbol used, and certify actual interval primes by isprime.
    code = r"""
cnt(d)={my(h=0);forstep(b=d%2,sqrtint(-d\3),2,fordiv((b*b-d)/4,a,if(a>=b && 4*a*a<=b*b-d,h+=if(!b || a==b || 4*a*a==b*b-d,1,2))));h};
inert(d,y)={my(p=nextprime(y+1));while(kronecker(d,p)!=-1,p=nextprime(p+1));if(!isprime(p),error("composite"));p};
"""
    code += "ds="+str(fields)+";\n"
    code += r"""
for(i=1,#ds,d=ds[i];print([d,quaddisc(d),qfbclassno(d),if(d<0,cnt(d),0),vector(191,j,kronecker(d,j+2))]));
for(i=1,4,d=[-3,-4,5,-23][i];y=abs(d)^24;p=inert(d,y);M=inert(d,71*p);print([d,p,M]));
"""
    proc = subprocess.run(["gp", "-fq"], input=code, capture_output=True, text=True, check=True)
    require(not proc.stderr, "PARI: "+proc.stderr[:400])
    rows = list(map(json.loads, proc.stdout.splitlines()))
    require(len(rows) == len(fields)+4, "GP count")
    h = {}
    for D, (d, disc, cl, forms, syms) in zip(fields, rows):
        require(D == d == disc and cl > 0 and (D > 0 or forms == cl), "class count")
        require(all(syms[p-3] == symbol(D, p) for p in range(3, 194, 2) if isprime(p)), "symbol")
        h[D] = cl
    return h, rows[-4:]


def big_witness(D, p, M):
    # Exact modular checks inside the real interval, k=5. j=p has a
    # separate ordinary derivative p!, never expanded in memory.
    d = radicand(D)
    y, x = abs(D)**24, abs(D)**200
    S = M//64
    require(y < p < 7*p < M <= x and symbol(D, p) == symbol(D, M) == -1, "interval")
    require(5*p+9 < M and p < S and 100*(S-M//y) >= 99*S, "large strip")
    r, s, k = 5*p+9, 4, 5
    mod = p**(k+1)
    checked = 0
    for u, v in [(0, 1), (1, 2), (math.isqrt(M), math.isqrt(M))]:
        for j in (0, 1, 2, 5, 9, 10, 23, 64):
            a = b = 0
            for i in range(k+1):
                l = r-p*i
                if l < j:
                    continue
                coeff = (-1)**i*math.comb(k, i)*math.perm(l, j)
                z = power((u, v), l-j, d, mod)
                w = power((u, -v), s+i, d, mod)
                t, e = times(z, w, d, mod)
                a += t*coeff
                b += e*coeff
            require(a % (p**k) == b % (p**k) == 0, "large p divisibility")
            checked += 1
    return dict(D=D, p=p, M=M, S=S, n=M*S, k=k, tested=checked, mass=exponent(M, S, p))


def analytic(full):
    # Direct positivity and endpoint/injection checks on smaller intervals.
    # Full mode evaluates L(1) independently by the periodic digamma formula.
    if full:
        from flint import arb, ctx
        ctx.prec = 160
    N = 40000 if full else 4096
    primes, factor = [], [0]*(N+1)
    for i in range(2, N+1):
        if factor[i] == 0:
            primes.append(i)
            for j in range(i, N+1, i):
                factor[j] = i
    if full:
        theta = mass = arb(0)
        for i in range(2, N+1):
            if factor[i] == i:
                lp = arb(i).log()
                theta += lp
                mass += lp/i
            require(theta < 3*i and arb(i).log()-5 < mass < arb(i).log()+3, "prime envelope")
    cases = [-3, -4, -7, -8, -11, -15, -20, -23, -24, -31, -163, -427, 5, 8, 12, 13, 17, 29]
    injection, cuts, values = 0, 0, {}
    for D in cases:
        q = abs(D)
        chi = [0, 1]
        for n in range(2, N+1):
            chi.append(symbol(D, factor[n])*chi[n//factor[n]])
        require(sum(chi[1:q+1]) == 0 and chi[1:-q] == chi[q+1:], "period")
        a = [0]*(N+1)
        for i in range(1, N+1):
            for j in range(i, N+1, i):
                a[j] += chi[i]
        require(min(a) == 0 and all(a[p] == 1+symbol(D, p) for p in primes), "positivity")
        x, y = math.isqrt(N), math.isqrt(math.isqrt(N))
        splits = [p for p in primes if y < p <= x and chi[p] == 1]
        image = [i*p for i in range(1, y+1) for p in splits]
        require(len(set(image)) == len(image) and all(y < t <= x*y for t in image), "injection")
        H = lambda l, h: sum(F(a[i], i) for i in range(l+1, h+1))
        require(H(0, y)*sum(F(2, p) for p in splits) <= H(y, x*y), "harmonic injection")
        injection += len(image)
        if full:
            L = -sum(chi[i]*(arb(i)/q).digamma() for i in range(1, q+1))/q
            require(L*arb(q).log() > arb(1)/1000, "finite L")
            values[D] = L.str(11)
        for t in sorted({2, 3, q, 99, 100, q+1, 1023, 1024, 1025, N-1, N}):
            u = math.isqrt(t)
            left = sum(chi[j]*(t//j) for j in range(1, u+1))
            right = sum(sum(chi[u+1:t//k+1]) for k in range(1, u+1))
            A = sum(a[1:t+1])
            require(A == left+right and abs(right)*2 <= q*u, "hyperbola")
            if full:
                require(abs(A-t*L) < 4*q*arb(t).sqrt()/3, "hyperbola ball")
                require(abs(L-sum(chi[j]/arb(j) for j in range(1, u+1))) <=
                        arb(q)/(2*(u+1)), "character tail")
            cuts += 1
    return dict(discriminants=len(cases), N=N, endpoints=cuts, pairs=injection, L=values)


def cyclotomic():
    # K=Q(zeta_5), in the basis 1,T,T^2,T^3. Test actual order four,
    # order two and identity Frobenius graphs. Order two has two primes
    # above M. Checking each coordinate at p is legitimate here (abelian).
    one, T = (1, 0, 0, 0), (0, 1, 0, 0)
    def mul(a, b):
        c = [0]*5
        for i, j in product(range(4), repeat=2):
            c[(i+j) % 5] += a[i]*b[j]
        return tuple(c[i]-c[4] for i in range(4))
    def pw(z, n):
        x = one
        for _ in range(n):
            x = mul(x, z)
        return x
    def sigma(z, e):
        return tuple(sum(z[i]*pw(T, (e*i) % 5)[j] for i in range(4)) for j in range(4))
    results = []
    for e, M, p in [(2, 17, 7), (3, 23, 3), (4, 29, 19), (1, 31, 11)]:
        S = 3
        rows = []
        for u in range(M):
            z = (u, 1, 0, 0)
            w = sigma(z, e)
            for l in (p, M):
                require(all((a-b) % l == 0 for a, b in zip(pw(z, l), w)), "Frob5")
            for j in range(S):
                values = []
                for r, s in product(range(M), range(S)):
                    v = mul(pw(z, max(0, r-j)), pw(w, s))
                    values.append(tuple(math.perm(r, j)*t for t in v))
                rows.extend(map(list, zip(*values)))
        rank = len(pivots(rows, M))
        total, bad, _ = transformed(rows, M, S, p)
        wrong = next(l for l in [3, 7, 11, 13] if l % 5 != e)
        _, mismatch, _ = transformed(rows, M, S, wrong)
        require(rank == M*S and total and not bad and mismatch, "cyclic graph")
        results.append([e, M, p, rank, total, mismatch])
    return results


def mutations():
    rejected = {}
    def reject(name, msg, fun):
        try:
            fun()
        except AssertionError as err:
            require(str(err) == msg and name not in rejected, "wrong rejection: "+name+" "+str(err))
            rejected[name] = msg
            return
        raise AssertionError("survived: "+name)

    for name, choice, reason in [
        ("drop q=3", dict(qmin=4), "small conductor"),
        ("omit q=3,4", dict(qmin=5), "small conductor"),
        ("allow q=1", dict(qmin=1), "small conductor"),
        ("Y too short", dict(lo=5), "s count"),
        ("overcount s", dict(good=F(1)), "s count"),
        ("S too large", dict(divisor=32), "arch cutoff"),
        ("X too large", dict(hi=220), "arch cutoff"),
        ("X too short", dict(hi=180), "split mass"),
        ("arch 108", dict(ceiling=108), "arch cutoff"),
        ("ignore floor cost", dict(ceiling=114), "floor error"),
        ("inert 118", dict(inert=118), "floor error"),
        ("split 50", dict(split=50), "split mass"),
        ("ap=1", dict(ap=1), "split weight"),
        ("L too strong", dict(lower=440), "L bound"),
        ("units loss", dict(hfactor=4000), "class units and pi"),
        ("small U", dict(U=256), "U bound"),
    ]:
        reject(name, reason, lambda: budgets(replace(Budget(), **choice)))

    for D in (-12, -16, -27, 45):
        reject("bad D "+str(D), "fundamental", lambda: radicand(D))
    for D, M in [(-4, 13), (-163, 43), (-163, 47), (10009, 23), (-7, 7), (-4, 15)]:
        reject("bad auxiliary "+str((D, M)), "auxiliary", lambda: matrix_case(D, M, 3, False))

    M, S = 11, 5
    rows = build(-4, M, S)
    def test(cols, p=3, fault=""):
        _, bad, _ = transformed(cols, M, S, p, fault=fault)
        require(not bad, "column divisibility")
    test(rows)
    for fault, reason in [
        ("ceiling", "outside rectangle"), ("no-s-cap", "outside rectangle"),
        ("wrap", "outside rectangle"), ("shift", "outside rectangle"),
        ("backwards", "unitriangular"), ("scale", "unitriangular"),
        ("denominator", "denominator"), ("fixed-w", "column divisibility"),
        ("plus", "column divisibility"), ("omit-binomial", "column divisibility"),
        ("extra-p", "column divisibility"),
    ]:
        reject(fault, reason, lambda: test(rows, fault=fault))
    for jet in ("hasse", "power"):
        reject(jet, "column divisibility", lambda: test(build(-4, M, S, jet=jet)))
    reject("split 5", "column divisibility", lambda: test(rows, 5))
    reject("wrong conjugate", "column divisibility", lambda: test(build(-4, M, S, wsign=1)))
    reject("undersized grid", "rank", lambda: require(len(pivots(build(-4, M, S, side=2), M)) == M*S, "rank"))
    reject("one coordinate", "rank", lambda: require(len(pivots(rows[1::2], M)) == M*S, "rank"))
    require(len(pivots(build(-4, 13, 3), 13)) == 39, "split full rank witness")
    require(len(pivots(build(-40, 11, 1), 11)) == 10, "split rank witness")
    reject("split rank", "rank", lambda: require(len(pivots(build(-40, 11, 1), 11)) == 11, "rank"))
    reject("omit all positive jets", "rank", lambda: require(len(pivots(rows[:24], M)) == M*S, "rank"))
    # Ordinary derivatives of order >=M vanish in characteristic M. S>M alone
    # does not always lose rank; take S large enough for a dimension obstruction.
    reject("factorials nonunits", "rank", lambda: require(len(pivots(build(-4, 7, 13), 7)) == 91, "rank"))
    reject("unweighted radicand", "entry envelope",
           lambda: arch(build(-10007, 29, 3), [], -1, 29, 3, 1))
    reject("allow zero minor", "zero minor", lambda: valuation(det_z([[1,1],[1,1]]), 3))
    reject("round all floors up", "floor mass",
           lambda: require(exponent(11, 3, 7) == sum(min((r+6)//7, 2-s)
                                  for r, s in product(range(11), range(3))), "floor mass"))
    require(len(rejected) >= 25, "insufficient controls")
    return rejected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--selftest", action="store_true", help="run hostile mutations")
    parser.add_argument("--checkpoint", type=Path, help="versioned matrix results, full mode only")
    args = parser.parse_args()
    if args.checkpoint and not args.full:
        parser.error("--checkpoint needs --full")
    emit("universal_rational", budgets())
    if args.selftest:
        mutants = mutations()
        emit("rejected", mutants)
    emit("cyclic5_e_M_p_rank_mass_mismatch", cyclotomic())
    emit("analytic", analytic(args.full))
    emit("parameters", samples(args.full))
    cases = CASES if args.full else CASES[:2]
    if args.full:
        h, witnesses = pari(sorted(set(d for d, _, _ in cases)))
        emit("class_numbers", h)
        for b in witnesses:
            emit("interval_witness", big_witness(*b))
    totals = {"cases": len(cases), "columns": 0, "entries": 0, "inert_columns": 0,
              "odd_inert": 0, "odd_split": 0, "odd_ramified": 0, "bad_split_columns": 0}
    for case in cases:
        out = cached_matrix(case, args.checkpoint) if args.full else matrix_case(*case, False)
        emit("matrix", out)
        totals["columns"] += out["n"]
        totals["entries"] += out["n"]*out["rows"]
        totals["inert_columns"] += out["nontrivial_inert_columns"]
        for chi, v, k, bad in out["primes"].values():
            totals["odd_"+{-1:"inert", 1:"split", 0:"ramified"}[chi]] += 1
            if chi == 1:
                totals["bad_split_columns"] += bad
    totals["rejected"] = len(mutants) if args.selftest else 0
    emit("PASS", totals)


if __name__ == "__main__":
    main()
