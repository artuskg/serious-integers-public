#!/usr/bin/env python3
"""Wave 20 independent finite probes. Run with python3 -B on the staged worker.
Uses GNU factor for proposals and verifies them by the Lucas criterion. Read only the named corpus and write only to --work.
A checkpoint is a cache for this operator, not a proof certificate. Use a new
--work child directory to repeat. Nothing here decides an external theorem.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from math import exp, factorial, gcd, isqrt, log, pi, sqrt
import os
from pathlib import Path
import re
import subprocess

PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
ROOT = Path("/home/ubuntu/ext_openai_math_0a7d702/src")
WORK = Path("/home/ubuntu/w20_openai_math_382_384_audit_ckpt")
KEYS = "HOTZMSUALEPV"  # lexicographic glob order
EUCLID = "Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026"
counts = Counter()
rejections = []


def check(ok, message):
    if not ok:
        raise AssertionError(message)
    counts["accepted_conditions"] += 1


def mutant(name, attempt):
    if name in rejections:
        raise ValueError("duplicate mutation " + name)
    try:
        attempt()
    except AssertionError as err:
        rejections.append(name)
        counts["mutations_rejected"] += 1
        print("REJECT", name, str(err)[:125])
    else:
        raise AssertionError("SURVIVED " + name)


def digest(data):
    return sha256(data).hexdigest()


def files(root):
    papers = sorted(root.glob("preprints/*December-11-2026*/build/main.tex"))
    check(len(papers) == 12, "cohort cardinality")
    entries = dict(zip(KEYS, papers))
    entries["N"] = root / "preprints" / EUCLID / "build/main.tex"
    entries["index"] = root / "CONTENTS.md"
    entries["release"] = root / "history.md"
    return entries


def git(root, *argv):
    return subprocess.check_output(["git", "-C", str(root), *argv],
                                   env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="none"))


def provenance(root):
    check(git(root, "rev-parse", "HEAD").decode().strip() == PIN, "commit")
    meta = {}
    for code, path in files(root).items():
        rel = str(path.relative_to(root))
        blob = git(root, "rev-parse", PIN + ":" + rel).decode().strip()
        raw = git(root, "cat-file", "blob", blob)
        if code != "N" or path.exists():
            check(path.is_file() and path.resolve() == path and path.read_bytes() == raw,
                  "drift " + code)
        meta[code] = [rel, blob, digest(raw), len(raw.splitlines())]
    check(sum(meta[k][3] for k in KEYS) == 103626, "line inventory")
    return meta


def citations(root):
    # Inventory is syntactic. Interpret direction and hypotheses manually.
    entries = files(root)
    labels = {entries[k].parents[1].name: k for k in KEYS + "N"}
    refs = {}
    for code in KEYS:
        raw = entries[code].read_text()
        body = raw.split(r"\begin{thebibliography}")[0]
        bib = re.split(r"\\bibitem(?:\[[^]]*\])?\{([^}]+)\}", raw)[1:]
        result = {}
        for key, desc in zip(bib[::2], bib[1::2]):
            m = re.search(r"preprints/([^/]+)/paper\.pdf", desc)
            if not m:
                continue
            title = m.group(1)
            def numbers(regex):
                return [1 + body.count("\n", 0, t.start()) for t in re.finditer(regex, body)]
            # Include multi-key cites and optional arguments, plus deep links.
            use = numbers(r"\\cite\w*\s*(?:\[[^\]]*\]\s*)?\{(?:[^{}]*,\s*)?"
                          + re.escape(key) + r"\s*(?=,|\})")
            urls = numbers("preprints/" + re.escape(title) + "/")
            result[labels.get(title, title)] = [key, sorted(set(use + urls))]
        refs[code] = result
    return refs


def source_suite():
    out = citations(args.source)
    # Locate the shared source where each caller actually invokes the theorem.
    for key, line in (("E",2406),("A",3498),("V",2161),("Z",8729)):
        check(line in out[key]["H"][1], "adelic citation " + key)
    check(4971 in out["A"]["V"][1] and 7981 in out["V"]["A"][1], "two directions")
    check(1141 in out["O"]["M"][1] and 1781 in out["P"]["L"][1], "period/log inputs")
    # Euclidean components are in Git even when the physical checkout is sparse.
    nov = {}
    for part in ("intro", "prices", "compaction", "compressor", "curvature", "ew",
                 "crossing-appendix", "diagonal"):
        path = "preprints/"+EUCLID+"/build/"+part+".tex"
        raw = git(args.source, "cat-file", "blob", PIN+":"+path)
        nov[part] = [digest(raw), len(raw.splitlines())]
    return {"syntactic_references":out, "november_parts":nov}

def tensor_suite():
    """Exact finite slices of ATG and Adelic A.1, with w=1, lambda=2 on matrices."""
    from fractions import Fraction as Q
    from itertools import combinations, product
    from math import gcd, isqrt, prod

    totals = dict(matrices=0, primes=0, tight=0, bridge=0, frey=0, cut_checks=0)
    def diag(v):
        return [[x if i == j else 0 for j in range(len(v))] for i, x in enumerate(v)]

    def det(M):
        if len(M) == 1:
            return M[0][0]
        return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in M[1:]])
                   for j, x in enumerate(M[0]))

    def factors(n):
        n = abs(n)
        check(n > 0, 'zero has no finite support')
        p = 2
        while p*p <= n:
            if n % p == 0:
                yield p
                while n % p == 0:
                    n //= p
            p = 3 if p == 2 else p+2
        if n > 1:
            yield n

    def pp(x, p):
        check(x != 0, 'zero invariant factor')
        a = 1
        while x % p == 0:
            x //= p
            a *= p
        return a

    def product_bound(r, arch, finite, height, top_height):
        # Exponentials of sum_v (P_v-H), 2 h_F and 2 h_F(exterior^r).
        value = Q(arch, r)*finite
        check(1 <= value <= height, 'adelic gap budget')
        check(value**r >= r**r*top_height, 'minor lower bound')
        return value

    def matrix(M, extra=()):
        # Rank <= 2 with integral nuclear norm squared, or diagonal 3 by 3.
        h, w = len(M), len(M[0])
        g = [1]
        for k in range(1, min(w, h)+1):
            vals = [det([[M[i][j] for j in J] for i in I])
                    for I in combinations(range(h), k) for J in combinations(range(w), k)]
            if not any(vals):
                break
            g.append(gcd(*vals))
            top = sum(x*x for x in vals)
        r = len(g)-1
        check(r > 0, 'nonzero tensor required')
        s = [b//a for a, b in zip(g, g[1:])]
        check(prod(s) == g[-1] and all(y % x == 0 for x, y in zip(s, s[1:])), 'Smith chain')
        f = sum(x*x for row in M for x in row)
        if r == 1:
            arch = f
        elif r == 2:
            check(isqrt(top)**2 == top, 'integral spectral test')
            arch = f+2*isqrt(top)
        else:
            check(diag([M[i][i] for i in range(h)]) == M, 'diagonal spectrum')
            arch = sum(abs(M[i][i]) for i in range(h))**2
        check(f <= arch <= r*f, 'Euclidean upper and lower')
        primes = set(factors(g[-1]) if not extra else extra)
        finite, norm, minors, odd_norm = Q(1), Q(1), Q(1), Q(1)
        for p in primes:
            if g[-1] % p:
                continue
            totals['primes'] += 1
            sv = [Q(1, pp(x, p)**2) for x in s]
            check(sum(sv) <= r*max(sv) and prod(sv) == Q(1, pp(g[-1], p)**2), 'finite local')
            finite *= sum(sv)/r
            norm *= max(sv)
            minors *= prod(sv)
            if p != 2:
                odd_norm *= max(sv)
        check(norm*g[1]**2 == minors*g[-1]**2 == 1, 'all places')
        height, top_height = f*norm, top*minors
        value = product_bound(r, arch, finite, height, top_height)
        if w == h:
            # A10 at g=1. m=2 log(d/r), retaining the stronger bound without log cosh.
            dyad = sum(Q(1, pp(x, 2)**2) for x in s)/r
            check(Q(arch, r)*dyad*odd_norm >= w*Q(r, w)**4, 'bridge for separated matrices')
            totals['bridge'] += 1
        totals['matrices'] += 1
        totals['tight'] += int(value == height)
        return r, arch, finite, height, top_height

    for a, b, c, d in product(range(-2, 3), repeat=4):
        if a or b or c or d:
            r, *_ = matrix([[a, b], [c, d]])
            check(r == 1+int(a*d != b*c), 'flattening rank')
    for v in product(range(-2, 3), repeat=3):
        if any(v):
            matrix(diag(v))
    matrix([[1, 2, 0], [3, 4, 0], [0, 0, 0]])
    for p in (2, 3, 5, 7):
        last = 1
        for j in range(1, 11):
            q = p**j
            r, arch, finite, height, _ = matrix(diag((1, q)))
            gap = 1/finite
            check(1 < gap < 2 and gap > last and arch == (1+q)**2, 'gap sees depth')
            last = gap
    def scaled(x):
        _, arch, f, height, _ = matrix([[2*x, 3*x], [5*x, 7*x]])
        return arch*f, height
    check(scaled(1) == scaled(-30), 'scalar cancellation')
    r, a, f, h, t = matrix(diag((1, 8)))
    check(product_bound(2, 1, 4, 2, 1) == 2, 'one half identity, all places')
    mutant('tensor-no-finite-places', lambda: product_bound(2, 1, 1, 2, 1))
    mutant('tensor-dropped-arch-correction', lambda: product_bound(2, 2, 1, 2, 1))
    mutant('tensor-max-at-infinity', lambda: product_bound(2, 4, 1, 1, 1))
    mutant('tensor-doubled-finite-weight', lambda: product_bound(2, 400, Q(1, 10000), 2, 1))
    mutant('tensor-rank-erases-depth', lambda: check(f == Q(1+Q(1, 4), 2), '2 and 8'))
    # ATG rank test. Z rank one, G_12=-2^q, E_21=-2^-q. With b=q
    # the RHS is <1. Without b the lower estimate 2(1-eps^2)(q-1)/q >1.
    for q in range(3, 20):
        Z = [[1, 2**q], [Q(1, 2**q), 1]]
        eps2 = Q(1, 2*4**q)
        check(det(Z) == 0 and 2**q*Z[1][0] == 1 and eps2 < Q(1, 2), 'two-error rank-one witness')
        check(2*(1-eps2)*q/(q+q) < 1, 'rank with denominators')
    mutant('tensor-unpriced-denominator', lambda: check(2*(1-eps2)*(q-1)/q <= 1, 'rank too high'))
    # A product of degree-8 and degree-48 Frey data as diagonal label tensors.
    for p in (3, 5):
        t = p**4
        C = t-1
        for j in (0, 1):
            F = (2*t-1, t-2)[j]
            A, B, D = -F**4, (-16*t*C, 16*t*t*C)[j], (1-4*t*C, t*t+4*C)[j]
            check(A-B == -D*D, 'Frey square')
            triples = [(1, 4*t*C, F*F) if j == 0 else (F*F, 4*C, t*t),
                       ((A-B)**2*(A+8*B), 27*A*B*B, (A+2*B)**3),
                       ((A-B)*(A+8*B)**2, -27*A*A*B, (A-4*B)**3)]
            primes = {q for x in (6, p, C, F, D, A+8*B, A+2*B, A-4*B) for q in factors(x)}
            values = []
            for u, v, z in triples:
                check(u+v == z and gcd(u, v) == 1, 'signed primitive triple')
                r, a, f, h, _ = matrix(diag((u, v, z)), primes)
                values.append((Q(a, r)*f, h))
                totals['frey'] += 1
            for v, h in values[1:]:
                check(1 <= values[0][0]**3*v <= values[0][1]**3*h, '3:1 product')
    # Marked collision, B2 exchange Gram. The common rational scale cancels globally.
    contacts = []
    for R, p, sign in ((13, 3, -1), (47, 5, 1)):
        B = R**16
        delta = Q(B*B-16, B*B+16)
        check(pp(B+sign*4, p) == pp(delta.numerator, p) == p**3, 'contact depth')
        M = [[0, delta], [delta, 0]]
        check(det(M) == -delta**2 and sum(x*x for row in M for x in row) == 2*delta**2, 'marked form')
        check(Q(4*delta**2, 2)/delta**2 == 2, 'marked gap vanishes')
        contacts.append([R, p, 3, 6])
    # D1. An identity block gives Smith units. Equal singular values give zero gap.
    frames = []
    for d in range(2, 8):
        cols = diag([1]*d) + [[1, *z] for z in product((-1, 1), repeat=d-1)]
        rows = list(zip(*cols))
        gram = [[sum(x*y for x,y in zip(u,v)) for v in rows] for u in rows]
        m = 2**(d-1)+1
        check(gram == diag([m]*d) and sum(abs(x) for x in rows[0]) == m, 'signed columns')
        check([sum(a*b for a,b in zip(row, rows[0])) for row in rows] == [m]+[0]*(d-1), 'marked lift')
        check(product_bound(d, d*d*m, 1, d*m, m**d) == d*m, 'D1 gap')
        frames.append([d, m])
    lift = [Q(x, m) for x in rows[0]]
    check([sum(a*b for a,b in zip(row, lift)) for row in rows] == [1]+[0]*(d-1), 'real lift')
    mutant('tensor-padding-pullback', lambda: check(all(x.denominator==1 for x in lift), 'lift not integral'))
    # D1 one-place decoy: coefficient autocorrelation and exact squared mass over conjugates.
    for r, h in ((17,2), (257,4), (65537,8)):
        coeff = [(-1)**i.bit_count() for i in range(2**h)]
        check(len(coeff) < r-1 and sum(coeff) == 0, 'degree and value at one')
        check(sum(x*y*(r*int(i == j)-1) for i,x in enumerate(coeff)
                  for j,y in enumerate(coeff)) == r*2**h, 'conjugate Parseval')
        check(Q(44,7*r)**h*2**(h*(h-1)//2) < 1, 'one place upper bound')
    # Carbon 0009cac 1.1, 1.2. Rational axis squeeze, exact Pell norm, Euler-root tensors.
    for q in (2, 5, 17, 113):
        matrix([[2, 1], [0, -q*q]])  # clear 2q in diag(1/q,q) T_2^dual
        check(3 < q**4, 'axis cheaper than half coset')
    k, n = 1, 1
    for _ in range(12):
        check(3*k*k-2*n*n == 1 and 3*k*k>1, 'four conjugates')
        k, n = 5*k+4*n, 6*k+5*n
    # Three absolute factors multiply to k sqrt(3)-n sqrt(2), reciprocal of the fourth.
    mutant('tensor-omitted-conjugate', lambda: check(3*k*k >= 1+2*n*n and
           (3*k*k-1-2*n*n)**2 >= 8*n*n, 'retained product below one'))
    for p in (2, 3, 5):
        for s in (-1, 1):
            matrix(diag((1, s*p)))
            check((1+s*p)**2 <= 4*p if s < 0 else (1+s*p)**2 > 4*p, 'Euler trace decoys')
    # Nonrational scalar 3+sqrt(2) over K=Q(sqrt(2),i), times the identity.
    # Two arch places of mass 1/2 each, one place of mass 1/2 above split
    # 7 divides the scalar (i is inert); square the total exponential.
    check(3**2-2==7 and (3**2-2)**2*Q(1,7**2)==1 and pow(6,3,7)==6, 'quadratic scalar')
    mutant('tensor-arch-one-embedding', lambda: check((3+1)**2 <= 7, '3+sqrt(2)>sqrt(7)'))
    # Strassen's seven products, independently compared to all 64 coefficients.
    U = [(1,0,0,1), (0,0,1,1), (1,0,0,0), (0,0,0,1), (1,1,0,0), (-1,0,1,0), (0,1,0,-1)]
    V = [(1,0,0,1), (1,0,0,0), (0,1,0,-1), (-1,0,1,0), (0,0,0,1), (1,1,0,0), (0,0,1,1)]
    Z = [(1,0,0,1), (0,0,1,-1), (0,1,0,1), (1,0,1,0), (-1,1,0,0), (0,0,0,1), (1,0,0,0)]
    code = {(2*i+j, 2*j+k, 2*i+k) for i,j,k in product(range(2), repeat=3)}
    def strassen(out):
        for i,j,k in product(range(4), repeat=3):
            check(sum(u[i]*v[j]*z[k] for u,v,z in zip(U,V,out)) == int((i,j,k) in code), 'Strassen coefficient')
    strassen(Z)
    mutant('tensor-lost-strassen-term', lambda: strassen(Z[:-1]))
    # Group support code cut ranks, including the affine translates.
    for C in (code, {(i,j,i^j) for i,j in product(range(2), repeat=2)}):
        for a in (0,1):
            for i in range(3):
                support = {}
                for word in C:
                    other = tuple(word[j] for j in range(3) if j != i)
                    support.setdefault(word[i]^a, set()).add(other)
                sets = list(support.values())
                check(all(s == t or s.isdisjoint(t) for s,t in product(sets, repeat=2)), 'coset blocks')
                rank = len({frozenset(s) for s in sets})
                check(rank*len(C) == len(support)*len(set.union(*sets)), 'cut identity')
                check(rank == (4 if C == code else 2), 'crossing rank')
                totals['cut_checks'] += 1
    # Three binary wires on a 3-4-5 triangle, H=(3+4+5)log 2, F_infty^2=8.
    arch = prod(2**(w+1) for w in (3,4,5))
    check(arch == 2**12*len(code), 'shared-wire weighted gap')
    # A8 local sign/flip averaging for three ports, A10 midpoint recovery for two.
    bits = list(product((0,1), repeat=3))
    data = dict(zip(bits, (1,-2,0,5,4,-7,1,3)))
    def parity(signs):
        vals = [sum(data[b]*(-1)**sum(x*y for x,y in zip(b,z))
                    for b in bits if sum(x^y for x,y in zip(b,u)) % 2 == 0)**2
                for u in bits for z in signs]
        check(2*sum(vals) == len(vals)*sum(a*a for a in data.values()), 'parity second moment')
    parity(bits)
    mutant('tensor-omit-signs', lambda: parity([(0,0,0)]))
    for a,b in product((0,1), repeat=2):
        weights = [Q((-1)**(c*(a+b)), 2) for c in (0,1)]
        check(sum(x*x for x in weights) == Q(1, 2), 'arch bridge normalization')
        for t in (0,1):
            check(weights[0]+(-1)**t*weights[1] == int((a^t,b^t) == (b,a)), 'swap recovery')
    return dict(totals, contacts=contacts, D1_dimensions_and_price_denominators=frames,
                strassen_coefficients=64, parity_samples=64, pell=12, cyclotomic=3, dyadic_rank=17)


def flattening_suite():
    """Independent determinant slice and obstruction to Gaussian log-rank extension."""
    from math import prod
    def elimination(rows):
        rows=[list(map(F,row)) for row in rows]
        k=0
        for j in range(len(rows[0])):
            i=next((i for i in range(k,len(rows)) if rows[i][j]),None)
            if i is None:
                continue
            rows[i],rows[k]=rows[k],rows[i]
            x=rows[k]
            for i in range(k+1,len(rows)):
                y=rows[i]
                if y[j]:
                    a=y[j]/x[j]
                    rows[i]=[b-a*c for b,c in zip(y,x)]
            k+=1
        return k
    def detbound(r,t,Q,f2):
        # a=log Q, R=1, arch Euclidean norm squared f2. Check in integers.
        check(r**r*Q**(2*(r-t)) <= f2**r, "flattening determinant versus height")
    examples=0
    for r,N in product(range(2,10),(2,3,5,8,25,49,121)):
        for inv in (False,True):
            if inv:
                # adj(NI+J), with J the superdiagonal shift.
                Y=[[(-1)**(j-i)*N**(r-1-j+i) if j>=i else 0 for j in range(r)]
                   for i in range(r)]
                U=Y[:1]
                V=[[(-N)**i*x for x in U[0]] for i in range(r)]
            else:
                Y=[[N*int(i==j)+int(i+1==j) for j in range(r)] for i in range(r)]
                U=Y[:-1]
                V=U+[[sum(-(-N)**(r-1-i)*U[i][j] for i in range(r-1)) for j in range(r)]]
            t,Q=len(U),N**r
            check([elimination(M) for M in (Y,U,V)]==[r,t,t],"Jordan ranks")
            diff=[abs(x-y) for a,b in zip(Y,V) for x,y in zip(a,b)]
            check(gcd(*diff)==Q,"exact simulation precision")
            f2=sum(x*x for row in Y for x in row)
            detbound(r,t,Q,f2)
            check(r*N**(2*(r-t)) <= f2 <= r*N**(2*(r-t))*F(N*N,N*N-1),"sharpness")
            examples+=1
    mutant("minor-add-one-digit",lambda:detbound(r,t,Q*N,f2))
    # Four ordered legs A,B,C,D. The last one remembers the full triple.
    def blocks(q):
        Y=[(i,0,j,i*q+j) for i,j in product(range(q),repeat=2)]
        Y.append((q,1,q,q*q))
        return Y
    def cut(words, S):
        x=lambda w:tuple(w[i] for i in S)
        y=lambda w:tuple(w[i] for i in range(4) if i not in S)
        pairs={(x(w),y(w)) for w in words}
        return elimination([[int((u,v) in pairs) for v in set(map(y,words))]
                            for u in set(map(x,words))])
    witnesses=[]
    for q in range(2,8):
        Y=blocks(q)
        ranks=[cut(Y,S) for S in [(0,),(1,),(2,),(3,),(0,1),(1,2)]]
        A,B,C,D,X,Yr=ranks
        check(ranks==[q+1,2,q+1,q*q+1,q+1,q+1],"cut ranks")
        check(B*D > X*Yr,"strict failure of submodularity")
        check(A*B*C*D > (X*Yr)**2,"strict rectangle discrepancy")
        witnesses.append(ranks)
    mutant("cut-joint-convexity",lambda:check(B*D<=X*Yr,"collinear midpoint"))
    mutant("cut-rectangle",lambda:check(A*B*C*D<=(X*Yr)**2,"unit square"))
    # Exact test of the alternative equality case for abelian graph supports.
    code=[(i,(i+j)%3,j,3*i+j) for i,j in product(range(3),repeat=2)]
    check(cut(code,(1,))*cut(code,(3,)) <= cut(code,(0,1))*cut(code,(1,2)),
          "subgroup support")
    return dict(Jordan_cases=examples,square_witnesses=witnesses)


def split_suite():
    # GNU factor proposes factors. Recursively check Lucas certificates for all primes.
    from math import comb, prod
    cert = {2: [1, []]}
    def factors(n):
        if n == 1:
            return []
        line = subprocess.check_output(["factor", str(n)], text=True, timeout=45)
        fs = list(map(int, line.split(":")[1].split()))
        check(prod(fs) == n and min(fs) >= 2, "factor reconstruction")
        for p in set(fs):
            if p in cert:
                continue
            parts = factors(p - 1)
            a = next((b for b in range(2, min(p, 1000)) if pow(b, p-1, p) == 1 and
                      all(gcd(p, pow(b, (p-1)//q, p)-1) == 1 for q in set(parts))), None)
            check(a is not None, "full order modulo candidate")
            cert[p] = [a, parts]
        return fs

    def radical(n):
        return prod(set(factors(n)))

    def check_triple(r, exponent=32, a=256):
        c = r**exponent
        b = c-a
        check(r >= 3 and b > 0 and gcd(a, b) == 1, "primitive positive triple")
        x, y, z = r**16+16, r**8-4, r**8+4
        check(b == x*y*z and all(gcd(u, v) == 1 for u,v in combinations((x,y,z), 2)),
              "three disjoint factors")
        return x, y, z

    def term(k):
        return 7*k-8+gcd(8, k)

    def inspect_loss(k, coefficient, branch):
        check(0 <= coefficient <= 8*(k-1) and 0 <= branch <= k-1, "loss below excess")
        check(coefficient == 2*sum(k-(j*k+7)//8 for j in range(1, 8)), "ceiling identity")

    rows = []
    for r in range(3, 44, 2):
        x, y, z = check_triple(r)
        a, b, c = (Counter(factors(t)) for t in (x,y,z))
        M = x*y*z
        rad = prod(a)*prod(b)*prod(c)
        check(2*rad*radical(r) <= 2*rad*r and gcd(r, M) == 1, "radical bound")
        L = prod(p**term(k) for p,k in a.items())
        branches = [L*prod(p**(8*(k//2)) for p,k in fc.items()) for fc in (b,c)]
        check(max(branches)*rad**8 <= M**8, "both branch inequalities")
        # Raise to 16 to avoid taking logs. No test assumes a small triple is past the cutoff.
        R = 2*rad*radical(r)
        if R**512 >= r**(32*511):
            check((M//rad)**16 <= 2**16*r**17, "implication at measured radical")
        rows.append([r, rad, min(branches), max(branches), R**512 >= r**(32*511)])
    check(rows[-1][2] % 17**8 == 0, "nonzero marked loss at r=43")
    for k in range(1, 1025):
        inspect_loss(k, term(k), k//2)
    for N in (2, 3, 512, 1001):
        E = 1000*N
        for j in (1, 2, 3, 17, 10000):
            for v in (1, E*j-1, E*j, E*j+1, E*j+j-1, E*(j+1)-1):
                t = max(1, v//E)
                e = v//t
                check(1 <= e <= 2*E and 0 <= E*(v-1-t*(e-1)) <= 2*v, "V grouping")
    def slope(eps, N, b):
        check(N == 1 + (-(-1//eps)), "ceiling")
        check(33-32/(1+eps) == b, "slope")
    slope(F(1,511), 512, F(17,16))
    mutant("split-even", lambda: check_triple(4))
    mutant("split-wrong-constant", lambda: check_triple(3, a=16))
    mutant("split-wrong-exponent", lambda: check_triple(3, exponent=16))
    mutant("split-ceil", lambda: slope(F(1,511), 511, F(17,16)))
    mutant("split-stricter-slope", lambda: slope(F(1,511), 512, F(1)))
    mutant("split-ceiling-branch", lambda: inspect_loss(1, term(1), 1))
    mutant("split-gcd-denominator", lambda: inspect_loss(8, 7*8-8+2*gcd(8,8), 4))
    check(radical(256*3**32*(3**32-256)) == 2*3*rows[0][1], "factor union")
    mutant("split-count-prime-twice", lambda: check(radical(256*3**32*(3**32-256)) ==
                                                   4*3*rows[0][1],"factor 2 occurs once"))
    # Contact in F_p[t] is a negative control for a characteristic-blind proof.
    for p in (3, 5, 7):
        for j in (1,2,3):
            h = p**j
            check(all(comb(h,k)%p == 0 for k in range(1,h)), "Frobenius collapse")
            check(511*h > 512*2, "unbounded degree versus two finite places")
    return dict(columns=["r","rad_M","exp_8_min","exp_8_max","radical_premise_only"],
                rows=rows, lucas_primes=len(cert), largest_prime=max(cert), valuation_cases=1024)


def witt_suite():
    from math import comb
    # BCH evaluation over F_8 = F_2[x]/(x^3+x+1).
    def mul(x,y):
        s = 0
        while y:
            if y&1:
                s ^= x
            x = (x<<1) ^ (11 if x&4 else 0)
            y >>= 1
        return s
    def trace(v):
        w = mul(v,v)
        return v ^ w ^ mul(w,w)
    def moments(cube):
        R = [[(-1)**trace(mul(u,x)^mul(w,cube(x))) for x in range(8)]
             for u,w in product(range(8), repeat=2)]
        for i,j,k,l in product(range(8), repeat=4):
            val = sum(row[i]*row[j]*row[k]*row[l] for row in R)
            check(val == 64*int(all(d%2 == 0 for d in Counter([i,j,k,l]).values())),
                  "fourth joint moment")
    moments(lambda x: mul(mul(x,x),x))
    mutant("Witt-cube-to-square", lambda: moments(lambda x: mul(x,x)))
    # D = d/dz - z^(p-1)d/dY on monomials in the two highest slots.
    def apply(p, poly, sign):
        out = Counter()
        for (i,j),v in poly.items():
            if i:
                out[i-1,j] += v*i
            if j:
                out[i+p-1,j-1] += sign*v*j
        return {k:v%p for k,v in out.items() if v%p}
    def iterate(p, sign):
        for i,j in product(range(p+2),repeat=2):
            X = {(i,j):1}
            for _ in range(p):
                X = apply(p, X, sign)
            check(X == ({(i,j-1):j%p} if j%p else {}), "p-iterate of derivation")
    for p in (2,3,5,7,11):
        iterate(p,-1)
    mutant("Witt-derivation-sign", lambda: iterate(3,1))
    def translate(p, s, a, delta, n, J, j):
        x = a+delta
        ans = sum(comb(n,k)*a**(n-k)*comb(k,j)*delta**(k-j) for k in range(j,J+1))
        check((comb(n,j)*x**(n-j)-ans)%p**(s*(J+1-j)) == 0, "helper Hasse jet")
    for p,s,a,J in product((2,3,5),(1,2,3),(-3,0,7),(2,4,6)):
        for n in range(J+1, J+6):
            for j in range(J//2+1):
                translate(p,s,a,-2*p**s,n,J,j)
    mutant("Witt-helper-one-level-short", lambda: translate(3,2,0,3,4,3,1))
    # Small rational class of simulation inequalities. At u=1/m the optimizing
    # expression is (1-1/m) m^(-1/(m-1)). Compare after powering by m-1.
    for m in range(2,102):
        check((m-1)**(m-1) < m**m, "entropy maximum below one")
        check(F((m-1)**(m-1),m**m) >= F(1,2)**(2*(m-1)), "coarse lower floor")
    # Height/packet order test with k=t^10, S=t^8, delta=1/t.
    def little_o(deg, packet_power, S_power):
        check(deg+packet_power < S_power, "height not little-o of packet mass times S")
    little_o(6,1,8)
    mutant("H1-bounded-ratio", lambda: little_o(7,1,8))
    mutant("H1-vanishing-packet", lambda: little_o(6,3,8))
    # Selection for each predicate does not imply one common selection.
    tests = [{0,1}, {1,2}, {0,2}]
    check(all(a&b for a,b in combinations(tests,2)), "pairwise witnesses")
    mutant("H1-independent-phases", lambda: check(set.intersection(*tests), "empty intersection"))
    return dict(BCH_entries=8**4, primes=[2,3,5,7,11], jet_primes=[2,3,5],
                simulation_m=[2,101])


def spectral_suite():
    from math import comb
    # Irreducibles in the order 1,3,3',4,5. Rows below are multiplicities
    # of individual eigencharacters on generators, with rotation angles
    # 2pi/5 and 4pi/5 in the two 3-dimensional representations.
    dim = (1,3,3,4,5)
    restrictions = {
        2: [(1,1,1,2,3),(0,2,2,2,2)],
        3: [(1,1,1,2,1),(0,1,1,1,2),(0,1,1,1,2)],
        5: [(1,1,1,0,1),(0,1,0,1,1),(0,0,1,1,1),(0,0,1,1,1),(0,1,0,1,1)]
    }
    def dot(a,b):
        return sum(u*v for u,v in zip(a,b))
    def orders(n, prescribed):
        check(dot(dim,n) == prescribed and prescribed >= 0, "regular representation")
        check(dot(n,n) <= prescribed**2, "Foote-Murty")
        out = {}
        for m, rows in restrictions.items():
            check(tuple(map(sum,zip(*rows))) == dim, "cyclic dimensions")
            freq = [dot(row,n) for row in rows]
            check(min(freq) >= 0 and sum(freq) == prescribed, "cyclic sign")
            out[str(m)] = freq
        return out
    signed = (0,-1,1,1,0)
    bad4 = (1,1,1,-1,0)
    R = [orders(signed,4),orders(bad4,3),orders((0,-1,1,0,1),5)]
    # C5,C5' generate A5, intersect trivially. A4 is a point stabilizer.
    mC, mG, mA = R[1]["5"][0], bad4[0], bad4[0]+bad4[3]
    check((mA-mG, 3+mG-2*mC) == (-1,-2), "quotient and join/meet defects")
    mutant("Artin-cyclic-implies-global", lambda: check(min(signed)>=0, "negative irrep order"))
    mutant("Dedekind-quotient", lambda: check(mA>=mG, "A4 versus A5"))
    mutant("Dedekind-compositum", lambda: check(3+mG>=2*mC, "two Sylow 5 fields"))
    mutant("Artin-regular-off-line", lambda: orders(signed,0))
    # A proposed negative control actually PASSES the cyclic tests at degree 2.
    R.append(orders((0,-1,0,0,1),2))
    mutant("Artin-norm-only", lambda: orders((0,2,-1,0,0),3))
    ctl = []
    for n in product(range(-2,3),repeat=5):
        m = dot(n,dim)
        if m in (0,1) and dot(n,n)<=m*m:
            ctl.append((n,m))
    check(len(ctl)==2 and all(n==(m,0,0,0,0) for n,m in ctl), "zero and simple order cases")
    # Virtual completed quotient sqrt(41959) V_6^2/F. Constants have order 0.
    def coupled(g,h,u,v,q):
        check(min(g,h,u,v,q)>=0 and u+v+h==q+2*g, "UVH=QG^2")
        return 2*h-g
    center = [coupled(g,1,g,g,1) for g in (1,3,5)]
    check(center == [1,-1,-3], "41959 central order arithmetic")
    quartet = list(product((F(2,5),F(3,5)),(-1,1)))
    check(sum(coupled(1,0,0,2,0) for _ in quartet)==-4, "reflected formal quartet")
    mutant("41959-lost-numerator-square", lambda: check(center[1] == 1-3, "2h-g"))
    mutant("41959-uncoupled", lambda: coupled(1,0,0,1,0))
    # Real quadratic exceptional zero has residues -1/2 and +1/2.
    residues = [-F(z,2) for z in (1,-1)]
    check(sum(residues)==0 and max(residues)>0, "nonidentity class")
    mutant("quadratic-all-nonpositive", lambda: check(max(residues)<=0, "wrong class"))
    # ERH 1912-1956. Choose a genuine admissible small c for these mock parameters.
    c, delta = F(1,10**19), F(1,2000)
    a, xi = F(1,2)-delta, delta/1000
    check(xi**2*a**2 > 54*c, "Gaussian truncation regime")
    def score(b,g,sign=-1):
        return b-1+c*((1-b)**2+sign*g*g)/2
    mids = [score(b,g) for b,g in quartet]
    check(max(mids) > -F(1,2)+9*delta and mids.count(max(mids)) == 2, "conjugates tie")
    check(score(F(9,10),10**11) < max(mids), "suppress higher real part at large height")
    mutant("Gaussian-imaginary-sign", lambda: check(score(F(9,10),10**11,1)<max(mids),
                                                   "high zero wins with wrong sign"))
    def valuation(x,p):
        k=0
        while x%p==0:
            x//=p
            k+=1
        return k
    def dwork(p,k,sign):
        # pi^(p-1) = -p. Extract pi^k from coefficient of Z^k.
        z = sum(F(sign**j, p**j*factorial(j)*factorial(k-p*j)) for j in range(k//p+1))
        if z:
            v = F(k,p-1)+valuation(z.numerator,p)-valuation(z.denominator,p)
            check(v >= F(k*(p-1),p*p), "Dwork gain at degree "+str(k))
    for p in (2,3,5,7):
        for k in range(2*p*p+1):
            dwork(p,k,1)
    mutant("Dwork-reverse-sign", lambda: dwork(3,3,-1))
    def idempotent(k,m,flip=False):
        n=2*k-1
        A=[sum(comb(n,u)*comb(n-u,i-u)*(-1)**(i-u) for u in range(k,i+1))
           for i in range(n+1)]
        for i in range(n+1):
            coeff=sum(A[j]*comb(j,i)*m**(j-i) for j in range(i,n+1))
            d=(1+(-1)**i)*A[i]
            predicted=(m if i==0 else 0)+A[i]-(d+int(flip and i==k))*m
            check(coeff==predicted, "idempotent bit interpolation")
    for k,m in product(range(1,10),(0,1)):
        idempotent(k,m)
    mutant("bit-general-integer", lambda: idempotent(2,2))
    mutant("bit-coefficient", lambda: idempotent(2,1,True))
    return dict(A5=R, zero_simple=ctl, central= center, quotient=-1, compositum=-2,
                Dwork_coefficients=178, bit_polynomials=9, mock_quartet_size=len(quartet))


def cm_suite():
    # Numeric only. Truncated Epstein theta integral, composite Simpson in u=log t.
    # Run at two resolutions. Agreement is not a rigorous error bound.
    def jets(D,a,b,c,n):
        terms = []
        for x,y in product(range(-17,18),repeat=2):
            t = 2*pi*(a*x*x+b*x*y+c*y*y)/sqrt(D)
            if 0<t<55:
                terms.append(t)
        m1=m2=0.0
        h=6/n
        for i in range(n+1):
            u=i*h
            t=exp(u)
            theta=sum(exp(-z*t) for z in terms)
            w=h/3*(1 if i in (0,n) else 4 if i%2 else 2)
            m1+=w*theta*(t+1)
            m2+=2*w*theta*(t+1+u*(t-1))
        return m1,m2
    out={}
    for D,h,ref in [(167,11,2.914573474246),(283,3,5.994674647)]:
        forms=[]
        for a in range(1,isqrt(D//3)+1):
            for b in range(-a,a+1):
                c,rem=divmod(b*b+D,4*a)
                if rem==0 and a<=c and (b>=0 or (-b<a<c)):
                    forms.append((a,b,c))
        check(len(forms)==h, "reduced forms")
        estimates=[]
        for steps in (512,1024):
            jets_by_form={f:jets(D,*f,steps) for f in forms}
            A,B=map(lambda seq:sum(seq)/h,zip(*jets_by_form.values()))
            mean=sum(2*x+y-x*x for x,y in jets_by_form.values())/h
            var=sum((x-A)**2 for x,y in jets_by_form.values())/h
            tot=2*A+B-A*A
            check(abs(mean+var-tot)<1e-12 and abs(tot-ref)<1e-7, "CM variance / reference")
            estimates.append(tot)
        check(abs(estimates[1]-estimates[0])<1e-7, "CM step halving")
        if D==167:
            diff=jets_by_form[6,1,7][0]-jets_by_form[6,5,8][0]
            check(0.00798<diff<0.00799, "equal imaginary part, unequal class jets")
        else:
            check(mean<0<tot, "mean and orbit have opposite signs")
            mutant("CM-discard-variance", lambda: check(abs(mean-ref)<1e-6, "lost positive variance"))
        out[str(D)]={"classes":h,"point_mean":mean,"variance":var,"orbit":estimates}
    # Exact, separate from the integration. A hypothetical real pair near 0 and 1.
    def pair(x):
        return sum(2/u-1/u**2 for u in (x,1-x))
    check(pair(F(1,100)) < -9700, "mock Siegel pair")
    mutant("CM-real-pair-positive",lambda: check(pair(F(1,100))>=0,"negative Li contribution"))
    return out


def decoy_suite():
    # W20 R5, finite cells. The model does not impose reduction of actual primes.
    d = 1-F(13,15)
    b = F(1,3)
    check(1+b == 4*b == 10*d, "support budget tight")
    # Use a prime alphabet large enough for the signed dyadic dictionary.
    def dictionary(i,s):
        check(all(s%q!=0 for q in range(2,isqrt(s)+1)), "prime quotient")
        R = [F(1), F(-1)]
        for t in range(-i*i, i+1):
            if t:
                R.extend([F(2)**t, -F(2)**t])
        R.extend([F(1),F(1,4),F(1,16)])
        check(len(R)<s, "free cells")
        R.extend([0]*(s-len(R)))
        # For prime s the only rational relation between all s-th roots is their sum.
        check(R[0]==1 and R[0]!=R[-1] and sum(R)==F(21,16), "support and mean")
        return R
    small,big=dictionary(54,262147),dictionary(57,524309)
    # Realize every smaller-cell value in a nested dictionary. Store only totals.
    targets={v:i for i,v in enumerate(big)}
    check(all(v==big[targets[v]] for v in small), "matching across scales")
    mutant("13-15-every-pair-discrepant",lambda: check(small[1]!=big[targets[small[1]]],
                                                      "matched pair"))
    # R9, both families of chart means. Construct a different system of target values.
    N=307
    def terminal(u,v):
        while u>v or v>N*u:
            if u>v:
                u=1+(u-1)%v
            else:
                v=1+(v-1)%(N*u)
        return u,v
    rows=[]
    for v in range(1,36):
        cells=[terminal(u,v) for u in range(1,v+1) if gcd(u,v)==1]
        rows.append((v,0,0,cells,(max(1,v-1),v),F(v*v-3,v+1)))
    for u,t in product(range(3,18),range(1,N)):
        V=[v for v in range(t,N*u,N) if gcd(u,v)==1]
        check(max(V)>2*u,"private chart entry")
        rows.append((2*u,1,t,[terminal(u,v) for v in V],(u,max(V)),F(t-u,t+u)))
    weights={}
    for _,_,_,cells,pivot,target in sorted(rows):
        check(pivot in cells and pivot not in weights,"fresh terminal pair")
        residual=target*len(cells)-sum(weights.setdefault(i,0) for i in cells)
        weights[pivot]=residual/cells.count(pivot)
    def verify():
        for _,_,_,cells,pivot,target in rows:
            check(sum(weights[i] for i in cells)==target*len(cells),"prescribed mean")
    verify()
    for x,y in product(range(1,40),range(1,50)):
        if gcd(x,y)==1:
            check(terminal(x,y)==terminal(x+y,y)==terminal(x,y+N*x), "two periods")
    weights[1,1]+=1
    mutant("4-5-corrupt-pivot",verify)
    weights[1,1]-=1
    # Independent Rademacher signs on primes. Use the determinant-one trace
    # 1 recurrence at all these toy primes, and group by squarefree part.
    ps=(2,3,5,7,11,13)
    def column(n):
        mask,h=0,1
        for j,p in enumerate(ps):
            d=0
            while n%p==0:
                d+=1
                n//=p
            mask |= (d%2)<<j
            h *= (1,1,0,-1,-1,0)[d%6]
        return None if n!=1 else (mask,h)
    coeff=defaultdict(int)
    diagonal=0
    for n in range(1,65):
        c=column(n)
        if c is not None:
            mask,h=c
            coeff[mask]+=h*n
            diagonal+=(h*n)**2
    vals=[sum(v*(-1)**((z&m).bit_count()) for m,v in coeff.items()) for z in range(64)]
    true=sum(x*x for x in vals)//64
    check(sum(x*x for x in vals)==64*sum(v*v for v in coeff.values()),"Walsh covariance")
    mutant("Rademacher-independent-integers",lambda:check(diagonal==true,"square-class cross terms"))
    return dict(cell_sizes=[len(small),len(big)], means=len(rows), signs=len(vals),
                second_moment=true, diagonal=diagonal)


def period_suite():
    from math import comb, prod
    # ZP 12516-65, contracted exterior identity on every column.
    tested=0
    def clifford(r, signed):
        mu=[F((-1)**j*2**j,3**(r-j)) for j in range(r)]
        eps=[(1,0,-1)[j%3] for j in range(r)]
        scalar=sum(a*b for a,b in zip(eps,mu))
        diag=[prod(mu[j] for j in range(r) if (m>>j)&1) for m in range(1<<r)]
        def op(v, contraction):
            res=Counter()
            for m,a in v.items():
                for j in range(r):
                    bit=1<<j
                    if bool(m&bit) != contraction:
                        continue
                    sg=(-1)**((m&(bit-1)).bit_count()) if signed else 1
                    weight=eps[j] if contraction else F(diag[m^bit],diag[m])
                    res[m^bit]+=sg*a*weight
            return res
        for i in range(1<<r):
            col={i:1}
            left=op(op(col,False),True)
            left.update(op(op(col,True),False))
            check({k:v for k,v in left.items() if v}=={i:scalar}, "Clifford cross terms")
    for r in range(1,9):
        clifford(r,True)
        tested+=2**r
    mutant("ZP-drop-Koszul-sign", lambda:clifford(3,False))
    # P 2879-89. Exact mean degree with the slack variable.
    for h,d in product(range(1,8),range(1,11)):
        total=sum(i*comb(i+h-1,h-1) for i in range(d+1))
        check(total*(h+1)==comb(d+h,h)*h*d,"weak compositions")
    # H1 entropy examples on full dyadic wires. Read upper half of a label,
    # before and after a shear by a cold (hidden) uniform coordinate.
    for r in range(1,5):
        m=2**r
        N=m*m
        count=Counter((x//m, ((x+y)%N)//m) for x,y in product(range(N),repeat=2))
        check(len(count)==m*m and set(count.values())=={m*m}, "conditional uniformity")
        check(gcd(1,N)==1 and gcd(2,N)>1, "automorphism guard")
    mutant("H1-shear-zero-entropy",lambda:check(len(count)==m,"joint support exceeds marginal"))
    def ord2(n):
        return (n & -n).bit_length()-1
    def doubling(g):
        check(ord2(g*g-1)==1+ord2(g-1),"level four valuation")
    for u in range(1,101):
        doubling(1+4*u)
    mutant("ZP-level-two",lambda:doubling(3))
    def orders(d,m):
        return [j*m for j in range(d+1)]
    x,y=orders(5,1),orders(5,7)
    check([v>0 for v in x]==[v>0 for v in y],"same evaluation kernel")
    mutant("period-kernel-determines-jets",lambda:check(sum(x)==sum(y),"different means"))
    return dict(exterior_columns=tested, composition_cases=70, dyadic_levels=[4,16,64,256])


def lean_suite():
    """Pinned source scan, not elaboration. Retain raw hits (including comments).
    Follow simple OAI imports to a fixed point. Never run source commands.
    """
    root = args.source
    base = args.work / ("lean-" + digest(Path(__file__).read_bytes()))
    base.mkdir(parents=True, exist_ok=True)
    cfgs = ("ClassicalABC EffectiveABC SharpHigherABC TruncatedVojta UnboundedVojta "
            "EffectiveVojta EffectiveZilberPink ExtendedRiemannHypothesis HeckeArtin "
            "PadicSchanuel Schanuel RiemannZetaValues AlgebraicIndependenceEPi "
            "AlgebraicIndependenceExpPi ComplexFourExponentials ComplexLogarithms "
            "CurvePeriodApproximation CurvePeriodSubspace ExponentialPowers FourExponentials "
            "HoffmanBasis MinimalFourTermException PadicLogarithms PiPolynomialApproximation "
            "SchanuelDiscrepancies TranscendentalExpExp ZagierMZV").split()
    areas = ["NumberTheory/" + a + "/" for a in
             ["ABC", "Vojta", "EffectiveVojta", "ExtendedRiemannHypothesis", "Transcendence"]]
    areas.append("AlgebraicGeometry/ZilberPink/")
    files = {}
    for line in git(root, "ls-tree", "-r", PIN+":lean/OAI").decode().splitlines():
        spec, path = line.split("\t")
        if path.endswith(".lean"):
            files[path] = spec.split()[-1]
    def raw(p):
        return git(root, "show", PIN + ":lean/" + p).decode()
    check(raw("lean-toolchain").strip()=="leanprover/lean4:v4.34.1", "toolchain pin")
    patterns = re.compile(rb"\b(?:axioms?|sorry|admit|sorryAx|native_decide|ofReduceBool|ofReduceNat|mkSorry|mkSyntheticSorry|axiomDecl|addDecl|unsafeCast|run_tac|implemented_by|extern)\b")
    imports = re.compile(rb"(?m)^[ \t]*(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+(?:all[ \t]+)?OAI\.([^\s;]+)")
    def scan(data):
        return [sorted({x.decode().replace(".","/")+".lean" for x in imports.findall(data)}),
                [[m.group().decode(),1+data.count(b"\n",0,m.start())] for m in patterns.finditer(data)]]
    def cfg(d):
        check(set(d["permitted_axioms"])=={"propext","Quot.sound","Classical.choice"},
              "unapproved comparator configuration")
        check(d["solution_module"].startswith("OAI."), "solution path")
    # Only classify files with raw matches. Nested comments, line comments and
    # ordinary quoted strings. This is a lexical screen, not the Lean parser.
    def outside_comments(data):
        level = 0
        matches = []
        toks = re.compile(rb'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|' + patterns.pattern)
        i=0
        while i<len(data):
            if level:
                m=delims.search(data,i)
            else:
                m=toks.search(data,i)
            if m is None:
                break
            v=m.group()
            if v==b"/-":
                level+=1
            elif v==b"-/" and level:
                level-=1
            elif patterns.fullmatch(v):
                matches.append([v.decode(),data.count(b"\n",0,m.start())+1])
            i=m.end()
        if level:
            raise ValueError("unclosed comment in source scan")
        return matches
    delims = re.compile(rb'/-|-/')
    check(outside_comments(b"/- /- axiom -/ sorry -/ -- admit\naxiom z : True")==[["axiom",2]],
          "nested-comment control")
    registry = raw("formalization.yaml")
    targets = {}
    for k,n,p in re.findall(r"- comparator_config: ComparatorChallenges/(\w+)\.json\s+declaration: (\S+)\s+file: (\S+)",registry):
        if k in cfgs:
            targets[n]=[k,p]
    comp = {}
    todo = {p for p in files if p.startswith(tuple(areas))}
    for key in cfgs:
        data = json.loads(raw("ComparatorChallenges/"+key+".json"))
        cfg(data)
        fixture = raw(data["challenge_module"].replace(".","/")+".lean")
        sol = data["solution_module"].replace(".","/")[4:]+".lean"
        check(sol in files, "solution module exists")
        for n in data["theorem_names"]:
            check(n in targets and targets[n][0]==key and targets[n][1][4:] in files,"manifest "+n)
        todo.add(sol)
        comp[key]=[sol, data["theorem_names"], scan(fixture.encode())[1]]
    check(len(targets)==sum(len(x[1]) for x in comp.values())==63,"catalogue")
    check(len(set(x[1] for x in targets.values()))==23,"declaration files")
    mutant("lean-extra-axiom",lambda:cfg(dict(data,permitted_axioms=data["permitted_axioms"]+["sorryAx"])))
    mutant("lean-injected-term",lambda:check(not scan(b"theorem a : True := by sorry")[1],"hole"))
    seen = set()
    missing, hits = set(), {}
    graph = {}
    first = len(todo)
    while todo:
        new = set()
        todo = sorted(todo)
        for pos in range(0,len(todo),512):
            group = todo[pos:pos+512]
            identity = digest(json.dumps([(p,files[p]) for p in group]).encode())
            cache = base / (identity+".json")
            if cache.exists():
                chunk = json.loads(cache.read_text())
            else:
                env = dict(os.environ,GIT_NO_LAZY_FETCH="1",GIT_ALLOW_PROTOCOL="none")
                payload = "".join(files[p]+"\n" for p in group).encode()
                data = subprocess.check_output(["git","-C",str(root),"cat-file","--batch"],
                                               input=payload,env=env)
                at, chunk = 0, {}
                for p in group:
                    end = data.index(b"\n",at)
                    oid, kind, size = data[at:end].split()
                    if kind!=b"blob" or oid.decode()!=files[p]:
                        raise ValueError("git object mismatch")
                    at = end+1
                    chunk[p]=scan(data[at:at+int(size)])
                    at += int(size)+1
                tmp=cache.with_suffix(".part-"+str(os.getpid()))
                tmp.write_text(json.dumps(chunk))
                os.replace(tmp,cache)
            check(set(chunk)==set(group), "incomplete source batch")
            for p,(deps,found) in chunk.items():
                graph[p]=deps
                if found:
                    hits[p]=found
                for dep in deps:
                    (new if dep in files else missing).add(dep)
            seen.update(group)
        todo = new-seen
    def closure(p):
        visited=set()
        todo=[p]
        while todo:
            here=todo.pop()
            if here in visited:
                continue
            visited.add(here)
            todo.extend(d for d in graph[here] if d in graph)
        return [len(visited),sum(p in hits for p in visited),
                [a for a in areas if any(p.startswith(a) for p in visited)]]
    active = {}
    for path in sorted(hits):
        remain = outside_comments(raw("OAI/"+path).encode())
        if remain:
            active[path] = remain
    jac = "AlgebraicGeometry/ZilberPink/Jacobi/CurveInduction/"
    gate = "NumberTheory/Transcendence/PeriodBounds/HodgeBounds/FourierGates/"
    identifiers = {jac+"Interior.lean":117, jac+"System.lean":98, gate+"Actual.lean":94,
                   gate+"ActualArrays.lean":90,gate+"VariationBounds.lean":38}
    check(active=={p:[["admit",n]] for p,n in identifiers.items()}, "inspect unexpected token")
    check(first==15848 and len(seen)==16035 and not missing, "import inventory")
    check([k for x in comp.values() for k,n in x[2]]==["sorry"]*63,"fixture inventory")
    return dict(configs=comp, noncomment_hits=active, declarations=targets, first=first, closure_size=len(seen), unresolved=sorted(missing),
                paths={a:sum(p.startswith(a) for p in files) for a in areas+["NumberTheory/ABC/Effective/"]},
                closures={key:closure(val[0]) for key,val in comp.items()}, raw_hits=hits)


def intake_suite():
    """Independent integer checks for the 350a94c deductions, without loading its code."""
    from math import prod
    from itertools import permutations
    # Dense polynomials, constant term first.
    def add(a,b,s=1):
        return [(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b)))]
    def mul(*factors):
        a=[1]
        for b in factors:
            c=[0]*(len(a)+len(b)-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    c[i+j]+=x*y
            a=c
        return a
    def reduced(a):
        a=[x%13 for x in a]
        while a and not a[-1]:
            a.pop()
        return a
    def squarefree(a):
        b=reduced([i*a[i] for i in range(1,len(a))])
        check(len(reduced(a))==len(a), "degree drops")
        while b:
            while len(a)>=len(b):
                off=len(a)-len(b)
                a=reduced(add(a,[0]*off+b,-a[-1]*pow(b[-1],-1,13)))
            a,b=b,a
        check(len(a)==1, "repeated geometric mark")
    P=mul([-256]+[0]*7+[1],[-1,1],[-1,2])
    for i,(f,b,d) in enumerate([([-1,2],[0,16,-16],[1,4,-4]),
                                ([-2,1],[0,0,-16,16],[-4,4,1])]):
        a=mul([-1],f,f,f,f)
        check(add(a,b,-1)==mul([-1],d,d), "square factor")
        g=mul([-1],add(a,b,8))
        tp,tm=add(a,b,2),add(a,b,-4)
        diff=add(a,b,-1)
        check(add(mul(diff,diff,g,[-1]),mul(a,b,b),27)==mul(tp,tp,tp),"first cube")
        check(add(mul(diff,g,g),mul(a,a,b),-27)==mul(tm,tm,tm),"second cube")
        P=mul(P,d,g,tp,tm)
    check(len(P)==39 and P[-1]==-32768 and P[0]==2**22 and gcd(*P)==1,"primitive form")
    squarefree(P)
    J=[0]*154
    J[1::4]=P
    squarefree(J)
    norm=sum(map(abs,P))
    check(norm==836239477423071446 and norm<2**60,"prescribed log allowance")
    check(153-(152-F(1,16))==F(17,16),"joint budget")
    mutant("OA08-double-F1",lambda:squarefree(mul(P,[-2,1])))
    mutant("OA08-lost-infinity",lambda:check(153-(151-F(1,16))<=F(17,16),"one less mark"))
    # exp(40) < (11/4)^40, so -40 would not pay even the coefficient norm.
    mutant("OA08-minus-forty",lambda:check(norm<F(11,4)**40,"constant too small"))
    def fibre(d):
        check(d+1-153==d-152 and d%156==0 and d&(d-1)!=0,"Belyi complement")
    for d in (156,312,156*37):
        fibre(d)
    mutant("OA37-wrong-fibre",lambda:check(2*d-(d-1)==d,"lost one root"))
    r,q=67121,463297
    x=r**16+16
    check(all(q%i for i in range(2,isqrt(q)+1)) and x%q**2==0 and x%q**3!=0,"valuation two")
    check(14-8+gcd(8,2)==8 and q**128>x**9,"cutoff needed")
    mutant("OA05-uniform-small-r",lambda:check(q**128<=x**9,"false power inequality"))
    # Numeric sample independent of the implication at gigantic cutoffs.
    for n in range(128):
        check(64000*(n+3)>12*n+90 and 10**15*(n+2)>12*n+90, "tower innermost terms")
    check(F(1,511)/(1+2*F(1,511))==F(1,513),"multiplier parameter")
    mutant("lean-confuse-tau",lambda:check(F(1,513)==F(1,512),"different log targets"))
    # Reconstruct the 66 columns of the round-nine period frame (Git blob
    # 88056d1eaf17f34e6438e71eec4b3107d464695b, 'terms' only).
    X=[[-1,-1],[-1,-1],[1,1],[1,1],[-1,-1],[-1,-1],[-1,-1],[1,1],[2,2],[-1,-1],[1,1],[-1,-1],[1,1],[-1,-1],[-1,-1],[2,2],[-1,-1],[-1,-1],[208,68],[8,8],[32,-8],[270,-90],[200,70],[208,68],[192,-48],[25,-35],[-4,6],[208,68],[270,-90],[192,72],[270,-90],[208,68],[4,4],[264,-66],[198,198],[270,-90],[184,184],[416,156],[180,90],[360,180],[276,276],[270,-90],[832,-408],[-13,-13],[200,70],[256,96],[270,-90],[8,8],[720,360],[480,-120],[270,-90],[585,-195],[192,-48],[256,96],[64,-16],[240,240],[360,-720],[416,136],[416,156],[720,360],[416,-104],[132,132],[264,-66],[809,149],[480,-720],[360,-120]]
    def measure(Y,c,I):
        minors=[x*v-y*u for (x,y),(u,v) in combinations(Y,2)]
        check(gcd(*(x for col in Y for x in col))==c and gcd(*minors)==I,"image index")
        tr=sum(x*x+y*y for x,y in Y)
        det=sum(t*t for t in minors)
        check(tr*tr>=4*det>0, "archimedean gap nonnegative")
        u,v,w=[sum(F(a[i]*a[j],sum(x*x for x in a)) for a in Y) for i,j in ((0,0),(0,1),(1,1))]
        check(u+w==len(Y) and 81*(len(Y)**2-4*(u*w-v*v))<=64*len(Y)**2,"unit leverage")
        return (F(I,c*c), F(tr*tr,4*det),u*w-v*v)
    check(len(X)==66, "frame width")
    Y=[[32*x,32*y] for x,y in X]
    B=X[:3]+[list(map(sum,zip(*X[3:])))]
    a,b=measure(X,1,10),measure(B,1,13440)
    check(a==measure(Y,32,10240) and b[0]/a[0]==1344, "gap invariance and regrouping")
    mutant("OA19-Walsh-index",lambda:measure(Y,32,10))
    # Halfway between consecutive dual planes, then the two norm comparisons.
    for d in range(1,65):
        check(F(1,2*d)<=F(1,2)<=F(d,2),"transference constants")
    check(F(11*16+4,15*16+4)==F(45,61),"depth two")
    # All seven monomial rows and the squared norm, independently of the C_n test.
    def cone(v):
        m,x,y,z,w=v
        p=x+y
        check(min(m,w,m+z,p,p+z,x+z+w,y+z+w)>=0,"monomial positivity")
        M=m+3*p+4*z+5*w
        check(sum(t*t for t in v)<=M*M,"norm of Heilbronn vector")
        return M-m
    for j in range(1,100):
        check(cone((j,(j+1)//2,(j+1)//2,-j,j//2))==(3*j+1)//2,"quintic minimum")
        check(cone((0,-j,j,j,0))==4*j,"triplet minimum")
    mutant("OA24-strengthen-sign",lambda:check(cone((1,1,1,-1,0))>=3,"quintic gap two"))
    group=[g for g in permutations(range(5)) if
           sum(g[i]>g[j] for i,j in combinations(range(5),2))%2==0]
    check(len(group)==sum(sum(g[g[i]]==i for i in range(5))-1 for g in group)==60,
          "prime square indicator")
    check(F(1,2)-F(1,4)==F(1,4) and (1-F(1,96))**2>F(97,100),"nearest ordinate bound")
    # Smith index and archimedean trace are separate in a short full Hankel block.
    for n in range(1,25):
        rows=[[n*(i+j+1) for j in range(4)] for i in range(2)]
        minors=[rows[0][i]*rows[1][j]-rows[1][i]*rows[0][j] for i,j in combinations(range(4),2)]
        check(gcd(*minors)==n*n and sum(v*v for v in minors)==20*n**4,"Hankel index and Gram")
        check(sum(x*x for y in rows for x in y)**2 >=4*sum(v*v for v in minors),"trace term")
    return dict(norm=norm, degree=154, squarefree_mod=13, split_witness=[r,q,2],
                frame_indices=[10,13440,10240], cone_depths=99, hankel_scales=24)

suites = [
    ("intake", intake_suite), ("lean", lean_suite),
    ('source', source_suite),
    ('tensor', tensor_suite),
    ('flattening', flattening_suite),
    ('split', split_suite),
    ('witt', witt_suite),
    ('spectral', spectral_suite),
    ('cm', cm_suite),
    ('decoy', decoy_suite),
    ('period', period_suite),
]
minimum = 59

def run():
    manifest = provenance(args.source)
    ident = digest(Path(__file__).read_bytes() + json.dumps(manifest, sort_keys=True).encode())
    work = args.work.resolve()
    if not (work == WORK or WORK in work.parents) or args.source.resolve() != ROOT:
        raise ValueError("use the designated checkpoint and source directories")
    work.mkdir(parents=True, exist_ok=True)
    state = work / ("audit-" + ident + ".json")
    record = {"identity": ident, "manifest": manifest, "done": {}}
    if state.exists():
        record = json.loads(state.read_text())
        check(record["identity"] == ident and record["manifest"] == manifest, "cache identity")
    for title, fn in suites:
        if title in record["done"]:
            print("RESUME", title, record["done"][title]["counts"])
            continue
        counts.clear()
        rejections.clear()
        data = fn()
        record["done"][title] = dict(data=data, counts=dict(counts), rejected=list(rejections))
        buf = state.with_suffix(".partial-" + str(os.getpid()))
        buf.write_text(json.dumps(record, indent=2, sort_keys=True, allow_nan=False) + "\n")
        os.replace(buf, state)
        print("SAVED", title, counts, flush=True)
    all_names = [n for d in record["done"].values() for n in d["rejected"]]
    check(len(all_names) == len(set(all_names)) >= minimum, "unique rejection floor")
    total = sum(d["counts"]["accepted_conditions"] for d in record["done"].values())
    print("PASS", total, "conditions", len(all_names), "rejected", state)


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--work", type=Path, default=WORK)
    arg.add_argument("--source", type=Path, default=ROOT)
    args = arg.parse_args()
    run()
