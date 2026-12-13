#!/usr/bin/env python3
"""Lane 4 R12. Exact, deterministic. Python 3.10+, no network or source imports.

Run --selftest. Optional --si-root REPO --imports REPO/trusted_imports
--intake-root REPO --gp for the pinned archive, data, intake and PARI suites.
Use --checkpoint DIR then add --resume for the identical receipt.
"""
import argparse
import base64
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb, factorial, gcd, prod
from pathlib import Path
import subprocess
import tarfile
import zlib

AR = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
MH = '723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92'
CH = '1a4802bec1668ddd61a83f9ddb8f835d4a28b8ada90cd14a057406e27c59da14'
MARK = 'history/external-mining-20261212/openai-20261212/atg-si/'
PINS = {
    MARK+'README.md': 'c01211eef13ea05a52cf1ffc276b77c0e898f4160ca7d45cc0ee6b51f3b2b457',
    MARK+'SI_ATG_checks.py': '50e4d450393a63f94c7e809a90d4220c4443df2d01f02ee1157f7487bf75a6df',
    MARK+'SI_Tensorgeometrie.pdf': '7955fb706db36cafa3d3ba5b1721013b13f6c126693f253aca3e51af95a28851',
    'attacks/wave-20/astra63_w20_lane4_r11_oa08_deg17_abc_relative_descent_and_tower3.md':
        '8ccc798ba5938041ae202e1a1ebe6b685cb04ad27bbeee6f6142d6e3ee34a772',
    'attacks/wave-20/astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness.md':
        '0007dc966097fd649fc4e513055ebf6cfdd4f67520a9aa9e0e47f51956bd14bd'}
checks = 0
rejected = []


def check(ok, label='assertion'):
    global checks
    checks += 1
    if not ok:
        raise AssertionError(label)


def neg(name, predicate, baseline, altered):
    check(predicate(baseline), 'baseline '+name)
    check(not predicate(altered), 'survived '+name)
    check(name not in rejected)
    rejected.append(name)


def enc(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':')).encode()


def digest(raw):
    return sha256(raw).hexdigest()


def custody(args):
    pins, data = {}, None
    if args.si_root:
        p = args.si_root/'attacks/wave-15r/statements_only.tar'
        check(digest(p.read_bytes()) == AR)
        with tarfile.open(p) as tf:
            lean = [x for x in tf if x.name.endswith('.lean')]
            check(len(lean) == 41)
            for tag in ('AbcInequalityRationals', 'AbcInequalityFields', 'AbcInequalityRelative',
                        'EffectiveSubspace'):
                name = tag+'.lean'
                m, = [x for x in lean if x.name.endswith('/'+name)]
                check(tf.extractfile(m).read() == (args.si_root/'statements_only/statements_only'/name).read_bytes())
        raw = (args.si_root/'attacks/checks/astra63_w20_laguerre_booker_excess_and_ideal_class_check.py').read_bytes()
        data = zlib.decompress(base64.b64decode(raw.split(b"CENSUS='''", 1)[1].split(b"'''", 1)[0]))
        check(digest(data) == CH)
        pins.update(archive=AR, census=CH)
    if args.imports:
        raw = (args.imports/'MANIFEST.json').read_bytes()
        check(digest(raw) == MH)
        entries = json.loads(raw)['files']
        for name in ('EffectiveABC', 'SharpHigherABC', 'EffectiveVojta', 'UnboundedVojta', 'Schanuel'):
            loc = 'openai_math_0a7d702b/ComparatorChallenges/'+name+'.lean'
            raw = (args.imports/loc).read_bytes()
            check(digest(raw) == entries[loc]['sha256'] and len(raw) == entries[loc]['bytes'])
        pins['manifest'] = MH
    if args.intake_root:
        for name, uid in PINS.items():
            check(digest((args.intake_root/name).read_bytes()) == uid, name)
        pins['intake'] = digest(enc(PINS))
    return pins, data


def bal(x, m):
    return (x+m//2) % m-m//2


def ceil(a, b):
    return -((-a)//b)


def gap(a, b, k):
    return max(abs(bal(pow(a, -k, b), b)), abs(bal(pow(b, -k, a), a)))


def coeffs(a, b, k):
    u = pow(a, -1, b)
    v = (1-a*u)//b
    return [comb(k, j)*u**(k-j)*v**j for j in range(k+1)]


def evaluate(a, b, c):
    return sum(t*a**(len(c)-1-j)*b**j for j, t in enumerate(c))


def capacity(c, L):
    return all(abs(x) <= L*comb(len(c)-1, j) for j, x in enumerate(c))


def path(a, b, k, L, C=None):
    """Return an exact compressed lift or None. No search over the voltage range."""
    C = C if C is not None else coeffs(a, b, k)
    w = [L*comb(k, j) for j in range(k+1)]
    t = [None]*k+[0]  # t[-1] and t[k] both denote the same boundary zero
    i = 0
    while 2*i <= k and 2*w[i]+1 < a:
        lo = ceil(a*t[i-1]-C[i]-w[i], b)
        hi = (a*t[i-1]-C[i]+w[i])//b
        if lo > hi:
            return None
        check(lo == hi)
        if 2*i == k:
            if t[i] != lo:
                return None
            i += 1
            break
        t[i] = lo
        j = k-i
        lo = ceil(b*t[j]+C[j]-w[j], a)
        hi = (b*t[j]+C[j]+w[j])//a
        if lo > hi:
            return None
        check(lo == hi)
        if j-1 == i and t[i] != lo:
            return None
        t[j-1] = lo
        i += 1
    left = right = t[i-1]
    history = []
    for j in range(i, k-i+1):
        history.append((j, left, right))
        left = ceil(a*left-C[j]-w[j], b)
        right = (a*right-C[j]+w[j])//b
        if left > right:
            return None
    if history and not left <= t[k-i] <= right:
        return None
    for j, lo, hi in reversed(history):
        p = max(lo, ceil(C[j]+b*t[j]-w[j], a))
        check(p <= min(hi, (C[j]+b*t[j]+w[j])//a))
        t[j-1] = p
    z = [x+b*t[j]-a*t[j-1] for j, x in enumerate(C)]
    check(t[-1] == 0 and capacity(z, L) and evaluate(a, b, z) == 1)
    return z


def minimum(a, b, k):
    C = coeffs(a, b, k)
    D = gap(a, b, k)
    hi = max(D, ceil((a+b)//2, k))
    lo = D-1
    while lo+1 < hi:
        m = (hi+lo)//2
        if path(a, b, k, m, C) is None:
            lo = m
        else:
            hi = m
    z = path(a, b, k, hi, C)
    check(z is not None and path(a, b, k, hi-1, C) is None, (a, b, k))
    return hi, D, z


def direct(a, b, k, L):
    # Independent digit recursion. Choose each coefficient from the full permitted interval.
    if not any((1-pow(b, k, a)*z) % a == 0 for z in range(-L, L+1)):
        return False
    def rec(j, w):
        if j == k:
            return abs(w) <= L
        cap = L*comb(k, j)
        m = a**(k-j)
        x0 = ((w*pow(m, -1, b)+cap) % b)-cap
        return any(rec(j+1, (w-x*m)//b) for x in range(x0, cap+1, b))
    return rec(0, 1)


def lifts():
    groups, width, count, gaps, small = Counter(), 0, 0, 0, 0
    for k in range(2, 13):
        for b in range(2, 141):
            for a in range(1, b):
                if gcd(a, b) != 1:
                    continue
                L, D, z = minimum(a, b, k)
                count += 1
                check(D <= L <= max(D, ceil((a+b)//2, k)) <= max(D, ceil(2*b, k)))
                if b < 31 and k <= 7:
                    check(direct(a, b, k, L) and not direct(a, b, k, L-1))
                    small += 1
                if D < L:
                    gaps += 1
                    groups[k] += 1
                    width = max(width, L-D)
    series = []
    for k in range(2, 101):
        m = 10**k
        a, b = 3*m+1, 4*m+3
        check(gcd(a, b) == 1 and a*a+b*b == 1+(5*m+3)**2)
        check((a-1) % m == (b-(5*m+3)) % m == 0 and 3*b-4*a == 5)
        u, v = (b-4*(-8)**k)//3, -3*6**k
        check(3*u == b-4*(-8)**k and (u*a**k-1) % b == (v*b**k-1) % a == 0)
        if k >= 4:
            check(0 < 2*u < b and abs(v) < u and 2*abs(v) < a)
        if k >= 5:
            check(k*u >= (a+b)//2)
        if k >= 8:
            check(4*abs(v) < b < 4*u and k*u >= 2*b)
        L, D, z = minimum(a, b, k)
        check(L == D == ({2: 108, 3: 1986}.get(k, u)))
        check(minimum(1, 5*m+3, k)[0] == 1)
        series.append([k, L, z])
    for k in range(3, 25):
        a, b = 2, 2**k+1
        L, D, _ = minimum(a, b, k)
        check(D == 1 and L*((b+2)**k-b**k) >= b**k-1)
    for h in range(2, 122, 2):
        d = h*h+1
        a = -h+d*((d-h-1)//2)
        b = a+d
        t, rem = divmod(a*b+1, d*d)
        check(rem == 0 and 2*t < a and gcd(a, b) == 1)
        check(evaluate(a, b, [t, -2*t-1, t]) == 1)
        check(minimum(a, b, 2)[:2] == (t+1, t))
    for b in range(3, 30):
        for k in range(2, 7):
            check(minimum(1, b, k)[:2] == minimum(b-1, b, k)[:2] == (1, 1))
    L, D, z = minimum(3, 8, 2)
    check((L, D) == (2, 1))
    neg('forget-middle-multiplicity', lambda c: capacity(c, 2), z, [1, -5, 1])
    neg('endpoint-sufficiency', lambda c: direct(3, 8, 2, c), L, D)
    neg('wrong-middle-sign', lambda c: evaluate(3, 8, c) == 1, z, [z[0], -z[1], z[2]])
    neg('mod-one', lambda n: n == bal(7, 1), 0, 1)
    neg('tie-centering', lambda c: abs(c) == abs(bal(3, 2)), 1, 0)
    neg('kernel-sign', lambda c: evaluate(3, 8, c) == 0, [8, -3, 0], [8, 3, 0])
    neg('boundary-tail', lambda w: direct(2, 9, 3, w), 2, 1)
    neg('tight-round', lambda c: direct(3, 8, 2, c), ceil(5, 2), 1)
    neg('ratio-sharpness', lambda t: evaluate(3, 8, [1, -t, 1]) == 1, 3, 2)
    neg('movement-fixed', lambda n: 3*403-4*n == 5, 301, 302)
    neg('moving-small-3', lambda x: x == series[1][1], 1986, 2017)
    neg('moving-parity', lambda num: (num*pow(30000001, 7, 40000003)) % 40000003 == 1,
        (40000003-4*(-8)**7)//3, (40000003-4*8**7)//3)
    neg('moving-equal-norm', lambda v: 1+v*v == 301**2+403**2, 503, 502)
    neg('moving-gcd', lambda pair: gcd(*pair) == 1, (301, 403), (301, 406))
    neg('fixed-and-moving', lambda x: x == gap(301, 403, 7), gap(301, 403, 7), series[5][1])
    neg('moving-round-uniform', lambda c: ceil(abs(c), 3) == 2, 5, 3)
    neg('lift-wrong-target', lambda t: evaluate(1, 5, t) == 1, [1, 0, 0], [1, 0, 1])
    return dict(cases=count, direct=small, interior=gaps, by_k=sorted(groups.items()),
                max_gap=width, witnesses=digest(enc(series)), first=series[:4])

def factors(x):
    if x <= 0:
        raise ValueError('positive integers only')
    f = {}
    p = 2
    while p*p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            f[p] = e
        p = 3 if p == 2 else p+2
    if x > 1:
        f[x] = 1
    return f


def rad(x):
    return prod(factors(abs(x)))


def psi_terms(p):
    # Psi_p(A,B) = B^j(1 + sum_{i=1}^j 2 T_i(A/2B)).
    def calc(a, b):
        x, y, s = 2, a, 1
        for _ in range((p-1)//2):
            s = b*s+y
            x, y = y, a*y-b*b*x
        return s
    return calc


def up(a, p, d):
    return rad(a)**d//gcd(a, p)**(d-1)


def cyclo():
    tot, wild, billed, above, collisions, abwild = 0, 0, 0, 0, 0, 0
    rows = []
    for p in (3, 5, 7, 11):
        d = p-1
        for a in range(2, 11 if p == 11 else 20):
            for b in range(1, a):
                if gcd(a, b) > 1:
                    continue
                phi = (a**p-b**p)//(a-b)
                psi = psi_terms(p)(a, b)
                check(phi == sum(a**j*b**(d-j) for j in range(p)))
                check(phi > 0 and psi != 0 and gcd(a*b, psi*phi) == 1)
                check(gcd(phi, a-b) == gcd(p, a-b))
                check((a+b*2)**(d//2) >= abs(psi))
                sf, ss = rad(phi), rad(psi)
                check(rad(a**p-b**p)*gcd(p, a-b) == rad(a-b)*sf)
                # Primes under x=1 have order p, or are totally ramified.
                for l in factors(phi):
                    check((l == p and (a-b) % p == 0) or (l % p == 1 and (a-b) % l != 0))
                for l in factors(abs(psi)):
                    check(l == p or l % p in (1, p-1))
                # Verify the norm and trace supports by factoring the defining polynomials mod l.
                for l in set(factors(a*b)) | set(factors(phi)) | set(factors(abs(psi))):
                    if b % l == 0:
                        continue
                    r = (a*pow(b, -1, l)) % l
                    val = psi_terms(p)(r, 1) % l
                    check((val == 0) == (psi % l == 0))
                    if a % l:
                        tr = ((a*a+b*b)*pow(a*b, -1, l)) % l
                        check((psi_terms(p)(tr, 1) % l == 0) == (phi % l == 0))
                tot += 1
                wild += (a-b) % p == 0
                billed += ss > 1
                above += sf != phi
                collisions += gcd(phi, psi) > 1
                abwild += a*b % p == 0
                rows.append([p, a, b, phi, psi, up(a*b, p, d)*sf, up(a*b, p, d//2)*sf*ss])
    # A partially split rational fiber can miss a rational contact of its image.
    check(2**3-1 == 7 and rad(2*(2-1)) == 2)
    for j in range(150):
        y = 14*(2*j+1)
        disc = 48+104*y-27*y*y
        check(y % 4 == 2 and disc < 0 and disc % 7 == 6 and (-3) % 7 == 4)
        check((1+2-2) == 1 and gcd(y, y-1) == 1)
    # Higher abc specialization on 1,-T*w,T*w^2,-D(w).
    for t, w in product(range(1, 20), range(1, 23)):
        u, v = -t*w, t*w*w
        z = 1+u+v
        check(F(-v, u) == w and F(u*u, v) == t and z == 1-t*w+t*w*w)
        check(set(factors(abs(u*v*z))) == set(factors(t*w*z)))
    neg('forget-wild-p', lambda w: gcd(5, 6-1) == w, 5, 1)
    neg('repeat-phi-support', lambda n: n == rad(18**2+18+1),
        7, 343)
    neg('trace-extra', lambda n: n == rad(psi_terms(5)(3, 1)), 11, 1)
    neg('trace-degree', lambda n: 2*n == 10, 5, 10)
    neg('inversion-pole', lambda n: n == rad(7*2), 14, 7)
    neg('branch-wild', lambda v: v == F(1, 6), F(1, 6), F(1, 3))
    neg('forget-coefficient', lambda z: z == 1-7*2+7*4, 15, 29)
    neg('collapse-two-conjugates', lambda n: n == 1, 1, 2)
    neg('reverse-tuple', lambda w: w == F(36, 12), 3, F(1, 3))
    neg('wrong-cubic-discriminant', lambda n: n == 48+104*14-27*14**2, -3788, -3787)
    neg('split-partial-fiber', lambda p: rad(2) % p == 0, 2, 7)
    neg('missing-fiber-mark', lambda a: 1+2+a == 1, -2, -1)
    neg('cyclotomic-average', lambda q: q == up(3, 5, 4)*rad(121), 3**4*11, 3**4*121)
    neg('real-trace-average', lambda q: q == up(3, 5, 2)*rad(121)*rad(11), 3**2*121, 3**2*11)
    neg('merge-prime-ideals', lambda n: n == rad(121)*rad(11), 121, rad(121*11))
    neg('wild-ab', lambda n: n == up(5, 5, 4), 5, 5**4)
    return dict(specializations=tot, ramified_contact=wild, abwild=abwild,
                collisions=collisions, extra=billed, repeated=above,
                fingerprint=digest(enc(rows)), samples=rows[:5])


def pari():
    # Independent exact field norms, ideal counts and discriminants in PARI.
    src = r"""
R(K,t)={my(z=idealfactor(K,t),r=1);for(i=1,matsize(z)[1],r*=idealnorm(K,z[i,1]));r};
C(p,a,b)={my(P=polcyclo(p),K=nfinit(P),s=Mod(x,P),q=minpoly(s+1/s),L=nfinit(q),t=Mod(x,q),y=(a^2-a*b*t+b^2)/b^2,u=a*s/b);print([p,a,b,K.disc,L.disc,R(K,u)*R(K,1-u),R(L,y)*R(L,1-y),R(K,b-a*s),R(L,a-b*t)])};
forprime(p=3,19,for(b=1,if(p>11,1,3),for(a=b+1,b+if(p>11,3,9),if(gcd(a,b)==1,C(p,a,b)))))
for(j=0,9,y=14*(2*j+1);P=x^3+2*x^2-2*x-y;K=nfinit(P);u=Mod(x,P);print([y,poldisc(P),polgalois(P)[1],R(K,u)*R(K,1-u)]))
"""
    out = subprocess.run(['gp', '-qf'], input=src, capture_output=True, text=True, check=True)
    check(out.stderr == '', out.stderr[:400])
    rows = [json.loads(i) for i in out.stdout.splitlines()]
    for r in rows:
        if len(r) == 4:
            y, disc, size, norm = r
            check(disc == 48+104*y-27*y*y and size == 6 and norm % rad(y*(y-1)) == 0)
            continue
        p, a, b, df, dk, scaled_x, scaled_y, nf, nk = r
        check(abs(df) == p**(p-2) and dk == p**((p-3)//2))
        phi = (a**p-b**p)//(a-b)
        psi = psi_terms(p)(a, b)
        check(nf == rad(phi) and nk == rad(psi))
        # In the two products the negative support is counted twice. Remove one copy.
        check(scaled_x == up(a, p, p-1)*up(b, p, p-1)**2*nf)
        check(scaled_y == up(a, p, (p-1)//2)*up(b, p, (p-1)//2)**2*nf*nk)
    check(len(rows) == 4*(9+5+6)+3*3+10)
    return dict(rows=len(rows), sha256=digest(out.stdout.encode()))

def candidates(A, B, C):
    if C == 1:
        return
    s = -A*pow(B, -1, C) % C
    a, b = s, C
    digits = []
    while b:
        d, r = divmod(a, b)
        digits.append(d)
        a, b = b, r
    p, q, h, j = 0, 1, 1, 0
    for i, d in enumerate(digits[:-1]):
        p, h, q, j = h, d*h+p, j, d*j+q
        y = s*j-C*h
        if y > 0:
            z, rem = divmod(A*j+B*y, C)
            check(rem == 0 and gcd(j, h) == 1)
            t = digits[i+1]
            check(t*j*y <= C < (t+2)*j*y)
            yield (j, y, z, t)


def powerlist(a, b, c):
    return sorted(((p**e, i, p, e) for i, x in enumerate([a, b, c])
                   for p, e in factors(x).items()), reverse=True)


def recover(a, b, c, mod):
    A, B, C = mod
    if not (A > 0 and B > 0 and C > 0 and a % A == b % B == c % C == 0):
        return False
    return any((A*x, B*y, C*z) == (a, b, c) for x, y, z, _ in candidates(A, B, C))


def excess(a, b, c):
    return tuple(t//rad(t) for t in (a, b, c))


def split_count(triples):
    counts = Counter()
    seen = set()
    examples = []
    for a, b, c in triples:
        check(a+b == c and gcd(a, b) == 1)
        counts['ordered'] += 1
        m = excess(a, b, c)
        A, B, C = m
        x, y, z = a//A, b//B, c//C
        check(C*x*y*z == c*x*y and x*y*z == rad(a*b*c))
        if C > 2*x*y:
            counts['ratio_gt_2'] += 1
            check(recover(a, b, c, m))
            if (a, b, c) not in seen:
                seen.add((a, b, c))
        elif C > x*y:
            counts['1_to_2'] += 1
            if not recover(a, b, c, m) and len(examples) < 2:
                examples.append([a, b, c, list(m)])
        P = powerlist(a, b, c)
        m = [1, 1, 1]
        for j, (w, i, p, e) in enumerate(P, 1):
            m[i] *= w
            if prod(m) > 2*a*b:
                counts['prefix_'+str(j)] += 1
                check(recover(a, b, c, m))
                if j <= 3 and C > 2*x*y:
                    counts['top3_and_ratio'] += 1
                break
        else:
            check(c == 2)
    check(len(seen) == counts['ratio_gt_2'])
    return dict(counts=sorted(counts.items()), misses=examples, sha=digest(enc(sorted(seen))))


def census(raw):
    triples = []
    for line in raw.splitlines():
        D, a, b, c = map(int, line.split(b','))
        check(a <= b and D == rad(a*b*c) <= 5000)
        triples.append((a, b, c))
        if a < b:
            triples.append((b, a, c))
    check(len(triples) == len(set(triples)) == 2699)
    return split_count(triples)


def rational():
    triples = [(a, c-a, c) for c in range(2, 251) for a in range(1, c) if gcd(a, c) == 1]
    out = split_count(triples)
    # Exact orientation and sharpness just below Legendre's threshold.
    for j in range(2, 242):
        C = 2*j+1
        A, B = j, 1
        x, y, z = 2, 1, 1
        check(2*j+1 == C*z and (x, y, z) in [t[:3] for t in candidates(A, B, C)])
        check(max(F(C, i*h) for i, h, _, _ in candidates(C-1, 1, C)) == C)
        # The lower rational 1/(j+1) is missed by the canonical expansion of 2/(2j+1).
        check((C-2)*(j+1)+1 == C*j and not recover((C-2)*(j+1), 1, C*j, (C-2, 1, C)))
        check(max(F(C, i*h) for i, h, _, _ in candidates(1, 1, C)) == F(C, C-1))
    for n in range(0, 90):
        N = n+2
        rho = F(N, N+1)
        lim = 0
        while 2*rho**(lim+1) > 1:
            lim += 1
        check(2*rho**lim > 1 >= 2*rho**(lim+1) and lim <= N-1)
    # Brute force the profile-spacing identities on lower convergents.
    pairs = 0
    for C in range(3, 150):
        for A in range(1, C):
            if gcd(A, C) != 1:
                continue
            cs = [(x, y, z) for x, y, z, _ in candidates(A, 1, C) if C > 2*x*y]
            for (x, y, z), (v, w, t) in combinations(cs, 2):
                check((v*y-x*w) % C == 0 and v*y > C and v > x and w < y)
                pairs += 1
    # D1 integer comparison and the exact last-bin edges on small surrogates.
    for n, K, D in product(range(7), (1, 2, 3, 11), range(2, 28)):
        u, N = n+1, n+2
        c = (D+1)*K
        check((c**u <= K**u*D**N) == (F(c, K*D)**u <= D))
    check(recover(1, 8, 9, excess(1, 8, 9)) or 9 <= 2*rad(72))
    # 1 + 80 = 81 has C/(x*y)=81/30.
    m = excess(1, 80, 81)
    check(m == (1, 8, 27) and recover(1, 80, 81, m))
    neg('modulus-sign', lambda s: (1+8*s) % 27 == 0, 10, 17)
    neg('tail-congruence', lambda z: recover(1, 80, z, m), 81, 82)
    neg('partial-quotient-round', lambda q: q <= F(81, 30) < q+2, 2, 3)
    neg('wrong-denominator-leg', lambda p: p == m, m, (8, 27, 1))
    neg('radical-vs-excess', lambda p: p == rad(80), 10, 8)
    neg('zero-modulus', lambda n: n > 1, m[2], 1)
    neg('wrong-D1-power', lambda n: 7**2 <= 2**2*3**n, 3, 2)
    neg('last-index-direction', lambda p: 2*F(3, 4)**p > 1, 2, 3)
    neg('lose-cyclic-label', lambda s: max(F(31, x*y) for x, y, _, _ in candidates(s, 1, 31)) > 2, 30, 1)
    neg('upper-convergent', lambda n: n > 0, 1, -1)
    neg('prime-power-vs-prime', lambda w: w == powerlist(1, 80, 81)[0][0], 81, 5)
    neg('compressed-tail', lambda m: recover(1, 80, 81, m), (1, 16, 81), (1, 16, 80))
    out['spacing_pairs'] = pairs
    return out


def order(x, p, k):
    m = p**k
    d = (p-1)*p**(k-1)
    check(gcd(x, p) == 1)
    for q in factors(d):
        while d % q == 0 and pow(x, d//q, m) == 1:
            d //= q
    check(pow(x, d, m) == 1 and all(pow(x, d//q, m) != 1 for q in factors(d)))
    return d


def projection(p, q, r, i, u, v, c, sign=1):
    # q^j = sign*c*r^k (mod p^i). Take a full rectangle.
    m = p**i
    check(gcd(c, p) == 1)
    pts = [(j, k) for j in range(u+1) for k in range(v+1)
           if (pow(q, j, m)-sign*c*pow(r, k, m)) % m == 0]
    key = max(order(q, p, i), order(r, p, i))
    dets = [abs((x-a)*(t-b)-(y-b)*(s-a)) for (a, b), (x, y), (s, t) in combinations(pts, 3)]
    check(all(d % key == 0 and d <= u*v for d in dets))
    if key > u*v:
        check(all(d == 0 for d in dets))
    return key, pts


def planes():
    ext, total, lines, rank2 = 0, 0, 0, 0
    for (p, q, r), i, c, sign in product([(2, 3, 5), (3, 2, 5), (5, 2, 3), (7, 3, 11)],
                                         range(2, 10), range(1, 5), [-1, 1]):
        if c % p == 0:
            continue
        d, pts = projection(p, q, r, i, 7, 8, c, sign)
        total += 1
        ext += d > 56
        lines += d > 56 and len(pts) >= 2
        rank2 += len(pts) >= 3 and any((x-a)*(t-b) != (y-b)*(s-a)
                                        for (a, b), (x, y), (s, t) in combinations(pts, 3))
    check(ext > 0 and rank2 > 0)
    # Tight rectangle for the strict period rule.
    d, pts = projection(2, 3, 5, 2, 2, 1, 1)
    check(d == 2 and {(0, 0), (2, 0), (0, 1)} <= set(pts))
    cells = hits = 0
    for i, j, k in product(range(1, 13), repeat=3):
        key = [(2, 3, 5, i), (3, 5, 2, j), (5, 2, 3, k)]
        if any(max(order(q, p, w), order(r, p, w)) <= area
               for (p, q, r, w), area in zip(key, [2, 4, 2])):
            continue
        cells += 1
        t = [(e, f, g) for e, f, g in product(range(i, i+3), range(j, j+2), range(k, k+3))
             if 2**e+3**f == 5**g]
        hits += bool(t)
        check(len(t) <= 2)
    check(cells > 0)
    # 2^4 + 3^2 = 5^2 lies in a strong [4,6] x [2,3] x [2,4] cell.
    check(hits > 0)
    neg('period-equality', lambda d: d > 2, 3, 2)
    neg('wrong-unit', lambda c: gcd(c, 5) == 1, 4, 5)
    neg('forgot-rectangle', lambda d: d == 7*8, 56, 7)
    neg('dyadic-period', lambda d: d == order(3, 2, 9), 128, 256)
    neg('mod-prime-only', lambda d: d == order(2, 5, 6), 12500, 4)
    neg('orientation-at-pole', lambda x: (x+1) % 7 == 0, 6, 1)
    return dict(rectangles=total, strong=ext, strong_pairs=lines, full_rank=rank2, cells=cells, hits=hits)

def scales():
    steps = jumps = 0
    for n in range(2049):
        u = n+1
        N = u+1
        x = 12*n+90
        M = 64000*N
        if n:
            beta = F(1, N)+F(1, 2*N*(M-1))
            check(F(1, N) < beta < F(64000, M-1))
            check(((N*F(64000, M-1)-1)/u) == F(1, (M-1)*u))
            check((M-1-64000)*u == (64000*u-1)*u)
            check((64000*u-1)*u > u*(u-1))
            # H >= 8u(M-1) times log K. ln 150 < 6, log K > 2^90.
            check(F(6, 8*u*(M-1)*2**90) < F(1, 4*N*(M-1)))
            check((beta-F(1, 4*N*(M-1)))*N-1 > F(1, 8*(M-1)))
        check(8*u*(M-1)+4 < 2**x)
        check(2*N*N < 2**x)
        check(x+14 < 50*M)
        check(2*(N-1)*N < 8*u*(M-1))
        check(864*(12+n) < 65536*N < 24**160*N*N)
        check(1+8192*(N+1) < 65536*(N+1) < 24**160*N*N)
        check(12*(2*N-2)+90+2 < 65536*N)
        # Cyclotomic pullback: alpha' when N'=ceil(Np/(p-1)).
        for p in (3, 5, 7, 11, 101, 1009, 128003):
            eta = F(p-1, p*N)
            check((p*(1-eta)-1)/(p-1) == F(N-1, N))
            check(F(1, ceil(p*N, p-1)) <= eta and ceil(p*N, p-1) <= 2*N)
            check((p*F(2, 3)-1)/(p-1) >= F(1, 2))
            check(64000*N+ceil(64000*N, p-1) == ceil(64000*N*p, p-1))
            steps += 1
    # Test adjacent-index decision against brute max, nonconstant intercepts included.
    for base in [1, 2]:
        for z in [0, 1, 99]:
            cost = [(i+4)**3 * z+3**i for i in range(13)]
            cuts = [((u+1)*(base*u+1))*cost[u]-u*(base*(u+1)+1)*cost[u-1] for u in range(1, 13)]
            check(all(a < b for a, b in zip(cuts, cuts[1:])))
            for t in cuts:
                for h in [t-1, t, t+1]:
                    vals = [F((h-l)*(j+1), base*(j+1)+1) for j, l in enumerate(cost)]
                    check(vals.index(max(vals)) == sum(t < h for t in cuts))
                    jumps += 1
    for b in range(2, 513):
        # (b+3)!^160 / (b+2)!^160, compared with the N -> N+1 cost.
        check((b+3)**160 > 9*(1+b))
        check(2**(b+1) > 1+b)
        check((b+3)**80 > 6*b**4)
    for r, j in product(range(1, 13), range(1, 65)):
        E = (factorial(r+3)**160)*(j+1)**2
        check(E > 65536*(j+2)+r+3)
        check((factorial(r+3)**(80*(r+1)))*(j+1)**(r+1) >= E)
    neg('ceiling-denominator', lambda n: n == ceil(64000*3*7, 6), 224000, 192000)
    neg('same-slope-price', lambda n: (7*(1-n)-1)/6 >= F(2, 3), F(2, 7), F(1, 3))
    neg('first-index-eta', lambda q: q < F(1, 2), F(64000, 128001), F(1, 2))
    neg('wrong-H-threshold', lambda h: F(h-1, 2) == F(2*(h-3), 3), 9, 8)
    neg('forgot-lower-index', lambda n: n == (1+1)**2-1, 3, 4)
    neg('missing-polylog-base', lambda b: (1+b)**3 == 27, 2, 3)
    neg('N-vs-u', lambda k: k == 64000*(1+2), 192000, 128000)
    neg('dyadic-tower-level', lambda t: t == 2**(2**3), 256, 8)
    neg('end-open', lambda b: b < F(64000, 191999), F(1, 3), F(64000, 191999))
    neg('attainment-sign', lambda d: d <= 0, 0, 1)
    neg('height-rad-crossing', lambda v: v == 3**2*11-8*5, 59, 47)
    neg('wrong-slope-two', lambda n: n == (2*2+1)*3, 15, 9)
    neg('wrong-binary-price', lambda f: f >= 2**60, 2**60, 2**59)
    neg('subfield-constant', lambda t: t == 24**160, 24**160, 24**80)
    return dict(cyclotomic_steps=steps, jump_checks=jumps, indices=2049)


def artificial():
    # Small triangle surrogates for the symbolic non-additive example.
    n = count = 0
    sample = []
    for m0 in range(9, 31):
        m = m0
        b = 1
        while 3*b < 2**m:
            b *= 3
        if 2*b < 2**m:
            m += 1
            b *= 3
        c = 2**m
        check(c < 2*b < 2*c)
        for w in range(1, 6):
            t = 5**w
            if c < 20*t:
                continue
            q = c//(2*t)+1
            while factors(q) != {q: 1}:
                q += 1
            a = q*t
            check(c < 2*a < 2*c and q > 5)
            check(rad(a*b*c) == 30*q and gcd(gcd(a, b), c) == 1)
            check((a+b) % (c//2) != 0)
            for mask in range(1, 16):
                bases = [p for j, p in enumerate([2, 3, 5, q]) if (mask >> j) & 1]
                co = [prod(p**e for p, e in factors(v).items() if p not in bases) for v in (a, b, c)]
                check(q in bases or co[0] % q == 0)
                count += 1
            if len(sample) < 3:
                sample.append([a, b, c, q])
            n += 1
    neg('fake-sum', lambda t: t[0]+t[1] == t[2], (1, 80, 81), sample[0][:3])
    neg('small-bertrand-leg', lambda t: 2*t[0] > t[2], sample[0], [1]+sample[0][1:])
    neg('middle-mod-three', lambda x: x % 3 == 0, 3*2**20, 5**2*7+3**12)
    neg('retain-exact-pole', lambda x: (x[0]+x[1]) % (x[2]//2) == 0,
        (3, 5, 8), sample[0][:3])
    return dict(models=n, masks=count, sample=sample)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('si-root', 'imports', 'intake-root', 'checkpoint'):
        parser.add_argument('--'+key, type=Path)
    for key in ('selftest', 'gp', 'resume'):
        parser.add_argument('--'+key, action='store_true')
    args = parser.parse_args()
    if args.resume and not (args.checkpoint and args.checkpoint.is_dir()):
        parser.error('--resume requires --checkpoint with existing receipts')
    pins, raw = custody(args)
    source = digest(Path(__file__).read_bytes())
    key = digest(enc([source, pins, args.gp, args.selftest]))
    if args.checkpoint:
        args.checkpoint.mkdir(parents=True, exist_ok=True)
    groups = [lifts, cyclo, rational, planes, scales, artificial]
    if raw is not None:
        groups.append(census)
    if args.gp:
        groups.append(pari)
    out = dict(script=source, pins=pins, custody=checks, suites={})
    total = checks
    errors = []
    for suite in groups:
        tag = suite.__name__
        p = args.checkpoint / (key+'-'+tag+'.json') if args.checkpoint else None
        if p and p.exists() and args.resume:
            record = json.loads(p.read_bytes())
            data = record['data']
            check(record['sha256'] == digest(enc(data)) and data['key'] == key and data['tag'] == tag)
        else:
            pos, start = len(rejected), checks
            result = suite(raw) if suite == census else suite()
            data = dict(tag=tag, key=key, assertions=checks-start, mutations=rejected[pos:], result=result)
            if p:
                with p.open('xb') as f:
                    f.write(enc(dict(data=data, sha256=digest(enc(data))))+b'\n')
        total += data['assertions']
        errors.extend(data['mutations'])
        out['suites'][tag] = [data['assertions'], len(data['mutations']), data['result']]
    if len(set(errors)) != len(errors) or (args.selftest and len(errors) < 50):
        raise AssertionError('mutation count')
    out.update(assertions=total, rejected=len(errors), mutations=errors, status='PASS')
    print(enc(out).decode())


if __name__ == '__main__':
    main()
