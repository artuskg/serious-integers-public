#!/usr/bin/env python3
"""Exact radical census, cyclic saving, Eisenstein packet and elliptic tests.

Run with uv run --offline --with sympy python3 -B <this file> --selftest.
No external calls, extraction, data downloads or writes. See the companion proof.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from math import comb, gcd, prod
from pathlib import Path
import tarfile

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
TAR = ROOT / 'attacks/wave-15r/statements_only.tar'
TAR_HASH = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'


def check(ok, what):
    if not ok:
        raise AssertionError(what)


def order(x, p):
    check(x != 0, 'order of zero')
    t = 0
    while x % p == 0:
        x //= p
        t += 1
    return t


def archive():
    raw = TAR.read_bytes()
    check(len(raw) == 346624 and sha256(raw).hexdigest() == TAR_HASH, 'archive pin')
    with tarfile.open(TAR, 'r:') as tf:
        files = {a.name.split('/')[-1]: tf.extractfile(a).read().decode().splitlines()
                 for a in tf if a.isfile()}
    check(len(files) == 41, 'file count')
    for name, marks in {
        'AbcInequalityRationals': {15: 'naturalRadical', 18: 'a.Coprime b', 40: 'tower 3 (12 * n + 90)'},
        'BogomolovMiyaokaYau': {245: 'rho', 287: 'tau C l + ε', 313: 'ComputableBounds'},
        'SzpiroConjecture': {52: 'condExp', 61: 'logTameCond'},
        'SzpiroConjectureSharp': {101: 'naiveCurveHeight', 121: 'absoluteLogHeight', 127: 'naiveCurveHeight'},
        'LangSilvermanConjecture': {35: 'Regular', 53: 'InLogLattice', 75: 'finLogNorm',
            91: '-(m.finLogNormSum', 249: 'DegreeBelow', 254: 'Eventually', 322: 'Generates',
            330: 'Embedding.canon', 335: '1 ≤ H', 337: '∑ w ∈ S', 339: 'Eventually',
            340: 'finrank ℚ K * H', 341: 'Semistable.IsSemistable', 353: 'ack 32 A.dim',
            355: 'Generates {P} → Below', 377: 'OverGround ∧'}
    }.items():
        for lineno, text in marks.items():
            check(text in files[name + '.lean'][lineno-1], f'{name}:{lineno}')
    print('TAR', len(raw), len(files), TAR_HASH)


# Exact all-height census. For p^t dividing one leg, the ratio of the other
# legs is ±1 mod p^t. Raising to 2(p-1)p^m would cost one further bit at 2
# relative to the odd-prime formula; use p-1 at odd p and 2 at p=2.
def unit_row(p, others, m):
    T = p**(m+1)
    M = p**m
    power = (p-1 if p != 2 else 2) * M
    values = [pow(q, power, M*T)-1 for q in others]
    check(all(v % T == 0 for v in values), 'unit quotient')
    return [v//T for v in values], M


def reduced(B):
    if B.rows == 1:
        return B
    try:
        return B.lll()
    except AssertionError:
        # Some pure-Python LLL installations fail on large quotients. Recompute
        # the reduction with Fraction and nearest-integer division throughout.
        rows = [list(map(int, r)) for r in B.tolist()]

    def dot(u, v):
        return sum(x*y for x,y in zip(u,v))

    def gs(i):
        star = []
        for r in rows[:i+1]:
            v = list(map(F,r))
            for t in star:
                coef = dot(r,t)/dot(t,t)
                v = [x-coef*y for x,y in zip(v,t)]
            star.append(v)
        return star

    i = 1
    while i < len(rows):
        star = gs(i)
        for j in reversed(range(i)):
            mu = dot(rows[i],star[j])/dot(star[j],star[j])
            c = round(mu)
            rows[i] = [x-c*y for x,y in zip(rows[i],rows[j])]
        v,w = star[-2:]
        if dot(w,w) >= (F(3,4) - (dot(rows[i],v)/dot(v,v))**2)*dot(v,v):
            i += 1
        else:
            rows[i], rows[i-1] = rows[i-1], rows[i]
            i = max(i-1,1)
    return sp.Matrix(rows)


def kernel(row, modulus):
    d = gcd(modulus, *row)
    mod = modulus//d
    if mod == 1:
        return sp.eye(len(row)), 1
    a = [v//d for v in row]
    j = next(j for j, v in enumerate(a) if gcd(v, mod) == 1)
    t = pow(a[j], -1, mod)
    B = sp.eye(len(row))
    for i, v in enumerate(a):
        B[i, j] = mod if i == j else (-t*v) % mod
    # Reduction is untrusted. Re-certify congruences and index below.
    return reduced(B), mod


def certify(row, M, basis, B):
    n = len(row)
    check(basis.shape == (n, n) and all(v.is_Integer for v in basis), 'integral basis')
    check(all(x % M == 0 for x in basis*sp.Matrix(row)), 'wrong kernel')
    check(abs(basis.det()) == M//gcd(M, *row), 'wrong index')
    inverse = basis.inv()
    # If |x_i| <= B then every integer coordinate of x*basis^{-1} vanishes.
    return all(B*sum(abs(v) for v in inverse.col(i)) < 1 for i in range(n))


def shrink(S, p, B, stats):
    others = tuple(q for q in S if q != p)
    m, size = 1, p
    while size < (3*B)**len(others):
        m += 1
        size *= p
    while m < B:
        row, M = unit_row(p, others, m)
        basis, _ = kernel(row, M)
        if certify(row, M, basis, B):
            stats['certificates'] += 1
            return m  # e_p >= m+1 excluded
        m += 1
    return B


def bounds(S, stats):
    if S == (2,):
        return {2: 1}
    # von Känel--Matschke, arXiv:1605.06079 Prop. 10.2. For R<=5000,
    # log R<9 and log 2>1/2. No floating-point exponent or stopping test.
    B = 64*prod(S)
    while True:
        b = {p: shrink(S, p, B, stats) for p in S}
        if max(b.values()) == B:
            return b
        B = max(b.values())


def partitions(S):
    # Forget signs and permute the three supports. Include empty parts.
    out = set()
    for slots in product(range(3), repeat=len(S)):
        P = [tuple(q for j, q in zip(slots, S) if j == k) for k in range(3)]
        out.add(tuple(sorted(P, key=lambda s: (len(s), s))))
    return sorted(out)


def enum(S, b, stats, differences=True):
    def supported(z, U):
        if not z:
            return False
        for p in U:
            if z % p:
                return False
            k = order(z, p)
            if k > b[p]:
                return False
            z //= p**k
        return z == 1

    @cache
    def values(U):
        return tuple(prod(x) for x in product(*(tuple(p**j for j in range(1, b[p]+1)) for p in U)))

    found = set()
    for A, B, C in partitions(S):
        U, V = values(A), values(B)
        stats['pairs'] += len(U)*len(V)
        for x, y in product(U, V):
            for z in ((x+y, abs(x-y)) if differences else (x+y,)):
                if supported(z, C):
                    a, d, c = sorted((x, y, z))
                    check(a+d == c and gcd(a, d) == 1, 'primitive triple')
                    found.add((prod(S), a, d, c))
    return found


def census(limit):
    check(2 <= limit <= 5000, 'certified range')
    stats, found, caps = Counter(), set(), Counter()
    for r in range(2, limit+1, 2):
        fac = sp.factorint(r)
        if max(fac.values()) > 1:
            continue
        S = tuple(sorted(map(int, fac)))
        stats[len(S)] += 1
        b = bounds(S, stats)
        caps[len(S)] = max(caps[len(S)], max(b.values()))
        found.update(enum(S, b, stats))
    print('support/LLL', sorted(stats.items(), key=lambda z: str(z[0])), 'max caps', sorted(caps.items()))
    return sorted(found)


def radical_sieve(n):
    f = [1]*(n+1)
    for p in range(2, n+1):
        if f[p] == 1:
            for i in range(p, n+1, p):
                f[i] *= p
    return f


def brute(X, height):
    f = radical_sieve(height)
    return sorted((f[a]*f[c-a]*f[c], a, c-a, c) for c in range(2, height+1)
                  for a in range(1, c//2+1) if f[a]*f[c-a]*f[c] <= X and gcd(a, c) == 1)


def table(T, X, eta=F(1, 10)):
    # Ordered and inclusive. For any rational eta, c >= X^(1+eta) is integral-tested.
    t = 1+eta
    return tuple(sum(1+(a != b) for r, a, b, c in T if r <= X and pred(r,c)) for pred in (
        lambda r,c: True, lambda r,c: c <= X, lambda r,c: c > r,
        lambda r,c: c**t.denominator >= X**t.numerator))


def fingerprint(T):
    return sha256(''.join(f'{r},{a},{b},{c}\n' for r,a,b,c in T).encode('ascii')).hexdigest()


# Finite tests of the counting proof, not an asymptotic oracle.
def cyclic_cost(rad, keep, sign=-1):
    return tuple(sum(rad)-rad[j]+keep[j]+sign*keep[(j+1)%3] for j in range(3))


def roots(M, e):
    return {t for t in range(1, M) if pow(t,e,M) == 1}


def counting():
    tests = 0
    for a,b,c in product(range(7), repeat=3):
        for d in product(range(a+1), range(b+1), range(c+1)):
            r = (a,b,c)
            costs = cyclic_cost(r,d)
            check(sum(costs) == 2*sum(r) and 3*min(costs) <= 2*sum(r), 'cyclic charge')
            tests += 1
    for M in range(2,151):
        for e in range(1,14):
            check(len(roots(M,e)) <= (2*e)**len(sp.factorint(M)), 'CRT root bound')
    # Actual varying omitted primes. All variables raised to e have the same
    # residue, but the roots distinguishing the subsets need not be one.
    primes, M, e = (2,3,13,17,19), 385, 60
    pairs = [prod(x) for x in combinations(primes,2)]
    classes = roots(M,e)
    check(len(classes) == 240 and max(pairs) < M, 'root separation range')
    labels = {x*pow(pairs[0],-1,M) % M for x in pairs}
    check(labels <= classes and len(labels) == comb(len(primes),2), 'subset injection')
    # Mixed signed support; binning the sums modulo e must precede taking roots.
    vectors = [(p, i-3, 2-i) for i,p in enumerate((5,7,11,13,17,19))]
    checked = 0
    for A,B in combinations(list(combinations(vectors,2)),2):
        da = sum(v[1] for v in A)-sum(v[1] for v in B)
        db = sum(v[2] for v in A)-sum(v[2] for v in B)
        if da%3 or db%3:
            continue
        def term(v):
            return F(v[0])**3 * F(2)**v[1] * F(3)**v[2]
        y = F(prod(v[0] for v in A),prod(v[0] for v in B))*F(2)**(da//3)*F(3)**(db//3)
        check(y != 1 and y**3 == prod(map(term,A))/prod(map(term,B)), 'rational third root')
        checked += 1
    # Lattice/conic interpolation: product of bounds to weights 5/8,3/8.
    p,m,t = sp.symbols('P M T', positive=True)
    check(sp.simplify((p*m**F(1,3))**5*(m**F(1,3)*t*p**F(1,3))**3 /
                      ((p**2*m*t)**3/m**F(1,3))) == 1, 'conic interpolation')
    check((F(23)+3*F(11,9))/40 == F(2,3), 'height-ordered crossover')
    # Small strip-injectivity instances from the auxiliary height argument.
    for dim,q,V in ((2,2,(0,1)),(2,3,(-2,1))):
        D = (dim+1)*q
        K = D+q
        mon = [(i,j,k) for i in range(dim+1) for j in range(D) for k in range(D) if q*i+j+k<D]
        pts = [(x,y,z) for y in range(K+1) for z in range(K+1-y) for x in range(-K,K+1)
               if 0 <= dim*q*x+V[0]*y+V[1]*z < K]
        L = sp.Matrix([[x**i*y**j*z**k for i,j,k in mon] for x,y,z in pts])
        from sympy.polys.matrices import DomainMatrix
        check(DomainMatrix.from_Matrix(L).convert_to(sp.GF(1009)).rank()==len(mon),'strip rank')
    print('cyclic cases',tests,'root labels',len(labels),'mixed pairs',checked)


def forms(u,v):
    b = v*(u-v)*(u-2*v)
    c = u*(u-3*v)*(2*u-3*v)
    q = u*u-3*u*v+3*v*v
    return b,c,q,27*b*b,c*c,4*q**3


def check_poly(poly, label):
    check(sp.cancel(poly) == 0, label)


def packet_algebra():
    u,v,x,a,d = sp.symbols('u v x a d')
    b,c,q,U,V,W = forms(u,v)
    check_poly(U+V-W,'Eisenstein')
    j = sp.sqrt(-3)
    check_poly(((2*u-3*v+j*v)/2)**3 - (c+3*j*b)/2, 'norm cube')
    A,B = d-a,-a*d
    f = x*(x*x+A*x+B)
    X = x+A+B/x
    At,Bt = -2*A,A*A-4*B
    check_poly((1-B/x**2)**2*f-X*(X**2+At*X+Bt),'isogeny')
    check_poly(16*sp.discriminant(f,x)-16*a**2*d**2*(a+d)**2,'source disc')
    check_poly(16*sp.discriminant(x*(x*x+At*x+Bt),x)+256*a*d*(a+d)**4,'quotient disc')
    check_poly(16*(At**2-3*Bt)-16*(a*a-14*a*d+d*d),'quotient c4')
    C = U**2-14*U*V+V**2
    R = U*V*W**4
    check(sp.Poly(C**3,u,v).total_degree() == sp.Poly(R,u,v).total_degree() == 36, 'degree')
    check(abs(sp.resultant(C.subs(v,1),R.subs(v,1),u)) == 2**232*3**216, 'resultant')
    check(C.subs({u:1,v:0}) == 16, 'infinity')
    # Over the quadratic constant field the six rational rays are exactly mu_6.
    g,h = 2*u-3*v+j*v,2*u-3*v-j*v
    check_poly(g*h-4*q,'two other rays')
    check_poly(g**6-h**6-192*j*b*c,'sixth roots')
    z = sp.symbols('z')
    den,num = z**3+sp.I,z**3-sp.I
    check_poly(den**4-num**4-8*sp.I*z**3*(z**6-1),'degree-twelve fibre')
    check(sp.gcd(den**4-num**4,den**4,z)==1 and sp.discriminant(z**6-1,z)!=0, 'no collisions')
    print('packet degree 36; extra-cusp map degree 12; affine resultant 2^232 3^216; infinity checked')


def packet_samples():
    n = 0
    for u in range(-96,97):
        for v in range(1,97):
            if gcd(u,v) != 1:
                continue
            b,c,q,U,V,W = forms(u,v)
            if not b*c:
                continue
            g = 4*27**int(u%3==0)
            a,d,w = U//g,V//g,W//g
            check(gcd(U,V) == g and a+d == w == (q//(3 if u%3==0 else 1))**3,'primitive')
            check(gcd(w,6)==1 and order(a*d,2)>=2 and order(a*d,2)%2==0 and order(a*d,3)>=3, '2,3')
            check(max(u*u,v*v)<=8*q and q<=7*max(u*u,v*v),'definite')
            D,C = -256*a*d*w**4,16*(a*a-14*a*d+d*d)
            check(order(C,2)==4 and gcd(abs(D),abs(C))==16, 'local minimality invariant')
            check(abs(D) % 3 == 0 and order(D,3)%2 == 1, 'exception at three')
            n += 1
    for j in range(1,10):
        b,c,q,U,V,W = forms(5**j,1)
        check(order(U*V*W**4,5)==2*j and (U*U-14*U*V+V*V)%5,'unbounded pole')
    print('primitive packet samples',n,'I_2j checked j=1..9')


def rho(s):
    return 3*s if 3*s<=1 else 2-1/(3*s)


def S(k):
    return rho(F(3,2*k))


def W(k):
    e = 6//gcd(6,k)
    return 2*(1-F(1,e))+rho(F(6,e*k))/e


def budgets():
    check([W(i) for i in range(1,5)] == [F(35,18),F(17,9),F(11,6),F(16,9)], 'W')
    for k in range(1,1000):
        check(W(k) <= W(1) and W(2*k) <= W(2) and W(3*k) <= W(3), 'W majorant')
        check(W(4*k)<=W(4) and S(4*k)<=S(4), 'extra cusp majorant')
    C = 12*F(5,3)-3*(W(4)+S(4))
    check(C == F(34,3) and (36*W(1)/C,72/C) == (F(105,17), F(108,17)), 'field')
    check(6*W(1)/C == F(35,34) and 12/C == F(18,17), 'restricted abc')
    check(C-5*W(2)/2-W(1)-2*W(3) == W(1)-W(2)/2 == 1, 'parity slope')
    check(W(1)/(C-3*W(1)-2*W(3)) == F(35,33), 'ordinary abc')
    s = F(13,2)
    check(s-F(71,11)==F(1,22) and s-F(70,11)==F(3,22) and s-F(72,11)==-F(1,22), 'slacks')
    check(36-s*F(11,2)==F(1,4) and 6-s/6*F(11,2)==F(1,24), 'RF')
    check(s/(36-5*s)==F(13,7) and s/6-F(35,33)==F(1,44),'abc losses')
    print('BMY pre-slack H,N,D,T',C,36*W(1)/C,72/C,W(1)-W(2)/2)


def stage(n):
    # State = height coefficient and losses (at zero, one and infinity).
    # The charge is 2 - loss*gcd(k,4), *before* arbitrarily small slack.
    c, u, v, w = F(5,3), F(1,18), F(2,9), F(1,18)
    for _ in range(n):
        c, u, v, w = 2*c-((2-4*v)+(2-4*w))/2, u/2, u/2, u
    return c,u,v,w


def lifted_cost(u, k, different=True):
    e = 2//gcd(2,k)
    return 2*(1-F(1,e))*different + (2-u*gcd(k*e//2,4))/e


def correspondence():
    t,z = sp.symbols('t z')
    a = -(t-1)**2/(4*t)
    b = 1-((t-sp.I)/(t+sp.I))**4
    check_poly(1-a-(t+1)**2/(4*t),'lift above one')
    check_poly(a-F(1,2)+(t*t+1)/(4*t),'extra marks')
    check_poly(sp.discriminant((t-1)**2+4*z*t,t)-16*z*(z-1),'quadratic different')
    check_poly(b-8*sp.I*t*(t*t-1)/(t+sp.I)**4,'quartic')
    u,v = sp.symbols('u v')
    _,_,_,U,_,W0 = forms(u,v)
    r = sp.sqrt(-3)
    g,h = 2*u-3*v+r*v,2*u-3*v-r*v
    check_poly(4*U*(g*h)**3+W0*(g**3-h**3)**2,'field inverse packet')
    # Direct finite-field classification in split constant fields.
    samples = 0
    for p in (5,13,17,29,37,41,53,61,73,89,97):
        i = next(x for x in range(p) if (x*x+1)%p==0)
        for x in range(p+1):
            m,n = (x,1) if x<p else (1,0)
            A,B = -(m-n)**2, 4*m*n
            C,D = (m+i*n)**4-(m-i*n)**4, (m+i*n)**4
            check(gcd(A,B,p)==gcd(C,D,p)==1,'good maps')
            check((C%p==0)==(A*B*(A-B)%p==0),'four simple rays')
            check((D*(D-C)%p==0)==((2*A-B)%p==0),'two extra rays')
            samples += 1
    for k in range(1,1025):
        check(W(k)<=2-F(1,18)*gcd(k,4) and S(k)<=2-F(2,9)*gcd(k,4),'initial envelope')
    for n in range(1,41):
        q = 9*2**n
        c,u,v,w = stage(n)
        c0,u0,v0,w0 = stage(n-1)
        check(c==2-4*u and u==v==w/2==F(1,2*q),'closed form')
        check(2/c==F(q,q-1) and (2-(u+v+w)/3)/c==F(3*q-1,3*q-3),'all slopes')
        check(2*c0-c==((2-4*v0)+(2-4*w0))/2,'extra cusp cost')
        for k in range(1,65):
            check(lifted_cost(u0,k)<=2-u*gcd(k,4),'ramified charge')
            check(2-u0*gcd(k,4)==2-w*gcd(k,4),'pole transfer')
    c,u,v,w = stage(1)
    check(6*c==F(34,3) and (2-u)/c==F(71,68) and (2-(u+v+w)/3)/c==F(53,51),'one step')
    # Residual at additive primes with integral j, including small contacts.
    for d in range(1,11):
        for k in range(1,31):
            if (d+k)%3==0:
                check(6+d-2*k<=12,'j zero')
            if (d+k)%2==0:
                check(6+d-3*k<=12,'j minus 1728')
    print('correspondence: degree 2 to 4, residue points',samples,'40 steps, 53/51 first average; Szpiro residuals')


def B2(x):
    x = x % 1
    return x*x-x+F(1,6)


def bridge():
    for n in range(-60,61):
        check(-(-12*n//12)==n and -(-6*n//12)-F(n,2)==F(n%2,2),'rounding')
    check(B2(F(1,12)) == F(13,144) and B2(F(1,2)) == -F(1,12), 'local signs')
    cases = 0
    for r in range(1,9):
        for bits in product(range(2), repeat=r):
            if not sum(bits):
                continue
            pts = [F(i,r) for i,c in enumerate(bits) if c]
            total = sum(B2(x-y) for x in pts for y in pts)
            check(total >= F(len(pts)**2,6*r*r),'split Fourier lower bound')
            if len(pts)==r:
                check(total==F(1,6),'equality case')
            cases += 1
    check(24**2*12==6912 and 2304*6912**2*2**56 < 2**94,'polynomial constant')
    check(F(1,1152)-F(1,2**14)>F(1,2304),'average error')
    n,x = sp.symbols('n x')
    a = 4*n**2+2
    f = x*(x-4)*(x-a)
    check_poly(f.subs(x,2)-(4*n)**2,'family point')
    slope = f.diff(x).subs(x,2)/(8*n)
    check_poly(slope**2+4+a-4-a-1/(4*n*n),'double')
    check_poly(16*sp.discriminant(f,x)-256*a**2*(a-4)**2,'family bad primes')
    print('ground exponents -60..60; Bernoulli finite grids',cases,'; marked family OK')


def mutations(T):
    killed = []
    def reject(name, fn):
        try:
            fn()
        except AssertionError:
            killed.append(name)
        else:
            raise AssertionError('surviving mutation: '+name)
    def require(x):
        return lambda: check(x,'mutated')
    row,M = unit_row(5,(2,3),6)
    B,_ = kernel(row,M)
    check(certify(row,M,B,1),'certificate positive control')
    reject('sublattice',lambda: certify(row,M,B*2,1))
    reject('row',lambda: certify(row,M,sp.eye(2),1))
    reject('strict-gap',require(certify([1],7,sp.Matrix([[7]]),7)))
    good = enum((2,3),{2:3,3:2},Counter())
    check((6,1,3,4) in good,'difference positive control')
    reject('no-difference',require(enum((2,3),{2:3,3:2},Counter(),False)==good))
    reject('cap',require(fingerprint([s for s in T if s[-1] <= 5000]) == fingerprint(T)))
    reject('ordered',require(2*len(T)==table(T,5000)[0]))
    reject('local-quality',require(table(T,5000)[2]==table(T,5000)[3]))
    reject('nonprimitive',require(fingerprint(sorted(T+[(6,2,4,6)]))==fingerprint(T)))
    reject('cycle-sign',require(3*min(cyclic_cost((1,1,1),(1,1,1),1)) <= 6))
    reject('single-root',require(len(roots(385,60))==1))
    reject('no-CRT',require(len(roots(385,60))<=60))
    reject('repeated-prime',require(len(set((5,5,7)))==3))
    reject('source-disc',require(16*3**2*4**2*7**2==-256*3*4*7**4))
    _,_,_,U,V,W0 = forms(4,1)
    reject('even-at-three',require(order(U*V*W0**4,3)%2==0))
    reject('wrong-real-leg',require(U*V*W0**4 == U**4*V*W0))
    reject('general-field',require(F(72,11)<F(13,2)))
    reject('extra-charge',require(20-3*(W(3)+S(4))==F(34,3)))
    reject('unrestricted',require(F(13,2)/(36-5*F(13,2))==F(13,12)))
    c0,u0,v0,w0 = stage(0)
    c1,u1,v1,w1 = stage(1)
    reject('no-different',require(lifted_cost(u0,1,False)==2-u1))
    reject('charge-one-not-four',require(2*c0-((2-v0)+(2-w0))/2==c1))
    reject('no-base-change',require((2-u1)/c1>=F(35,33)))
    reject('ignore-even-order',require(lifted_cost(u0,2)==2-u1))
    reject('index-collapse',require(stage(5)[1]==stage(1)[1]))
    reject('szpiro-residue',require(6+10-2<=12))
    reject('six',require(-(-6*7//12)==F(7,2)))
    reject('relative',require(F(36,12)==F(36,12*3)))
    reject('bad-degree',require(3*5<=5))
    reject('arch-loss',require(F(16,5)+F(1,12)+F(1,12)>4))
    reject('pointwise-positive',require(B2(F(1,2)) >= 0))
    reject('small-mean',require(F(1,1152)-F(1,1024)>=F(1,2304)))
    print('mutations rejected',len(killed), ','.join(killed))


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--selftest',action='store_true')
    cli.add_argument('--limit',type=int,default=5000)
    cli.add_argument('--eta',type=F,default=F(1,10))
    cli.add_argument('--triples',action='store_true',help='print sorted r,a,b,c (a<=b)')
    cli.add_argument('--all-x',action='store_true',help='print every integer cutoff, including X=1')
    args = cli.parse_args()
    check(args.eta>0 and 2<=args.limit<=5000,'range or eta')
    check(not args.selftest or args.limit==5000,'selftest uses the full range')
    archive()
    counting()
    packet_algebra()
    packet_samples()
    budgets()
    correspondence()
    bridge()
    T = census(args.limit)
    print('unordered',len(T),'sha256',fingerprint(T),'max c record',max(T,key=lambda t:t[-1]))
    print('X ordered c<=X c>rad tail eta='+str(args.eta))
    cuts = range(1,args.limit+1) if args.all_x else sorted({*filter(lambda i:i<=args.limit,
            (2,10,30,50,100,250,500,1000,2000,3000,4000,5000)),args.limit})
    for X in cuts:
        print(X,*table(T,X,args.eta))
    if args.selftest:
        check(len(T)==1350 and fingerprint(T)=='1a4802bec1668ddd61a83f9ddb8f835d4a28b8ada90cd14a057406e27c59da14','full census')
        check(table(T,5000)==(2699,2563,296,74),'totals')
        check([s for s in T if s[-1]<=5000]==brute(5000,5000),'independent triangle')
        for r,a,b,c in T:
            check(a+b==c and gcd(a,b)==1 and prod(sp.factorint(a*b*c))==r,'output verification')
        print('independent triangle c<=5000 agrees; all triples refactored')
        mutations(T)
    if args.triples:
        for r,a,b,c in T:
            print(f'{r},{a},{b},{c}')
    print('PASS')


if __name__=='__main__':
    main()
