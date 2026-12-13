#!/usr/bin/env python3
"""Wave 20 finite certificates. Run with -B, --root DIR --work DIR.
The root contains attacks/wave-15r, statements_only and trusted_imports.
Interruptions preserve completed stages. Use a fresh work directory for a full replay.
Only the finite calculations listed in the report are certified.
"""
import argparse
import hashlib
import json
import math
import os
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import tarfile
import time


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def require(ok, what):
    if not ok:
        raise ValueError(what)


def sources(root):
    tar = root / "attacks/wave-15r/statements_only.tar"
    mf = root / "trusted_imports/MANIFEST.json"
    expected = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
    manifest = "723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92"
    require(tar.stat().st_size == 346624 and digest(tar.read_bytes()) == expected, "tar")
    require(digest(mf.read_bytes()) == manifest, "manifest")
    actual = {}
    with tarfile.open(tar) as src:
        for entry in src:
            if not entry.isfile():
                continue
            p = Path(entry.name)
            require(p.parent == Path("statements_only") and p.suffix == ".lean", "member")
            data = src.extractfile(entry).read()
            require(p.name not in actual and data == (root / "statements_only" / p).read_bytes(), entry.name)
            actual[p.name] = digest(data)
    require(len(actual) == 41, "member count")
    files = json.loads(mf.read_bytes())["files"]
    need = ["EffectiveABC", "EffectiveVojta", "SharpHigherABC", "TruncatedVojta", "UnboundedVojta"]
    for suffix in ["ComparatorChallenges/" + name + ".lean" for name in need] + ["docs/383.md", "docs/382.md"]:
        k = "openai_math_0a7d702b/" + suffix
        data = (mf.parent / k).read_bytes()
        require(len(data) == files[k]["bytes"] and digest(data) == files[k]["sha256"], suffix)
    return dict(tar=expected, members=len(actual), manifest=manifest, interfaces=len(need)+2)


class Test:
    """Compare the unchanged algorithm and one-error variants on the same oracle cases."""

    def __init__(self):
        self.count = 0
        self.killed = {}

    def ok(self, cond, label):
        require(cond, label)
        self.count += 1

    def challenge(self, label, cases, oracle, impl, variants):
        data = [(row, oracle(*row)) for row in cases]
        self.ok(bool(data), label)
        for row, correct in data:
            self.ok(impl(*row) == correct, (label, row, correct))
        for name, changes in variants.items():
            key = label + "/" + name
            require(key not in self.killed, key)
            for row, correct in data:
                got = impl(*row, **changes)
                if got != correct:
                    self.killed[key] = [str(row)[:135], str(correct)[:135], str(got)[:135]]
                    break
            else:
                raise ValueError("survived " + key)


def plus(*ps):
    return [sum(p[i] if i < len(p) else 0 for p in ps) for i in range(max(map(len, ps)))]


def mul(*ps):
    a = [1]
    for p in ps:
        if isinstance(p, int):
            p = [p]
        b = [0] * (len(a) + len(p) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(p):
                b[i+j] += x*y
        a = b
    return a


def deriv(a):
    return [j*a[j] for j in range(1, len(a))]


def rem(a, p=7):
    a = [x % p for x in a]
    while a and not a[-1]:
        a.pop()
    return a


def radical(n):
    prod = 1
    for p in range(2, math.isqrt(n)+1):
        if n % p == 0:
            prod *= p
            while n % p == 0:
                n //= p
    return prod*n


def q1(t):
    def oracle(a, b, u, K):
        c = a+b
        if math.gcd(a, b) != 1:
            return None
        r = math.prod(p for p in range(2, c+1)
                      if a*b*c % p == 0 and all(p % d for d in range(2, math.isqrt(p)+1)))
        return F(c, K*r)**u <= r

    def test(a, b, u, K, *, skip=0, exp=1, power=True, strict=False, cop=True, raw=False):
        if cop and math.gcd(a, b) != 1:
            return None
        c = a+b
        z = math.prod(x for i, x in enumerate((a, b, c), 1) if i != skip)
        rhs = (K**u if power else K)*(z if raw else radical(z))**(u+exp)
        return c**u < rhs if strict else c**u <= rhs

    t.challenge("abc", [(a, b, u, k) for a in range(1, 10) for b in range(1, 122)
                        for u, k in ((1, 1), (2, 1), (10, 1), (100, 1), (100, 2))],
                oracle, test, {"omit-a": dict(skip=1), "omit-b": dict(skip=2),
                "omit-c": dict(skip=3), "lost-saving": dict(exp=0), "overpay": dict(exp=2),
                "unpowered-K": dict(power=False), "nonprimitive": dict(cop=False),
                "multiplicity": dict(raw=True)})

    def index(n, *, factor=64000, offset=2, limit=128001):
        return max(limit, factor*(n+offset))

    def least(n):
        beta = min(F(1, 2), F(1, n+2))
        return int(64000/beta) + (beta == F(1, 2))

    t.challenge("bin", [(n,) for n in range(161)], least, index, {
        "strict-end": dict(limit=128000), "wrong-eta": dict(offset=3),
        "round-up-twice": dict(factor=64001), "use-u": dict(offset=1)})

    def extra(t0, *, sign=1, k=2, d=16, end=1):
        return (t0+sign)*(k*t0+1)*(4*t0**2+1)*(d*t0**4+end)

    def coefficients(x):
        return (x+1)*sum((2*x)**i for i in range(8))

    t.challenge("geometric", [(r**4,) for r in range(5, 18, 2)], coefficients, extra, {
        "branch": dict(sign=-1), "linear": dict(k=1),
        "quartic": dict(d=8), "constant": dict(end=-1)})

    def oa(s):
        C = s-1
        K = s*s-s+1
        U, V = K**3, s*s*C*C
        P = (s**8-256)*C*(2*s-1)
        M = (s+1)*(s-2)*(2*s-1)
        loss = 1
        for a, b, d in ((2*s-1, -16*s*C, 1-4*s*C), (s-2,16*s*s*C,s*s+4*C)):
            loss *= d*(2*b-a**4)*(-4*b-a**4)
            P *= a**4-8*b
        P *= loss
        f = (36*U-343*V, 4*U-125*V, 16*U**2-52504*U*V+389017*V**2,
             16*U**2-23224*U*V-12167*V**2)
        rest = ((73984*U**4-822272*U**3*V+4976160*U**2*V**2-9640064*U*V**3+13997521*V**4)
                *(16*U**2-288856*U*V-1685159*V**2)*(400*U**2+1256*U*V+2197*V**2))
        S = C*K*M*rest*math.prod(f)
        if not P:
            return 0
        for m, above, below in [(17, 1, 1), (16, s+2, f[0]), (11, (s+2)*loss, math.prod(f))]:
            t.ok(P % above == S % below == 0, "OA divisions")
            t.ok((S//below) % (P//above) == 0, "OA credit")
            t.ok(V*U*(4*U-27*V)*rest*(math.prod(f)//below) ==
                 (s*S//below)*K**2*M*s*C, "OA pullback")
            if s >= 625 and s % 16 == 1:
                g = {17: 2**29*255, 16: 2**27*85, 11: 2**17*85}[m]
                t.ok((S//below) % (g*(P//above)) == 0, "OA fixed divisor")
                t.ok(S//below < {17:256,16:88,11:133}[m]*g*U**(m-2), "metric")
        return S//P

    credit = math.gcd(*(oa(r**4) for r in range(5, 18, 2)))
    t.ok(credit == 2**29*3*5*17 == 136902082560, "credit gcd")
    t.ok(255*credit == 34910031052800 and 24*16 == 384, "quotient")
    # Interpolate the integral quotient with consecutive values at 10,...,62.
    # An integer polynomial of degree at most 52 is fixed by these values.
    values = [oa(i) for i in range(10, 63)]
    coeff, basis = [0], [1]
    for i in range(53):
        c, r = divmod(values[0], math.factorial(i))
        t.ok(not r, "integral Newton coefficient")
        coeff = plus(coeff, mul(c, basis))
        values = [b-a for a,b in zip(values,values[1:])]
        basis = mul(basis, [-10-i, 1])
    t.ok(all(sum(a*r**(4*i) for i,a in enumerate(coeff)) % p == 0
             for p in (3, 5, 17) for r in range(p)), "odd divisors")
    t.ok(all(sum(a*math.comb(i, j)*16**j for i,a in enumerate(coeff) if i >= j) % 2**29 == 0
             for j in range(53)), "two-adic")
    for p in (5, 17, 32):
        for r in range(p):
            if p == 32 and r % 2 == 0:
                continue
            s = r**4
            U, V = (s*s-s+1)**3, s*s*(s-1)**2
            forms = [36*U-343*V, 4*U-125*V, 16*U**2-52504*U*V+389017*V**2,
                     16*U**2-23224*U*V-12167*V**2]
            if p == 32:
                t.ok([math.gcd(z, p) for z in forms] == [4, 4, 16, 16], "two credits")
            else:
                t.ok(math.prod(forms) % p != 0, "unit at 5,17")
    t.ok(255*12 < 35*88 and 255*12*1024 < 133*35*3*15**2, "allocation constants")

    def jump(N, a, b, H):
        return F(N, N+1)*(H-b) - F(N-1, N)*(H-a)

    def price(N, a, b, H, *, sign=1, sq=2, sub=1, denom=1):
        return F(H-N**sq*b+sign*(N**sq-sub)*a, N*(N+denom))

    t.challenge("envelope", [(N, 13, 157, N*N*144+13+i)
                             for N in range(2, 116) for i in (-1, 0, 1)], jump, price,
                dict(sign=dict(sign=-1), square=dict(sq=1), boundary=dict(sub=0), index=dict(denom=0)))
    t.ok(160*2**17*31//2 > 50*index(99)+2, "rational F2")
    return dict(credit=credit, last_bin=index(99), exponent=12*99+90, switch=101**2)


def b18(r, R, d, u, *, base=16, add=1, const=70, slope=3, dp=7, up=6, jp=7, floor=True):
    J = ((d+1)*u).bit_length() - (0 if floor else 1)
    return (base*(r+R+add))**(slope*r+const)*(d+1)**dp*u**up*J**jp


def q2(t):
    def exponent(r, R, d, u):
        m = (d+1)*u
        j = next(i for i in range(1, 1000) if 2**i > m)
        return (16*r+16*R+16)**(70+3*r)*((d+1)*u*j)**7//u

    t.challenge("single", product(range(2, 7), range(6, 10), [1, 3, 5], [1, 2, 9]),
                exponent, b18, dict(base=dict(base=15), axes=dict(add=0),
                slope=dict(slope=2), r0=dict(const=69), degree=dict(dp=6),
                exponent=dict(up=7), bits=dict(jp=6), rounding=dict(floor=False)))

    def recursive(r, R, H, steps):
        deg, h = 1, F(r*r)
        for k, a, v in steps:
            if k:
                h = k*h + deg*(a*R*H+v)
                deg *= k
        return h

    def final(r, R, H, steps, *, keep=False, rank=0, rows=True, affine=True,
              height=True, vcharge=True, weighted=True, useprod=True):
        p = [(max(1, k), a, v) for k, a, v in steps if k or keep]
        coeff = math.prod(k for k, a, v in p) if useprod else 1
        return coeff*((r+rank)**2 + sum(
            F(a*(R if rows else 1)*(H if height else 0)*(1 if affine else k)
              + (v if vcharge else 0), k if weighted else 1) for k, a, v in p))

    t.challenge("fiber", [(r, r+3, 5, [(0, 2, 1), (2, 3, 8), (0, 1, 2)]
                           + [(3, 1, 5)]*(r-2)) for r in range(2, 11)],
                recursive, final, dict(vertical=dict(keep=True), dimension=dict(rank=-1),
                row_cost=dict(rows=False), bidegree=dict(affine=False),
                specialize=dict(height=False), cut_height=dict(vcharge=False),
                denominator=dict(weighted=False), product=dict(useprod=False)))
    for r, u, j in product(range(2, 12), range(1, 19), range(1, 10)):
        g = F(1, r*u)
        theta = g*j/144
        a = 3*g/4-(1+g)*theta
        t.ok(a >= 9*g/16 and a-g/4 > (2+g/4)*g/8, "branch slack")
    for q in range(2, 56):
        for s in (3, 8, 21):
            m = sum(range(q))
            t.ok(s*F(m, q-1) == q+m*F(s-2, q-1), "sharp multiplier")
    t.ok(radical(80*81) == 30 and 30**96 < 81**95, "forced cut")
    for s, p in enumerate([3, 5, 7, 11, 13, 17], 1):
        primes = [j for j in range(3, p+1) if radical(j) == j and all(j%i for i in range(2,j))]
        target = 2**(s+1)*math.prod(primes)
        M = 2**(target-1).bit_length()
        t.ok((8*p)**s > (M//2)*2**(2*s-1), "pigeonhole")
    return dict(b5_bits=b18(5, 6, 1, 1).bit_length(), b2=b18(2, 3, 1, 1))



def q3(t):
    def wr(x, *, left=-8, flip=-1, double=1, power=2, twist=1, sign=-1, omit=False):
        g = twist+F(double,x*x)+F(left,(x+1)**2)
        gp = -F(2*double,x**3)-F(2*left,(x+1)**3)
        f = F(1,(x-1)**power)+F(flip,(x+1)**power)
        fp = -F(power,(x-1)**(power+1))-F(power*flip,(x+1)**(power+1))
        return g*fp+(0 if omit else sign*f*gp)

    t.challenge("wronskian", [(x,) for x in range(-8,9) if abs(x)>1],
                lambda x: F(-12,x*x*(x*x-1)),wr,dict(
                    residue=dict(left=8), reflected=dict(flip=1), pole=dict(double=2),
                    derivative=dict(power=1), twist=dict(twist=0), sign=dict(sign=1),
                    omitted=dict(omit=True)))
    h, x2 = [-1,0,1], [0,0,1]
    P, D = mul(x2,h), mul(x2,h,h)
    g = plus(D,mul(h,h),mul(-8,x2,[-1,1],[-1,1]))
    f = [0,0,0,4]
    raw = plus(mul(g,deriv(f)),mul(-1,f,deriv(g)))
    t.ok(raw == mul(-12,D,h) and rem(raw) == rem(mul(2,D,h)), "polynomial W")
    t.ok(rem(plus([1,0,0,0,-1],mul(-1,[1,1],*[ [1,-1] ]*3))) == [0,2,0,5],
         "harmonic 211")
    B, C = [0,1], [-1,-1]
    Y, Z = mul(C,plus(B,[3])), mul(B,plus(C,[3]))
    res = plus(mul(C,plus(B,[-1]),Z,Z),mul(-3,C,Y,Z),
               mul(-1,B,plus(C,[-1]),Y,Y),mul(3,B,Y,Z))
    t.ok(res == mul(10,B,B,C,C,[1,2])+[0], "four simple, centered")
    signs = [(1,1,1,1),(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)]

    def direct(p,q,r,a,b):
        c = -a-b
        z = [sum(xs[j]*signs[j+1][i] for j in range(3))
             for xs in [(p,q,r)] for i in range(4)]
        w = [[(0,a,b,c)[i^j] for j in range(4)] for i in range(4)]
        u = [-sum((z[i]-z[j])*w[i][j] for j in range(4)) for i in range(4)]
        def pair(s,h):
            return sum(signs[s][i]*signs[h][j]*(z[i]-z[j])**3*w[i][j]
                       for i,j in product(range(4),repeat=2))
        return (sum(u[i]*signs[1][i] for i in range(4)),pair(0,1),pair(1,2),pair(1,3))

    def closed(p,q,r,a,b, *, coef=8, mult=32, diag=1, off=3, swap=False, diff=1,
               scale=3, tail=3, rel=-1):
        c = rel*(a+b)
        X,Y,Z = p*p,q*q,r*r
        if swap:
            Y,Z=Z,Y
        return (coef*a*p,mult*p*(diag*a*X-off*b*Z-off*c*Y),
                32*r*((b-diff*a)*Z-scale*a*Y),
                32*q*((c-a)*Y-tail*a*Z))

    t.challenge("hadamard", product([0],range(1,5),range(1,5),range(-2,3),range(-3,4)),
                direct,closed,dict(cross=dict(diff=-1), shear=dict(scale=1),
                tail=dict(tail=1), relation=dict(rel=1), swap=dict(swap=True)))
    t.challenge("first-row", product(range(1,5),range(1,5),range(1,4),range(1,5),range(-2,3)),
                lambda *a:direct(*a)[:2],lambda *a,**kw:closed(*a,**kw)[:2],
                dict(coef=dict(coef=4),mult=dict(mult=16),diag=dict(diag=-1),off=dict(off=1)))
    for a,b in product(range(7),repeat=2):
        c = -a-b
        t.ok(a*b*c-54*a*b*c-9*(a**3+b**3+c**3)==-80*a*b*c,"det")
    orientation=contact(t)
    ranks=elliptic(t)
    t.ok(ranks==[[0,2,343],[0,3,343],[1,1,343],[1,2,343],[2,2,343],[3,6,343],
                 [6,0,252],["cyclic",2,3,343],["cyclic",2,4,343]], "level ranks")
    return dict(mod7=2, harmonic=-1, simple_resultant=res,orientation=orientation,ranks=ranks)

def contact(t):
    def resonant(a,b,s,i, *, exact=3, pole=2, sign=1, mod=7, residue=True):
        return ((i==exact*b-pole*a+2+sign*s or (i-2*a+1)%mod==0)
                and (not residue or i!=2*a-1))

    def orders(a,b,s,i):
        # z has order i-2a. W(v,z) has initial order i-2a-2
        # unless its coefficient disappears. The dlog residue must vanish.
        j=i-a-a
        if j==-1:
            return False
        return (j+1)%7==0 or j-2==3*b-4*a+s

    t.challenge("pole-budget",[(a,b,s,i) for a,b,s,i in product(range(5),range(5),
                  range(2),range(13)) if a!=b],orders,resonant,
                dict(cube=dict(exact=2),square=dict(pole=1),root=dict(sign=-1),
                     characteristic=dict(mod=5),residue=dict(residue=False)))
    for a,b,s in product(range(5),range(5),range(2)):
        if b<=a:
            continue
        feasible=[i for i in range(9) if orders(a,b,s,i)]
        t.ok(all(i>=5 for i in feasible),"X deficit cost")
        t.ok(all(not (-a-1<=i-2*a<=-2 or 0<=i-2*a<=4-a)
                 for i in feasible),"size four")
        if b-a>=2 and b<=3:
            t.ok(all(i>=6 for i in feasible),"large deficit")
    for d in (2,3):
        for ra,rb in product(range(4-d),repeat=2):
            if ra+rb>3-d:
                continue
            for sa,sb in ((0,0),(1,0),(0,1)):
                t.ok(not(orders(ra+d,ra,sa,0) and orders(rb+d,rb,sb,0)),
                     "opposite deficits")
    ok=set()
    for r in (1,2):
        for M,N,K in product(range(5),repeat=3):
            if K<r or K>max(M,N) or (M!=N and K!=max(M,N)):
                continue
            for sz,sd,b in product(range(3-r),repeat=3):
                if sz+b>sd:
                    continue
                h=K-b
                out=r+1+sd+3*K-2*M-2*N
                if M!=N and out!=0:
                    continue
                if M==N and ((M>K and out!=K-M) or (M==K and out>=0)):
                    continue
                for i,j in product(range(M+1),range(N+1)):
                    if h<min(i,j) or (i!=j and h!=min(i,j)):
                        continue
                    if i==j==M==N:
                        continue
                    inside=r+1+sz+3*h-2*i-2*j
                    if i!=j:
                        valid=inside==0
                    elif h==i:
                        valid=inside>=1
                    else:
                        valid=inside==h-i if h-i!=r else inside>r
                    if valid:
                        t.ok(i==j==h-r and i>=2 and h>=3,"center orientation")
                        ok.add((r,i,h))
    t.ok(ok=={(1,2,3),(1,3,4),(2,2,4)},"orientation census")
    for l in range(1,5):
        for n in range(l,5):
            for s in range(2):
                t.ok((n+2*l==2+s)==(n==l==s==1),"H budget")
                t.ok(n!=l+2+s or l<=2,"small twist")
    t.ok(rem(deriv([0,0,5,0,3,0,1]))==
         rem(plus(mul(*([[4,1]]*6)),mul(-1,*([[-4,1]]*6)))),"H derivative")
    for e,j in enumerate((0,2,1,-2)):
        if e:
            t.ok(4*e-max(2*e,7*(e-1),1)==j,"cube order")
    return sorted(ok)

def curve(p,a,b):
    sq={}
    for y in range(p):
        sq.setdefault(y*y%p,[]).append(y)
    pts=[(x,y) for x in range(p) for y in sq.get((x**3+a*x+b)%p,())]
    def add(P,Q):
        if P is None or Q is None:
            return Q if P is None else P
        x,y=P
        u,v=Q
        if x==u and (v+y)%p==0:
            return None
        if x==u:
            m=(3*x*x+a)*pow(2*y,-1,p)%p
        else:
            m=(v-y)*pow(u-x,-1,p)%p
        r=(m*m-x-u)%p
        return r,(m*(x-r)-y)%p
    def rep(n,P):
        R=None
        for _ in range(n):
            R=add(R,P)
        return R
    return pts,add,rep


def elliptic(t):
    from itertools import permutations
    p,a,b=211,1,189
    pts,add,rep=curve(p,a,b)
    P,Q=(2,58),(4,62)
    torsion={add(rep(i,P),rep(j,Q)) for i,j in product(range(7),repeat=2)}
    t.ok(len(torsion)==49 and all(rep(7,R) is None for R in torsion),"level")
    def neg(T):
        return (T[0],(-T[1])%p) if T else None

    def miller(R,T):
        # Successive line/vertical quotients for 1+1,...,6+1.
        A=R
        q=1
        for _ in range(6):
            x,y=A
            u,v=R
            X,Y=T
            C=add(A,R)
            if C is None:
                q=q*(X-x)%p
            else:
                m=((3*x*x+a)*pow(2*y,-1,p) if A==R else (v-y)*pow(u-x,-1,p))%p
                q=q*(Y-y-m*(X-x))*pow(X-C[0],-1,p)%p
            A=C
        require(q!=0 and A is None,"Miller evaluation")
        return q

    sample=[T for T in pts if T not in torsion and 0<T[1]<p//2][:9]
    t.ok(len(sample)==9,"odd samples")
    def odd(R):
        # Use evaluations at six pairs as coordinates in the odd space.
        values=[]
        for T in sample:
            u,v=add(T,neg(R))[0],add(neg(T),neg(R))[0]
            A,B=miller(R,T)**2,miller(R,neg(T))**2
            values.append([(math.comb(7,i)*(A*u**i-B*v**i)*pow(2*T[1],-1,p))%p for i in range(8)])
        for j,T in enumerate(sample[6:],6):
            weights=[math.prod((T[0]-U[0])*pow(S[0]-U[0],-1,p)
                      for U in sample[:6] if U!=S)%p for S in sample[:6]]
            t.ok(all(sum(weights[k]*values[k][i] for k in range(6))%p==values[j][i]
                     for i in range(8)),"odd interpolation")
        return values[:6]

    def bivector(R):
        c=odd(R)
        def bracket(i,j):
            # (u-v)*Q = ai(u)aj(v)-aj(u)ai(v)
            h=[[0]*7 for _ in range(7)]
            for x in range(6,-1,-1):
                for y in range(7):
                    h[x][y]=((h[x+1][y-1] if x<6 and y else 0)+
                              (c[i][x+1]*c[j][y]-c[j][x+1]*c[i][y]))%p
            def value(x,y):
                return h[x][y] if 0<=x<7 and 0<=y<7 else 0
            t.ok(all((value(x-1,y)-value(x,y-1)-c[i][x]*c[j][y]+c[j][x]*c[i][y])%p==0
                     for x,y in product(range(8),repeat=2)),"bracket division")
            return h
        return {(i,j):bracket(i,j) for i,j in combinations(range(6),2)}
    pairs=list(combinations(range(6),2))
    signs=[]
    for I in pairs:
        for J in pairs:
            if set(I)&set(J):
                continue
            K=tuple(sorted(set(range(6))-set(I)-set(J)))
            w=I+J+K
            signs.append((I,J,K,(-1)**sum(i>j for k,i in enumerate(w) for j in w[k+1:])))
    def rank(rows):
        m=0
        for j in range(len(rows)):
            k=next((i for i in range(m,len(rows)) if rows[i][j]),None)
            if k is None:
                continue
            rows[m],rows[k]=rows[k],rows[m]
            z=pow(rows[m][j],-1,p)
            v=[i*z%p for i in rows[m][j:]]
            for i in range(m+1,len(rows)):
                row=rows[i]
                x=row[j]
                if x:
                    row[j:]=[(a-x*b)%p for a,b in zip(row[j:],v)]
            m+=1
        return m
    def matrix(R,S,T):
        A,B,C=map(bivector,(R,S,T))
        rows=[[0]*343 for i in range(343)]
        for i,j in product(range(7),repeat=2):
            for k,l in product(range(7),repeat=2):
                coeff={K:0 for K in pairs}
                for I,J,K,s in signs:
                    coeff[K]+=s*A[I][i][j]*B[J][k][l]
                for x in range(7):
                    row=rows[49*i+7*k+x]
                    y=49*j+7*l
                    row[y:y+7]=[sum(coeff[K]*C[K][x][z] for K in pairs)%p for z in range(7)]
        t.ok(all(rows[i][j]==rows[j][i] for i in range(343) for j in range(i)),"symmetry")
        return rank(rows)
    def orbit(T):
        S=[(0,0),(1,0),(0,1),T]
        out=[]
        for u,v,w,z in permutations(S):
            x,y=v[0]-u[0],v[1]-u[1]
            h,j=w[0]-u[0],w[1]-u[1]
            det=(x*j-h*y)%7
            if det:
                dx,dy=z[0]-u[0],z[1]-u[1]
                out.append(((dx*j-h*dy)*pow(det,-1,7)%7,(x*dy-y*dx)*pow(det,-1,7)%7))
        return set(out)
    reps=[]
    for T in product(range(7),repeat=2):
        if T in ((0,0),(1,0),(0,1)):
            continue
        O=orbit(T)
        if min(O)==T:
            reps.append(min(u for u in O if u not in ((6,0),(0,6))))
    t.ok(len(reps)==6 and sum(len(orbit(u)) for u in reps)==46,"orbit census")
    runs=[]
    for i,j in reps+[(6,0)]:
        R=add(rep(i,P),rep(j,Q))
        v=matrix(P,Q,R)
        runs.append([i,j,v])
    for i,j in ((2,3),(2,4)):
        runs.append(["cyclic",i,j,matrix(P,rep(i,P),rep(j,P))])
    return runs

def tangencies(t):
    def power(n,a=3,b=4):
        x,y=1,0
        for _ in range(n):
            x,y=a*x-b*y,b*x+a*y
        return x,y
    def norm(n,m):
        u,v=power(n)
        x,y=power(m)
        # 5**(m-n) * |z**n - 5**(n-m)*z**m|**2 - 1
        return F((u*5**m-x*5**n)**2+(v*5**m-y*5**n)**2,5**(m+n))-1

    def seq(n,m, *, shift=True, collision=1, offset=1, pair=2, amplitude=2):
        j=m if shift else 0
        a,b=power(n)
        x,y=power(j)
        return amplitude*5**(n+j)-pair*(a*x+collision*b*y)-offset

    t.challenge("tangency",product(range(32),range(1,20)),norm,seq,
                dict(unshifted=dict(shift=False),conjugate=dict(collision=-1),
                     offset=dict(offset=0),trace=dict(pair=1),constant=dict(amplitude=1)))
    char=mul([-5,1],[-1,1],[25,-6,1])
    for m in range(1,26):
        values=[seq(i,m) for i in range(35)]
        t.ok(all((z==-1 if i==m else z>=1) for i,z in enumerate(values)),"unique hit")
        t.ok(all(sum(w*values[n+j] for j,w in enumerate(char))==0 for n in range(31)),
             "shifted recurrence")
        t.ok(max(values[:2])+1>=F(5**m,5),"input height")
    # Independent circle and two-phase examples with integral characteristic data.
    # Store one real root or one conjugate pair per factor.
    for order in (6,7,8,9):
        pairs=[(39,52),(25,60)]
        if order>=8:
            pairs.append((63,-16))
        factors=[[-65,1],[-1,1]]+[[a*a+b*b,-2*a,1] for a,b in pairs]
        if order%2:
            factors.append([-2,1])
        cp=mul(*factors)
        t.ok(len(cp)==order+1 and cp[0]!=0 and len({tuple(f) for f in factors})==len(factors),
             "simple characteristic")
        s=[]
        for j in range(36):
            X,Y=power(j,3,4)
            U,V=power(j,5,12)
            lead=(4 if order<8 else 3)*65**j+2*sum(power(j,a,b)[0] for a,b in pairs)
            if order>=8:
                expected=F((65**j+X*13**j+U*5**j)**2+(Y*13**j+V*5**j)**2,65**j)
            else:
                expected=2*((5**j+X)*13**j+(13**j+U)*5**j)
            t.ok(lead==expected>=0,"dominant identity")
            s.append(lead-1-(2**j if order%2 else 0))
        t.ok(all(sum(cp[i]*s[i+j] for i in range(len(cp)))==0 for j in range(36-order)),
             "forward recurrence")
    for d in range(1,121):
        t.ok(d*d*(2*6**d+1)**(d+1)<2**(10*(d+1)**2),"natural height gap")
    return char


def q4(t):
    def signed(c,x,p,q):
        return math.prod(c+x+i*p+j*q for i,j in product((-1,1),repeat=2))

    def eliminant(c,x,p,q, *, cp=1, xp=1, p2=2, q2=2, side=2, cross=4, product=True):
        a,b = p**p2,q**q2
        return ((cp*c+xp*x)**2-a-b)**side-cross*(a*b if product else a+b)

    t.challenge("critical", product(range(1,6),range(-4,3),range(5),range(5)),
                signed,eliminant,dict(dc=dict(cp=0),anchor=dict(xp=-1),p=dict(p2=1),
                q=dict(q2=1),square=dict(side=1),mixed=dict(cross=2),norm=dict(product=False)))

    def trace(a,b,n):
        u,v = 2,2*a
        for _ in range(n):
            u,v = v,2*a*v-(a*a+b*b)*u
        return u

    def binom(a,b,n, *, twice=2, flip=-1, offset=0, slope=2):
        return twice*sum(flip**j * math.comb(n,2*j)*a**(n-2*j)*b**(slope*j)
                         for j in range(n//2+1+offset))

    t.challenge("trace", product((16,56),(63,33),range(19)),trace,binom,
                dict(pair=dict(twice=1),gaussian=dict(flip=1),endpoint=dict(offset=-1),
                     degree=dict(slope=1)))
    t.ok(trace(16,63,1)+trace(56,33,1)==144 and trace(16,63,1)+2*trace(56,33,1)==256,
         "amplitudes")
    def mx(u,v,w):
        vals = [u,-u,v,-v,w]
        return vals.count(max(vals))>=3

    def support(u,v,w, *, parity=-1, tie=True, abs_u=True, both=True, weak=True):
        top = abs(u) if abs_u else u
        return (u+v)*(u+parity*v)==0 and ((both and top==0 and (w<=0 if weak else w<0))
                                           or (top!=0 and (w==top if tie else w>=top)))

    t.challenge("maxima", product(range(-5,6),repeat=3),mx,support,
                dict(signed=dict(parity=1),strict=dict(tie=False),abs=dict(abs_u=False),
                     all_tied=dict(both=False),zero=dict(weak=False)))
    t.ok(mul(*[[1,1]]*4)==[1,4,6,4,1],"fourth-order")
    for k in range(2,10):
        t.ok((k-2)//2<=3,"character count")
        fact=math.factorial(k)
        for H in (1,2,3,10**5,10**60):
            logW=10**4*(fact+1)**4+10*(fact+1)*(2*(H+1)).bit_length()
            t.ok(1000*logW < (fact+H+490)**9,"tower input")
    for a,b,d in product(range(1,6),repeat=3):
        x=[1,0,1]
        Dp=plus([0,0,4*(d*d-a*a)],mul(a*a,x,x))
        Dq=plus([0,0,4*(d*d-b*b)],mul(b*b,x,x))
        e=plus(mul(d*d,[1,3,1],[1,3,1]),mul(-1,Dp),mul(-1,Dq))
        Q=plus(mul(e,e),mul(-4,Dp,Dq))
        t.ok(any(Q) and len(Q)<=9,"degree-eight")
        if a==b==d:
            t.ok(Q==mul(d**4,[1,3,1],[1,3,1],[-1,3,-1],[3,3,3]),"torus example")
    return dict(tangency=tangencies(t),order=9, degree=8, amplitudes=[144,256])

def exp_interval(x,n=90):
    require(0 <= x < n, "Taylor domain")
    term = acc = F(1)
    for j in range(1,n+1):
        term *= F(x,j)
        acc += term
    return acc,acc+term*x/(n+1)/(1-x/F(n+2))


def q5(t):
    def printed(e,n, *, offset=1, shift=64, size=6, base=2, power=5, times=True):
        u=n+offset
        return 2**shift*u**size*((e*u if times else e).bit_length()-1+base)**power

    def direct(e,n):
        a,j=e*(n+1),2
        while a>1:
            a//=2
            j+=1
        return (2**32*(n+1)**3)**2*j**5

    t.challenge("roth", product(range(2,31),range(29)),direct,printed,
                dict(offset=dict(offset=2),shift=dict(shift=63),size=dict(size=5),
                     base=dict(base=1),power=dict(power=6),bits=dict(times=False)))
    v=F(24321,10000)
    y=F(1822,1000)/(v-2)+F(911,1000)
    t.ok(F(316227,100000)**2 < 10 and
         exp_interval(y)[1] < (253+80*F(316227,100000))/3, "Voutier exponent")
    t.ok(128**10000*10**(40*24321)*5**24321 < 10**1020000,"Voutier transfer")
    t.ok(exp_interval(F(23026,10000))[0]>10,"log10")
    for i,H in enumerate((414,3459)):
        t.ok((2+F(1,i+1)-v)*H > 102*F(23026,10000),"strict gap")
    t.ok(v-F(7,3)==F(2963,30000) and 1-F(7,3)/v==F(2963,72963),"denominator")
    def incidence(b,k):
        eps=F(k,b+k+1)
        return ((b+eps)/(k-eps),1/(k-eps))

    def slopes(b,k, *, shift=1, a=1, c=1, l=1, j=0):
        return (F(b+shift,k+j),F(b+k+a,k**l*(b+c*k)))

    t.challenge("adjunction", product(range(1,31),range(1,10)),incidence,slopes,
                dict(extra=dict(shift=0),shift=dict(a=0),missing=dict(c=0),
                     normalization=dict(l=0),canonical=dict(j=1)))
    t.ok([incidence(b,1) for b in (14,41,17)] ==
         [(15,F(16,15)),(42,F(43,42)),(18,F(19,18))],"quartic and quintic")
    def N3(g,e, *, weak=False, zero=1, trunc=0, ram=1, factor=2):
        bound=4*(g+e)**2
        j,m=0,3
        last=0
        for n in range(1,bound+1):
            if n==m:
                m*=3
                j+=1
            if n-(factor*g-zero) < (e**ram)*(j+trunc)+(0 if weak else 1):
                last=n
        return last+1

    def krzb(g,e):
        # Last failure in each base-three interval is bounded by its endpoint
        # and by the integral threshold there.
        return 1+max(min(3**(j+1)-1,2*g-1+e*j) for j in range(30)
                     if 3**j <= 2*g-1+e*j)

    t.challenge("KRZB", product(range(3,17),range(1,9)),krzb,N3,
                dict(weak=dict(weak=True),zero=dict(zero=0),ceil=dict(trunc=1),
                     ram=dict(ram=0),differentials=dict(factor=1)))
    t.ok(krzb(3,1)==7 and (5*3*3+6*3-2*3-8)*7==343,"count")
    for D in range(2,40):
        t.ok(sum(j-1 for j in range(2,D))==(D-1)*(D-2)//2,"Runge constraints")
        t.ok(200*(D+2)**17 < D**48,"Runge height")
    return dict(cubic=[direct(3,i) for i in range(3)],count=343)

def interval(t):
    # Machin's formula, alternating remainders, directed dyadic bounds
    # and positive Taylor series. Guard precision exceeds 192 bits.
    scale=1<<224
    def lower(x):
        return F((x*scale)//1,scale)
    def upper(x):
        return -lower(-x)
    def atan(q):
        z=sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(64))
        return z,z+F(1,129*q**129)
    a,b=atan(5)
    c,d=atan(239)
    pl,ph=lower(16*a-4*d),upper(16*b-4*c)
    s=math.isqrt(3*scale**2)
    sl,sh=F(s,scale),F(s+1,scale)
    el,eh=exp_interval(F(1),90)
    zl=lower(1/exp_interval(upper(ph*sh/4),100)[1])
    zh=upper(1/exp_interval(lower(pl*sl/4),100)[0])
    def major(z,pi,e):
        c0=1+2*z/(1-z**3)
        c1=2/(1-z*z)
        return (c0**12*c1**8*(5/(pi*e))**5)**2/(256*pi**20)
    lo=major(zl,ph,upper(eh))
    hi=major(zh,pl,lower(el))
    t.ok(0<lo<hi and hi-lo<F(1,2**192),"majorant precision")
    t.ok(lo*exp_interval(F(11532869984,10**9),170)[0]>1,"strict lower log")
    t.ok(hi*exp_interval(F(11532869983,10**9),170)[1]<1,"strict upper log")
    t.ok(F(-1153287,100000)<F(-11532869984,10**9),"rounding error")
    disc=-256*(6**6*2**5-5**5)
    t.ok(disc==-381405952 and disc%5==3 and disc%3!=0,"sextic at 3 and 5")
    return disc


def q6(t):
    def rho(g,s):
        return 3*s if 3*s<=g-1 else 2*g-2-F((g-1)**2,3*s)

    def scalar(g,s, *, factor=3, shift=1, upper=1, hyp=2, clip=True):
        L=2*(g-shift)
        x=F(L,2*factor*s)
        if clip:
            x=min(upper,x)
        return L*(1-x)+factor*s*x**hyp

    t.challenge("rho", [(g,F(a,b)) for g in range(2,12) for a in range(1,10)
                        for b in (1,2,5,20)],rho,scalar,dict(
                            coefficient=dict(factor=2),g=dict(shift=0),cap=dict(upper=2),
                            contact=dict(hyp=1),interior=dict(clip=False)))
    def lattices(k, *, mul1=2, mul2=2, sign=-1, first=2, odd=1, end=1):
        L=mul1*sum(min(i,k-i) for i in range(1,k))
        L2=mul2*sum(min(i,a*k-i) for a in range(odd,3) for i in range(first,a*k-end))
        return L,L2+sign*L,13*L-L2

    def nodes(k):
        d=2*(1 if k%2 else 4)+(2*k)*k*2
        L=k*k//2
        return L,12*L-d,d

    t.challenge("lattice",[(k,) for k in range(3,44)],nodes,lattices,dict(
                lambda1=dict(mul1=1),lambda2=dict(mul2=1),degree=dict(sign=1),
                basis=dict(first=1),parity=dict(odd=2),infinity=dict(end=0)))
    for k in range(3,80):
        g=k-1
        L,d,e=2*g-2,nodes(k)[1],nodes(k)[2]
        t.ok(-2*L+2*rho(g,F(1))+2*k*rho(g,F(k,2))==d+F(2,3)*max(k-5,0)**2,
             "weighted")
        t.ok((g-1)*e <= (2*g+1)*d,"slope")
        for r in range(1,24):
            for s in (F(1),F(k,2),F(1,13),F(17,5)):
                t.ok(L-r*(L-rho(g,s))<=rho(g,s/r),"specialization")
        for m in (1,2):
            for a in range(1,m+1):
                for b in range(m,a*k-m+1):
                    t.ok(2*min(b,a*k-b)==2*b-2*max(0,2*b-a*k), "transition")
    def power(n,D, *, factor=5, offset=4, dimension=4, delta=5, divide=2, base=2):
        u=factor*n+offset
        return (F(10,divide)*(base+F(1,u+1)),dimension+u+D+delta)

    t.challenge("product", product(range(30),range(1,8)),
                lambda n,D:(10+F(1,n+1),5*n+D+13),power,dict(
                    index=dict(factor=10),end=dict(offset=5),dimension=dict(dimension=2),
                    ack=dict(delta=4),height=dict(divide=1),slope=dict(base=1)))
    # Track the formal powers of 2, pi, det(period), det(Im), Delta.
    def norm(ratio, *, invert=False, mass=5, sq=10, delta=1):
        i=-1 if invert else 1
        return (ratio[0]+8*i,ratio[1]+20*i,ratio[2]*F(sq,10),ratio[3]+mass,ratio[4]*delta)

    t.challenge("thomae",[((-8,-20,10,0,1),)],lambda _: (0,0,10,5,1),norm,
                dict(invert=dict(invert=True),square=dict(sq=5),
                     metric=dict(mass=10),discriminant=dict(delta=-1)))
    t.ok(2**16*F(9,12)**5>1,"Gram")
    t.ok(-1*4**4*4**10//2**12==-65536 and 5**5*2**8%5==0,"odd primes")
    t.ok(4**2*5**5*4**4//2**12==3125,"dyadic")
    t.ok(2**8*F(22,7)**20*(F(8,5)**12*F(11,5)**8*F(3,5)**5)**2 <
         exp_interval(F(50),180)[0],"arch budget")
    return dict(sextic=interval(t),disc=-65536, families=[nodes(k)[1:] for k in range(3,7)])

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=Path("."))
    p.add_argument("--work", type=Path, required=True, help="persistent checkpoint directory")
    p.add_argument("--through", type=int, choices=range(1,7), default=6)
    args=p.parse_args()
    pins=sources(args.root)
    script=digest(Path(__file__).read_bytes())
    key=digest(encode([pins,script]))
    directory=args.work/key
    directory.mkdir(parents=True,exist_ok=True)
    print(json.dumps(dict(pins=pins,script=script)),flush=True)
    checks=kills=0
    records=[]
    for i,fn in enumerate((q1,q2,q3,q4,q5,q6)[:args.through],1):
        file=directory/(fn.__name__+".json")
        resume=file.is_file()
        if resume:
            item=json.loads(file.read_bytes())
        else:
            t=Test()
            result=fn(t)
            payload=dict(key=key,seat=i,tests=t.count,killed=t.killed,result=result)
            item=dict(data=payload,sha256=digest(encode(payload)))
            part=directory/(fn.__name__+"."+str(os.getpid())+"."+str(time.time_ns())+".part")
            with part.open("xb") as f:
                f.write(encode(item)+b"\n")
                f.flush()
                os.fsync(f.fileno())
            os.replace(part,file)
            item=json.loads(file.read_bytes())
        d=item["data"]
        require(item["sha256"]==digest(encode(d)) and d["key"]==key and d["seat"]==i,
                "invalid checkpoint")
        require(len(d["killed"]) >= 15 and d["tests"]>0 and
                all(len(w)==3 and w[1]!=w[2] for w in d["killed"].values()), "mutation evidence")
        records.append(item["sha256"])
        checks+=d["tests"]
        kills+=len(d["killed"])
        print(json.dumps(dict(seat=i,resumed=resume,checks=d["tests"],killed=len(d["killed"]),
                              result=d["result"],sha256=item["sha256"])),flush=True)
    require(args.through!=6 or kills>=80,"mutation floor")
    print(json.dumps(dict(stages=args.through,checks=checks,killed=kills,receipt=digest(encode(records)))))


if __name__=="__main__":
    main()
