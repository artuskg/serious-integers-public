#!/usr/bin/env python3
"""Independent Turn-2 audit. No imports from the submitted packet; no pickle I/O.

python3 -B this_file.py --selftest                       # pure Python
python3 -B this_file.py --packet RELEASE --fresh RUN/w20_turn2 --selftest
RELEASE contains MANIFEST.json. Packet checks require python-flint; --fresh is
optional. This checker never executes source found in the packet. No network or disk writes.
"""
import argparse
from array import array
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations, product
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import zipfile

P = 41959
MANIFEST = '8176b36194c9f3fa1b0ecdb7b86addc2178d85ef8e32056ac0c5509b7a46a54f'
SPIN = ('b53bae20efdbaf03878dbdb65ae012de74f85be7db9a47c35aa97d469c02a1b5',
        'ef009da3df80ac8450bedd9fef4f46d62eb4467d77fa5ead38cda8a580441fa5')


def check(cond, msg='identity'):
    if not cond:
        raise ValueError(msg)


def digest(path):
    h = sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def rank(vs):
    piv = {}
    for x in vs:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)


def val(x, p):
    if not x:
        return 10**6
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n


def mod(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def log7(x, digits=6):
    # Iwasawa log by the sixth power, then log(1+z). j>=2*digits
    # gives v(z^j/j)>=j-v_7(j)>=digits. Use one guard digit here.
    x = Q(x)
    x *= Q(7)**(val(x.denominator, 7)-val(x.numerator, 7))
    z = mod(x, 7**(digits+1))**6 % 7**(digits+1)-1
    check(z % 7 == 0)
    return mod(-sum(Q((-z)**i, 6*i) for i in range(1, 2*digits)), 7**digits)


def jac8(x, y, a, m=None):
    # Projective division coordinates. No division by an intermediate y.
    z = 1
    for _ in range(3):
        s, d = 4*x*y*y, 3*x*x+a*z**4
        u = d*d-2*s
        x, y, z = u, d*(s-u)-8*y**4, 2*y*z
        if m:
            x, y, z = (v % m for v in (x, y, z))
    return x, y, z


def heights():
    rows = []
    for a, x, y, dx, dy in [(100,20,100,40,260), (-36,12,36,24,132),
                            (-225,60,450,240,2820)]:
        check(y*y == x**3+a*x and 2*y*dy == (3*x*x+a)*dx)
        X, Y, Z = jac8(x, y, a)
        t = Q(-X*Z, Y)
        den = Q(X, Z**2).denominator
        check(isqrt(den)**2 == den and mod(t, 7) == 0 and X*Y % 7)
        h = mod((log7(isqrt(den))-log7(t)-Q(5*a,12)*t**4)/Q(32), 7**6)
        ell = mod((t+Q(2*a,5)*t**5)/8, 343)
        R = []
        for s in [0, 7]:
            U, V, W = jac8(x+dx*s, y+dy*s, a, 49)
            check(W % 7 == 0 and U*V % 7)
            R.append(-U*pow(V,-1,49) % 49)
        slope = (R[1]-R[0])//7 % 7
        rows.append((ell, h % 49, R[0] % 7, slope, -slope*pow(32*R[0],-1,7) % 7))
    check(h == 75264)
    return rows


def discs():
    return {(t,w,z) for t,w,z in product(range(7), repeat=3)
            if (4*t**4+1-5*w*w) % 7 == (4*t**4-1-3*z*z) % 7 == 0}


def rank_descent(b):
    # alpha_b classes: N^2=dU^4+(b/d)V^4, primitive locally.
    keep = []
    for d in range(1, abs(b)+1):
        if b % d or any(d % (i*i) == 0 for i in range(2,isqrt(d)+1)):
            continue
        for e in ([d,-d] if b < 0 else [d]):
            for m in (16,9,125):
                sq = {i*i % m for i in range(m)}
                if not any((e*u**4+(b//e)*v**4) % m in sq for u in range(m)
                           for v in range(m) if gcd(u,v,m)==1):
                    break
            else:
                keep.append(e)
    return sorted(keep)


def factors(bound):
    out = set()
    for l in range(3,bound+1,2):
        if any(l % i == 0 for i in range(2,isqrt(l)+1)):
            continue
        if l % 4 == 3:
            if l*l <= bound:
                out.add((l,0))
        else:
            for a in range(1,isqrt(l)+1):
                b = isqrt(l-a*a)
                if a*a+b*b == l and a % 2:
                    out.update([(a,b),(a,-b)])
    return out


def ec(p,s):
    a, b = (-4500+3000*s) % p, (-140000+98000*s) % p
    check((s*s-2) % p == 0 and (4*a**3+27*b*b) % p)
    def add(U,V):
        if U is None or V is None:
            return V if U is None else U
        x,y = U
        u,v = V
        if x == u and (y+v) % p == 0:
            return None
        m = ((v-y)*pow(u-x,-1,p) if x!=u else (3*x*x+a)*pow(2*y,-1,p)) % p
        w = (m*m-x-u) % p
        return w,(m*(x-w)-y) % p
    def mul(n,U):
        if n < 0:
            return mul(-n,(U[0],-U[1] % p))
        V = None
        while n:
            if n & 1:
                V = add(U,V)
            U, n = add(U,U), n//2
        return V
    return a,b,add,mul


def small_exponents(primes=(7,17,23)):
    out = []
    for p in primes:
        for s in range(p):
            if (s*s-2) % p:
                continue
            a,b,_,mul = ec(p,s)
            pts = [(x,y) for x,y in product(range(p),repeat=2) if (x**3+a*x+b-y*y) % p == 0]
            out.append((len(pts)+1,next(i for i in range(1,25) if all(mul(i,T) is None for T in pts))))
    return out


def log_bounds(n):
    # ln n by the atanh series after binary range reduction, positive
    # arguments <= 1/3. A geometric majorant bounds every omitted term.
    a=n.bit_length()-1
    lo=hi=Q(0)
    for mult,z in [(a,Q(1,3)),(1,Q(n-2**a,n+2**a))]:
        s=2*sum(z**i/i for i in range(1,32,2))
        lo+=mult*s
        hi+=mult*(s+2*z**33/(33*(1-z*z)))
    return lo,hi


def twist_floor(B,denom,M):
    # E(F_{p^2}) annihilators from pi^2-t*pi+p=0. At 17,
    # (pi+3)^2=-8, pi^2-1=-6*(pi+3). The other traces vanish.
    S=[7,17,23,47];C=Q(34163849,10**6)
    trace=[p+1-small_exponents([p])[0][0] for p in S]
    check(trace==[0,-6,0,0])
    needed=[p+1 if t==0 else 6*8 for p,t in zip(S,trace)]
    if any(M%m for m in needed):return False
    for ram in product([0,1],repeat=4):
        m=2 if all(ram) else M
        charge=sum(log_bounds(p)[0]/(1+j) for p,j in zip(S,ram))
        if charge-C/6<=Q(m*m,denom):return False
    return (4*64**2<=B and 8+denom*(log_bounds(60)[1]+C/3)<B and 9*denom<=B)


def saturation(root):
    data = load(root/'geometric/g30_visible_odd_saturation_output.json')['rows']
    todo = factors(626)
    for r in data:
        if r['Gaussian_norm'] > 626:
            continue
        a,b = r['Gaussian_factor']
        # Normalize to real part odd; associates give the same divisibility.
        aa,bb = (a,b) if a%2 else (b,-a)
        if aa < 0:
            aa,bb = -aa,-bb
        todo.remove((aa,bb))
        l = a*a+b*b if b else a
        w = r['witness']
        p,s = w['residue_prime'],w['sqrt2']
        check(p>5 and not any(p%k==0 for k in range(2,isqrt(p)+1)))
        A,B,add,mul = ec(p,s)
        squares = {i*i%p for i in range(p)}
        n = 1
        for x in range(p):
            q = (x**3+A*x+B)%p
            n += (1 if not q else 2*int(q in squares))
        check(n==w['curve_order'] and n % (2*l)==0 and n//l % l)
        D = (140+20*s)%p, (900+900*s)%p
        I = add(((-35+20*s)%p,(-75+50*s)%p),((-40+20*s)%p,0))
        check(I==tuple(w['point_iD']) and tuple(w['point_D'])==D)
        T = add(mul(a,D),mul(-b,I)) if b else D
        R = mul(n//l,T)
        check(R and mul(l,R) is None and R==tuple(w['nonzero_ell_component']))
    check(not todo,'missing Gaussian factors')


def hecke_tree(kind, depth=9):
    a,b,c,d,e = (145950,69610,301415,-5,140252)
    if kind=='formal':
        a,b,c,d,e = 25,0,0,10,2
    if kind=='weighted':
        a,c,d = 5*a,5*c,5*d
    level = {(0,0)}
    counts = [1]
    for i in range(1,depth):
        q = 5**i
        level = {(X,Y) for x,y in level for X in range(x,5*q,q) for Y in range(y,5*q,q)
                 if (X*Y-a*X-b*X*X)%(5*q)==(Y*Y-c*X-d*Y-e*X*X)%(5*q)==0}
        counts.append(len(level))
        if i==2:
            check({(x//5%5,y//5%5) for x,y in level} == {
                'actual':{(0,0),(1,0),(0,4)},'formal':{(0,0),(0,2)},'weighted':{(0,0)}}[kind])
    return counts,len({(x%5**7,y%5**7) for x,y in level})


def branches():
    a,b,c,d,e = 145950,69610,301415,-5,140252
    result=[]
    for x,y in [(0,0),(0,-5),(322105,0),(315025,129950)]:
        check((x*y-a*x-b*x*x)%5**8==(y*y-c*x-d*y-e*x*x)%5**8==0)
        u,v,w,t = y-a-2*b*x,x,-c-2*e*x,2*y-d
        s = val(gcd(u,v,w,t),5)
        result.append((s,val(u*t-v*w,5)-s))
    return result


def contact(p,r,n,d):
    check(n*d and gcd(n,d)==1 and p>2 and n*d%p and (n-d)%p==0 and n!=d)
    k=val(n-d,p)
    H=p**r*(n*n+d*d)
    check(gcd(H,n*d)==1 and val(n*n-d*d,p)==k)
    check(p**(2*r+2*k) <= (1 if n*d>0 else 2)*H*p**r)
    return r+k,r+2*k,H


def D2(j):
    # determinant of 1,Y,Y^2 in Z[1/2][t]/(g), not a discriminant ratio
    def reduce(c):
        while len(c)>3:
            b=c.pop()
            for i,z in enumerate([256**3,3*256**2,768-j]):
                c[-3+i]-=z*b
        return c
    v = [Q(768),Q(48),Q(1)]
    inv = [Q(-x,256**3) for x in (3*256**2,768-j,1)]
    y = [z+4096*w for z,w in zip(v,inv)]
    z = reduce([sum(y[i]*y[k-i] for i in range(3) if 0<=k-i<3) for k in range(5)])
    return y[1]*z[2]-y[2]*z[1]


# Pairs in Z[phi]. Independent CRT/Chebyshev classification, no character table.
def times(x,y):
    a,b=x; c,d=y
    return a*c+b*d, a*d+b*c+b*d


def powertrace(x,n):
    a,b=(2,0),x
    for _ in range(n):
        a,b=b,tuple(t-z for t,z in zip(times(b,x),a))
    return a


def gram():
    seen = {}
    for k in range(60):
        x,y,z = (powertrace(t,k) for t in [(0,0),(1,0),(1,-1)])
        xyz = times(times(x,y),z)
        det = tuple(int(j==0)*8+2*xyz[j]-2*sum(times(t,t)[j] for t in [x,y,z]) for j in (0,1))
        seen.setdefault((x,y,z),(k,det))
    return dict(seen.values())


def matmul(a,b):
    return tuple((a[2*i]*b[j]+a[2*i+1]*b[j+2])%5 for i,j in product(range(2),repeat=2))


def density():
    # Build the quotient map by generators. Search A5 generators of types 2,3.
    E=(1,0,0,1);Z=(4,0,0,4);A=(0,4,1,0);B=(0,4,1,1)
    g=(1,0,3,2,4);h=(0,2,4,3,1)
    def perm(a,b):return tuple(a[i] for i in b)
    id5=tuple(range(5))
    mapping={E:id5}; todo=[E]
    while todo:
        x=todo.pop()
        for m,u in [(A,g),(B,h)]:
            y=matmul(m,x);t=perm(u,mapping[x])
            if y not in mapping:
                todo.append(y);mapping[y]=t
            check(mapping[y]==t)
    check(len(mapping)==120 and len(set(mapping.values()))==60 and mapping[Z]==id5)
    V=[x for x in range(32) if not x.bit_count()%2]
    counts=Counter();types=Counter()
    for M,u in mapping.items():
        y=M;f=1
        while y not in (E,Z):
            f+=1;y=matmul(M,y)
        b=int(y==Z); S={}
        for x in V:
            t=x; w=0
            for _ in range(f):
                w^=t;t=sum(((t>>i)&1)<<j for i,j in enumerate(u))
            check(x==t)
            S[x]=w
        types[f,rank(S.values()),b]+=1
        for c,d in product(V,repeat=2):
            e=51+4*rank([S[c],S[d]])+b
            check(59+60//f-e>=19)
            counts[e]+=1
    check(types=={(1,4,0):1,(1,4,1):1,(2,2,1):30,(3,2,0):20,(3,2,1):20,(5,0,0):24,(5,0,1):24})
    return {e:Q(v,30720) for e,v in counts.items()}


def units(root):
    # Use only candidate polynomials, not sign masks, pivots, group matrices or
    # provisional class numbers. Recover every orbit polynomial from its
    # *integer* coefficients by certified balls, then prove integrality exactly.
    from flint import arb, fmpz_poly, fmpz_mat, ctx
    ctx.prec=1600
    G=[g for g in permutations(range(5)) if sum(g[i]>g[j] for j in range(5) for i in range(j))%2==0]
    H=[3,13,-15,-18,-1,1]
    roots=sorted(z.real for z,m in fmpz_poly(H).complex_roots() if z.imag==0 and m==1)
    check(len(roots)==5 and all(roots[i]<roots[i+1] for i in range(4)))
    primes=[1381,1489,1571]
    def orient(q):
        xs=[x for x in range(q) if sum(t*x**i for i,t in enumerate(H))%q==0]
        check(len(xs)==5)
        d=prod(xs[j]-xs[i] for j in range(5) for i in range(j))%q
        if d!=P%q:
            check(d==(-P)%q); xs[:2]=xs[1::-1]
        return xs
    systems=[roots]+[orient(q) for q in primes]
    def label(n,g):
        if n==5:
            return g[0],
        if n==12:
            i=g.index(0);return g[i:]+g[:i]
        if n==20:
            return g[:2]
        a,b=sorted(g[:2]),sorted(g[2:4])
        if n==15 and a>b:
            a,b=b,a
        return tuple(a+b)
    def value(n,l,xs):
        v=[xs[i] for i in l]
        if n==5:
            return v[0]
        if n==12:
            return sum(a*b*(a-b) for a,b in zip(v,v[1:]+v[:1]))
        if n==20:
            return v[0]+2*v[1]
        return v[0]*v[1]+(1 if n==15 else -1)*v[2]*v[3]
    def polynomial(text,n):
        cs=[Q(0)]*n
        for t in text.replace(' ','').replace('-','+-').split('+'):
            if t:
                z,s,e=t.partition('*y')
                cs[int(e[1:]) if e else int(bool(s))]+=Q(z)
        return cs
    def certify(F,c):
        den=lcm(*(x.denominator for x in c));num=[int(x*den) for x in c]
        rows=[];x=num
        for _ in c:
            rows.append(x)
            x=[a-b*x[-1] for a,b in zip([0]+x,F[:-1])]
        pol=list(fmpz_mat(rows).charpoly())
        check(abs(pol[0])==den**len(c) and all(a%den**j==0 for j,a in enumerate(pol[::-1])), 'nonunit')
        return num,den
    vectors={};columns=[];polys={}
    for n in [15,20,30,12,5]:
        if n==5:
            raw=[list(map(Q,c)) for c in [[-17,-57,156,27,-11],[172,1010,691,14,-38]]]
        elif n==12:
            raw=[list(map(Q,c)) for c in load(root/'analytic/canonical_degree12_generator.json')['unit_coefficients_in_gamma']]
        else:
            raw=[polynomial(t,n) for t in load(root/f'root/real_degree{n}_unit_discovery.json')['unit_polynomials']]
        labels=sorted({label(n,g) for g in G}); check(len(labels)==n)
        F=[arb(1)]
        vals=[value(n,l,roots) for l in labels]
        check(all(not x.overlaps(y) for i,x in enumerate(vals) for y in vals[:i]))
        for v in vals:
            F=[a-v*b for a,b in zip([0]+F,F+[0])]
        F=[int(t.unique_fmpz()) for t in F];check(F[-1]==1)
        def act(l,g):
            return label(n,tuple(g[i] for i in l))
        for j,c in enumerate(raw):
            check(len(c)<=n);num,den=certify(F,c+[Q(0)]*(n-len(c)))
            polys[n,j]=num,den
            masks={l:0 for l in labels}
            for k,xs in enumerate(systems):
                for l in labels:
                    t=value(n,l,xs);v=0
                    for z in reversed(num):
                        v=v*t+z
                    if k:
                        q=primes[k-1];v=pow(v*pow(den,-1,q),(q-1)//2,q)
                        check(v in (1,q-1));bit=v==q-1
                    else:
                        check(v<0 or v>0);bit=v<0
                    masks[l] |= int(bit)<<(60*k)
            for l in labels:
                v=sum(masks[act(l,g)]<<i for i,g in enumerate(G))
                vectors[n,j,l]=v
                if n!=5:
                    columns.append(v)
    check(len(columns)==1669)
    ranks=[rank(v%(1<<(60*i)) for v in columns) for i in range(1,5)]
    check(ranks==[51,59,59,60], 'sign and split ranks')
    word=[(0,'1234'),(1,'0124'),(2,'1234'),(2,'0234'),(2,'0124'),(3,'0134'),
          (3,'0314'),(3,'0214'),(3,'0123'),(3,'0213'),(7,'0234'),(3,'01'),(13,'01'),(15,'01')]
    def word_vec(g,terms):
        u=0
        for j,s in terms:
            n=20 if len(s)==2 else 15
            u^=vectors[n,j,label(n,tuple(g[int(i)] for i in s))]
        return u
    u=word_vec(G[0],word)
    check(u and not u%(1<<60) and {word_vec(g,word) for g in G}=={u},'unit invariant')
    check(all(len({word_vec(g,word[:i]+word[i+1:]) for g in G})>1 or
              word_vec(G[0],word[:i]+word[i+1:])%(1<<60) or not word_vec(G[0],word[:i]+word[i+1:])
              for i in range(len(word))), 'factor deletion')
    V=[]
    for j in [0,1]:
        block=[vectors[5,j,(i,)] for i in range(5)]
        check(rank(block)==4 and all(not t%(1<<60) for t in block))
        check(not (block[0]^block[1]^block[2]^block[3]^block[4]))
        V+=block
    check(rank(V+[u])==9 and rank(columns+V)==60)
    check(rank(columns[:625])==48 and rank(x%(1<<60) for x in columns[:625])==39)
    print('unit ranks',ranks,'positive 1+4+4; all 14 word deletions rejected',flush=True)
    return [(tuple(map(int,s)),*polys[20 if len(s)==2 else 15,j]) for j,s in word]


def unit_frobenius(q,word):
    """Return order and trace from the unit alone, not a Spin chart.

    P is excluded. The given orientation sends the positive Vandermonde
    of a cyclically ordered root tuple to class 3. At 2 it is important
    to orient after lifting. At dyadic and denominator primes divide the
    unit numerator only after evaluation to enough extra precision.
    """
    from flint import nmod_poly as poly
    h=[3,13,-15,-18,-1,1]
    H=poly(h,q)
    fs=sorted([g for g,e in H.factor()[1]],key=lambda g:g.degree())
    f=fs[-1].degree()
    check([g.degree() for g in fs] in ([1]*5,[1,2,2],[1,1,3],[5]))
    if f==2:
        return 4,(0,0)
    F=fs[-1];xs=[poly([-int(t[0])],q) for t in fs if t.degree()==1]
    if f>1:
        xs.append(poly([0,1],q))
        for _ in range(f-1):
            xs.append(xs[-1].pow_mod(q,F))
    target=8 if q==2 else q
    prec=max(val(den,q) for _,_,den in word)
    m=target*q**prec
    def convert(a,M):
        return poly(list(map(int,a.coeffs())),M)
    if m!=q:
        G=convert(F,m);ys=[]
        for x in xs:
            c,inv,_=H.derivative().compose_mod(x,F).xgcd(F);check(c==1)
            t=convert(x,m);inv=convert(inv,m)
            for _ in range(val(m,q)-1):
                t=(t-inv*poly(h,m).compose_mod(t,G))%G
            check(not poly(h,m).compose_mod(t,G));ys.append(t)
        xs=ys
    else:
        G=F
    vand=poly([1],m)
    for i in range(5):
        for j in range(i):
            vand=vand*(xs[i]-xs[j])%G
    neg=(vand==(-P)%m)
    check(neg or vand==P%m)
    if neg:
        xs[0],xs[1]=xs[1],xs[0]
    L=convert(G,target) if prec else G
    u=poly([-1],target)
    for seq,num,den in word:
        if len(seq)==4:
            a,b,c,d=seq;z=(xs[a]*xs[b]+xs[c]*xs[d])%G
        else:
            a,b=seq;z=xs[a]+2*xs[b]
        y=poly([x%m for x in num],m).compose_mod(z,G)
        if m!=q:
            factor=q**val(den,q);cs=list(map(int,y.coeffs()))
            check(all(c%factor==0 for c in cs),'nonintegral local unit')
            y=poly([c//factor for c in cs],target);den//=factor
        u=(u*y*pow(den,-1,target))%L
    if q==2:
        # The square on the residue field is bijective. An odd unit gives
        # the unramified class iff it is a square mod 4 but not mod 8.
        v=convert(u,2).pow_mod(2**(f-1),F);v=convert(v,8)
        t=(u-v*v)%L
        check(all(int(a)%4==0 for a in t.coeffs()))
        for bits in product((0,1),repeat=f):
            w=v+2*poly(list(bits),8)
            check((w*w)%L!=u,'dyadic square')
        delta=-1
    else:
        chi=pow(int(F.resultant(u)),(q-1)//2,q)
        check(chi in (1,q-1));delta=1 if chi==1 else -1
    trace={1:(2*delta,0),3:(-delta,0),5:(-delta,delta) if neg else (0,-delta)}[f]
    return f if delta==1 else 2*f,trace


def check_traces(root,word,limit=10**7):
    counts=Counter()
    with (root/'analytic/spin_primes_10000000.jsonl').open() as f:
        for line in f:
            r=json.loads(line);q=r['p']
            if q>limit:
                break
            if q==P:
                check(r['Euler_polynomial_r']==[1]);continue
            o,(a,b)=unit_frobenius(q,word)
            check((r['binary_order'],r['trace_r'],r['trace_rprime'])==(o,[a,b],[a+b,-b]),str(q))
            counts[o]+=1
    print('unit-only trace recheck',sum(counts.values()),sorted(counts.items()),flush=True)


def period_height():
    # Direct area of the two genus-one quotients in the ORIGINAL Neron frame.
    from flint import ctx,arb
    ctx.prec=192
    s=arb(2).sqrt();m=3-2*s
    K=lambda v: arb.pi()/(2*arb(1).agm((1-v).sqrt()))
    area=4*K(m)*K(1-m)/30
    hn=-(2*area**2/(3+2*s)).log()/2
    hs=hn-3*arb(2).log()/2-arb(15).log()
    check(arb('1.20695771982247')<hn<arb('1.20695771982248'))
    check(arb('-2.54081325211966')<hs<arb('-2.54081325211965'))
    return hn.str(22),hs.str(22)


def dirichlet(root):
    # Independent prime-power convolution for every n (not SPF factorization).
    from flint import ctx,arb
    import csv
    base=root/'analytic'; N=10**7
    path=base/f'spin_primes_{N}.jsonl';cf=base/f'spin_coefficients_{N}.csv'
    check((digest(path),digest(cf))==SPIN,'spin file hashes')
    prime=bytearray(b'\1')*(N+1);prime[0:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if prime[p]:
            prime[p*p::p]=bytes((N-p*p)//p+1)
    a=array('i',[1])*(N+1);b=array('i',[0])*(N+1)
    count=Counter(); traces={}
    with path.open() as f:
        for p in range(2,N+1):
            if not prime[p]:
                continue
            row=json.loads(next(f));check(row['p']==p)
            if p==P:
                check(row['ramified'] and row['Euler_polynomial_r']==[1])
                a[p::p]=array('i',[0])*(N//p); b[p::p]=array('i',[0])*(N//p);continue
            t=tuple(row['trace_r']);o=row['binary_order'];count[o]+=1
            check(t in {1:[(2,0)],2:[(-2,0)],3:[(-1,0)],4:[(0,0)],5:[(-1,1),(0,-1)],
                        6:[(1,0)],10:[(0,1),(1,-1)]}[o])
            if p<=300000:
                traces[p]=powertrace(t,5)
            q=p;x,y=(1,0),t
            while q<=N:
                c,d=y
                for i in range(q,N+1,q):
                    if i%(q*p):
                        a[i],b[i]=a[i]*c+b[i]*d,a[i]*d+b[i]*(c+d)
                q*=p;x,y=y,tuple(j-k for j,k in zip(times(t,y),x))
        check(not f.readline())
    check(count=={1:5584,2:5503,3:110755,4:165906,5:132560,6:110877,10:133393})
    with cf.open() as f:
        check(next(f).strip()=='n,a,b')
        for i,row in enumerate(csv.reader(f),1):
            check(tuple(map(int,row))==(i,a[i],b[i]),'coefficient')
        check(i==N)
    # w's coefficients are rational integers. No use of Adams on a(n) for composite n.
    n=300000;w=[1]*(n+1);w[P::P]=[0]*(n//P)
    for p,(t,z) in traces.items():
        check(z==0);x,y=1,t;q=p
        while q<=n:
            for j in range(q,n+1,q):
                if (j//q)%p:
                    w[j]*=y
            x,y=y,t*y-x;q*=p
    ctx.prec=256;u=2*arb.pi()/(5*P);total=arb(0)
    for j in range(1,n+1):
        if w[j]:
            total+=w[j]*(3*j*u).sin()*(4*j*u).bessel_k(0)
    total*=(arb(4)/(5*P)).sqrt();tail=(-(n+1)*4*u).exp()/(1-(-4*u).exp())
    check(total-tail>arb('0.2372702485') and total+tail<arb('0.2372702487'),'Fricke tail')
    print('all 10M coefficients; 300k w partial',total.str(21),'tail',tail.str(12),flush=True)


def metadata(release):
    path=release/'MANIFEST.json';check(digest(path)==MANIFEST)
    members=load(path)['members'];check(len(members)==991)
    for k,r in members.items():
        f=release/k;check(f.stat().st_size==r['bytes'] and digest(f)==r['sha256'],k)
    root=release/'w20_turn2'; reg=load(root/'reports/tasks.json');tasks=load(root/'verification/SUMMARY.json')['tasks']
    modules=[f for d in ('analytic','algebraic','geometric','root') for f in (root/d).glob('*.md')
             if 'candidate_index' not in f.name and 'release_modules' not in f.name and not f.name.startswith('mining_leads')]
    report=(release/'W20_BIG1_TURN2_report.md').read_text()
    check(len(modules)==91 and all(f.read_text().strip() in report for f in modules))
    check(len(reg)==len(tasks)==137 and len({t['script'] for t in reg})==132)
    check(len(set(t['task'] for t in tasks))==137)
    byname={t['name']:t for t in reg}; outputs=0; missing=[]; seen=Counter()
    old=zipfile.ZipFile(root/"input/turn1_complete.zip")
    generated={k:v for t in tasks for k,v in load(root/t["receipt"])["output_sha256"].items()}
    for t in tasks:
        r=load(root/t['receipt']);q=byname[t['task']]
        check(r['task']==t['task'] and r['script']==q['script']==t['script'])
        check(r['script_sha256']==t['script_sha256']==digest(root/q['script']))
        check(r['status']=='PASS' and not any([r['missing_outputs'],r['process_returncode'],r['returncode']]))
        check(r['log_sha256']==digest(root/'verification/logs'/(r['task']+'.log')))
        check(set(r['output_sha256'])==set(q['outputs'])==set(t['published_outputs']))
        for k,v in t['published_outputs'].items():
            check(r['output_sha256'][k]==members['w20_turn2/'+v]['sha256'],k)
            outputs+=1
        for k,v in r['input_sha256'].items():
            if k.startswith('../'):
                check(sha256(old.read(k.split('/',2)[2])).hexdigest()==v)
                seen['prior']+=1
            elif v==members.get('w20_turn2/'+k,{}).get('sha256'):
                seen['default']+=1
            elif v==generated.get(k):
                seen['fresh']+=1
            else:
                check(not any(v==u['sha256'] for u in members.values()))
                missing.append((r['task'],k))
    old.close()
    check(seen=={'prior':17,'default':79,'fresh':46} and len(missing)==10)
    check(len({k for _,k in missing})==5)
    check(outputs==152)
    print('137 sealed receipts/logs;',outputs,'outputs; input edges',seen,'unbound',len(missing),flush=True)
    return root


def packet_arithmetic(root):
    saturation(root)
    print('saturation 113; direct period heights',period_height(),flush=True)
    for N,m in [(2534,49500),(3360,107520)]:
        h=load(root/f'algebraic/homological_N{N}_output.json')
        check(h['homological_idempotent_denominator']==m and h['f_rank']==2)
    q=load(root/'algebraic/full_wild_local_output.json')
    v=q['lattice_Smith_2_valuations'];w=q['transformed_target_2_valuations']
    check(len(v)==len(w)==737 and max(v)==29 and q['modulus_exponent']>34)
    ask=[5+x-y for x,y in zip(v,w)]
    check(max(ask)==11 and [j for j,a in enumerate(ask) if a==11]==[727,728,730,731,732,733,734])
    check(q['target_raw_denominator']==1120 and q['full_Fourier_congruence_number']==105*2**max(ask))
    word=units(root)
    check_traces(root,word)
    genus(root)
    dirichlet(root)


def genus(root):
    from flint import nmod_poly
    data=load(root/'analytic/all_twists_exact_genus_formula.json')
    cases=data['all_positive_fundamental_discriminants_through_5000']+data['additional_P_ramified_examples']
    def fundamental(d):
        if d%4!=1:
            if d%4 or (d//4)%4 not in (2,3):
                return False
            d//=4
        return not any(d%(i*i)==0 for i in range(2,isqrt(d)+1))
    Ds={d for d in range(1,5001) if fundamental(d)}|{4*P,8*P}
    check({r['D'] for r in cases}==Ds and len(cases)==len(Ds)==1519)
    orders={}
    for line in (root/'analytic/spin_primes_1000000.jsonl').open():
        r=json.loads(line)
        if r['p']>5000:
            break
        orders[r['p']]=r['binary_order']
    eps=([-17,-57,156,27,-11],[172,1010,691,14,-38])
    def local(p):
        fac=nmod_poly([3,13,-15,-18,-1,1],p).factor()[1]
        f=lcm(*(h.degree() for h,e in fac))
        delta=1 if p!=P and orders[p]==f else -1
        ubit=(1-(-1)**((p**f-1)//2)*delta)//2
        # Use the base character on the norm, with extension parity f/deg h.
        exact=[]
        for h,e in fac:
            v=0
            for j,a in enumerate(eps):
                x=int(h.resultant(nmod_poly(a,p)))
                check(x%p)
                v+=(pow(x,(p-1)//2,p)==p-1)*((f//h.degree())%2)*(1<<j)
            exact.extend([v]*(h.degree()*e))
        check(len(exact)==5 and not (exact[0]^exact[1]^exact[2]^exact[3]^exact[4]))
        return (20 if p==P else 60//f),exact,ubit
    table={p:local(p) for p in orders.keys()|{P} if p!=2}
    check(table[P][0]==20 and rank(table[P][1])==2 and table[P][2]==0)
    for r in cases:
        D=r['D'];beta=val(D,2);b=(beta+((D>>beta)-1)//2)%2;R=12*int(beta>0);rows=[]
        ps=[p for p in table if D%p==0]
        for p in ps:
            g,h,c=table[p];R+=g;rows+=h;b|=c
        t=rank(rows);e=51+4*t+b;k=59+R-e
        check((R,t,b,e,k,k)==tuple(r[n] for n in ('finite_ramified_places_of_L',
              'V_multiplicity_obstruction_rank','trivial_obstruction_bit','exact_unit_norm_index_exponent',
              'exact_ambiguous_class_order_over_h_L_exponent','ordinary_class_two_rank_lower')))
        check(D==1 or k>=12*(len(ps)+int(beta>0))+7)
    print('reconstructed all 1519 twist rows including both P controls',flush=True)


def cm_budget(attack):
    # O = Z[sqrt(-2)]. Reduction to Z/c inside O/c loses the following
    # index, not necessarily c. The ramified 2 and the split 3 matter.
    def index(c):
        phi=sum(gcd(i,c)==1 for i in range(c))
        units=sum(gcd(i*i+2*j*j,c)==1 for i in range(c) for j in range(c))
        check(units%phi==0 and units>=phi*phi and 2*phi*phi>=c)
        return units//phi
    for c in range(1,97):
        primes=[p for p in range(2,c+1) if not c%p and all(p%j for j in range(2,isqrt(p)+1))]
        chi=lambda p:0 if p==2 else (1 if pow(-2,(p-1)//2,p)==1 else -1)
        check(index(c)==c*prod(Q(p-chi(p),p) for p in primes))
    attack('split-index-is-not-c',lambda q:q==index(3),2,3)
    attack('ramified-is-not-inert',lambda q:q==index(2),2,3)
    # The O-core of H=<1> in O/3 is zero even though H has order three.
    core={(x,0) for x in range(3) if x%3==0}
    attack('cyclic-kernel-as-CM-core',lambda k:k==len(core),1,3)
    # For [[1,N],[N,1+N^2]] a short probe is (1,N), not (1,0).
    cost=lambda x,y:(x*x+(y-1024*x)**2)
    attack('fixed-probe-in-shear',lambda v:cost(*v)<=4*4**8,(1,1024),(1,0))
    # The dual of O for the real trace pairing contains sqrt(-2)/2.
    attack('dual-as-primal',lambda b:b<=Q(2,4),Q(1,4),1)
    # Duplication on E_0, determinant of degree-7 Bezout map.
    F=[1,0,-4,0,4];G=[0,4,-16,8,0]
    rows=[[0]*i+v+[0]*(3-i) for v in [F,G] for i in range(4)]
    def determinant(a):
        if not a:return 1
        return sum((-1)**i*x*determinant([row[:i]+row[i+1:] for row in a[1:]])
                   for i,x in enumerate(a[0]) if x)
    check(determinant(rows)!=0 and all(sum(x*x for x in row)<32**2 for row in rows))
    attack('singular-duplication',lambda a:determinant(a)!=0,rows,rows[:7]+rows[:1])
    # BP, one archimedean sector. Upper bound uses 11*d in the numerator.
    attack('too-short-sector',lambda n:Q(4,1024)+Q(11,n)<Q(1,64),2**16,2**9)
    attack('missing-sector-count',lambda j:1024*(j*2**16)**2<=2**48,6,9)
    for g in range(1,65):
        u=10*g**4;n=2*g  # log2 of the least U
        check(1+8*g**4<=u and 2+2*n*(n-1).bit_length()<=u)
        check(48<=5*u and 19<=2*u and 1+2*u<=3*u)
        check(4+17*u<=40*g*u)
        check(400*(g+1)**5<=64*400*g**5)


def controls():
    # Directed attacks. Every predicate is also tested on its unmutated input.
    rejected=[]
    def attack(name,test,good,bad):
        check(test(good),'bad positive '+name)
        check(not test(bad),'escaped mutation '+name)
        rejected.append(name)
    check(discs()==set(product([1,6],repeat=3)))
    attack('lost-disc',lambda x:x==discs(),discs(),discs()-{(6,6,6)})
    attack('infinity',lambda a:all((5*x*x-a)%7 for x in range(7)),4,5)
    for b,w in [(100,2),(-25,4),(-36,8),(9,1),(-225,4),(900,2)]:
        xs=rank_descent(b);check(len(xs)==w)
        attack('extra-class-'+str(b),lambda c:c==xs,xs,xs+[7])
    h=heights();check(h==[(49,7,1,0,0),(273,14,5,3,3),(329,0,6,6,5)])
    attack('wrong-A-depth',lambda x:val(h[0][0],7)==x,2,1)
    attack('C-height-unit-after-7',lambda c:c==h[2][1],0,7)
    attack('wrong-lambda-sign',lambda x:x==(-h[2][4]+2*h[1][4]-4*mod(Q(2,12),7))%7,5,3)
    attack('one-disc-shrink',lambda x:min(x*(n-1)-1-n//6 for n in range(2,20))>=1,2,1)
    attack('tail-seed',lambda k:all(7**(2*i//3)>=k*i*i for i in (5,6,7)),4,14)
    attack('lost-basepoint',lambda x:x==56477^118513,70252,56477)
    check(rank([118513,125966,127199,56044,70252])==5)
    attack('missing-inert',lambda v:v==factors(626),factors(626),factors(626)-{(23,0)})
    attack('early-stop',lambda v:v==factors(56),factors(56),factors(48))
    check(len(factors(626))==113 and len(factors(56))==16)
    es=small_exponents();check(es==[(8,4)]*2+[(24,12)]*4)
    check(small_exponents([47])==[(48,24)]*2)
    attack('bad-annihilator',lambda k:all(k%e==0 for n,e in es),12,8)
    attack('torsion-floor',lambda B:B>=8 and B*4>=20,8,7)
    attack('twist-order-instead-of-square-field',lambda m:twist_floor(32768,2048,m),48,24)
    attack('unsupported-twist-floor',lambda d:twist_floor(32768,d,48),2048,1920)
    attack('half-the-proved-budget',lambda B:twist_floor(B,2048,48),32768,16384)
    for T in range(501):
        check(2*isqrt(5*T//4)<=isqrt(8*T))
    # At a fixed component one denominator of order e can cost e digits.
    # The two evaluations of its ratio must agree only after e+1 digits.
    for p in [2,3,5,7]:
        for e in range(1,12):
            f=lambda x:p*x+x*x
            u,v=p,2*p
            for k in range(e):
                u,v=f(u),f(v)
                check(val(v-u,p)>=k+2)
    attack('lost-residue-digit',lambda n:((3**n+3**4)//3**4)%3==1,5,4)
    attack('dyadic-frame',lambda v:Q(1,2)-v==Q(3,2),-1,0)
    attack('dilatation-boundary',lambda r:2*r-r-3>0,4,3)
    attack('shift-sign',lambda s:min(2*(3+i) for i in range(7))==s*6,1,-1)
    attack('proper-vs-weak-index',lambda a:4*19+4*a<19**2,60,72)
    attack('twist-at-2',lambda v:v%2==0,val(-1,2),val(-2,2))
    attack('D12-odd-valuation-witness',lambda q:val(12,q)%2==1,3,2)
    attack('P-residue',lambda z:pow(z,(P-1)//2,P)==P-1,32021,-32021)
    check(-2*978*36258%P==32021)
    expected={51:Q(431,2048),52:Q(463,2048),55:Q(195,2048),56:Q(483,2048),59:Q(71,1024),60:Q(167,1024)}
    counts=density();check(counts==expected)
    attack('swap-central-bit',lambda x:x==counts,expected,{k:expected[k+(-1 if k%2==0 else 1)] for k in expected})
    check(branches()==[(1,2),(1,1),(1,1),(1,2)])
    for kind,nums in [('actual',[1,25,75,175,300,300,300,300,300]),
                      ('formal',[1,25,50,150,150,150,150,150,150]),
                      ('weighted',[1,25,25,625,1875,4375,7500,7500,7500])]:
        cnt,ext=hecke_tree(kind);check(cnt==nums)
        attack('mislabel-'+kind,lambda x:x==cnt[2],nums[2],nums[2]+25)
        if kind=='actual':
            check(ext==4 and hecke_tree(kind,8)[1]==12)
    attack('boundary-n=2M',lambda k:sum(x*(x-2)%4==0 for x in range(4))==k,2,4)
    attack('wild-homology-as-full',lambda m:m==2**11*105==448*480,215040,107520)
    attack('new-as-full',lambda m:m==2**2*3**2*5**3*11==44*1125,49500,1125)
    for p,r,k in product([3,5,7,11,13],range(4),range(1,9)):
        t=p**k
        check(contact(p,r,t+1,1)[:2]==(r+k,r+2*k))
        H=contact(p,r,(1+t)//2,(1-t)//2)[2]
        check(H<p**(r+2*k))
    attack('omit-log2',lambda C:5**13<=C*contact(5,1,7813,-7812)[2],2,1)
    for j in range(-4,5):check(4096*D2(j)==(j+3375)*(j*j+191025*j-121287375))
    attack('normalization-factor',lambda d:d*D2(0)==-409344890625,4096,2048)
    for a,b,expected in [(7,32761,[12,0,1]),(1,4374,[2])]:
        j=Q(256*(a*a+a*b+b*b)**3,(a*b*(a+b))**2)
        check([val(D2(j).numerator,p) for p in ([3,5,11] if a==7 else [11])]==expected)
    for k in range(1,51):check(val(D2(-3375+11**k).numerator,11)==k)
    G=gram();check(len(G)==18 and G[5]==(-2,0))
    attack('Gram-sign',lambda x:x==G[5],(-2,0),(2,0))
    attack('proper-as-global',lambda k:k=={i for i,(a,b) in G.items() if min(8*a+13*b,2*a+3*b)>=0},
           {0,1,7},{0,1,5,7})
    check(all(max(8*a+13*b,2*a+3*b)<0 for i,(a,b) in G.items() if i not in (0,1,7)))
    attack('Adams-positive',lambda v:v==powertrace((1,-1),5),(-2,0),(2,0))
    attack('Witt-descent',lambda v:v==2*1**2-2**2,-2,0)
    cm_budget(attack)
    check(len(set(rejected))==len(rejected)>=20)
    print('selftest PASS; negative controls',len(rejected),flush=True)


def fresh_receipts(root,reference):
    d=root/'logs/reproduction'; registry=load(reference/'reports/tasks.json')
    results=[];reused=0;edges=0
    for i,t in enumerate(registry):
        p=d/(t['name']+'.receipt.json')
        if not p.exists():
            continue
        r=load(p);check(r['task']==t['name'] and r['status']=='PASS' and r['returncode']==0,t['name'])
        check(r['script_sha256']==digest(reference/t['script'])==digest(root/t['script']))
        check(digest(d/(t['name']+'.log'))==r['log_sha256'])
        for k,v in r['output_sha256'].items():
            check((root/k).is_file() and digest(root/k)==v,k)
            reused+=int((reference/k).is_file() and digest(reference/k)==v)
        for k,v in r['input_sha256'].items():
            check(digest(root/k)==v,k);edges+=1
        results.append((i,digest(p)))
    check(set(range(len(registry)))-{29}<=set(i for i,_ in results))
    print('local receipts',len(results),'unchanged input edges',edges,'outputs identical to default',reused,
          'bundle',sha256(json.dumps(results,separators=(',',':')).encode()).hexdigest(),flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet',type=Path)
    parser.add_argument('--fresh',type=Path)
    parser.add_argument('--selftest',action='store_true')
    a=parser.parse_args()
    if a.selftest or not a.packet:
        controls()
    if a.packet:
        root=metadata(a.packet)
        if a.fresh:
            fresh_receipts(a.fresh,root)
        packet_arithmetic(a.fresh or root)
        print('packet PASS')


if __name__=='__main__':
    main()
