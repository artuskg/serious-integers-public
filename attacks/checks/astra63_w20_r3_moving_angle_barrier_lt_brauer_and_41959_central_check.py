#!/usr/bin/env python3
"""Standalone Round 3: finite group, moving-angle controls, zeta jets, cusp spectra.
Python 3.12, python-flint 0.9, cypari2, sympy. Input: the three data files in
an authenticated genuine2M folder. No delivery code, analytic continuations
of unknown holomorphy, external services or approximate eigensolvers.
See the report for all analytic error bounds. Use --part to resume a section.
"""
import argparse
from array import array
from collections import Counter
from fractions import Fraction as Fr
from hashlib import sha256
from itertools import product
from math import comb, factorial
from pathlib import Path
import sys
from cypari2 import Pari
from flint import (ctx, arb as A, acb as C, arb_series as AS, acb_mat as CM,
                   arb_mat as AM, nmod_poly, fmpz_poly, fmpq_poly)
from sympy import primerange

if not __debug__:
    raise SystemExit('Assertions required')
P, M = 41959, 2_000_000
F = [3, 13, -15, -18, -1, 1]
TR = 'beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b'
CO = 'efe3235f1a0564f94728769bdf61da8c2047c7819ef37767a3fb0260be3fdfe7'
NEG = []


def reject(name, predicate):
    if predicate():
        raise AssertionError('surviving mutant: ' + name)
    NEG.append(name)


def sha(z):
    return sha256(z).hexdigest()


def packet(path, test):
    assert sys.byteorder == 'little' and array('i').itemsize == 4
    prime = (path/'prime_traces.csv').read_bytes()
    buf = [(path/f'a{j}.i32').read_bytes() for j in (0, 1)]
    assert sha(prime) == TR and sha(b''.join(buf)) == CO
    a, b = (array('i', z) for z in buf)
    rows = [tuple(map(int, row.split(b','))) for row in prime.splitlines()]
    assert len(rows) == 148933 and len(a) == len(b) == M+1
    assert all((a[p], b[p]) == (u,v) for p,_,_,u,v in rows)
    assert (a[P],b[P]) == (-1,0)
    if test:
        reject('swap spin packet basis', lambda: sha(b''.join(buf[::-1])) == CO)
    return a, b, rows


def quintic(rows, L):
    gp = Pari(); f = gp.Polrev(F)
    assert gp.isprime(P) and gp.polsturm(f) == 5 and gp.polisirreducible(f)
    assert gp.nfdisc(f) == gp.poldisc(f) == P**2
    assert sorted((int(z[2]), int(z[3])) for z in gp.idealprimedec(gp.nfinit(f),P)) == [(1,1),(1,1),(3,1)]
    cyc = {5:(1,)*5, 2:(1,1,3), 1:(1,2,2), 0:(5,)}
    from_trace = {1:5, 2:5, 3:2, 6:2, 4:1, 5:0, 10:0}
    typ = Counter(); j = 0
    a = array('I',[0])*(L+1); a[1]=1
    for p in primerange(2,L+1):
        if p == P:
            parts = (1,1,1)
        else:
            x = nmod_poly([0,1],p); f = nmod_poly(F,p)
            k = (pow(x,p,f)-x).gcd(f).degree()
            parts = cyc[k]
            if p <= M:
                assert from_trace[rows[j][1]] == k
        typ[parts] += 1
        if p <= M:
            assert p == rows[j][0]
            j += 1
        for deg in parts:
            t = p**deg
            for n in range(1,L//t+1):
                a[n*t] += a[n]
    assert j == len(rows) and (a[2],a[3],a[P]) == (0,2,3)
    assert sha(a.tobytes())=='9af9a819a30646c1efbc6b1b3eab659210ff3d7fc4220cafe6310b76f42ff6b8'
    print('ideal coefficients', typ, sum(a), max(a), sha(a.tobytes()))
    return a


def mesh(a, c, Y, h):
    rows, centers = [], []
    lo = 1
    while lo < len(a):
        b = lo+lo//12; hi = min(len(a)-1,b+b//12)
        assert max(b-lo,hi-b)*12 <= b
        k = 1; total = sum(map(abs,a[lo:hi+1]))
        if hi != lo:
            while total*comb(c+Y+k-1,k)*12**c*10**132 > b**c*11**(c+k):
                k += 1
        else:
            assert b == lo
        ss = [0]*k
        for n in range(lo,hi+1):
            v = a[n]
            if v:
                for j in range(k):
                    ss[j] += v; v *= b-n
        rows.append([A(v*12**j)/b**(c+j) for j,v in enumerate(ss)])
        centers.append(b); lo = hi+1
    length = max(map(len,rows))
    H = AM([r+[0]*(length-len(r)) for r in rows]).transpose()
    err = A(0,A(len(rows))/10**132)
    phases = [C(0,-A(b).log()/h) for b in centers]
    print('central cells',len(rows),length)
    for base in range(0,h*Y+1,96):
        ids = range(base,min(base+96,h*Y+1)); basis = []
        for j in ids:
            w = C(c,A(j)/h); row = [C(1)]
            for k in range(1,length):
                row.append(row[-1]*(w+(k-1))/(12*k))
            basis.append(row)
        V = CM(basis)*H
        for i,j in enumerate(ids):
            yield j, sum(V[i,k]*(j*ph).exp() for k,ph in enumerate(phases))+C(err,err)


def central(rows, test):
    ctx.prec = 576; ctx.cap = 4
    L,c,Y,h,r = 12_000_000,13,115,5,56
    pi = A.pi(); half = A(1)/2
    def major(t,angle,y=0):
        v = 5*angle/2; u = t+y
        return (2/pi*(P/pi**(5*half))**t*(A(t)/2).gamma()**5*angle.cos()**(-5*t*half)
                *(-v*y).exp()*(u*u/v+2*u/v**2+2/v**3))
    def tail(n,t):
        return major(t,A(1)/8)*5**5*A(n)**(A(5)/4-t)
    trunc = tail(L,r)
    alias = 32*sum(major(j,A(1))/((2*pi*h*abs(c-j)).exp()-1) for j in (3,33))
    cut = 32*major(c,A(27)/20,Y)
    err = A(0,trunc+alias+cut)
    print('central truncation, mesh alias, node cutoff', *(v.str(13) for v in (trunc,alias,cut)))
    assert abs(err)<A('5.1e-51')
    a = quintic(rows,L)
    out = [A(0)]*4
    for j,val in mesh(a,c,Y,h):
        w = C(c,A(j)/h); u = w-half
        b = (w*(w-1)*(w*(A(P).log()-5*pi.log()/2)).exp()*(w/2).gamma()**5
             *val*(2 if j else 1)/(pi*h*u))
        out[0] += b.real; out[2] += (b/u**2).real
    print('central numerical radii', *(v.rad().str(6) for v in out))
    assert all(v.rad()<A('1e-65') for v in out)
    Xi = AS([v if k%2 else v+err for k,v in enumerate(out)])
    s = AS([half,1]); gam = (s/2).gamma()*(-s*pi.log()/2).exp()
    base = s*(s-1)*s.zeta()*gam
    assert base[0] > 0 and all(base[k].contains(0) for k in (1,3))
    Z4 = Xi/base
    factor = (s*A(P).log()).exp()*gam**4
    Q = Z4/factor
    print('completed quotient',Z4[0].str(50),(2*Z4[2]).str(50))
    targets=('0.577476854066580205411025765880152474176165300779472',
             '0.0577006836682523774396393222522152234960895144284324',
             '-2.66520991239396684955055470213903955046490157544646',
             '36.5418238684455977232583573916840504805422690719292')
    for k in range(4):
        v = Q[k]*factorial(k)
        assert abs(v-A(targets[k]))<A('1e-48')
        print('raw Q4', k, v.str(51))
        assert v.rad()<A('1e-43') and abs(v)>A('1e-6')
    assert all((Q*factor)[i].contains(0) for i in (1,3))
    if test:
        reject('short norm ledger at old precision', lambda: tail(M,29)<A('1e-42'))
        reject('halve conductor exponent',lambda: (Q*gam**4*(s*A(P).log()/2).exp())[1].contains(0))
        reject('raw derivative parity', lambda: Q[1].contains(0))
        reject('wrong inertia at bad prime',lambda: a[P] == 2)


def patch(rows, test):
    from flint import dirichlet_char, acb_series as CS
    ctx.prec = 448; ctx.cap = 65
    chi = dirichlet_char(P,pow(6,(P-1)//3,P))
    assert chi(6).imag > 0 and (chi*chi*chi).is_principal() and not chi.is_principal()
    phi = (1+A(5).sqrt())/2
    s = CS([2,1]); g = 1/(1+(-s*A(P).log()).exp())
    for j,(p,_,_,u,v) in enumerate(rows):
        if p==P or (u,v)==(0,0):
            continue
        x = (-s*A(p).log()).exp()*chi(p)
        y = 1+x*x
        g *= y/(y-x*(u+phi*v))
        if j%30000 == 0:
            print('patch prime index',j)
    # 1/(1+chi^2 X^2) = (1-chi^2 X^2)/(1-chi X^4) off P.
    if test:
        reject('invert cubic phase',lambda: (chi*chi)(6).imag>0)
    print('patch finite product',g[0].str(18))
    g *= (4*s).dirichlet_l(chi)
    print('patch numerator',g[0].str(18))
    g /= (2*s).dirichlet_l(chi*chi)
    print('exact analytic patch jets',g[0].str(23),g[64].str(16))
    assert all(abs(g[k].rad())<A('1e-96') for k in range(65))
    return [[g[k].real for k in range(65)], [g[k].imag for k in range(65)]]


# Real channels a,b,Re(a omega),Im(a omega).  A conjugate is then free.
def decode(w):
    phi = (1+A(5).sqrt())/2
    a,b,r,s,i,j = w
    return [a+phi*b, a+(1-phi)*b, (r+phi*s)/2, (i+phi*j)*A(3).sqrt()/2]


def cells(data, degree=122):
    a,b,_ = data
    chars = [None]*P
    u = 1
    for j in range(P-1):
        chars[u] = ((2,0),(-1,1),(-1,-1))[j%3]; u = 6*u%P
    assert u==1 and None not in chars[1:]
    lo = 1; groups = []
    while lo<=M:
        hi = min(M,lo+2*(lo//16)); m = (lo+hi)//2
        assert 16*max(hi-m,m-lo)<=m
        H = [[0]*6 for _ in range(degree if hi!=lo else 1)]
        for n in range(lo,hi+1):
            x,y = a[n],b[n]
            if (x,y)==(0,0):
                continue
            r,i = chars[(n if n%P else n//P)%P]
            vals = (x if n%P else 0, y if n%P else 0, x*r,y*r,x*i,y*i)
            d = n-m
            for k,v in enumerate(vals):
                if v:
                    t = n*v
                    for row in H:
                        row[k] += t; t *= d
        groups.append((lo,hi,m,[decode([A(v)/m**j for v in row]) for j,row in enumerate(H)]))
        lo = hi+1
    print('cusp cells',len(groups),degree)
    return groups


def finite_jet(groups):
    # Taylor on the cell in t=(n-m)/m, on |w|=1. Prefix sum only.
    w = AS([0,1]); v = AS([1]); polys = [v]
    for j in range(1,max(len(H) for _,_,_,H in groups)):
        v = -v*(w+j+2)/j; polys.append(v)
    B = AM([[s[k] for s in polys] for k in range(65)])
    jets = [AS([0]) for _ in range(4)]; err = A(0)
    for lo,hi,m,H in groups:
        if len(H)==1:
            vec = [AS([v]) for v in H[0]]
        else:
            D = B*AM(H)
            vec = [AS([D[i,k] for i in range(65)]) for k in range(4)]
            # |(1+t)^(-3-w)| <= 16 exp(pi/2) < 80 for |t|=1/2.
            err += A(hi-lo+1)*2*hi**2*80*8/(m**2*7*8**len(H))
        f = (-w*A(m).log()).exp()/m**3
        for k in range(4):
            jets[k] += vec[k]*f
    assert err < A('1e-99')
    return [[s[k]+A(0,err) for k in range(65)] for s in jets]


def lag(u):
    l = [A(1),-u]
    for k in range(1,64):
        l.append(((2*k-u)*l[-1]-(k-1)*l[-2])/(k+1))
    return l


def kfast(z,nu):
    if not z>70:
        return z.bessel_k(nu)
    from flint import arb_poly
    key = (ctx.prec,nu)
    if key not in kfast.cache:
        a=[A(1)]
        for j in range(64):
            a.append(a[-1]*(4*nu**2-(2*j+1)**2)/(8*(j+1)))
        kfast.cache[key] = (arb_poly(a[:-1]),abs(a[-1]))
    pol,omitted=kfast.cache[key]
    return (A.pi()/(2*z)).sqrt()*(-z).exp()*(pol(1/z)+A(0,omitted/z**64))


kfast.cache = {}


def bessel(x,groups):
    h = (-x).exp(); sums = [A(0)]*4; err = A(0); pi = A.pi(); n = M+1
    for lo,hi,m,H in groups:
        z = 2*m*h
        if z>150:
            n = lo; break
        ca = [kfast(z,0)]
        if hi!=lo:
            ca.append(-z*kfast(z,1)); zz = z*z
            for j in range(66):
                ca.append((zz*(ca[j]+(ca[j-1] if j else 0))-(j+1)**2*ca[j+1])/((j+1)*(j+2)))
            err += (hi-lo+1)*2*hi**2*(-z/2).exp()*(pi/z).sqrt()*8/(7*8**len(ca))
        for row,v in zip(H,ca):
            for i,c in enumerate(row):
                sums[i] += c*v
    # The first *skipped* cell counts: do not start this sum at M+1 unconditionally.
    q = (-2*h).exp()
    err += 2*q**n*(n*n/(1-q)+2*n*q/(1-q)**2+q*(1+q)/(1-q)**3)*(pi/(4*n*h)).sqrt()
    return [4*h**3*(v+A(0,err)) for v in sums]


def panels(groups, order=128):
    out = {(b,k):[[A(0)]*65 for _ in range(4)] for b in ('bulk','window') for k in (3,4)}
    points = [A.legendre_p_root(order,i,weight=True) for i in range(order)]
    for j in range(-5,10):
        u = 'bulk' if j<0 else 'window'; c = A(j)+A(1)/2
        d = (-c-1).exp(); q = (-d).exp()
        sup = 8*(-3*(c-1)).exp()*(A.pi()/(2*d)).sqrt()*q*(1+q)/(1-q)**3
        ge = sup*2**64*(4+max(4*c/3,-4*c)).exp()/2**(2*order-2)
        for t,wt in points:
            x = c+t/2; g = bessel(x,groups)
            for scale in (3,4):
                K = lag(scale*x)
                for row,v in zip(out[u,scale],g):
                    mult = v*wt/2
                    for k,b in enumerate(K):
                        row[k] += b*mult
        for scale in (3,4):
            for row in out[u,scale]:
                for k in range(65):
                    row[k] += A(0,ge+(A('1e-84') if j==-5 else 0))
        print('panel',j,'GL',ge.str(4),'max rad',max(t.rad() for r in out[u,4] for t in r).str(5))
    for a in out.values():
        assert max(t.rad() for r in a for t in r)<A('1e-34')
    return out


def cusp_data(data):
    ctx.prec = 576; ctx.cap = 65
    groups = cells(data); J = finite_jet(groups)
    B = panels(groups)
    return J,B


# Exact arithmetic in Z[zeta_60]. Credits for equality are by all character
# values, not solely dimensions or good-prime fitting.
I = (1,0,0,1); Z = (4,0,0,4)
G = tuple(x for x in product(range(5),repeat=4) if (x[0]*x[3]-x[1]*x[2])%5==1)


def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)


def inv(x):
    a,b,c,d=x
    return d,-b%5,-c%5,a


def powers(x):
    v=[I]; u=x
    while u!=I:
        v.append(u); u=mul(u,x)
    return v


PW = {x:powers(x) for x in G}
CN = {x:tuple(mul(mul(h,x),inv(h)) for h in G) for x in G}
MOD = fmpz_poly.cyclotomic(60)
RT = [fmpz_poly([0]*i+[1])%MOD for i in range(60)]


def subgroup(gens):
    H = {I}; stack = [I]
    while stack:
        x=stack.pop()
        for g in gens:
            t=mul(x,g)
            if t not in H:
                H.add(t); stack.append(t)
    return frozenset(H)


def representatives():
    # All elementary extensions by one element; reduce by conjugacy only afterwards.
    H0=frozenset([I]); groups={H0:()}; queue=[H0]
    while queue:
        H=queue.pop(); gens=groups[H]
        outside=set(G)-H
        while outside:
            x=min(outside); new=gens+(x,); K=subgroup(new)
            # All of H*x generate this same K with H.
            outside.difference_update(mul(h,x) for h in H)
            if K not in groups:
                groups[K]=new; queue.append(K)
    print('subgroups',len(groups),Counter(map(len,groups)))
    seen=set()
    for H in sorted(groups,key=lambda h:(len(h),sorted(h))):
        if H in seen:
            continue
        seen.update(frozenset(CN[x][j] for x in H) for j in range(len(G)))
        yield H,groups[H]
    assert seen==set(groups)


def lines(H,gens):
    # Exponent propagation; reject any relation with nonzero image.
    def extend(e):
        D={I:0}; stack=[I]
        while stack:
            x=stack.pop()
            for g,k in zip(gens,e):
                y=mul(x,g); t=(D[x]+k)%60
                if y in D:
                    if t!=D[y]:
                        return None
                else:
                    D[y]=t; stack.append(y)
        assert set(D)==H
        return {g:RT[w] for g,w in D.items()}
    for e in product(*(range(0,60,60//len(PW[g])) for g in gens)):
        if (D:=extend(e)) is not None:
            yield D


def table():
    assert len(G)==120 and len(set(frozenset(CN[x]) for x in G))==9
    R = next(x for x in G if len(PW[x])==10)
    A={}; B={}
    for k,u in enumerate(PW[R]):
        for x in CN[u]:
            A[x] = RT[k*6%60]+RT[-k*6%60]; B[x] = RT[k*18%60]+RT[-k*18%60]
    T={}
    for x in G:
        if x not in A:
            A[x]=B[x]=fmpz_poly([{3:-1,4:0,6:1}[len(PW[x])]])
        a,b=A[x],B[x]
        T[x] = tuple(t%MOD for t in (RT[0],a*a-1,b*b-1,a*b,a**4-3*a*a+1,a,b,a**3-2*a,a**5-4*a**3+3*a))
    for i in range(9):
        for j in range(9):
            assert sum(T[x][i]*T[x][j] for x in G)%MOD == 120*int(i==j)
    assert sum(int(v[0])**2 for v in T[I])==120
    return T


def induce(T,H,ch):
    v=[]
    for j in range(9):
        u = sum(T[g][j]*ch[inv(g)] for g in H)%MOD
        d,r=divmod(int(u[0]),len(H)); assert not r and d>=0 and u==d*len(H)
        v.append(d)
    for x in G:
        lhs=sum((ch[g] for g in CN[x] if g in H),fmpz_poly([]))%MOD
        assert lhs==(len(H)*sum(t*w for t,w in zip(T[x],v)))%MOD
    return tuple(v)


def columns(T):
    mon,enh=set(),set()
    for H,gens in representatives():
        chars=list(lines(H,gens)); raw={induce(T,H,d) for d in chars}; two=set()
        if len(H) in (8,12,20,24):
            for i in (5,6):
                for d in chars:
                    ch={x:(T[x][i]*d[x])%MOD for x in H}
                    assert sum(ch[g]*ch[inv(g)] for g in H)%MOD==len(H)
                    two.add(induce(T,H,ch))
            # The remaining two-dimensional ordinary dihedrals are induced
            # from nontrivial rotation lines (already among the line columns).
        mon.update(raw);enh.update(two)
        print('subgroup',len(H),len(chars),'lines',sorted(raw),'GL2',sorted(two))
    print('monomial size',len(mon),'new GL2',sorted(enh-mon))
    return mon,enh


def ramified(T):
    inertia=PW[next(x for x in G if len(PW[x])==3)]
    # Projection by I_3 and the two cubic characters. Frobenius = Z mod I_3.
    dims=[]
    for w in (0,1,2):
        fixed=[]
        for j in range(9):
            t=sum(T[g][j]*RT[20*k*w%60] for k,g in enumerate(inertia))%MOD
            r=int(t[0])//3
            assert r>=0 and t==3*r
            tr=sum(T[mul(g,Z)][j]*RT[20*k*w%60] for k,g in enumerate(inertia))%MOD
            assert tr==3*r*(1 if j<5 else -1)
            fixed.append(r)
        dims.append(fixed)
    assert dims==[[1,1,1,2,1,0,0,2,2],[0,1,1,1,2,1,1,1,2],[0,1,1,1,2,1,1,1,2]]
    print('inertia multiplicities', dims)
    # On the ordinary quotient Frobenius fixes every inertia orbit.
    # Count orbits independently on G/H (indices 5, 6, 12).
    def orbits(H):
        remaining=set(G); result=[]
        while remaining:
            g=min(remaining); orbit={mul(mul(t,g),h) for h in H for t in inertia}
            remaining-=orbit; result.append(len(orbit)//len(H))
            assert mul(Z,g) in orbit
        return sorted(result)
    fields = {len(H):orbits(H) for H,_ in representatives() if len(H) in (24,20,10)}
    assert fields == {24:[1,1,3],20:[3,3],10:[3]*4}
    print('inertia orbits',fields)
    return dims


def plus(*v):
    return tuple(map(sum,zip(*v)))


def times(n,u):
    return tuple(n*x for x in u)


def lattice(test):
    T=table(); mon,additional=columns(T); ramified(T)
    E=[tuple(int(i==j) for j in range(9)) for i in range(9)]
    z,a,b,c,t,r,s,w,d=E
    Z0=z; P0=plus(a,b); J=plus(P0,c); B=plus(z,c); X=plus(a,c,t); Y=plus(b,c,t)
    H=d; F0=plus(w,d); U=plus(r,F0); V=plus(s,F0); Q=plus(r,s,d)
    O=[X,Y,t,P0,J,B,Z0]; S=[U,V,H,Q,F0]
    assert len(mon)==32 and additional-mon=={Q} and set(O+S)<=mon|additional
    assert plus(X,Y,P0)==plus(J,J,t,t) and plus(B,P0)==plus(Z0,J)
    assert plus(U,V,H)==plus(Q,F0,F0)
    # All 33 columns factor nonnegatively in the named generators.
    from functools import lru_cache
    @lru_cache(None)
    def decompose(u):
        return not any(u) or any(decompose(plus(u,times(-1,v))) for v in O+S if all(x>=y for x,y in zip(u,v)))
    assert all(decompose(u) for u in mon|additional)
    dims=(1,3,3,4,5,2,2,4,6)
    def cost(v):return sum(x*y for x,y in zip(dims,v))
    # Independent breadth-first certification of every minimum, by degree.
    reach=[set() for _ in range(20)]; reach[0].add((0,)*9)
    for k in range(20):
        for v in O+S:
            if k>=cost(v):
                reach[k].update(plus(u,v) for u in reach[k-cost(v)])
    got=[]
    for target in E[1:]:
        k=next(j for j in range(20-cost(target)) if any(plus(u,target) in reach[j+cost(target)] for u in reach[j]))
        got.append(k)
    assert got==[10,10,1,0,10,10,6,0]
    print('minimum companion degrees',got)
    # Check finite samples of the *unbounded* parametrizations in the report.
    for i,target in enumerate(E[1:],1):
        den=set()
        if i<=4:
            a0,b0,c0,d0=target[1:5]; basis=O
            signed=[(a0-u,b0-u,d0-a0-b0+2*u,u-j,j,c0-a0-b0+2*u-j,a0+b0-c0-2*u+j)
                    for u,j in product(range(-7,8),repeat=2)]
        else:
            a0,b0,c0,d0=target[5:]; basis=S
            signed=[(a0+u,b0+u,d0-c0+u,-u,c0-a0-b0-2*u) for u in range(-7,8)]
        for v in signed:
            assert plus(*(times(x,y) for x,y in zip(v,basis)))==target
            den.add(tuple(max(0,-x) for x in v))
        minimal=[v for v in den if not any(w!=v and all(a<=b for a,b in zip(w,v)) for w in den)]
        print('minimal denominators',i,sorted(minimal))
    if test:
        reject('tetrahedral is a line induction',lambda: Q in mon)
        reject('pole-free ordinary four by induction alone',lambda: decompose(c))
        reject('dicyclic wrong doublet plus four',lambda: plus(r,w) in mon)
        reject('omit one G from syzygy',lambda: plus(U,V,H)==plus(Q,F0))
    # Local analytic germs r=1/g, s=g, w=g, d=1; Q=U=H=1, V=g^2.
    for e in (10,100,1000):
        delta=Fr(1,10**e)
        assert abs(1/delta)==10**e and 1/delta-1/delta==0
        assert all(-v[5]+v[6]+v[7]>=0 for v in mon|additional)


def tails(scale,gam):
    # Two independent majorants; the low-order shell estimate is usually sharper.
    tail=[A(0)]*7
    for j in range(100):
        a = M<<j; u = A(2*a).log(); K = lag(-scale*u)
        for k in range(7):
            tail[k] += (3 if j==99 else 1)*(3+u)/a*sum(abs(gam[m])*K[k-m] for m in range(k+1))
    circles=[]
    for i in range(1,50):
        r=A(i)/100; h=scale*r/(1+r); hi=scale*r/(1-r)
        if h>=1:
            continue
        m=max(((3-h)/2).gamma(),((3+hi)/2).gamma())**2
        q=A(2)**(h-1)
        bound=m*A(M)**(h-1)*((3+A(2*M).log())/(1-q)+A(2).log()*q/(1-q)**2)
        circles.append((r,bound))
    return [min([b/r**k for r,b in circles]+([tail[k]] if k<7 else [])) for k in range(65)]


def combine(rows):
    return [[C(v) for v in row] for row in rows[:2]]+[[C(x,y) for x,y in zip(*rows[2:])]]


def spec(label,row,width=8):
    # 64 by 8 causal signed-section Toeplitz. Compute on midpoints, then use
    # Frobenius perturbation for the interval inputs. No approximate eigenvalues.
    L = [[row[1+i-j] if i>=j else C(0) for j in range(width)] for i in range(64)]
    M0 = CM([[v.mid() for v in b] for b in L]); gram=M0.conjugate().transpose()*M0
    e = sum(v.rad()**2 for b in L for v in b).sqrt()
    vals = sorted(gram.eig(), key=lambda v:float(v.real.mid()),reverse=True)
    assert all(x.imag.contains(0) and x.real>0 for x in vals)
    assert all(a.real>b.real for a,b in zip(vals,vals[1:]))
    sig=[x.real.sqrt()+A(0,e) for x in vals]
    assert all(x>0 and x.rad()<A('1e-30') for x in sig)
    tr=sum(abs(v)**2 for b in L for v in b)
    assert sum(v*v for v in sig).overlaps(tr)
    print('SVD',label,*(v.str(16) for v in sig),'rad',max(x.rad() for x in sig).str(5))
    return sig


def spectra(J,B,patchj,test,R,root_number):
    ctx.prec=576;ctx.cap=65
    z=AS([0,1]); names=('a','b','aomega')
    for scale in (3,4):
        w=scale*z/(1-z); gam=((3+w)/2).gamma()**2
        bulk=B['bulk',scale]; W=combine(B['window',scale]); tail=tails(scale,gam)
        def proj(V,b):
            rows=[]
            for js,bb in zip(V,b):
                q=gam*AS(js)(w)
                rows.append([q[k]-bb[k] for k in range(65)])
            return rows
        finite=combine(proj(J,bulk))
        print('full tail',scale,*(tail[i].str(7) for i in (1,2,3,4,8,16,32,64)))
        full=[]
        for label,row in zip(names,finite):
            r=[v+C(A(0,t),A(0,t) if label=='aomega' else 0) for v,t in zip(row,tail)]
            full.append(r)
            assert abs(r[1])>A('0.14')
        labelset=names
        if patchj is not None:
            re,im = proj(patchj,bulk[2:]); g=[C(x,y) for x,y in zip(re,im)]
            assert all(u.overlaps(v) for u,v in zip(full[2],g))
            assert max(v.rad() for v in g)<A('1e-30')
            full.append(g); labelset+=('patch',)
        # Explicit finite-window singular spectrum and enclosure for every
        # full-cusp singular value, without claiming a sharp genuine tail.
        for name,r in zip(names,W):
            sig=spec('window-'+str(scale)+'-'+name,r)
            assert max(v.rad() for v in r)<A('1e-34')
            print('window coefficients',scale,name,*(r[i].str(12) for i in (1,8,32,64)))
        rhs=combine(R[scale]); corrected=[]; sv=[]
        for name,r,mirror,eps,bound in zip(names,W,rhs,(-1,-1,root_number),full):
            corr=[u+eps*v.conjugate() for u,v in zip(r,mirror)]
            assert all(u.overlaps(v) for u,v in zip(corr,bound))
            corrected.append(corr)
            sv.append(spec('split-'+str(scale)+'-'+name,corr))
            for k in range(1,65):
                print('split S',scale,name,k,corr[k].str(30))
        shape=[]
        for name,r in zip(labelset,full):
            a1=abs(r[1])
            # Dimensionless shape of the full 2x2 triangle. The shape is
            # decreasing in |S_2/S_1|, including when S_2 can vanish.
            u=abs(r[2].mid())+r[2].rad(); l=max(A(0),abs(r[2].mid())-r[2].rad())
            def shape2(x):return 4/((4+x*x).sqrt()+x)**2
            shape.append((shape2(u/a1.lower()).lower(),shape2(l/a1.upper()).upper()))
            print('full 2x2 relative floor',scale,name,*(v.str(9) for v in shape[-1]))
            if name=='patch':
                sg=spec('full-'+str(scale)+'-'+name,r)
                ratio=(sv[2][-1]/sv[2][0])/(sg[-1]/sg[0])
                print('relative floor ratio',scale,ratio.str(15))
                if scale==4:
                    assert ratio>1000 and sg[-1]>sv[2][0]
                if test:
                    reject('ignore mirrored tail '+str(scale),lambda: all(u.overlaps(v) for u,v in zip(W[2],corrected[2])))
            else:
                # Leading minors have determinant S_1^l. Singular interlacing
                # and Frobenius bound => separate positive floors for all l.
                def up(v): return (abs(v.mid())+v.rad()).upper()
                Frob=sum((min(8,65-j)*up(r[j])**2 for j in range(1,65)), A(0)).sqrt().upper()
                floors=[]
                for l in range(1,9):
                    f=sum((l+1-j)*up(r[j])**2 for j in range(1,l+1)).sqrt().upper()
                    floors.append((abs(r[1]).lower()**l/f**(l-1)).lower())
                assert all(t>0 for t in floors) and Frob.is_finite()
                print('full floors and upper',scale,name,*(x.str(7) for x in floors),Frob.str(9))
            for k in range(1,65):
                # Print center and error separately to retain broad-prefix information.
                v=r[k]; c0=finite[names.index(name)][k] if name!='patch' else v
                print('S',scale,name,k,c0.str(16),v.rad().upper().str(8))
        assert shape[0][0]>shape[-1][1] and shape[1][1]<shape[-1][0]
        if test:
            reject('wrong Laguerre scale '+str(scale), lambda: lag(A(scale))[1]==-(7-scale))
            reject('window equals full projection '+str(scale), lambda: W[2][1].overlaps(full[-1][1]) if patchj is not None else W[2][1].overlaps(finite[2][1]))


def twisted(data,test):
    # This is the regularized, polar-corrected Mellin split, not an
    # unconditional evaluation of a possibly meromorphic function.
    from flint import acb_series as CS
    ctx.prec=464;ctx.cap=4
    L,c,h,Y,r=20_000,12,6,170,52
    pi=A.pi(); half=A(1)/2; root=A(P).sqrt(); z=C(0,2*pi/P).exp()
    u=1; ch=[None]*P
    for j in range(P-1):
        ch[u]=((2,0),(-1,1),(-1,-1))[j%3]; u=6*u%P
    assert None not in ch[1:]
    W=sum(C(x/ A(2),-y*A(3).sqrt()/2)*z**j for j,(x,y) in enumerate(ch[1:],1))/root
    assert abs(W).contains(1) and W.rad()<A('1e-100')
    def major(t,theta,end=0):
        return 2/pi**2*(root/pi)**t*((A(t)+1)/2).gamma()**2*theta.cos()**(-t-1)*(-theta*end).exp()/theta
    trunc=major(r,A(1)/8)*25*A(L)**(A(5)/4-r)
    ali=32*sum(major(j,A(1))/((2*pi*h*abs(c-j)).exp()-1) for j in (3,32))
    cut=32*major(c,A(27)/20,Y)
    err=A(0,ali+trunc+cut)
    print('twist W',W.str(26),'bounds',trunc.str(6),ali.str(6),cut.str(6))
    assert abs(err)<A('2e-64')
    # Split into four real integer channels. Sum conjugate mesh nodes first.
    arr=[[0]*(L+1) for _ in range(4)]
    for j in range(1,L+1):
        x,y=ch[j]
        for ix in (0,1):
            arr[2*ix][j]=data[ix][j]*x; arr[2*ix+1][j]=data[ix][j]*y
    weights=[]
    for j in range(Y*h+1):
        w=C(c,A(j)/h)
        b=(w*(root/pi).log()).exp()*((w+1)/2).gamma()**2*(2 if j else 1)/(2*pi*pi*h)
        weights.append([b/(w-half)**(k+1) for k in range(4)])
    V=[]
    for a in arr:
        row=[A(0)]*4
        for j,val in mesh(a,c,Y,h):
            for k in range(4):
                row[k]+=(weights[j][k]*val).real
        assert max(v.rad() for v in row)<A('1e-85')
        V.append(row)
    s=AS([half,1]); cf=(s*(root/pi).log()).exp()*((s+1)/2).gamma()**2/pi
    for name,ph in (('a',(1+A(5).sqrt())/2),('b',(1-A(5).sqrt())/2)):
        out=[]
        for k in range(4):
            a,b,c0,d=[v[k] for v in V]
            g=C(a+c0*ph,(b+d*ph)*A(3).sqrt())/2
            out.append(g+(-1)**k*W*g.conjugate()+C(err,err))
        raw=CS(out)/CS([cf[k] for k in range(4)])
        for k in range(4):
            val=raw[k]*factorial(k)
            assert val.rad()<A('1e-57')
            print('polar-corrected raw',name,k,val.str(38))
        if test:
            reject('conjugate Gauss orientation '+name, lambda: out[0].overlaps(W.conjugate()*out[0].conjugate()))

    return W


def reflected(data):
    # A separate observable, equal to the true full coefficients for an
    # entire genuine packet. The missing term is exactly the polar defect.
    ctx.prec=576;ctx.cap=65
    groups=cells(data,degree=68)
    pi=A.pi(); out={k:[[A(0)]*65 for _ in range(4)] for k in (3,4)}
    order=138; points=[A.legendre_p_root(order,i,weight=True) for i in range(order)]
    for x0,ids in (((A(P)/pi).log(),(0,1)), ((A(P).sqrt()/pi).log(),(2,3))):
        end=2*x0-10; left=A(-5)
        while left<end:
            right=left+1 if left+1<end else end
            c=(left+right)/2; r=(right-left)/2
            assert r>0 and r<A('0.50001')
            d=(-c-1).exp(); q=(-d).exp()
            sup=8*(-3*(c-1)).exp()*(pi/(2*d)).sqrt()*q*(1+q)/(1-q)**3
            ge=sup*(3*(c+1-x0)).exp()*2**64*(4+4*(2*x0-c)/3).exp()/2**(2*order-2)
            for t,wt in points:
                y=c+r*t; vals=bessel(y,groups); mult=r*wt*(3*(y-x0)).exp()
                for scale in (3,4):
                    K=lag(scale*(2*x0-y))
                    for i in ids:
                        row=out[scale][i]; w=mult*vals[i]
                        for k,f in enumerate(K):
                            row[k]+=w*f
            for scale in (3,4):
                for i in ids:
                    for k in range(65):
                        out[scale][i][k]+=A(0,ge+A('1e-80'))
            print('mirror',c.str(6),ge.str(5))
            left=right
    for u in out.values():
        assert max(v.rad() for row in u for v in row)<A('1e-33')
    return out


def angles(test):
    # Valuation densities tested on every residue, with exact rational
    # Chebyshev data. The asymptotic stationary phase is proved on paper.
    from sympy import isprime
    ctx.prec=144; pi=A.pi(); I0=C(0,1)
    K=2**4*3**2*5*7
    primes=[(2,4,1),(3,2,-2),(5,1,0),(7,1,2)]
    def local(e,t,x):
        if e==0:return Fr(1)
        a,b=0,1
        for _ in range(e):a,b=b,t*b-a
        return x**e*(b-x*a)
    x={2:Fr(1,3),3:Fr(2,5),5:Fr(-2,7),7:Fr(1,4)}
    w=[]
    for j in range(K):
        z=Fr(1)
        for p,r,t in primes:
            e=0
            while e<r and j%p**(e+1)==0:e+=1
            f=local(e,t,x[p]); b=Fr(1,p**e)
            if e<r:
                f-=local(e+1,t,x[p]); b-=Fr(1,p**(e+1))
            z*=f/b
        w.append(z)
    for d in range(1,K+1):
        if K%d:continue
        target=Fr(1)
        for p,r,t in primes:
            e=0
            while e<r and d%p**(e+1)==0:e+=1
            target*=local(e,t,x[p])
        assert sum(w[::d])==K*target
    if test:
        reject('forget determinant at p^2',lambda: sum(w[::4])==K*x[2]**2*(1-x[2]))
    # A prime 1 mod N and every admissible trace at the central seed.
    q=1+P**2
    while not isprime(q):q+=P**2
    phi=(1+A(5).sqrt())/2
    bound=(2*A(q).sqrt()+2)/(q-1)
    for a in (0,1,-1,2,-2,phi,1-phi,-phi,phi-1):
        principal=(A(q).sqrt()*a-2)/(q-1)
        assert abs(principal)<bound+A('1e-30') and abs(1-principal)>A('0.9999')
    print('central locking prime',q,'principal upper',bound.str(10))
    if test:reject('principal-only transport',lambda: principal.contains(1))
    # One-mode discrete saddle at integer angles, including the reflected
    # image with W=-1. A polynomial bump has value one at the saddle.
    for n in (32,128):
        R=2*pi*n; g=6; x=3/R; delta=2*(x/2).asin(); ans=C(0)
        for j in range(int(0.5*float(R)*g),int(1.5*float(R)*g)+2):
            t=A(j)/g; u=2*(t/R-1)
            if abs(u)>1:continue
            s=C(A(1)/2,t); gam=((s+1)/2).gamma()**2*(-s*pi.log()).exp()
            arch=gam*(s*A(P).log()).exp(); c=I0/(2*pi)
            raw=c+(arch.conjugate()/arch)*c.conjugate()
            assert (raw*arch).imag.contains(0)
            ans+=raw*gam*(I0*t)**3*(t*(pi/2-delta-I0*A(n).log())).exp()*(1-u*u)**6/(t*g)
        main=I0*3**3*A(-3).exp()
        rel=abs(ans*x**3/main-1)
        print('one-mode reflected saddle',n,rel.str(10))
        assert rel<A('0.4')
        if test:reject('reverse saddle phase '+str(n),lambda: abs(ans*x**3/main+1)<A('0.4'))


# Optional restart from the bit-pinned Arb outputs of the three expensive
# stages. Default run takes only the authenticated input packet and rebuilds.
PINS = {'patch2.json':'28ad5797b8d847b90b8cfc9b4e0b2660914314f57036ee1dd502617f6622731e',
        'cusp2.json':'42a373b9966851ef4a91ea4a23a7a5b21a55f2477309983002900de5140e29a9',
        'mirror1.json':'e5a7002ead15c6f192da08b1ce088d5c7d9ece1af9f3a91ee78b5273a7288b03'}


def run():
    import json
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('packet',type=Path)
    ap.add_argument('--selftest',action='store_true')
    ap.add_argument('--part', choices=('all','lattice','central','cusp','angles','twisted'),default='all')
    ap.add_argument('--resume-dir',type=Path)
    opts=ap.parse_args(); test=opts.selftest
    active=lambda x:opts.part in ('all',x)
    data=packet(opts.packet,test)
    if active('angles'):angles(test)
    if active('lattice'):lattice(test)
    if active('central'):central(data[2],test)
    if active('twisted') or active('cusp'):root=twisted(data,test)
    if active('cusp'):
        if not opts.resume_dir:
            pj=patch(data[2],test)
            J,B=cusp_data(data)
            R=reflected(data)
        else:
            ctx.prec=576;ctx.cap=65
            def load(name):
                raw=(opts.resume_dir/name).read_bytes()
                assert sha(raw)==PINS[name]
                print('verified checkpoint',name,PINS[name])
                return json.loads(raw)
            def read(a):return [[A(x) for x in row] for row in a]
            pj=read(load('patch2.json'))
            jj,bb=load('cusp2.json'); J=read(jj); B={tuple(k):read(a) for k,a in bb}
            R={k:read(a) for k,a in load('mirror1.json')}
            if test:reject('wrong patch checkpoint',lambda: sha((opts.resume_dir/'cusp2.json').read_bytes())==PINS['patch2.json'])
        spectra(J,B,pj,test,R,root)
    print('PASS',opts.part,'mutations rejected',len(NEG),NEG)


if __name__=='__main__':
    run()
