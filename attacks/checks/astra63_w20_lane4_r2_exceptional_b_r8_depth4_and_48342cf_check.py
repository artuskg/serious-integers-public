#!/usr/bin/env python3
"""Exact independent controls for the exceptional split and prime-start audit.

Run with Python >=3.10, PARI/GP on PATH, --selftest. No data files, network,
probable-prime substitutions, or writable caches. Finite checks only.
"""
import argparse
import hashlib
import itertools
import math
import subprocess
from fractions import Fraction as F
from functools import lru_cache
from math import comb, gcd, prod, isqrt

if not __debug__:
    raise SystemExit('Keep the assertions enabled')


def gp(text, timeout=300):
    result = subprocess.run(['gp', '-fq', '-s', '384M'], input=text, text=True,
                            capture_output=True, check=True, timeout=timeout)
    assert not result.stderr.strip(), result.stderr[:1500]
    return result.stdout.strip().splitlines()


def primes(n):
    ok = [False, False] + [True] * (n-1)
    for i in range(2, isqrt(n)+1):
        if ok[i]:
            for j in range(i*i, n+1, i):
                ok[j] = False
    return [i for i in range(2, n+1) if ok[i]]


def ordp(n, p):
    assert n
    t = 0
    while not n % p:
        n //= p
        t += 1
    return t


@lru_cache(None)
def small(n):
    assert 0 < n <= 1000000
    out = []
    j = 2
    while j*j <= n:
        k = ordp(n, j)
        if k:
            out.append((j,k))
            n //= j**k
        j += 1
    if n != 1:
        out.append((n,1))
    return tuple(out)


def marks(a,b):
    f = 2*a**4 - b**4
    g = f**4 - 128*a**4*(b**4-a**4)*b**8
    assert g == (4*a**8-4*a**4*b**4+17*b**8)**2 - 288*b**16
    return abs(f), abs(g)


R = tuple(range(3,514,2)) + (821,)
P = tuple(primes(1621)[1:257])
SPLITS = (9, 21, 3**8, 5**8, 7**8, 3**16)
FACT = {}


def prepare():
    work = set()
    for r in R:
        B = r**8
        work.update((r,B,B-4,B+4,B*B+16))
    for p in P:
        work.update((p-1,p+1,p*p+1,p))
        work.update(marks(p,1)+marks(1,p))
    for B in SPLITS + (25**8,):
        for a,b in ((B-4,B+4),(B+4,B-4)):
            work.update((a,b,B,B*B+16,marks(a,b)[0]))
    work = sorted(n for n in work if n > 1000000)
    code = '''check(n)={my(f=factorint(n));for(i=1,matsize(f)[1],if(!isprime(f[i,1]),error("nonprime"));print1(f[i,1]," ",f[i,2]," "));print()};\n'''
    for j in range(0, len(work), 256):
        seg = work[j:j+256]
        out = gp(code+''.join(f'check({n})\n' for n in seg))
        assert len(out) == len(seg)
        for n,row in zip(seg,out):
            vals = list(map(int,row.split()))
            pairs = tuple(zip(vals[::2], vals[1::2]))
            assert len(vals) == 2*len(pairs) and all(k>0 for q,k in pairs)
            assert prod(q**k for q,k in pairs) == n
            assert [q for q,k in pairs] == sorted({q for q,k in pairs})
            FACT[n] = pairs
    print('proved large factorizations',len(work),'arguments',len(R),len(P),P[-1])


def fac(n):
    return small(n) if n <= 1000000 else FACT[n]


def odd(n):
    return [(q,k) for q,k in fac(n) if q!=2]


def sf(arr):
    return prod(q for q,k in arr if k%2)


def simple(arr):
    return prod(q for q,k in arr if k==1)


def sq(arr):
    return prod(q**(k//2) for q,k in arr)


def whole(d,k):
    return F(k+d-gcd(d,k),d)


def corr(d,k):
    return F(k*(d-1)-d+gcd(d,k), d)


def power(q,k):
    k=F(k)
    assert k.denominator == 1
    return F(q)**k.numerator


def old(a,b):
    # Split or S1b. Never infer individual contacts from inseparable reductions.
    if max(a,b) in P and min(a,b)==1:
        p=max(a,b)
        return odd(p-1)+odd(p+1)+odd(p*p+1),odd(a),odd(b)
    B=(a+b)//2
    assert abs(a-b)==8
    return odd(B)+odd(B*B+16),odd(a),odd(b)


def formula(a,b,n,nu):
    """Rational multiplier for g_n^m; exact dyadic version for odd nu."""
    m=2**(n+1)
    J,G=marks(a,b)
    C,A,D=old(a,b)
    Fs = odd(J) if n>=3 else []
    Gs = odd(G) if n>=4 else []
    allq = [q for row in (C,A,D,Fs,Gs) for q,k in row]
    assert len(set(allq))==len(allq)
    different = (n+2)*m-1 if nu%2 else 0
    coeff=power(2,-(3*m//2+nu-6)-different)
    disc=2**different
    for row,e in ((C,1),(A,4),(D,8)):
        for q,k in row:
            coeff*=power(q,4*m*k*(e==8)-m*whole(m,e*k))
            disc*=q**(m-gcd(m,e*k))
    residual=1
    for row,j in ((Fs,1),(Gs,2)):
        for q,k in row:
            Q=2**(n-j-1)
            prices=[corr(Q,k),corr(Q//2,k)]+([F(0),F(0)] if j==2 else [])
            assert min(prices)>=0
            demand=max(prices)
            coeff*=power(q,m*demand)
            residual*=int(power(q,m*m*(demand-sum(prices)/len(prices))))
            disc*=int(power(q,F(m,2**j)*(2-F(gcd(Q,k),Q)-F(gcd(Q//2,k),Q//2))))
    return coeff,disc,residual


def gp_fields():
    # Build absolute polynomials from forward images z_i, recover previous
    # z_i by subresultants (gcd); do not use the external primitive elements.
    code=r'''
need(c)=if(!c,error("field identity"));
nextf(F)=my(g=polresultant(subst(F,y,x),y^2*(1-2*x)^4+64*x*(1-x)*(y-1),x));g/content(g);
field(n,a,b,mul,dis,res,nu)={
 my(ps=vector(n),zs=vector(n),us=vector(n),m=2^(n+1));
 ps[1]=y-1+(a/b)^4;for(i=2,n,ps[i]=nextf(ps[i-1]));
 my(f=subst(ps[n],y,y^4));need(poldegree(f)==m && polisirreducible(f));
 my(pair=nfinit(f,3),nf=pair[1],t=pair[2]);zs[n]=t^4;us[1]=a/b;
 forstep(i=n,2,-1,
   my(z=zs[i],g=gcd(subst(ps[i-1],y,x),z^2*(1-2*x)^4+64*x*(1-x)*(z-1)));
   need(poldegree(g)==1);zs[i-1]=-polcoef(g,0)/polcoef(g,1);
   my(d=1-2*zs[i-1]);us[i]=(4/d^2-z)/(8/d^3-4/d);
   need(us[i]^4+z==1 && (1-us[i])^2==2*zs[i-1]*(1+us[i]^2)));
 need(zs[1]==1-(a/b)^4);
 my(g=t/us[n]*prod(i=2,n,1-2*zs[i-1])/prod(i=2,n-1,us[i]^2));
 my(id=idealpow(nf,idealinv(nf,idealmul(nf,nf.diff,idealadd(nf,1,us[n]))),m));
 my(h=idealdiv(nf,mul*g^m,id),ex=valuation(nf.disc,2));
 need(denominator(h)==1 && abs(nf.disc)==dis*if(nu==5,1,2^ex));
 need(idealnorm(nf,h)==res*if(nu==5,1,2^(ex*m)));
 if(nu==5,
   need(ex==(n+2)*m-1 && idealprimedec(nf,2)[1].e==m);
   need(denominator(idealdiv(nf,mul*g^m/2,id))!=1));
 if(n==2,
   my(d=1-2*zs[1],s=-64*zs[1]*(1-zs[1])/d^4);
   need(t^8-s*t^4+s==0 && t^8+s*t^4-s!=0);
   need(res==1 && idealhnf(nf,g^8*mul)==id);
   need(idealnorm(nf,idealdiv(nf,mul*2^31*g^8,id))==2^248);
   need(issquare(mul));need(idealhnf(nf,g^4*sqrtnint(numerator(mul),2)/sqrtnint(denominator(mul),2))==idealpow(nf,idealinv(nf,idealmul(nf,nf.diff,idealadd(nf,1,us[n]))),4)));
 print(n," ",a," ",b," ",ex," ",res)
};
'''
    cases=[]
    for B in SPLITS:
        for a,b in ((B-4,B+4),(B+4,B-4)):
            cases.append((2,a,b))
            if B in (9,21,3**8,3**16):
                cases.append((3,a,b))
    cases.append((3,25**8+4,25**8-4))
    cases += [(4,7,1),(4,1,7)]
    expected=[]
    for n,a,b in cases:
        nu=ordp(abs(a**4-b**4),2)
        assert nu==5
        mul,dis,res=formula(a,b,n,nu)
        code+=f'field({n},{a},{b},{mul},{dis},{res},{nu})\n'
        expected.append(f'{n} {a} {b} {(n+2)*2**(n+1)-1} {res}')
    out=gp(code,360)
    assert out==expected,(out,expected)
    print('absolute field/ideal tests',len(out),'nonunit residual', [s for s in out if s.split()[-1]!='1'])


def split():
    h=hashlib.sha256()
    counts=[0]*8
    for r in R:
        B=r**8
        c=B*B+16
        ps=odd(c)
        p8=prod(q**(8-gcd(k,8)) for q,k in ps)
        gap8=4*prod(q**((k%8)-gcd(k,8)) for q,k in ps if k%8)
        assert p8*prod(q**(7*k-8+gcd(8,k)) for q,k in ps)==c**7
        counts[0]+=int(sq(ps)>1)
        counts[1]+=int(gap8>4)
        counts[2]+=int(sq(odd(B-4))>1 and sq(odd(B+4))>1)
        both=[]
        for a,b in ((B-4,B+4),(B+4,B-4)):
            assert gcd(a,b)==1
            u=F(a,b); y=1-u**4; d=1-2*y
            assert (1-u)**2/(2*(1+u*u))==F(16,c)
            assert abs(y)==F(32*B*c,b**4) and ordp(abs(a**4-b**4),2)==5
            T=sf(odd(a))
            mul,dis,res=formula(a,b,2,5)
            assert dis==2**31*p8*T**4 and res==1
            assert all(isqrt(x)**2==x for x in (mul.numerator,mul.denominator))
            before=F(b**3,32*prod(q**math.ceil(F(k,8)) for q,k in odd(B)+ps)*prod(q**((k+1)//2) for q,k in odd(a)))
            assert before**8==mul*gap8
            # For all eight embeddings, lambda_8 = pref * H^4; if y>0,
            # H=1+sqrt(1-d^2). Compare H^4 using rational pairs in Q(sqrt(z)).
            pref=F(b**16,2**31*p8*T**4)
            assert pref==mul*64*abs(y*(1-y))
            z=1-d*d
            if z>=0:
                s=1+6*z+z*z; t=4*(1+z)
                test=1/pref-s
                win=test>0 and test*test>t*t*z
                assert 0<z<1
            else:
                s=d**4; t=0; win=pref*s<1
            assert pref * (16 if z>=0 else s)<1
            assert win
            both.append((pref,s,t,z))
        assert (r**8-4)==(r**4-2)*(r**4+2)
        assert (r**8+4)==(r**4-2*r*r+2)*(r**4+2*r*r+2)
        target=p8*max(sf(odd(B-4)),sf(odd(B+4)))**4
        counts[3]+=int(target>=c**8)
        counts[4]+=int(target>=c**9)
        counts[5]+=int(target>=gap8*c**8)
        counts[6]+=int(sq(ps)==1 and sq(odd(B-4))==1 and sq(odd(B+4))==1)
        counts[7]+=int(sq(odd(B-4))>1 or sq(odd(B+4))>1)
        h.update(repr((r,p8,gap8,both)).encode())
    assert h.hexdigest()=="f3af06c7dc6d175dee2b5bfd0d2e4122a9c911baa78ed4db773cd40060fd3c4a"
    print('split [c sq,odd gain,both sq,target 8,target 9,before 8,all sf,either sq]',counts,h.hexdigest())


def prime_grid():
    h=hashlib.sha256()
    tallies=[[0]*10 for _ in range(2)]
    joint=[0]*4
    for p in P:
        C=odd(p-1)+odd(p+1)+odd(p*p+1)
        U=sf(C)
        assert U>1
        rows=[]
        for j,(a,b) in enumerate(((p,1),(1,p))):
            f,g=marks(a,b)
            ff,gg=odd(f),odd(g)
            assert f%2==g%2==1 and g%3
            assert gcd(g,f*p*(p**4-1))==gcd(f,p*(p**4-1))==1
            assert g==sf(gg)*sq(gg)**2
            total=prod(q**(32-gcd(k,32)) for q,k in C)*p**(28-4*j)
            simple32=U**31*p**(28-4*j)*simple(ff)**20*simple(gg)**4
            full32=total*prod(q**(32-4*gcd(4,k)-8*gcd(2,k)) for q,k in ff)*sf(gg)**4
            _,ds,rs=formula(a,b,4,ordp(p**4-1,2))
            assert ds//(ds&-ds)==full32 and full32>=simple32
            cost=(35*p**8)**64 * p**3
            # Charges exclude dyadic places and are exact even for repeated k.
            hits=(sq(ff)>1,sq(gg)>1,simple(ff)>p**3,simple(gg)>p**8,
                  simple32**2>p**515,full32**2>p**515,
                  simple32**2>cost,full32**2>cost,rs==1,full32<p**256)
            tallies[j]=[x+int(y) for x,y in zip(tallies[j],hits)]
            rows.append((simple32,full32,simple(ff),simple(gg),rs))
        xy=rows[0][0]*rows[1][0]
        checks=(xy**63>p**32768,xy>p**515,xy>(35*p**8)**64*p**3,
                min(rows[0][1],rows[1][1])**2>(35*p**8)**64*p**3)
        joint=[x+int(y) for x,y in zip(joint,checks)]
        h.update(repr((p,U,rows)).encode())
    assert h.hexdigest()=="92b6f657d45c74b4ab37050ff319f456c466f5b63f0c0bd5761335474b639f9c"
    print('prime +/- [F repeat,G repeat,F>3,G>8,S pro,F pro,S cert,F cert,R=1,full short]',tallies)
    print('joint [R1 zero slack, refined zero slack, some simple cert,both full cert]',joint,h.hexdigest())


def transfer():
    # Test BOTH component traces on entire ideal bases. Use a formal quadratic
    # algebra alpha^2=-2, root s=alpha*t and reduction in the target field.
    text=r'''
need(c)=if(!c,error("transfer"));
tracecheck(p,n,m,rev)={
 my(z=1-p^4, d=1-2*z, S=-64*z*(1-z)/d^4, deg=4*2^(n-1));
 my(fs=if(n==1,y^4-z,y^8-S*y^4+S),ft=if(n==1,y^4-4*z,y^8-4*S*y^4+16*S));
 my(a=if(rev,ft,fs),b=if(rev,fs,ft));need(polisirreducible(a)&&polisirreducible(b));
 my(A=nfinit(a/content(a),3),B=nfinit(b/content(b),3),fa=A[1],fb=B[1],ta=A[2],tb=B[2]);
 my(us=if(n==1,p,(4/d^2-ta^4/if(rev,4,1))/(8/d^3-4/d)));
 my(ut=if(n==1,p,(4/d^2-tb^4/if(rev,1,4))/(8/d^3-4/d)));
 my(da=abs(fa.disc),db=abs(fb.disc),ea=valuation(da,2),eb=valuation(db,2));
 need(da/2^ea==db/2^eb && 2*abs(ea-eb)<=3*deg);
 my(ja=idealpow(fa,idealinv(fa,idealmul(fa,fa.diff,idealadd(fa,1,us))),m));
 my(jb=idealpow(fb,idealinv(fb,idealmul(fb,fb.diff,idealadd(fb,1,ut))),m));
 my(wrong=0,yes=0);
 for(i=1,deg,
   my(X=nfbasistoalg(fa,ja[,i]),pol=lift(modreverse(ta)),expr=lift(subst(lift(X),y,Mod(pol,a))));
   need(subst(expr,y,ta)==X);
   my(ok=0);
   for(j=0,1,
     forstep(e=0,m-1,max(1,m-1),
       my(tr=0);
       for(k=0,deg-1,my(h=e+j+if(rev,k,-k));if(h%2==0,tr+=2^(e+1)*(-2)^(h/2)*polcoef(expr,k)*tb^k));
       if(tr!=0,if(e==m-1,ok=1));
       my(den=denominator(jb^(-1)*nfalgtobasis(fb,tr)));
       if(e==m-1||ea==eb,need(den==1),if(den>1,wrong++))));
   need(ok);yes+=ok);
 print(yes," ",wrong," ",ea," ",eb)
};
'''
    for p,n in ((3,1),(5,1),(7,1),(7,2)):
        for m in (1,3,8):
            for rev in (0,1):
                text+=f'tracecheck({p},{n},{m},{rev})\n'
    rows=[tuple(map(int,row.split())) for row in gp(text)]
    assert len(rows)==24 and sum(row[0] for row in rows)==120
    assert any(wrong for _,wrong,_,_ in rows)
    print('transfer bases',len(rows),'vectors',sum(row[0] for row in rows),
          'uncleared nonintegral trace components',sum(row[1] for row in rows))


def delayed():
    # K4 computed directly from z4, not by the twist formula under test.
    lines=gp(r'''
nextf(F)=my(g=polresultant(subst(F,y,x),y^2*(1-2*x)^4+64*x*(1-x)*(y-1),x));g/content(g);
ps=vector(5);ps[1]=3*y+2;for(i=2,5,ps[i]=nextf(ps[i-1]));
[nf,u]=nfinit(ps[5],3);ds=vector(4,i,if(i<4,abs(nfdisc(ps[i+1])),abs(nf.disc)));
for(i=1,4,print(ds[i]))
for(i=2,3,print(abs(nfdisc(subst(ps[i],y,y^4)))==ds[i+1]))
for(i=1,2,q=if(i==1,7,13921);for(j=1,#idealprimedec(nf,q),my(z=idealprimedec(nf,q)[j]);print(q," ",z.e," ",z.f," ",nfeltval(nf,u,z))))
''')
    assert list(map(int,lines[:6]))==[40,2**11*3**2*5**3,2**31*3**6*5**7,2**79*3**14*5**15*7**4,1,1]
    bins={}
    for row in lines[6:]:
        p,e,f,v=map(int,row.split())
        key=(p,e,v)
        bins[key]=bins.get(key,0)+e*f
    assert bins=={(7,2,1):8,(7,1,1):8,(13921,1,1):4,(13921,1,2):4,(13921,1,0):8}
    print('delayed contacts (prime, index, integral z4 order):degree',bins)


def counts():
    def tab(d):
        return [0]+[prod(p**(16-16*gcd(k,d)//d) for p,k in odd(i)) for i in range(1,4097)]
    A,B=tab(16),tab(8)
    n=ns=0
    rows=[]
    for c in range(2,4097):
        r=[0,0,0]
        lower=(5*c)**16
        upper=lower*c*c
        for b in range(1,c,2):
            if gcd(c,b)!=1:
                continue
            n+=1
            a,H=c-b,2*c-b
            den=A[a]*B[b]*A[c]
            r[0]+=int(den<upper)
            r[1]+=int(den<lower)
            if den<upper and sq(fac(c))==sq(fac(H))==1:
                r[2]+=int(den*H**4<upper)
            if c<=180:
                ns+=1
                q=ordp(a*c,2)
                y=F(H**2,2**(1+q//16))
                x=F(H**8*sq(fac(H))**8,2**(9+q//2))
                pred=2**(1+(q%16)//2)
                for u,d in ((a*c,16),(b,8),(H,2)):
                    for p,k in odd(u):
                        y/=p**((k+d-1)//d)
                        if d!=2:
                            x*=power(p,-8*whole(d,k))
                        if k%d:
                            pred*=power(p,F(8*(k%d-gcd(k,d)),d))
                assert y**8==x*pred
        rows.append(r)
    stats=[(sum(a),sum(x>0 for x in a),max(a),a.index(max(a))+2) for a in zip(*rows)]
    assert (n,ns)==(3400543,6596)
    assert stats[:2]==[(11128,2034,297,4096),(4427,978,148,4096)]
    print('count and split filter',n,ns,stats)
    assert F(2,3)*(F(2,16)+F(1,8))+F(2,3)*F(9,8)==F(11,12)
    assert F(1,2)*(F(1,16)+F(1,8)+F(9,8))==F(21,32)
    assert F(21,32)-F(15,32)-F(1,8)==F(1,16)


def november():
    checked=strict=skip=0
    for a,b,c,d in itertools.product(range(-4,5),repeat=4):
        det,tr=a*d-b*c,a+d
        if not det and not tr:
            skip+=1
            continue
        for p in (3,5,7):
            h=ordp(det if det else tr,p)
            first=ordp(math.gcd(a,b,c,d),p)
            exps=([first,h-first] if det else [first])
            loss=sum(x>0 for x in exps)
            length=sum(exps)
            assert loss<=length<=loss*h
            if loss==1:
                # Find a kernel vector with nonzero Bockstein class by direct reduction.
                im={( (a*i+b*j)%p,(c*i+d*j)%p) for i,j in itertools.product(range(p),repeat=2)}
                good=False
                for i,j in itertools.product(range(p),repeat=2):
                    x,y=a*i+b*j,c*i+d*j
                    if x%p==y%p==0 and (x//p%p,y//p%p) not in im:
                        good=True
                        break
                assert good==(length==1)
            checked+=1
            strict+=int(length<loss*h)
    assert (checked,strict,skip)==(19560,48,41)
    print('saturation [checked,strict,excluded]',checked,strict,skip)


def divisor(r,k,p,h,e=1):
    # DP from leaf sets upward, grouped by their next residue. Compute minima
    # by min-plus convolution, not sorted marginal lists.
    e=r*k*h+1 if e is None else e
    def node(L,mod):
        if len(L)==1:
            x=L[0]
            return {1:-h*x} if x<k else {0:0,1:-h*x}
        groups={}
        for v in L:
            groups.setdefault(v%(mod*p),[]).append(v)
        cost={0:0}
        for V in groups.values():
            vals=node(V,mod*p)
            tmp={}
            for a,ca in cost.items():
                for b,cb in vals.items():
                    if a+b<=r:
                        z=ca+cb+e*comb(b,2)
                        tmp[a+b]=min(z,tmp.get(a+b,z))
            cost=tmp
        return cost
    off=sum((r-d)*ordp(d,p) for d in range(1,r))
    return h*(k*r+comb(r,2))-e*off+node(range(r+k),1)[r]


def corner(r,k,p):
    return k*k+sum(ordp(r+i-j,p)-ordp(i+j-1,p)
                   for i in range(1,k+1) for j in range(1,k+1))


def collision():
    cases={(r,p,h) for r in range(1,26) for p in (2,3,5,7,11,13) for h in (1,2,3)}
    for s in (3,7,9,13**2,47**2):
        B=s**8
        for p in (3,5,7,13,17,79,83):
            for v in (s**16,B-4,B+4,B*B+16):
                if v%p==0:
                    for r in (1,2,8,16):
                        cases.add((r,p,ordp(v,p)))
    cases=sorted(cases)
    text='''smith(r,p,h)={my(A=matrix(r,r,i,j,if(i<j,0,binomial(r,i-j)*p^(h*(r-i+j)))));my(ds=matsnf(A));forstep(i=r,1,-1,print1(valuation(ds[i],p)," "));print()};\n'''
    lines=gp(text+''.join(f'smith({r},{p},{h})\n' for r,p,h in cases))
    assert len(lines)==len(cases)
    t=0
    wrong=[]
    for (r,p,h),line in zip(cases,lines):
        ex=list(map(int,line.split()))
        assert ex==sorted(ex) and len(ex)==r and sum(ex)==r*r*h
        assert ex.count(1)==int(h==1 and r%p!=0)
        for k in range(1,r+1):
            d=divisor(r,k,p,h)
            assert d==sum(ex[:k])
            t+=1
            if h==1 and p<=5 and r<25 and d!=corner(r,k,p):
                wrong.append((p,r,k,d))
    assert wrong==[(3,r,k,d) for r,s in ((15,171),(18,177),(21,177),(24,180)) for k,d in ((13,s),(14,s+27))]
    assert [divisor(256,128,p,1) for p in (2,3,5)]==[16512,16507,16385]
    assert divisor(2,1,2,1,2)==2 and divisor(2,1,2,1,None)==2
    assert ordp(7**8-4,3)==ordp(13**16-4,3)==ordp(47**16+4,5)==3
    print('collision elementary-divisor comparisons',t,'corner misses',wrong)


PREC=2**224


def cut(q):
    return F((q*PREC)//1,PREC)


def upper(q):
    return -cut(-q)


def lowroot(q):
    assert q>=0
    return F(isqrt((q*PREC**2)//1),PREC)


class Disc:
    """Gaussian rational ball; radius is Euclidean. No floating-point tests."""
    def __init__(self,x,y=0,e=0):
        self.x,self.y=cut(x),cut(y)
        self.e=upper(e+abs(x-self.x)+abs(y-self.y))

    def __add__(self,b):
        if not isinstance(b,Disc):
            b=Disc(b)
        return Disc(self.x+b.x,self.y+b.y,self.e+b.e)

    __radd__=__add__

    def __neg__(self):
        return Disc(-self.x,-self.y,self.e)

    def __rsub__(self,a):
        return a+(-self)

    def __mul__(self,b):
        if not isinstance(b,Disc):
            b=Disc(b)
        x,y=self.x,self.y
        return Disc(x*b.x-y*b.y,x*b.y+y*b.x,
                    (abs(x)+abs(y))*b.e+(abs(b.x)+abs(b.y)+b.e)*self.e)

    __rmul__=__mul__

    def norm(self):
        r=lowroot(self.x**2+self.y**2)
        return max(0,r-self.e),r+self.e+F(1,PREC)

    def inv(self):
        d=self.x**2+self.y**2
        a=self.norm()[0]
        assert a>0
        return Disc(self.x/d,-self.y/d,self.e/(a*a))

    def sqrt(self):
        # Choose either approximate root w. One actual root lies inside
        # |z-w^2|/|w| of w, since the farther root has distance >= |w|.
        h=lowroot(self.x**2+self.y**2)
        x=lowroot(max(0,(h+self.x)/2))
        y=lowroot(max(0,(h-self.x)/2))*(1 if self.y>=0 else -1)
        e=self.e+abs(self.x-x*x+y*y)+abs(self.y-2*x*y)
        return Disc(x,y,e/max(abs(x),abs(y)))


def arch(a,b,n):
    m=2**(n+1)
    nu=ordp(abs(a**4-b**4),2)
    mul,_,res=formula(a,b,n,nu)
    cases=[(Disc(1-F(a,b)**4),Disc(1))]
    for i in range(2,n+1):
        nxt=[]
        for z,acc in cases:
            d=1-2*z
            w=(z*(1-z)).sqrt()
            for sign in (-1,1):
                v=(1+(2*sign)*w)*d.inv()
                sqv=v*v
                nxt.append((1-sqv*sqv,acc*d*(v.inv() if i==n else sqv.inv()),v))
        if i<n:
            cases=[(z,x) for z,x,v in nxt]
    vals=[]
    for z,x,v in nxt:
        ends=[]
        for i in (0,1):
            ends.append(mul*z.norm()[i]**(m//4)*(x.norm()[i]*max(1,v.norm()[i]))**m)
        assert ends[1]*2**70<ends[0]*(2**70+1)
        assert ends[1]<1 or ends[0]>1
        vals.extend([ends]*4)
    assert len(vals)==m
    return all(hi<1 for lo,hi in vals),res==1


def arch_tests():
    out=[]
    for n in (2,3,4):
        paired=[]
        for p in P:
            paired.append([arch(a,b,n) for a,b in ((p,1),(1,p))])
        out.append(([sum(x[j][0] for x in paired) for j in range(2)],
                    sum(all(z[0] for z in x) for x in paired),
                    sum(any(z[0] for z in x) for x in paired),
                    sum(win and clear for x in paired for win,clear in x)))
    print('explicit maximum prime witnesses +/-; both; either; wins with odd residual 1',out)
    rows=[]
    for B in SPLITS+(25**8,):
        rows.append((B,arch(B-4,B+4,3),arch(B+4,B-4,3)))
    print('split depth 3 [B, (win,clear) by orientation]',rows)


def quartic_certificate():
    # Exact check of the enlarged determinant cell. No analytic theorem is simulated.
    e=F(1,10**6); hi=F(3001,3000); b=2+2*e; w=F(24809,100000); m=3*w
    u,v=(hi-m)/4,(b-m)/4
    assert m<min(1-e,4-2*hi) and F(3,20)<=v/u<=5
    assert w**3*10>(F(5,16)*(hi+b/2))**4 and w**2*5>((hi+b/2)/3)**3
    d4,d3,d2,d1=[F(4729,100000),F(5097,100000),F(6899,100000),F(76819,1200000)]
    for h,t,D in ((4,d4,u+v),(3,d3,v),(2,d2,min(3*u,2*v,u+v))):
        assert t**h*(2*u+v)**(h-1)*D>=(u*v)**h
    assert 3*d2**2>=u**2 and d1>=max(u/2,min(u,v/4))
    assert d4<=d3<=d2 and d1<=d2
    assert 1-m-d4-d3-2*d2-F(4,50000)==F(1941,100000)
    assert 1-m-2*u-F(2,50000)==F(15319,120000)
    for j in range(2):
        base=F(31,8)+F(7-j,8)+F(5,2)
        assert 8*(8+F(3,64)-base)==F(51+8*j,8)
        assert 4*(base+2-8-F(3,64))==F(77-8*j,16)
    pols=gp('''for(j=0,1,a=if(j,1,x);b=if(j,x,1);d=2*a^4-b^4;G=d^4-128*a^4*(b^4-a^4)*b^8;print([polisirreducible(d),polisirreducible(G),abs(poldisc(G))==2^184*3^16]))
print(apply(P->polisirreducible(P),[x^16+16,x^4-2,x^4+2,x^4-2*x^2+2,x^4+2*x^2+2]))
''')
    assert pols==['[1, 1, 1]','[1, 1, 1]','[1, 1, 1, 1, 1]']


def lifts():
    tests=[]
    for q in (17,241,257,353,401,433,577,977):
        assert q in primes(1000)
        a=next(x for x in range(1,q) if (x**16+16)%q==0)
        for k in range(1,7):
            a+=q**k*((-(a**16+16)//q**k*pow(16*a**15,-1,q))%q)
            assert (a**16+16)%q**(k+1)==0
        r=next(v for v in (a+j*q**7 for j in range(6)) if v%2 and v>=q**7 and ordp(v**16+16,q)==7)
        assert r<6*q**7 and (r**8-4)*(r**8+4)%q
        assert whole(8,7)-int(whole(8,7))==F(3,4)
        tests.append((q,r))
    print('Hensel exact order seven',tests)


def mutations():
    # Each pair (actual, corrupted prediction) must disagree. Additional negative
    # controls in field(), tracecheck(), collision() run on actual ideal bases.
    bad=[]
    def kill(name,actual,wrong):
        assert actual!=wrong,name
        bad.append(name)
    kill('power first',whole(8,7),F(1))
    kill('eight vs four denominator',whole(8,3)*2,int(whole(8,3)*2))
    kill('erase dyadic',2**248,1)
    kill('count B as simple',gcd(8,8),1)
    kill('squarefree vs radical',sf(odd(3**2*5)),15)
    kill('rank loss suffices',ordp(2*23**2,23),1)
    kill('ramified corner',divisor(2,1,2,1,2),3)
    kill('higher corner',divisor(15,13,3,1),corner(15,13,3))
    kill('N pole unramified at three',2//gcd(2,3),1)
    kill('equal signs',F(7,8),F(3,4))
    kill('G repeated simple',simple(odd(marks(1,89)[1])),marks(1,89)[1])
    kill('G full vs simple at odd k',sf([(3,3)]),simple([(3,3)]))
    kill('forget Nth powers',prod(p**(8-gcd(8,k)) for p,k in odd(3**8)),3**7)
    kill('pole duplicate height',F(1,8),F(1,4))
    kill('lost half-mark first order',ordp(13**16-4,3),1)
    kill('unramified discarded sign',corr(2,2),0)
    for k in range(1,257):
        for d in (2,4,8,16,32):
            assert int(whole(d,k))==(k+d-1)//d
            assert (d//2*whole(d,k)).denominator==1
            assert 0<=corr(d,k)<=k-1
        assert 0<=7*k-8+gcd(8,k)<=8*(k-1)
    for n in range(2,15):
        m=2**(n+1)
        for nu in (5,7,9,13,41):
            z=F(nu); D=F(0)
            for i in range(2,n+1):
                e=2**(i-2); j=e*(z+6)
                assert j.denominator==1 and int(j)%2
                D+=F(2*e+1,2*e)
                z=(z+6)/2
            D+=F(2*m+3,m)
            assert m*D==(n+2)*m-1 and m*z/4==3*m//2+nu-6
    print('adversarial pairs',len(bad))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selftest',action='store_true',required=True)
    parser.parse_args()
    prepare()
    split(); prime_grid(); arch_tests()
    quartic_certificate(); lifts(); mutations()
    counts(); november(); collision(); transfer(); gp_fields(); delayed()
    print('PASS: finite arithmetic and mutation controls, not an asymptotic proof')


if __name__=='__main__':
    main()
