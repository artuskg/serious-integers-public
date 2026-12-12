#!/usr/bin/env python3
"""Wave 20, spar 2. Offline exact finite certificates. No proof assistant.
uv run --offline --with sympy python3 -B attacks/wave-20/astra63_w20_spar2_moduli_transport_and_rw_check.py --selftest
"""
import argparse
import hashlib
import io
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import ceil, comb, factorial, gcd
from pathlib import Path
import tarfile
import sympy as S

ROOT=Path(__file__).resolve().parents[2]


def check(v,label):
    if not v:
        raise AssertionError(label)


def zero(expr,label):
    check(S.cancel(expr)==0,label)


def archive():
    raw=(ROOT/'attacks/wave-15r/statements_only.tar').read_bytes()
    check(len(raw)==346624 and hashlib.sha256(raw).hexdigest()==
          'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8','archive pin')
    anchors={'EffectiveMordellSharp':[(26,'SuperellipticCondition'),(64,'HasLargeHeight'),(73,'Superelliptic'),
              (79,'SmoothPlane'),(101,'2 ^ 55'),(103,'Mordell'),(105,'2 ^ 420')],
             'AbcInequalityFields':[(47,'logarithmicRadical'),(68,'^ 160'),(78,'2 ^ 13')],
             'VojtaConjecture':[(22,'Bounded'),(312,'exceptional'),(343,'logRoot F'),(385,'vojtaExplicit')],
             'BogomolovMiyaokaYau':[(158,'IsStable'),(171,'GlobalSections'),(222,'IsThick')],
             'ArtinHolomorphy':[(27,'inertiaInvariants'),(34,'IsEulerFactor')]}
    with tarfile.open(fileobj=io.BytesIO(raw)) as f:
        check(sum(m.isfile() for m in f)==41,'file count')
        for name,span in anchors.items():
            rows=f.extractfile('statements_only/'+name+'.lean').read().decode().splitlines()
            for i,a in span:
                check(a in rows[i-1],name+':'+str(i))
    print('archive pin OK, 41 files,',sum(map(len,anchors.values())),'line anchors')


def transport(bad=0):
    X,l,t,w=S.symbols('X l t w')
    f=X*(X-1)*(X-l)
    P=3*X**4-4*(1+l)*X**3+6*l*X**2-l*l+bad
    zero(4*f*(3*X-(1+l))-S.diff(f,X)**2-P,'duplication fixed abscissae')
    zero(S.discriminant(P,X)+2**8*3**3*l**4*(l-1)**4,'equianharmonic discriminant')
    a,b,c,d,e=S.Poly(P,X).all_coeffs()
    zero(12*a*e-3*b*d+c**2,'quartic invariant I')
    # Four roots including infinity: 0,1,t,infinity and infinity plus the three cube roots of -1.
    def I(g):
        a,b,c,d,e=[S.expand(g).coeff(X,i) for i in range(4,-1,-1)]
        return 12*a*e-3*b*d+c*c
    zero(I(X*(X-1)*(X-t))-(t*t-t+1),'cross ratio')
    zero(I(X**3+1),'fixed elliptic branch')
    # Identity for moving the fourth root to the other orientation.
    zero((1-t)**2-(1-t)+1-(t*t-t+1),'swap orientation')
    # Isogenies from y^2=t^3+A t^2+B t, then the translated branch pair.
    for A,B,scale,shift,k in [(6,-3,4,1,1),(0,4,4,0,0)]:
        x=(t+A+B/t)/scale-shift
        y2=(1-B/t**2)**2*(t**3+A*t**2+B*t)/64
        zero(y2-(x**3+1 if k else x**3-x),'degree-two isogeny')
        h=S.symbols('h')
        rel=(h*h-A)**2-4*B
        g=S.expand(((w*w+h)**2-A)**2-4*B-rel)
        zero(g-w**2*(w**2+2*h)*(w**4+2*h*w*w+2*h*h-2*A),'small quartic')
    # Smooth plane receiver F=Y^4-X^3 Z-Z^4: affine Jacobian and derivative at infinity.
    Z=S.symbols('Z'); G=w**4-X**3*Z-Z**4
    check(S.groebner([g.subs(Z,1) for g in (G,G.diff(X),G.diff(w))],X,w).contains(S.Integer(1)), 'smooth affine')
    check(G.diff(Z).subs({X:1,Z:0,w:0})==-1,'smooth infinity')
    check(2*9*2*4==144 and 2*9*2*4*2==288,'degrees')
    check(2*4==8 and 2*4*2==16,'four fixed labels')
    check(2**420>8*(200+12*2**55) and 5**8>5*4**8,'height budget')
    for n in range(5,101):
        check(24*2*2*2*288*factorial(n)<=2**18*factorial(n),'degree constant')
        check((2**18*factorial(n)).bit_length()<=4*n*n,'log degree envelope')
    print('equianharmonic roots, normalizations, degree 8/144 and 16/288, quartic and budget OK')


def fermat(wrong=False):
    t=S.symbols('t'); a=2*t+1; b=5*t+1
    P,Q0,D=2*a*b,a*a-b*b,a*a+b*b
    zero(P**2+Q0**2-D**2,'Pythagorean line')
    h=a*b*(a-b)*(a+b)*D
    check(S.degree(h,t)==6 and S.discriminant(h,t)!=0,'squarefree sieve input')
    for n in range(4,81):
        g=gcd(n,2) if not wrong else 1
        costs=[Q(n-gcd(n,v),n*v) for v in range(2,4*n+1,2)]
        check(max(costs)==Q(n-g,2*n),'tame mask slope')
        check(3*max(costs)>Q(n-3,n),'triangle absorption obstruction')
    check(Q(1,3)+Q(1,4)+Q(1,12)==Q(2,3) and 1-Q(4,3)*Q(2,3)==Q(1,9),'abc margin')
    print('Fermat slopes n=4..80, degree-six squarefree sieve polynomial, abc margin OK')


# Full ternary tree. Each level j is totally wild over its predecessor (index 3^j).
def divceil(a,b):
    return (a+b-1)//b


def length_block(E,j,k):
    # Taylor order n=1..k-1 over ONE vertex field, before restriction of scalars.
    return [(k-n)*E-max(0,(k-2*n)*E+divceil((n%3)*j,3)) for n in range(1,k)]


def spec(e,word,m,k,wrong=False):
    out=[]
    for h,J in enumerate(word):
        q=3**h
        check(0<J<=e*q and J%3,'admissibility')
        for L in length_block(m*q*e,m*J,k):
            check(L>=0,'length')
            out.extend([(L+i)//q for i in range(q)] if not wrong else [L//q]*q)
    return tuple(sorted(a for a in out if a))


def repeat_block(e,w,m,k):
    # Predict all degrees from only the quadratic products at m,2m, and ranks.
    r=(3**len(w)-1)//2; out=[]
    for n in range(1,k):
        d=min(n,k-n); i=n%3 if 2*n<=k else 0
        if not i:
            out.extend([d*m*e]*r);continue
        b=spec(e,w,i*m,2); out.extend([a+(d-i)*m*e for a in (0,)*(r-len(b))+b])
    return tuple(sorted(x for x in out if x))


def decoder(e,d,m,T):
    a=sorted(m*e-x for x in T); groups=[]
    for x in a:
        if not groups or x-groups[-1][-1]>1:
            groups.append([])
        groups[-1].append(x)
    g=sorted(groups,key=len)
    check([len(x) for x in g]==[3**j for j in range(d)],'separate defect blocks')
    return tuple(3*sum(x)//m for x in g)


def swan(word):
    # tower different via transitivity; subtract the codimension of invariants
    d=0
    for j in word:
        d=3*d+2*(j+1)
    return d+1-3**len(word)


def slopes(word):
    v=[]
    for i,J in enumerate(word):
        u=Q(J)
        for h in reversed(word[:i]):
            u=min(u,h)+max(Q(0),u-h)/3
        v.append(u)
    return Counter({t:3**sum(x<=t for x in v)-3**sum(x<t for x in v) for t in v})


def forest(e,words,m,k):
    return tuple(sorted(t for w in words for t in spec(e,w,m,k)))


def tree_tests():
    n=0
    for e in range(1,25):
        seen={}
        for C,J in product(range(1,e+1),range(1,3*e+1)):
            if not (C%3 and J%3): continue
            w=(C,J); T=spec(e,w,5,2)
            check(T not in seen,'tame quintic injectivity');seen[T]=w
            check(decoder(e,2,28,spec(e,w,28,2))==w,'large tame inverse')
            if e<=9:
                for k in range(2,11):
                    check(spec(e,w,1,k)==repeat_block(e,w,1,k),'degree reduction')
            n+=1
    for e in (1,2):
        for w in product(*[[v for v in range(1,3**i*e+1) if v%3] for i in range(4)]):
            check(decoder(e,4,244,spec(e,w,244,2))==w,'depth-four inverse')
            check(sum(a*b for a,b in slopes(w).items())==swan(w),'Herbrand versus different')
    for a,b in [((1,5),(2,4)),((1,1,5),(1,2,4))]:
        for m in (1,2,4):
            check(spec(2,a,m,2)==spec(2,b,m,2),'small probe collision')
        check(spec(2,a,5,2)!=spec(2,b,5,2),'quintic separation')
    for M in (1,2,4,8,16,32,64):
        q=1; d=2
        while 3*q<4*M: q*=3;d+=1
        a=(1,)*(d-2)+(1,5);b=(1,)*(d-2)+(2,4)
        for m in range(1,M+1):
            if m%3:
                for k in (2,3,4,7):
                    check(spec(2,a,m,k)==spec(2,b,m,k),'depth beats bounded probes')
        check(swan(a)!=swan(b),'different Swan')
    A=((1,13),(4,22));B=((1,22),(4,13))
    for m in range(1,34):
        if m%3:
            for k in range(2,17):
                check(forest(12,A,m,k)==forest(12,B,m,k),'two-orbit swap')
    for f,Ds in ((A,(5,10)),(B,(8,7))):
        for (C,J),D in zip(f,Ds):
            check(3*D-2*C==J and D%3 and C<D,'mixed extension')
            check(slopes((C,J))==Counter({C:2,D:6}),'orbit jumps')
        check(sum(map(swan,f))==100,'two orbit sum')
    # Unequal subtree sizes: even the conductor total changes.
    X=((1,13),(4,));Y=((4,13),(1,))
    for m in range(1,34):
        if m%3:
            for k in range(2,17):
                check(forest(12,X,m,k)==forest(12,Y,m,k),'unequal-depth swap')
    check(tuple(sum(map(swan,f)) for f in (X,Y))==(40,52),'different total in same tree')
    check([tuple(sorted(2*m-t for t in spec(2,(1,5),m,2))) for m in (1,2,4)]==
          [(0,1,1,1),(1,1,1,2),(2,2,2,3)],'depth-two defect table')
    print('all-probe forest collision: Swan 40 vs 52, Artin 50 vs 62')
    print('ternary:',n,'quintic inverses; depth, degree and forest tests OK; swap slopes 5,10 vs 8,7')


def ordp(n,p):
    if not n: return 10**6
    h=0
    while n%p==0:
        n//=p;h+=1
    return h


def smith(M,E,precision=32):
    """Elementary lengths over pi^E=3 via exact quotients mod 3^precision.
    Each pivot remains visible; shifts lower the certified precision, never guess a zero.
    """
    def order(x):
        return min(i+E*ordp(a,3) for i,a in enumerate(x))
    def mul(a,b):
        c=[0]*E
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:
                        if i+j>=E: c[i+j-E]+=3*x*y
                        else: c[i+j]+=x*y
        return c
    M=[list(row) for row in M]
    off=0; out=[]
    while M:
        d,i,j=min((order(x),i,j) for i,row in enumerate(M) for j,x in enumerate(row))
        check(d<precision*E,'invisible pivot')
        if d:
            precision-=divceil(d,E)
            check(precision>0,'insufficient Smith precision')
            def shift(x):
                y=[]
                for i in range(E):
                    q,j0=divmod(i+d,E); r,c=divmod(x[j0],3**q)
                    check(c==0,'nonintegral pivot shift'); y.append(r%(3**precision))
                return y
            M=[[shift(x) for x in row] for row in M]
            off+=d
        out.append(off); top=M.pop(i); pivot=top.pop(j)
        check(order(pivot)==0,'unit after shift')
        mod=3**precision
        for row in M:
            p=row.pop(j)
            for l,v in enumerate(row):
                row[l]=[(a-b)%mod for a,b in zip(mul(pivot,v),mul(p,top[l]))]
    return tuple(x for x in out if x)


def matrix(case,k,m,omit=False):
    # Columns: actual products q=pi^power Z^i H^a, not predicted elementary lengths.
    # Exact coefficients in Q[r]/(r^e-3)[z]/H via monic remainders; r=pi^m.
    from sympy.polys.rings import ring
    R,z,r=ring('z,r',S.QQ); e=12 if isinstance(case,tuple) else 6; E=e*m
    if e==6:
        if case=='A':
            C,J=1,10; gamma=r**5/3; v0=1+r**2; s=-r**4/3+z*r**5/3
        else:
            C,J=4,7; gamma=(r**2-r**4)/3; v0=1+r; s=-r**4/3-r*z*z+r**5/3
        H=z**3-r**4*z*z+(1+r*r)*z+gamma
    else:
        C,D=case; J=3*D-2*C; gamma=r**(e-C)/3; v0=r**(e-D)
        H=z**3+z+gamma
    def red(f): return f.rem([H,r**e-3])
    def weight(f):
        return min((Q(j)-Q(i*C,3)+e*(ordp(int(c.numerator),3)-ordp(int(c.denominator),3))
                    for (i,j),c in red(f).terms() if c),default=10**6)
    if e==12:
        # Solve for the best approximation over the centre by cancelling successive
        # negative digits, rather than taking the Herbrand prediction as input.
        s=R.zero
        for _ in range(24):
            v=weight(s**3+s+v0/3)
            if v>=0 or v.denominator!=1: break
            i=next(i for i in range(3) if (v+i*C)%3==0)
            a=int((v+i*C)/3); d0,j=divmod(a,e)
            step=(z**i*r**j)*R.domain(Q(3)**d0)
            trials=[red(s+step),red(s-step)]
            s=max(trials,key=lambda b:weight(b**3+b+v0/3))
            check(weight(s**3+s+v0/3)>v,'strict gain in approximation')
    s=red(s)
    check(weight(gamma)==-C and weight(H.diff(z))==0 and weight(s)==(-2 if e==6 else -Q(D,3)),'centre NP')
    check(weight(s**3+s+v0/3)==-Q(J,3),'inner approximation NP')
    def scalar(f,i,t):
        # coefficient of z^i times pi^t (reduced powers of r, no cancellation between slots).
        out=[0]*E
        for (a,j),c in f.terms():
            if a!=i or not c: continue
            q,b=divmod(j*m+t,E)
            v=Q(int(c.numerator),int(c.denominator))*Q(3)**q
            check(v.denominator==1,'nonintegral coordinate')
            out[b]+=int(v)
        return out
    # Truncated Taylor ring in T=Z-beta (unshifted). T^k contributes nothing on inner discs.
    def pol(*c): return list(c[:k])+[R.zero]*max(0,k-len(c))
    def mul(u,v):
        return [red(sum((u[i]*v[n-i] for i in range(n+1)),R.zero)) for n in range(k)]
    def powers(u,N):
        p=[pol(R.one)]
        for _ in range(N):p.append(mul(p[-1],u))
        return p
    Zpow=powers(pol(z,R.one),2*k)
    Hpow=powers(pol(R.zero,H.diff(z),3*z-(r**4 if e==6 else R.zero),R.one),k)
    Wpow=powers(pol(-9*s,R.one),2)
    Bpow=powers(pol(243*v0,R(81),R.zero,R.one),k//3)
    local=[mul(Wpow[n%3],Bpow[n//3]) for n in range(k)]
    def coordinates(power,i,a):
        out=[]
        # Low: reduction of q(beta+T) mod T^k in shifted monic digits.
        values=mul(Zpow[i],Hpow[a]); low=[R.zero]*k
        for n in reversed(range(k)):
            low[n]=values[n]
            for j in range(n):values[j]=red(values[j]-low[n]*local[n][j])
        for n,f in enumerate(low):
            cut=max(0,(k-2*n)*3*E+(0 if omit else divceil((n%3)*m*J,3)))
            for h in range(3):out.append(scalar(f,h,power-divceil(cut+h*m*C,3)))
        # High: ordinary H-adic digits of the same product.
        f=z**i; D=[R.zero]*(k+1)
        for n in range(a,k+k//3+1):
            f,d=f.div(H);f=f.rem([r**e-3]);d=d.rem([r**e-3])
            if n>=k:
                for h in range(3):
                    j=3*(n-k)+h
                    if j<=k:D[j]=d
                    else:check(not any(I==h and c for (I,_),c in d.terms()),'degree')
        check(not f,'high remainder')
        for j,d in enumerate(D):
            i0=j%3; cut=max(divceil(i0*m*C,3),(2*j-k)*E)
            out.append(scalar(d,i0,power-cut))
        return out
    first=[(E+divceil(i*m*C,3),i,0) for i in range(3)]+[(0,0,1),(E,1,1)]
    cols=[coordinates(*map(sum,zip(*p))) for p in combinations_with_replacement(first,k)]
    check(len(cols)==comb(k+4,4) and len(cols[0])==4*k+1,'matrix dimensions')
    got=smith(zip(*cols),E)
    check(got==spec(e,(C,J),m,k),'product versus spectrum')
    return got


def matrices():
    for m,k in [(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(4,2)]:
        a,b=[matrix(c,k,m) for c in 'AB']
        check((a==b)==(m<4 and (m,k)!=(2,4)),'old pair test')
        print('Smith index',m,'k',k, 'A', a,'B',b)
    for m,k in [(1,2),(1,3),(1,4),(2,2),(2,4)]:
        cols={q:matrix(q,k,m) for q in [(1,5),(4,10),(1,8),(4,7)]}
        check(sorted(cols[1,5]+cols[4,10])==sorted(cols[1,8]+cols[4,7]),'two true nine-leaf blocks')
        check(sorted(cols[1,5]+spec(12,(4,),m,k))==sorted(cols[4,7]+spec(12,(1,),m,k)),'nine plus three leaves')
    print('20 more nine-leaf Smith blocks over index-12 base, greedy inner approximants OK')
    for k in range(2,50):
        check(spec(6,(1,10),1,k)==spec(6,(4,7),1,k),'whole series sample')


def dyadic(change=0):
    z,t,w=S.symbols('z t w')
    f=4*(1+t)**3+t**3
    zero(5**2*f.subs(t,t/5)-(t**3+12*t*t+60*t+100),'second quotient')
    zero(S.expand(f.subs(t,1/t)*t**3)-(4*(t+1)**3+1),'first quotient')
    check(S.discriminant(f.subs(t,z**2),z)!=0,'genus two')
    P=3*t**4+48*t**3+360*t**2+1200*t+1200
    F=t**3+12*t*t+60*t+100
    check(ordp(int(16*(12**2-3*60)),2)==6 and ordp(int(16*S.discriminant(F,t)),2)==8,'potentially good')
    zero(4*F*(3*t+12)-F.diff(t)**2-P,'3-division polynomial')
    G=S.expand(P.subs(t,2*(w+1))/16); h=S.expand(F.subs(t,2*(w+1))/4)
    check(S.Poly(G,w).all_coeffs()==[3,36,180,414,342],'dyadic quartic')
    def val(p):
        r=S.Poly(S.rem(p,G,w),w)
        return min(i+4*ordp(int(a),2) for (i,),a in r.terms() if a)
    check(val(G.diff(w))==4 and val(h-(1+w**(3+change))**2)==7,'dyadic differents')
    def mul(A,B):
        a,b,c,d=A; p,q,r,s=B
        return ((a*p+b*r)%3,(a*q+b*s)%3,(c*p+d*r)%3,(c*q+d*s)%3)
    L={M for M in product(range(3),repeat=4) if (M[0]*M[3]-M[1]*M[2])%3==1}
    I=(1,0,0,1);J=(2,0,0,2)
    Q8={M for M in L if mul(M,M) in (I,J)}
    check(len(L)==24 and len(Q8)==8 and {A for A in L if mul(A,A)==I}=={I,J},'SL2 vs quaternion')
    check(all(mul(A,B) in Q8 for A,B in product(Q8,repeat=2)),'quaternion closure')
    for p in product(range(3),repeat=2):
        if p==(0,0):continue
        check(len({((a*p[0]+b*p[1])%3,(c*p[0]+d*p[1])%3) for a,b,c,d in Q8})==8,'free action')
    u=Q(4-3,3); v=u+(2*4+2-7-7*u)/4
    check((u,v)==(Q(1,3),Q(1,2)) and 2*v==1,'dyadic breaks')
    print('dyadic: projective different 4, vector different 10; last break',v,'; genus-two Swan 1 vs 4, Artin 3 vs 8')


def main():
    a=argparse.ArgumentParser();a.add_argument('--selftest',action='store_true'); args=a.parse_args()
    archive();transport();fermat();tree_tests();matrices();dyadic()
    if args.selftest:
        tests=[('wrong division quartic',lambda:transport(1)),('forget base ramification',lambda:fermat(True)),
               ('miss inner approximation',lambda:matrix('A',4,2,True)),
               ('no restriction rounding',lambda:check(spec(6,(1,10),1,2,True)==(4,5,5,5),'round')),
               ('false cubic separator',lambda:check(spec(6,(1,10),1,3)!=spec(6,(4,7),1,3),'pair')),
               ('false forest uniqueness',lambda:check(forest(12,[(1,13),(4,22)],8,4)!=forest(12,[(1,22),(4,13)],8,4),'forest')),
               ('wrong dyadic approximant',lambda:dyadic(1)),('truncated Smith pivot',lambda:smith([[[9,0]]],2,2))]
        for label,f in tests:
            try: f()
            except AssertionError: continue
            raise AssertionError('survived mutation: '+label)
        print('mutations rejected:',len(tests),', '.join(name for name,_ in tests))
    print('PASS: finite exact checks; general proofs in companion report')


if __name__=='__main__':main()
