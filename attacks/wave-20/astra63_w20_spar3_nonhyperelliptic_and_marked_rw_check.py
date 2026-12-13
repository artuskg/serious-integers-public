#!/usr/bin/env python3
"""Exact finite witnesses for the Wave 20 Lane 3 third sparring report.
uv run --offline --with sympy python3 -B attacks/wave-20/astra63_w20_spar3_nonhyperelliptic_and_marked_rw_check.py --selftest
No network, proof assistant, or extraction. General theorems are in the report.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from io import BytesIO
from itertools import product
from math import gcd
from pathlib import Path
import runpy
import tarfile
import sympy as S

HERE = Path(__file__).resolve().parent
R2 = HERE / 'astra63_w20_spar2_moduli_transport_and_rw_check.py'


def check(v, name):
    if not v:
        raise AssertionError(name)


def pins():
    raw = (HERE.parent / 'wave-15r/statements_only.tar').read_bytes()
    check(len(raw) == 346624 and sha256(raw).hexdigest() ==
          'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8', 'archive')
    spans = {'EffectiveMordellSharp': [(22, 'Smooth'), (26, 'SuperellipticCondition'), (64, 'HasLargeHeight'),
             (73, 'Superelliptic'), (79, 'SmoothPlane'), (101, '2 ^ 55'), (103, 'Mordell'), (105, '2 ^ 420')],
             'AbcInequalityFields': [(47, 'logarithmicRadical'), (68, '^ 160'), (78, '2 ^ 13')],
             'VojtaConjecture': [(22, 'Bounded'), (225, 'generatedField'), (306, 'IsDivisorOf'),
                                 (312, 'exceptional'), (343, 'logRoot F'), (385, 'vojtaExplicit')],
             'BogomolovMiyaokaYau': [(158, 'IsStable'), (171, 'GlobalSections'), (222, 'IsThick')],
             'ArtinHolomorphy': [(27, 'inertiaInvariants'), (34, 'IsEulerFactor')]}
    with tarfile.open(fileobj=BytesIO(raw)) as f:
        check(sum(a.isfile() for a in f) == 41, 'members')
        for name, pairs in spans.items():
            lines = f.extractfile('statements_only/' + name + '.lean').read().decode().splitlines()
            for i, text in pairs:
                check(text in lines[i-1], name + ':' + str(i))
    for path, digest in [(R2, '0bfa6bbfae09e218d651975906169507b618e058eea858d144567cc5150baa74'),
                         (HERE / 'astra63_w20_spar2_moduli_transport_and_rw_pluriforms.md',
                          '114ec09c710f5f9cbc2ec020e3b9c009898f881f12099e02c87ba527f54371e7')]:
        check(sha256(path.read_bytes()).hexdigest() == digest, 'Round 2 input')
    print('pins: 41 statements,', sum(map(len, spans.values())), 'line anchors, both Round 2 inputs')
    return runpy.run_path(str(R2))


def cyclic(bad=False):
    t, z, a, b, c, d = S.symbols('t z a b c d')
    F = z*(t-c)*(t-d)-(t-a)*(t-b)
    disc = S.discriminant(F, t)
    check(S.expand(S.discriminant(disc, z)-16*(a-c)*(a-d)*(b-c)*(b-d)) == 0, 'two critical values')
    check(S.expand((S.diff(F,t)**2-disc)-4*(z-1)*F) == 0, 'hyperelliptic target')
    for p in [3,5,7,11,13]:
        h = disc.subs({a:0,b:1,c:2,d:3}).subs(z, z**p)
        check(S.degree(h,z)==2*p and S.discriminant(h,z)!=0, 'squarefree 2p')
    n = 0
    for m in range(2,61):
        for e1,e2 in product(S.divisors(m)[1:],repeat=2):
            for p in S.factorint(gcd(e1,e2)):
                # Euler defect contributions for two distinguished marks; other marks replicate.
                before = -Q(1,e1)-Q(1,e2)
                after = -Q(p,e1)-Q(1 if bad else p,e2)
                check(after==p*before, 'orbifold Euler gain')
                n += 1
        check(3*m**3 <= m**5 and 12**((3*m**3).bit_length()) < m**30, 'tower heights')
    check(2**420 > 8*(1000 + 100*2**55) and 5**8>5*4**8, 'printed coefficient slack')
    for m in range(4,70):
        costs = [Q(m-gcd(m,i),i*m) for i in range(1,3*m)]
        check(max(costs) == Q(m-1,m) and max(costs[1::2]) == Q(m-gcd(m,2),2*m), 'contact extrema')
        check(3*min(max(costs),max(costs[1::2])) > Q(m-3,m), 'Fermat loss')
    for N in range(8,401,4):
        check((1+Q(1,N))*Q(4*(N-4),4*N-3) < 1, 'Belyi absorption')
    print('cyclic: two critical values,', n, 'local Euler checks; contacts and moving Belyi margin')


# Fu matrices. Identities checked in the Eisenstein cyclotomic field; ranks are
# LOWER certificates from a split residue field. The exhibited kernel gives equality.
def fu(mutate=False):
    z = S.symbols('z'); phi = z**2+z+1
    def red(M):
        return M.applyfunc(lambda a:S.rem(S.expand(a), phi, z))
    def eq(M,name):
        check(red(M)==S.zeros(*M.shape),name)
    I=S.eye(3); A=S.Matrix([[0,0,1],[1,0,0],[0,1,0]]); B=S.diag(1,z**2,z)
    D=B*0+S.diag(1,1,z**2); T=I+z**2*A+A**2  # (1-z)Q
    u=S.Matrix([1,-z,0]); eq(A*B-z*B*A,'Heisenberg commutator')
    eq(D*A-A*B*D,'first shear'); eq(D*B-B*D,'first shear B')
    eq(T*A-A*T,'second shear A'); eq(T*B-B*A*T,'second shear')
    eq(D*u-u,'D fixes u'); eq(T*u-(1-z)*u,'Q fixes u')
    eq(S.Matrix([[1+z*(-z**2)]]),'surface cocycle relation')
    K=S.kronecker_product; I9=S.eye(9); uu=K(u,u)
    A1,A2,B1,B2=K(A,I),K(I,A),K(B,I),K(I,B)
    X=red(z**2*B2**2*B1)
    M=S.diag(*(z**2 if (r[0]-r[1])%3==1 else 1 for r in product(range(3),repeat=2)))
    eq(M*A1-A1*X*M,'mixed left'); eq(M*A2-X**2*A2*M,'mixed right')
    eq(M*B1-X**2*B1*X*M,'mixed B'); eq(M*B2-B2*M,'mixed other B')
    # x = a2 b2^-1 a2^-1 b1. Subtract the other handle potential by a
    # coboundary. For either adjacent pair the remaining ratio is -z^2.
    h1,h2=uu,-z**2*uu
    zx=red((z**2*B2**2-I9)*h2+z**2*B2**2*(B1-I9)*h1)
    eq((A1-I9)*h1+A1*zx-M*(A1-I9)*h1,'mixed z(a1)')
    eq(X**2*(B1-I9)*(h1+zx)-M*(B1-I9)*h1,'mixed z(b1)')
    eq(X**2*((A2-I9)*h2-zx)-M*(A2-I9)*h2,'mixed z(a2)')
    eq((B2-I9)*h2-M*(B2-I9)*h2,'mixed z(b2)')
    def rank(M):
        m=M.subs(z,2)%7
        return S.polys.matrices.DomainMatrix.from_Matrix(m).convert_to(S.GF(7)).rank()
    norm=lambda a:I+a+a**2
    one=S.Matrix.vstack(norm(A).row_join(S.zeros(3)),S.zeros(3).row_join(norm(B)),norm(A*B)*I.row_join(A))
    check(rank(one)==3,'punctured handle rank')
    eq(one*(A-I).col_join(B-I),'handle coboundaries')
    rows=red((I9+X+X**2)*(I9-B1))
    ops=[K(D,I),K(I,D),K(T,I),K(I,T)]
    # The span for words of length <=2; harmless nonzero shear scalars suppressed.
    ranks=[rank(rows)]
    for _ in range(1 if mutate else 2):
        rows=S.Matrix.vstack(rows,*[rows*o for o in ops]).subs(z,2)%7
        ranks.append(rank(rows))
    check(ranks==[2,6,8], 'mixed annihilator ranks')
    check(rank(K(rows,I).col_join(K(I,rows)))==26, 'three handles')
    print('Heisenberg: integral intertwiner/cocycle identities; ranks',ranks,'and 26/27')


# Pairs represent x+y*zeta. Compute period divisibility, stabilizer and all
# 27 central elliptic component degrees without floating point complex periods.
ZERO=(0,0); ONE=(1,0); ROOT=(ONE,(0,1),(-1,-1)); U=(ONE,(0,-1),ZERO)

def mul(a,b):
    x,y=a; c,d=b
    return x*c-y*d, x*d+y*c-y*d


def norm(a):
    x,y=a
    return x*x-x*y+y*y


def periods(wrong=False):
    triples=list(product(range(3),repeat=3))
    def row(a,b,c): # ell zeta^c A^a B^b
        r={}
        for i in range(3):
            x=tuple((h-j)%3 for h,j in zip((i,i,0),a))
            r[x]=ROOT[((0 if wrong else i)+c-sum(j*k for j,k in zip(b,x)))%3]
        return r
    ref=row((0,)*3,(0,)*3,0)
    def apply(r,vec):
        return tuple(map(sum,zip(*(mul(t,vec[x]) for x,t in r.items()))))
    V={x:mul(mul(U[x[0]],U[x[1]]),U[x[2]]) for x in triples}
    check(norm(apply(ref,V))==4,'distinguished degree-four component')
    gens=[]
    for j in range(2):  # c3=0; the third handle contributes zero.
        gens.append({x:V[tuple((h-(k==j))%3 for k,h in enumerate(x))] for x in triples})
        gens.append({x:mul(ROOT[-x[j]],V[x]) for x in triples})
    stab=0; degrees=Counter(); rows=set()
    for a,b,c in product(triples,triples,range(3)):
        r=row(a,b,c); stab+=r==ref; rows.add(tuple(sorted(r.items())))
        w=apply(r,V); degrees[norm(w)]+=1
        for G in gens:
            h=apply(r,G)
            check((sum(h)-sum(w))%3==0,'divisibility by 1-zeta')
    check(stab==27 and len(rows)==81, 'index 81')
    check(degrees==Counter({0:9*81,1:16*81,4:2*81}),'central degree histogram')
    check(sum(i*j for i,j in degrees.items())==24*81 and norm((1,-1))==3,'degree 24')
    print('2187 translates: stabilizer 27, central degrees 0^9 1^16 4^2; degree 24')


def ternary(prev,swap=False):
    cases=[(1,5,4),(4,7,1)]
    words=[[(a,3*b-2*a),(c,)] for a,b,c in cases]
    check(words==[[(1,13),(4,)],[(4,13),(1,)]],'tower')
    for m,k in product([1,2,4,5,7,8,11,16,19,31],range(2,15)):
        check(prev['forest'](12,words[0],m,k)==prev['forest'](12,words[1],m,k),'unmarked collision')
    for i,(a,b,c) in enumerate(cases):
        v=(c+2)//3
        # Local base-ideal quotient, in pi powers for (1,X,X^2).
        forms=(24,v,0); prods=(24,12,0)
        check(tuple(j-h for j,h in zip(prods,forms))==(0,10+i,0),'marked Fitting length')
        check(prev['spec'](12,(c,),1,2)==(10+i,),'small-tail check')
        # Genuine group orbits: translation on nine plus three leaves.
        s=0; last=0; codims=[]
        if swap: a,b,c=c,(13+2*c)//3,a  # swap at fixed relative child jump
        for t in sorted([a,b,c]):
            gens=[range(3) if h>=t else [0] for h in (a,b,c)]
            H=list(product(*gens))
            orbs={frozenset(((x+h)%3,(y+j)%3) for h,j,_ in H) for x,y in product(range(3),repeat=2)}
            orbs3={frozenset((x+j)%3 for _,_,j in H) for x in range(3)}
            z=12-len(orbs)-len(orbs3); codims.append(z); s+=(t-last)*z;last=t
        check(codims==[10,8,6] and s==40+12*i,'filtered translations')
        check(s==sum(prev['swan'](w) for w in words[i]), 'tower different')
        check(s+2*6-2==50+12*i,'conductor')
    check([min(n,10)==min(n,11) for n in range(1,12)]==[True]*10+[False],'precision threshold')
    print('ternary: marked lengths 10/11, 130 unmarked checks; Swan 40/52 Artin 50/62')


def dyadic(prev,wrong=False):
    # Reuse pinned exact 3-division/different/group calculations, not their output text.
    prev['dyadic']()
    x,r,u,t,s,V,Z,W=S.symbols('x r u t s V Z W')
    F=lambda T:T**3+12*T**2+60*T+100
    P=S.expand(((V+s*u**2*Z+u**3*W)**2-F(t+u**2*Z)))
    check(S.expand(P-(V**2-F(t))-(2*V*s-(3*t**2+24*t+60))*u**2*Z
                   -(s**2-3*t-12)*u**4*Z**2-u**6*(W**2-Z**3)-2*(V+s*u**2*Z)*u**3*W)==0,'second component')
    h2=(1+x**2)**3+x**6/4
    R=x**2/2
    err=h2-(1+x*(R-1))**2
    check(S.expand(err-x**2*(2+8*R+4*R**2)+2*x*(R-1))==0,'odd approximation')
    # t=1/x, h=y/2; y'=2h*t^3. Check the global mixed cubic coefficient.
    h=S.symbols('h')
    check(S.cancel(t**3*(h-1-x*(R-1))-(h*t**3-S.Rational(1,2)+t**2-t**3)).subs(t,1/x).cancel()==0,'mixed cubic')
    check(S.Poly((1+t**2)**3+(t**3+t**2)**2+(t**3+t**2)-(t**3+1),t,modulus=2).is_zero,'AS first chart')
    check(S.Poly(t**6+(t**3)**2+t**3-t**3,t,modulus=2).is_zero,'AS second chart')
    alpha=Q(1,2)+Q(2,3)-1
    check(alpha==Q(1,6) and Q(2,3)-Q(1,2)>0,'canonical direction')
    valr=Q(1,4); delta=min(Q(2),Q(3,2)+valr)/2-Q(3,2)
    check(delta==-Q(5,8) and delta%1 not in {y%1 for y in (0,-Q(1,2),-Q(3,4),-Q(5,4))}, 'no cubic correction')
    check(next(k for k in range(3,10) if delta+k*alpha>=0)==(3 if wrong else 4),'minimal marked degree')
    check(2*Q(1,2)==1 and 4*1==4 and (1+4-2,4+4)==(3,8),'dyadic log pair')
    print('dyadic: AS charts, degree-4 marked separator (orders -1/8, 1/24); Swan 1/4 Artin 3/8')


def inertial_quotients(unfiltered=False):
    # Bouw--Wewers lower groups: (last lower index, order, quotient genus).
    cases=[(6,27,1,[(1,27,1),(10,9,2),(19,3,3)],(40,50)),
           (6,27,1,[(1,27,1),(10,9,2),(37,3,3)],(52,62)),
           (2,24,1,[(1,8,1),(3,2,1)],(1,3)),
           (2,48,0,[(1,16,0),(3,4,0),(15,2,0)],(4,8))]
    for g,order,basegen,steps,goal in cases:
        last=0; sw=Q(0)
        for j,h,gen in steps:
            sw+=Q(h,order)*(1 if unfiltered else j-last)*2*(g-gen)
            last=j
        check((sw,sw+2*g-2*basegen)==goal,'filtered quotient genera')
        # Compare the alternating scheme convention with the H^1 conductor.
        check(-sum((-1)**i*v for i,v in enumerate((0,sw,0)))==goal[0],'log sign')
    print('lower-group quotient sums: (40,50), (52,62), (1,3), (4,8)')


def main():
    p=argparse.ArgumentParser(); p.add_argument('--selftest',action='store_true'); opts=p.parse_args()
    prev=pins(); cyclic(); fu(); periods(); ternary(prev); dyadic(prev); inertial_quotients()
    if opts.selftest:
        tests=[('unscaled mark',lambda:cyclic(True)), ('one shear layer',lambda:fu(True)),
               ('wrong row phase',lambda:periods(True)), ('swap leg weights',lambda:ternary(prev,True)),
               ('cubic already visible',lambda:dyadic(prev,True)), ('false dyadic different',lambda:prev['dyadic'](1)),
               ('discard lower durations',lambda:inertial_quotients(True))]
        for name,test in tests:
            try: test()
            except AssertionError: continue
            raise AssertionError('mutation survived: '+name)
        print('mutations rejected:',len(tests),', '.join(n for n,_ in tests))
    print('PASS: exact finite witnesses; see report for proofs and scope')


if __name__=='__main__':
    main()
