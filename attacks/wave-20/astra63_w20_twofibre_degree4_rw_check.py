#!/usr/bin/env python3
"""Wave 20 Lane 3. Exact finite checks, not a proof assistant or a conjecture oracle.

Run: uv run --offline --with sympy python3 -B attacks/wave-20/astra63_w20_twofibre_degree4_rw_check.py --selftest
"""
import argparse
from collections import defaultdict, Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, comb, prod
from pathlib import Path
import io
import tarfile

import sympy as S

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / 'attacks/wave-15r/statements_only.tar'
SHA = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
INF = 10**8
x, z, a, u, s, p, w, t = S.symbols('x z a u s p w t')


def check(test, msg):
    if not test:
        raise AssertionError(msg)


def zero(value, msg):
    check(S.cancel(value) == 0, msg)


def source(data):
    check(len(data) == 346624 and sha256(data).hexdigest() == SHA, 'archive bytes')
    anchors = {
        'ErdosSzemeredi': {17:'def sums', 20:'def prods', 46:'A * C', 50:'max', 52:'tower 9', 54:'tower 9'},
        'UniformMordellCountSharp': {70:'GeometricallyIntegral', 91:'G (C.genus +', 108:'ack 11', 114:'Count ∧ Model'},
        'UniformBombieriLang': {42:'def Regular', 46:'def GeneralType', 88:'ack 23', 90:'Dominates', 92:'Irred', 95:'GeneralType', 100:'Count'},
        'EffectiveMordellSharp': {26:'SuperellipticCondition', 64:'HasLargeHeight', 73:'Superelliptic', 101:'2 ^ 55', 105:'2 ^ 420', 122:'AllDegrees'},
        'AbcInequalityFields': {47:'logarithmicRadical', 68:'^ 160', 78:'2 ^ 13', 84:'SharpInequalityFixedDegree'},
        'VojtaConjecture': {22:'def Bounded', 186:'truncatedCount', 312:'exceptional', 325:'truncatedCount', 343:'logRoot F', 359:'logRoot F', 386:'vojtaBothDegrees'}
    }
    with tarfile.open(fileobj=io.BytesIO(data)) as tf:
        files = [m for m in tf if m.isfile()]
        check(len(files) == len({m.name for m in files}) == 41, 'member count')
        for name, lines in anchors.items():
            text = tf.extractfile('statements_only/' + name + '.lean').read().decode().splitlines()
            for n, token in lines.items():
                check(token in text[n-1], f'{name}:{n}')
    print('archive: 346624 B, SHA-256 OK, 41 members,', sum(map(len, anchors.values())), 'line anchors')


def Q(s0, p0):
    return x*(x-s0)**2-4*p0


def common(b, c):
    return S.Poly(S.gcd(Q(*b), Q(*c)), x).degree()


def cubic(sign=1):
    zero(S.discriminant(Q(s,p), x)-sign*16*p*(s**3-27*p), 'cubic discriminant sign')
    zero(Q(3*a,a**3)-(x-a)**2*(x-4*a), 'nodal specialization')
    y = (s-x+w/x)/2
    zero(4*x*(x*y*(s-x-y)-p)-(x*Q(s,p)-w**2), 'ordered inverse')
    G = z**3+s**2*z**2+8*s*p*z+16*p**2
    zero(G.subs(z,-4*p/x)-16*p**2*Q(s,p)/x**3, 'elliptic model')
    zero((16*s*(s**3-24*p))**3/(16*S.discriminant(G,z)) -
         s**3*(s**3-24*p)**3/(p**3*(s**3-27*p)), 'j invariant')
    examples = [((1,1),(1,2),0), ((0,F(1,4)),(2,F(1,4)),1),
                ((13,36),(7,9),2), ((13,36),(13,36),3)]
    for b,c,r in examples:
        check(common(b,c) == r, 'common branch roots')
        for i,j in (b,c):
            check(j and i**3 != 27*j, 'bad example')
    for r in range(3):
        check(2*(4-r)-2 == -8+2*(7-r), 'normalization genus')
    # Pairwise different branch words need not be independent for four labels.
    # (i,j,i+j), (i+j,k,i+j+k), (j,k,j+k), (i,j+k,i+j+k).
    words = [(1,3),(4,8),(3,8),(1,11)]
    M = Counter()
    for i,j in words:
        b,c = i*i+i*j+j*j, F((i*j*(i+j))**2,4)
        roots = (i*i,j*j,(i+j)**2)
        zero(Q(b,c)-prod(x-r for r in roots), 'three branch roots')
        M.update((0,*roots))
    check(len(M) == 7 and all(v%2 == 0 for v in M.values()), 'dependent cover')
    # Transverse dual parabolas, and a rational off-boundary locus at five anchors.
    zero(S.discriminant(x*(s-x)**2-z*(s-z)**2,s) - 4*x*z*(x-z)**2, 'dual crossing')
    check(set(i*(13-i)**2 for i in (1,9,16)) == {144}, 'first branch group')
    check(set(i*(13-i)**2 for i in (0,13)) == {0}, 'zero sector')
    # Take a different nonzero level, with three distinct nonzero roots.
    check(S.discriminant(Q(13,1),x) != 0 and common((13,36),(13,1)) == 0, 'second group')


def surface(shift=2):
    # Plane of (x,t), two bidegree (3,4) branches. The pole pairs must be disjoint.
    branches=[]
    for j,v,w0 in [(2,t,1),(4,t+shift,t+3)]:
        N=v**2+w0**2; D=v*w0
        check(S.gcd(v,w0)==1 and j not in (1,3), 'moving parameter')
        H=S.expand(D**2*(x*(x-j)**2-(1-j)**2)+N**2)
        check(S.degree(H,x)==3 and S.degree(H,t)==4, 'branch bidegree')
        zero(H.subs(x,1)-N**2, 'rational section')
        check({F((1-j)**2),F((1-j)**2-4)}.isdisjoint({0,F(4*j**3,27)}), 'critical values')
        branches.append(H)
    R=S.Poly(S.resultant(*branches,x),t)
    check(R.degree()==24 and R.is_sqf and S.gcd(R.as_expr(),t*(t+shift)*(t+3))==1,'24 transverse intersections')
    print('moving j surface: horizontal branch (6,8); 24 transverse crossings, x=1 section')


def moments(k, target):
    check(F(2)+F(1,k) == target, 'star exponent')
    check(F(1)+F(1,4*k) <= F(9,8), 'balanced shrunken-set conversion')
    check(1-F(1,5*k+1) >= F(10,11), 'one anchored slot')
    loss=1-F(1,4*k+2)
    check(loss >= F(9,10) and 2+(2*loss-1)/k==2+4*(1-loss), 'simultaneous anchors')
    check(1+2*F(k+1,2*k+1)==4-2*loss, 'separate aspect ratios')


def simultaneous(wrong=False):
    # On the same additive row, switch from a high energy product to a ratio.
    A={1,2,3,4,6,8,9,12,16,18,24,32,36,48}
    B={60-v for v in A}; C={3*v for v in A}
    sums=Counter(x+b for x in A for b in B)
    s0=max(sums,key=sums.get); U={x for x in A if s0-x in B}
    pairs=Counter(x*c for x in U for c in C)
    ratios=Counter(F(c,x) for x in U for c in C)
    check(sum(n*n for n in pairs.values())==sum(n*n for n in ratios.values()), 'energy')
    q=max(pairs,key=pairs.get) if wrong else max(ratios,key=ratios.get)
    X={-x for x in U if q*x in C}; a=len(A)
    check(len(X)*len(pairs)>=len(U)*len(C), 'ratio versus product anchoring')
    check(len(X)*len(sums)*len(pairs)>=a*len(B)*len(C), 'two ratios')
    check(all(s0+x in B and -q*x in C for x in X), 'same row')
    check(1-F(1,4*2+2)==F(9,10), 'simultaneous loss')


def incidence():
    cubic(); surface(); simultaneous()
    A = tuple(i for i in range(-5,8) if i)
    X = defaultdict(set)
    for v in A:
        good = 0
        for b,c in combinations_with_replacement(A,2):
            S0,P0 = v+b+c,v*b*c
            if S0**3 == 27*P0:
                continue
            check(v*v*(b-c)**2 == v*(v*(v-S0)**2-4*P0), 'incidence')
            X[v].add((S0,P0)); good += 1
        check(good == len(X[v]) and good >= len(A)*(len(A)+1)//2-3*len(A), 'degree')
    freq = Counter(k for row in X.values() for k in combinations(sorted(row),2))
    check(sum(freq.values()) == sum(comb(len(row),2) for row in X.values()), 'two stars')
    for k in range(2,65):
        moments(k,F(2*k+1,k))
    check(1-F(1,5*2+1) == F(10,11), 'anchored loss')
    check(1-F(1,12) == F(11,12), 'plain loss')
    check((79-60*F(6,1139))/59 == F(4,3)+F(6,1139)/18 == F(1519,1139), 'benchmark')
    check(F(9,8)<F(5,4)<F(4,3)<F(1519,1139)<F(3,2), 'balance ordering')
    # Exact abstract matching model. Fix the two high coefficients, interpolate the rest.
    q=7
    blocks = defaultdict(set)
    n = 0
    for T in combinations(range(q),3):
        r = sum(T)%q; d = sum(i*j for i,j in combinations(T,2))%q
        for V in product(range(q), repeat=3):
            f = [0,0,0,r,d]
            for i,v in zip(T,V):
                j,k = (t0 for t0 in T if t0!=i)
                lam = (v-r*i**3-d*i**4)*pow((i-j)*(i-k),-1,q)%q
                for m,c in enumerate([j*k,-j-k,1]):
                    f[m]=(f[m]+lam*c)%q
            for i,v in zip(T,V):
                check(sum(c*i**m for m,c in enumerate(f))%q == v, 'quartic interpolation')
            block=blocks[tuple(f)]
            check(block.isdisjoint(zip(T,V)), 'matching'); block.update(zip(T,V)); n+=1
    check(n==comb(q,3)*q**3 and len(blocks)<=q**5, 'model size')
    seen=set()
    for block in blocks.values():
        for five in combinations(sorted(block),5):
            check(five not in seen, 'five common points'); seen.add(five)
    print('fibres: r=0..3, dependent four-cover, star algebra k=2..64; matching triples',n,'blocks',len(blocks))


def j4(points):
    def det(b,c):
        return 1 if b is None else (-1 if c is None else b-c)
    js = set()
    for b,c,d,e in permutations(points):
        m = F(det(b,d)*det(c,e),det(b,e)*det(c,d))
        js.add(256*(1-m+m*m)**3/(m*m*(1-m)**2))
    check(len(js)==1, 'j independent of ordering')
    return js.pop()


def pencil(n,k):
    # Enumerate all inertia partitions of n, allow only indices dividing k.
    defects=set()
    for length in range(1,n):
        for row in combinations_with_replacement(range(1,n+1),length):
            if sum(row)==n and all(k%i==0 for i in row):
                defects.add(n-length)
    return {row for m in range(1,1+(2*k+2)//(k-1))
            for row in combinations_with_replacement(sorted(defects),m) if sum(row)==2*n+2}


def transport(mult=3):
    J = S.Matrix(4,4,lambda i,j: S.sign(j-i))
    check(J.det()==1, 'star unimodular')
    mats=[]
    for i in range(4):
        N = S.eye(4)[:,i]*J[i,:]; U=S.eye(4)+2*N
        check(U.T*J*U==J and N*N==S.zeros(4), 'monodromy'); mats.append(U-S.eye(4))
    check(S.Matrix.hstack(*mats).rank()==4, 'span of images')
    budgets = [(n,k,g) for n,k,g in product(range(1,5),range(2,5),range(2,6)) if k*(g-1)<n]
    check(budgets==[(3,2,2),(4,2,2),(4,3,2)], 'RH cases')
    check(not pencil(3,2) and not pencil(4,3) and pencil(4,2)=={(2,)*5,(1,1,2,2,2,2)}, 'trace profiles')
    A = (0,1,2,3,None)
    js = [j4([d for d in A if c!=d]) for c in A]
    check(js == [1728,F(21952,9),F(21952,9),1728,F(35152,9)], 'omitted j values')
    patterns = Counter()
    for row in product((1,2,3),repeat=5):
        if row[0]^row[1]^row[2]^row[3]^row[4]:
            continue
        counts=Counter(row)
        check(sorted(counts.values())==[1,1,3], 'parity multiplicities')
        patterns[tuple(i for i,t0 in enumerate(row) if counts[t0]==1)] += 1
    check(len(patterns)==10 and set(patterns.values())=={6}, 'marked codes')
    check([c for c in patterns if all(js[i]==1728 for i in c)]==[(0,3)], 'unique CM pair')
    G = mult*(u**2-1)*(2*u**2+1)*(u**2+2)
    X = 3*u**2/(u**2-1)
    for i,r in ((1,u),(2,S.Integer(1))):
        zero((X-i)**3-(X-i)-G*r**2/(u**2-1)**4, 'fixed CM morphism')
        zero(X.diff(u)*(u**2-1)**2/(2*r)+3*u**(i-1), 'two differentials')
    quartic = (u**2-1)*w**2-3*(2*u**2+1)*(u**2+2)
    zero(quartic.subs(w**2,G/(u**2-1)**2), 'quartic receiver')
    check(S.Poly(quartic,u,w).total_degree()==4 and S.discriminant(G,u)!=0, 'fixed model')
    zero(S.discriminant(prod(x-i for i in range(4))*(x-a),x)-144*prod((a-i)**2 for i in range(4)), 'moving discriminant')
    print('transport: 3 RH cases, two profiles, 60 codes / 10 marks; sextic and quartic OK')


def odd(q):
    return {int(r) for r,m in S.factorint(abs(q.numerator*q.denominator)).items() if r>3 and m%2}


def height_arithmetic(anchors=5):
    cols=[(1,0),(1,1),(1,1),(0,1),(1,1)]
    counts=Counter(); denominator=False
    for i,j in product(range(-12,23),range(1,6)):
        X=F(i,j)
        if X in range(4):
            continue
        f=prod(X-k for k in range(4))
        for y in (F(1),F(3,7),f):
            A=X-y*y/f
            if A in range(4):
                continue
            L=odd(f/(X-3)); R=odd(f/X)
            check(L|R==odd((X-A)*(X.denominator if anchors==5 else 1)), 'odd union with denominator')
            for r in L|R:
                b=4 if X.denominator%r==0 else X.numerator*pow(X.denominator,-1,r)%r
                check(b in range(5) and (int(r in L),int(r in R))==cols[b], 'local column')
                if A.denominator%r:
                    check(b<4 and (A.numerator-b*A.denominator)%r==0, 'integral collision')
                else:
                    denominator=True
                counts[b]+=1
    check(denominator and len(counts)==5, 'coverage: all five anchors and denominators')
    b=z*(x-z)*(x-2*z); c=x*(x-3*z)*(2*x-3*z); q=x*x-3*x*z+3*z*z
    zero(27*b*b+c*c-4*q**3, 'abc identity')
    check(24*35**2 <= 175**2 and F(1,16)**2 + F(1,16) + F(1,16) < F(15,32)**2, 'height constants')
    check(6-F(13,12)*F(11,2)==F(1,24) and 6-F(12,11)*F(11,2)==0, 'absorption')
    # 2^420 > 4*(2*2^55 + 10), and (5/4)^4>2. No giant powers constructed.
    check(2**420>4*(2*2**55+10) and 5**4 > 2*4**4, 'printed slack')
    print('height: odd hits by anchor 0,1,2,3,infinity', [counts[i] for i in range(5)], 'abc/degree slack OK')


# Exact multiplication in Q[theta]/(theta^E-base), base=3 or -3.
# These are dense subfields of the local fields, not finite precision expansions.
pi = S.Symbol('pi')


def v3(n):
    if not n:
        return INF
    k=0
    while n%3==0:
        n//=3; k+=1
    return k


class DVR:
    def __init__(self,E,base=3):
        self.E=E
        self.base=base

    def coeffs(self,expr):
        v=[F(0)]*self.E
        for term in S.Add.make_args(S.expand(expr)):
            b,power=term.as_coeff_exponent(pi)
            if not b:
                continue
            check(b.is_Rational and power.is_Integer, 'Laurent coefficient')
            q,r=divmod(int(power),self.E)
            v[r]+=F(int(b.p),int(b.q))*F(self.base)**q
        return tuple(v)

    def ord(self,A):
        return min((i+self.E*(v3(b.numerator)-v3(b.denominator)) for i,b in enumerate(A) if b),default=INF)

    def integral(self,expr):
        A=self.coeffs(expr)
        check(all(c.denominator==1 for c in A),'matrix is not integral')
        return tuple(int(c) for c in A)

    def mul(self,A,B):
        v=[0]*self.E
        for i,b in enumerate(A):
            if b:
                for j,c in enumerate(B):
                    if c:
                        k=i+j
                        if k>=self.E:
                            v[k-self.E]+=b*c*self.base
                        else:
                            v[k]+=b*c
        return tuple(v)

    def smith(self,M):
        # Minimum-valuation pivot. Keep the numerator of the Schur complement,
        # recording the accumulated scalar valuation instead of dividing.
        A=[[self.integral(entry) for entry in row] for row in M]
        lengths=[]; shift=0
        while A:
            val,i,j=min((self.ord(c),i,j) for i,row in enumerate(A) for j,c in enumerate(row))
            check(val < INF and val >= shift, 'rank/integrality')
            lengths.append(val-shift)
            pivot=A.pop(i); b=pivot.pop(j)
            for row in A:
                lead=row.pop(j)
                for k,entry in enumerate(row):
                    row[k]=tuple(c-d for c,d in zip(self.mul(b,entry),self.mul(lead,pivot[k])))
            shift+=val
        check(lengths==sorted(lengths),'DVR elimination')
        return tuple(k for k in lengths if k)


def divH(expr,H):
    # Monic division in Z; coefficients can be Laurent polynomials in pi.
    f=S.Poly(S.expand(expr),z,domain='EX')
    d,r=f.div(S.Poly(H,z,domain='EX'))
    return d.as_expr(),r.as_expr()


def predicted(e,C,J,m):
    h=ceil(F(m*J,3)); r=ceil(F(m*C,3))
    return tuple(sorted(i for i in [m*e-r]+[m*e-(h+j)//3 for j in range(3)] if i))


def invert(h):
    return (3*h-1)//2 if h else 0


def decode32(e,lengths):
    defects=sorted(32*e-i for i in lengths)
    lone=[v for i,v in enumerate(defects) if all(abs(v-w)>1 for j,w in enumerate(defects) if j!=i)]
    check(len(lone)==1,'separated large probe')
    r=lone[0]
    return 3*r//32, 3*(sum(defects)-r)//32


def decode4(e,lengths,restrict=True):
    # Remove each putative centre. Positive ceil(4*j/3) is 2 or 3 mod 4.
    defects=sorted(4*e-i for i in lengths)
    possible=set()
    for i,r in enumerate(defects):
        others=defects[:i]+defects[i+1:]
        l=sum(others)
        C=3*r//4; J=3*l//4
        if not (0<C<=e and C%3 and 0<=J<=3*e and (J==0 or J%3)):
            continue
        if restrict and J>C and (J-C)%3:
            continue
        if r!=(4*C+2)//3 or l!=(4*J+2)//3 or max(others)-min(others)>1:
            continue
        possible.add((C,J))
    check(len(possible)==1,'quartic inverse needs the compositum restriction')
    return possible.pop()


def compute(case,m,sign=1,wrong=False):
    # m tame totally ramified probe, sign chooses a uniformizer relation.
    # Q cases: e=1, theta^m=sign*3. A,B: e=6, rho=sign*theta^m, rho^6=3.
    if case.startswith('Q'):
        e=1; R=DVR(m,sign*3); c=S.Integer(0)
        H=z**3+z+S.Rational(1,3)
        U,V,lam={'Q0':(1,1,1),'Q0b':(1,4,1),'Q1':(-1,1,1),'Q1b':(2,-1,-1)}[case]
        guess=lam*z
    else:
        e=6; R=DVR(m*e); rho=sign*pi**m
        c=-rho**(-2)
        U=1
        if case=='A':
            Vc=1+rho**4+rho**5; V=1+rho**2
            guess=c+z/rho
        else:
            Vc=1+rho**2; V=1+rho
            guess=c-rho*z**2+1/rho
        H=S.expand((z+c)**3+z+c+Vc/3)
    # Newton polygon at the centre and at the proposed inner approximant.
    def weight(expr,j=0):
        poly=S.Poly(expr,z,domain='EX')
        return min((F(R.ord(R.coeffs(b)),m)-F(k*j,3) for (k,),b in poly.terms()),default=INF)
    C=-weight(H.subs(z,0))
    check(C.denominator==1 and C>0 and C%3 and C<=e,'centre NP')
    C=int(C)
    check(weight(H.diff(z),C)==0 and weight(S.expand(H).coeff(z,2))>=0, 'centre unit linear term')
    check(weight(guess,C)==-F(e,3),'approximation valuation')
    Finner=(t**3+U*t+S.sympify(V)/3)
    residual=divH(Finner.subs(t,guess),H)[1]
    jump=max(0,-3*weight(residual,C))
    check(int(jump)==jump and (not jump or jump%3), 'inner NP')
    J=int(jump)
    check((C,J)=={'Q0':(1,0),'Q0b':(1,0),'Q1':(1,1),'Q1b':(1,1),'A':(1,10),'B':(4,7)}[case], 'computed breaks')
    # L1 products against a triangular basis of L2 in the generic product span.
    A=[ceil(F(i*m*C,3)) for i in range(3)]
    h=ceil(F(m*J,3)) if not wrong else 0
    B=[ceil(F(h+i*m*C,3)) for i in range(3)]
    L1=[3*pi**A[i]*z**i for i in range(3)]+[H,3*z*H]
    def coords(expr):
        q,q0=divH(expr,H); q2,q1=divH(q,H)
        q0+=divH(9*guess*H.diff(z)*q1,H)[1]
        out=[]
        for Q0,D in [(q0,[9*pi**i for i in A]),(q1,[pi**i for i in B]),(q2,[1,pi**A[1],9])]:
            g=S.Poly(Q0,z,domain='EX')
            check(g.degree()<=2,'H expansion')
            out.extend(g.nth(i)/D[i] for i in range(3))
        return out
    cols=[coords(f*g) for f,g in combinations_with_replacement(L1,2)]
    check(len(cols)==15 and len(cols[0])==9,'saturation rank')
    actual=R.smith(list(zip(*cols)))
    check(actual==predicted(e,C,J,m), 'actual multiplication Smith spectrum')
    return actual


def wild():
    for case in ['Q0','Q0b','Q1','Q1b','A','B']:
        ground=compute(case,1); quad=compute(case,2)
        check(compute(case,2,-1)==quad, 'second ramified quadratic')
        print('Smith',case,'base',ground,'quadratic (both)',quad)
    check(predicted(6,1,10,2)==predicted(6,4,7,2)==(9,10,10,11),'collision')
    first=compute('A',4); second=compute('B',4)
    check(first!=second,'quartic separator')
    print('quartic separator',first,second)
    n=n4=0
    for e in range(1,49):
        for C in range(1,e+1):
            if not C%3:
                continue
            for J in range(3*e+1):
                if J and not J%3:
                    continue
                L=predicted(e,C,J,2)
                check(len(L)==4 and invert(8*e-ceil(F(2*C,3))-sum(L))==J,'fixed-centre inverse')
                check(decode32(e,predicted(e,C,J,32))==(C,J),'unlabelled inverse')
                if J<=C or (J-C)%3==0:
                    check(decode4(e,predicted(e,C,J,4))==(C,J),'quartic inverse')
                    n4+=1
                n+=1
    print('quartic inverse with necessary upper-break congruence:',n4)
    print('inverse tests on formal admissible triples (no realizability assertion):',n)


def complements():
    b,c,d = S.symbols('b c d')
    zero(S.discriminant((x-a-b*t)**2-4*(c+d*t)/x,t)-
         16*(b*d*x*x+(b*b*c-a*b*d)*x+d*d)/x**2, 'affine pencil')
    for h,k in product(range(3,51),range(2,33)):
        joint=2+F(h-2,k)
        check(1+(joint-2)/(2*(h-1))<F(5,4), 'hypothetical prefix barrier')
        check(1-F(h-2,(2*h-2)*k+2)>F(3,4), 'prefix asymmetric barrier')
        if h>=4:
            for v in (F(1,7), F(5,4)):
                entries=(v,-v)+(1,)*(h-4)+(k/v,-k/v)
                check(len(entries)==h and sum(entries)==h-4 and prod(entries)==k*k,'prefix sweep')
    # After an unramified step, an order-9 regular wild orbit has codimension
    # 8 of invariants, and codimension 6 upon restriction to the last C3.
    for C,J,D,sw in [(1,10,4,26),(4,7,5,38)]:
        check(J>C and J==3*D-2*C,'two breaks')
        disc=2*(J+1)+6*(C+1)
        check(8*C+F(6*(J-C),3)==disc-8==2*C+6*D==sw,'wild conductor')
    print('affine discriminant, prefix stress, Jacobian Swan sums 26/38 OK')


def controls():
    bad=[('archive byte',lambda:source(ARCHIVE.read_bytes()[:-1]+b'Z')),
         ('Carbon sign',lambda:cubic(-1)),('star loss',lambda:moments(3,F(5,2))),
         ('product instead of ratio',lambda:simultaneous(True)),
         ('CM constant',lambda:transport(1)),('drop infinity',lambda:height_arithmetic(4)),
         ('erase inner jump',lambda:compute('A',2,wrong=True)),
         ('false decoder uniqueness',lambda:check(predicted(6,1,10,2)!=predicted(6,4,7,2),'unique')),
         ('collide surface poles',lambda:surface(0)),
         ('drop compositum restriction',lambda:decode4(6,predicted(6,1,5,4),restrict=False))]
    for name,f in bad:
        try:
            f()
        except AssertionError:
            continue
        raise AssertionError('mutation survived: '+name)
    print('mutations rejected:',len(bad),', '.join(label for label,_ in bad))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selftest',action='store_true')
    args=parser.parse_args()
    source(ARCHIVE.read_bytes()); incidence(); transport(); height_arithmetic(); wild(); complements()
    if args.selftest:
        controls()
    print('PASS: exact finite checks; geometric arguments and implications are in the report')
