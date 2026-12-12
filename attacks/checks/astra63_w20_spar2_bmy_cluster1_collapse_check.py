"""Wave 20 lane 2, round 2: exact finite tests, not a proof of the hand arguments.

Supply --archive if running outside the repository. No imports of other checkers.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1, sha256
from io import BytesIO
from itertools import combinations, product
import json
from math import comb, factorial, gcd, prod
from pathlib import Path
import re
import tarfile

import sympy as sp


SEAL = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
TREE = '8c3d5478ea29beb686fda26c93088e09b2f1e045'
FREE_HASH = 'c00987fac5cfc7fc0154fe5b8d0c4bd341eec90ca1c0624fcae9a607d4f0369a'
PRINT_HASH = '09ef11b98b78fa5db327fb3d62a9d683a33385fc5baa41160a36551301747d46'
# Third column: representative in both registers, printed only, or neither.
ROWS = '''AbcInequalityFields 82 D
AbcInequalityRationals 46 P
AbcInequalityRelative 67 B
ArtinHolomorphy 57 B
BogomolovMiyaokaYau 320 B
BombieriLangConjecture 223 P
BombieriLangHeights 424 B
BombieriLangHypersurface 190 D
ClassGroupsAndFields 137 B
DedekindConjecture 22 D
EffectiveFaltings 119 D
EffectiveFaltingsCosets 428 P
EffectiveMordell 106 P
EffectiveMordellSharp 121 B
EffectiveRidout 50 D
EffectiveRoth 24 P
EffectiveShafarevich 99 P
EffectiveSubspace 72 B
ErdosSzemeredi 60 B
ExtendedRiemannHypothesis 8 B
FourTermEquation 34 B
FueterPolyaConjecture 279 D
FueterPolyaExplicit 16 D
HeightConjecture 303 B
LangSilvermanConjecture 376 B
MordellPlaneCurves 67 D
PolynomialValues 53 B
SerreUniformityQuestion 105 B
ShafarevichVarieties 240 B
SharpMordellConjecture 782 B
SkolemPositivity 201 D
SkolemProblem 172 D
SzpiroConjecture 188 D
SzpiroConjectureSharp 249 D
TorsionConjecture 85 B
UniformBombieriLang 99 B
UniformMordellCount 70 D
UniformMordellCountSharp 113 P
VojtaConjecture 384 B
ZilberPinkConjecture 310 B
ZilberPinkHeights 392 B'''
TABLE = {f: (int(i), mode) for f, i, mode in map(str.split, ROWS.splitlines())}
BMY, RAT, REL = 'BogomolovMiyaokaYau', 'AbcInequalityRationals', 'AbcInequalityRelative'
FIELDS, SZ, SH = 'AbcInequalityFields', 'SzpiroConjecture', 'SzpiroConjectureSharp'
SUB, LS, EM, EMS = 'EffectiveSubspace', 'LangSilvermanConjecture', 'EffectiveMordell', 'EffectiveMordellSharp'
PAIR = frozenset((EM, 'MordellPlaneCurves'))
# Literal projections from the Frontier 15 certificate. Last word is the conclusion.
COMMON = '''AbcInequalityFields AbcInequalityRationals SzpiroConjectureSharp
AbcInequalityRelative AbcInequalityFields
ArtinHolomorphy DedekindConjecture
BombieriLangConjecture EffectiveSubspace PolynomialValues FueterPolyaConjecture
BombieriLangHeights EffectiveSubspace PolynomialValues UniformBombieriLang FueterPolyaConjecture
EffectiveFaltingsCosets EffectiveFaltings
EffectiveMordell MordellPlaneCurves
EffectiveSubspace EffectiveRidout
EffectiveSubspace FueterPolyaExplicit
EffectiveSubspace SkolemPositivity
EffectiveSubspace SkolemProblem
EffectiveSubspace PolynomialValues VojtaConjecture FueterPolyaConjecture
MordellPlaneCurves EffectiveMordell
SzpiroConjectureSharp SzpiroConjecture
UniformBombieriLang UniformMordellCount
UniformMordellCountSharp UniformMordellCount'''
PRINT = 'BombieriLangConjecture BombieriLangHeights BombieriLangHypersurface'
FREE = '''AbcInequalityFields AbcInequalityRationals
AbcInequalityFields AbcInequalityRationals SzpiroConjecture
AbcInequalityRationals HeightConjecture SzpiroConjecture
AbcInequalityRationals SharpMordellConjecture SzpiroConjecture
BombieriLangConjecture UniformMordellCountSharp
BombieriLangHeights BombieriLangConjecture
BombieriLangHeights BombieriLangHypersurface
BombieriLangHeights EffectiveShafarevich
BombieriLangHeights UniformMordellCount
BombieriLangHeights UniformMordellCount UniformMordellCountSharp
BombieriLangHypersurface UniformMordellCountSharp
EffectiveFaltings EffectiveMordell
EffectiveMordellSharp EffectiveMordell
EffectiveRidout EffectiveRoth
EffectiveShafarevich EffectiveMordell
FourTermEquation FueterPolyaExplicit
FueterPolyaConjecture FueterPolyaExplicit
HeightConjecture AbcInequalityRationals
HeightConjecture EffectiveShafarevich
ShafarevichVarieties EffectiveShafarevich
SharpMordellConjecture AbcInequalityRationals
SkolemPositivity SkolemProblem
SzpiroConjecture AbcInequalityRationals
UniformMordellCount VojtaConjecture UniformMordellCountSharp
VojtaConjecture AbcInequalityRationals
VojtaConjecture EffectiveFaltings
VojtaConjecture EffectiveFaltingsCosets
VojtaConjecture EffectiveMordell
VojtaConjecture EffectiveRidout
VojtaConjecture EffectiveShafarevich
VojtaConjecture FueterPolyaExplicit
VojtaConjecture UniformMordellCount'''
GUARD = {
    FIELDS: {47: 'logarithmicRadical x + log', 57: '∀ d n', 68: 'factorial ^ 160',
             76: '∀ (t : ℕ) (F : Type)', 78: 'Real.log (finrank ℚ F)', 85: 'InequalityFixedDegree'},
    REL: {26: 'finrank k F = r', 28: 'finrank ℚ k', 46: 'E : ℕ', 57: '2 ^ 13 * (t + 2)'},
    RAT: {40: 'tower 3 (12 * n + 90)'},
    BMY: {158: 'def IsStable', 160: 'basicOpen', 247: 'def tau', 280: 'finrank ℚ F ≤ d',
          283: 'detDegree C\' 2 ξ₂ s₂ t₂ / finrank F E', 287: '(tau C l + ε)',
          313: 'Computable A', 314: 'A (g, d, n)'},
    SZ: {179: 'Computable₂', 184: 'integerConstant'}, SH: {128: 'logTameCond', 239: 'GeneralisedSzpiro',
        246: 'faltingsHeightInt', 247: 'tamagawaProduct'},
    LS: {337: 'Real.log (Ideal.absNorm w.asIdeal)', 339: 'Eventually', 340: 'relFaltingsHeight',
         341: 'IsProper', 353: '^ ack 32 A.dim', 355: 'Generates {P}', 371: 'Over A (B * t)'},
    EMS: {101: '^ 2 ^ 55', 105: '^ 2 ^ 420', 119: 'Siegel'},
    SUB: {51: '2 ^', 65: 'leftHandSide', 66: 'singleBound', 68: '4 ^ r * (r + 1) ^ 2'},
    'VojtaConjecture': {312: 'Data.exceptional', 343: 'logRoot F + (B + weilTerm', 345: '(1 + logRoot F)'},
}


class Failure(Exception):
    pass


def require(ok, message):
    if not ok:
        raise Failure(message)


def obj(kind, blob):
    return sha1(kind + b' ' + str(len(blob)).encode() + b'\0' + blob).digest()


def literals(docs):
    require(set(docs) == TABLE.keys() and len(TABLE) == 41, 'member identities')
    for f, (n, _) in TABLE.items():
        lines = docs[f].splitlines()
        require([i + 1 for i, s in enumerate(lines) if s.startswith('def Statement ')] == [n], f+' wrapper')
        require(lines[n-1].startswith('def Statement : Prop :=') and
                'theorem statement : Statement := sorry' in lines[n:], f+' statement-only')
        for i, part in GUARD.get(f, {}).items():
            require(part in lines[i-1], f+' line '+str(i)+' '+part)


def archive(raw):
    require(len(raw) == 346624 and sha256(raw).hexdigest() == SEAL, 'archive seal')
    members = {}
    with tarfile.open(fileobj=BytesIO(raw), mode='r:') as tf:
        for m in tf:
            if m.isdir() and m.name == 'statements_only':
                continue
            hit = re.fullmatch(r'statements_only/([a-zA-Z0-9]+)\.lean', m.name)
            require(hit and m.isfile() and hit[1] not in members, 'tar layout')
            members[hit[1]] = tf.extractfile(m).read()
    tree = b''.join(b'100644 '+n.encode()+b'.lean\0'+obj(b'blob',x) for n,x in sorted(members.items()))
    require(obj(b'tree',tree).hex() == TREE and sum(map(len,members.values())) == 314896 and
            sum(x.count(b'\n') for x in members.values()) == 7424, 'tree and census')
    docs = {k:x.decode() for k,x in members.items()}
    literals(docs)
    return docs


def rules(text):
    return {(frozenset(r[:-1]),r[-1]) for r in map(str.split,text.splitlines())}


def digest(edges):
    return sha256(json.dumps(sorted([sorted(x),y] for x,y in edges),separators=(',',':')).encode()).hexdigest()


def close(seed, edges):
    s = set(seed)
    while True:
        news = {y for x,y in edges if x <= s} - s
        if not news:
            return s
        s.update(news)


def components(nodes,edges):
    arcs = {(frozenset({x}),y) for xs,y in edges for x in xs}
    reach = {f:close({f},arcs) for f in nodes}
    return {frozenset(x for x in reach[f] if f in reach[x]) for f in nodes}


def graph(free, extra=None, remove=None, pair=True):
    nodes = set(TABLE)
    base = rules(COMMON) | rules(FREE if free else PRINT)
    require(digest(base) == (FREE_HASH if free else PRINT_HASH), 'Frontier 15 projection')
    edges = set(base)
    if free:
        edges.update((frozenset({BMY}),x) for x in (SZ,SH,RAT))
    if extra:
        edges.add((frozenset({BMY}),extra))
    if remove:
        edges = {(x,y) for x,y in edges if y != remove}
    require(all(x and x <= nodes and y in nodes for x,y in edges), 'graph endpoints')
    reps = {f for f,(_,code) in TABLE.items() if code == 'B' or (not free and code == 'P')}
    blocks = {PAIR if not free and f == EM and pair else frozenset({f}) for f in reps}
    require(sum(map(len,blocks)) == len(set().union(*blocks)), 'disjoint')
    require(all(not close(nodes-x,edges)&x for x in blocks), 'mandatory complement')
    require(close(reps, edges) == nodes, 'constructive upper')
    require(close({BMY},edges) == ({BMY,RAT,SZ,SH} if free else {BMY}), 'BMY closure')
    require((len(edges),len(components(nodes,edges)),len(blocks)) ==
            ((51,37,21) if free else (17,40,28)), 'gates, SCCs and basis')
    return digest(edges)


def price(mark,k):
    def rho(t):
        return 3*t if 3*t <= 1 else 2-1/(3*t)
    if mark == '1':
        return rho(Q(3,2*k))
    e = 6//gcd(6,k)
    return 2-Q(2,e)+rho(Q(6,e*k))/e


def bmy_local(modulus=4, scale=2, fee=2, mass=2, exponents=(2,0,0)):
    require(sum(exponents)-1 == 1 and -1-((-6-6-4)-(-3-2)) == 10, 'determinant frame')
    require((3*2-2*1)*mass == 8, 'parameter-two change of measure')
    for k in range(1,1201):
        for mark,weight in (('0',Q(1,18)),('1',Q(2,9))):
            cost = price(mark,k)
            require(weight*gcd(k,modulus) <= 2-cost <= weight*k, 'loss sandwich')
            if k in {1,2,4}:
                require(2-cost == weight*k,'exact small contact')
        e = 2//gcd(k,2)
        u = Q(1,18)
        proposed = fee*(1-Q(1,e))+(2-u*gcd(e*k//2,4))/e
        true_fee = 2*(1-Q(1,e))+(2-u*gcd(e*k//2,4))/e
        require(true_fee <= proposed <= 2-u*gcd(k,4)/scale,'different and lift')
    for p in (2,3):
        for e in range(2,256):
            t,j = e,0
            while t%p == 0:
                j,t=j+1,t//p
            require(e-1+e*j < e*(1+(e.bit_length()-1)), 'wild envelope')


def maps(four=4,sign=-1):
    r,z = sp.symbols('r z'); i=sp.I
    a=sign*(r-1)**2/(4*r); b=1-((r-i)/(r+i))**four
    require(sp.cancel(1-a-(r+1)**2/(4*r)) == 0, 'left map')
    require(sp.cancel(b-8*i*r*(r*r-1)/(r+i)**4) == 0, 'right map')
    require(sp.discriminant(r*r+(4*z-2)*r+1,r) == sp.expand(16*z*(z-1)), 'branch divisor')
    require(sp.cancel(sp.diff(b,r)+8*i*(r-i)**3/(r+i)**5) == 0, 'ramification of B')
    require(sp.expand((r-1)*(r+1)*r*(r-i)*(r+i)) == r**5-r,'finite marks')


def tower(extra_fee=2, miss=False, left_degree=2, steps=24):
    # (mark, contact, protected) -> number of geometric points on the normalized tower.
    marks = Counter({(x,1,True):1 for x in ('0','1','inf')})
    m=l=1; genus=R=0
    C,u,v,w = Q(5,3),Q(1,18),Q(2,9),Q(1,18)
    for n in range(1,steps+1):
        new=Counter(); odd=outside=0
        for (mark,k,pro),number in marks.items():
            branches = 2 if mark=='inf' else gcd(2,k)
            if branches == 1:
                odd += number
                if not pro:
                    outside += number
            kk = k if mark=='inf' else k//branches
            new['0',kk,pro] += number*branches
        new['1',4,False] += l; new['inf',4,False] += l
        require(odd%2 == 0, 'degree-two ramification parity')
        R=2*R+(0 if miss else outside); genus=2*genus-1+odd//2
        m*=left_degree; l*=4; marks=new
        protected=sum(x for (_,_,p),x in marks.items() if p)
        require(protected == 4 == m+2-2*genus+R, 'left RH')
        require((R>0) == (n>=4),'delayed branch outside initial marks')
        require(sum(marks.values()) == l+2-2*genus,'right RH')
        require(all(sum(k*x for (s,k,_),x in marks.items() if s==a) == l for a in ('0','1','inf')), 'fibre degrees')
        extras=extra_fee*R+sum(price(s,k)*x for (s,k,p),x in marks.items() if not p)
        C,u,v,w=2*C-2+2*v+2*w,u/2,u/2,u
        require((Q(5,3)*l-extras)/m == C == 2-u-v-w == 2-Q(2,9*m), 'sharp degree ledger')
        require(2/C == Q(9*m,9*m-1) and (u,v,w)==(Q(1,18*m),)*2+(Q(1,9*m),), 'tower constants')
    return m,l,genus,R


def slack(scale=16,cap=24,sz=40,ratio=896):
    for t in (*range(101),1000,10000):
        n=1+t.bit_length(); m=2**n
        D=cap*m*7; P=10000*(100+D+1); b=scale*(t+1)*P**(n+3)
        require(D>=4*6*m*7 and b>0 and P**(n+3)*16*(t+1)<=b, 'degree and epsilon budget')
        a=Q(P**(n+3),b); C=2-Q(2,9*m)
        require(C-a>1 and (2+a)/(C-a)<=1+Q(1,t+1),'free ABC conversion')
        eps=Q(1,36*t+sz+1)
        require(6*(1+eps)/(1-5*eps) == 6+Q(1,t+1),'Szpiro index')
    require(ratio>=max(16*56,28**2), 'split averaging constant')
    for k in (4,8,16,32,64,128,256):
        W=1+k*k; d0=Q(1,2)+1+k
        require(W<=7*(k+W) and W>k*d0/2 and W/k>k,'scalar field obstruction')
    for k in range(1,81):
        require(all((a+1)**k <= (2*k)**k*2**a for a in range(3*k+1)), 'small Tamagawa primes')


def geometry(vwt=2,hwt=4,base=2,extra=1,log=True):
    # Vary actual differential operators, vertical contamination and trivialization.
    u,v,w,z,t = sp.symbols('u v w z t')
    s=sp.Matrix([[1,u,v,w,u**2+v**2]])
    def deriv(x):
        return lambda row: row.diff(x)
    def hess(row,V,A,B):
        U=(A,B); init=row.col_join(V(row)).col_join(A(row)).col_join(B(row))
        return sp.Matrix(2,2,lambda i,j:sp.expand(init.col_join(U[i](U[j](row))).det(method='domain-ge')))
    h0=hess(s,deriv(w),deriv(u),deriv(v))
    require(h0==2*sp.eye(2),'Gauss-rank-two graph')
    # A nonconstant frame and scaling tested via exact jet evaluation, not finite differences.
    V=lambda row:(u+2)*row.diff(w)
    A=lambda row:2*row.diff(u)+v*row.diff(v)+w*row.diff(w)
    B=lambda row:row.diff(u)+3*row.diff(v)+(u-v)*row.diff(w)
    f=u+v+w+1; rows=f*s
    for x0 in ((1,2,3),(2,-1,1),(-1,4,1)):
        pt=dict(zip((u,v,w),x0))
        J=sp.Matrix.vstack(rows,V(rows),A(rows),B(rows)).subs(pt)
        J2=sp.Matrix(2,2,lambda i,j:J.col_join((A,B)[i]((A,B)[j](rows)).subs(pt)).det())
        target=4*f.subs(pt)**10*(u.subs(pt)+2)**vwt*(6-v.subs(pt))**hwt
        require(J2.det()==target and hwt-vwt==base,'adapted jet character')
    hor=hess(s, lambda r:w*r.diff(w),deriv(u),deriv(v)).det()
    ver=hess(s,deriv(w),lambda r:u*r.diff(u),deriv(v)).det()
    cross=hess(s.subs({u:z,v:z*t}),deriv(w),lambda r:z*r.diff(z),lambda r:t*r.diff(t)).det()
    require(hor==4*w**2 and ver==4*u**4 and sp.expand(cross)==4*z**8*t**4,'horizontal, vertical and crossing orders')
    mat=sp.Matrix([[1,1],[0,1]]) if log else sp.Matrix([[z,z*t],[0,z*t]])
    require(mat.det()==1,'base log subbundle')
    # Blowup of a 2-fold or 3-fold centre and reduced-log branch prices.
    for c in range(1,8):
        for k in range(c+1):
            require((c-1)+extra-k==c-k>=0,'SNC blowup cost')
    for e in range(1,49):
        require(e-1+extra-e==0,'log ramification')


def spaces():
    # F_2^5, bit k represents vector k, coordinates 0..1 span the fixed kernel.
    todo=[frozenset([0])]; seen=set(todo)
    for U in todo:
        for x in set(range(32))-U:
            larger=U|frozenset(y^x for y in U)
            if larger not in seen:
                todo.append(larger); seen.add(larger)
    return [(sum(1<<x for x in U),sum(1<<x for x in {z>>2 for z in U})) for U in todo]


def incidence(rows,miss_line=False):
    def dim(mask):
        return mask.bit_count().bit_length()-1
    require(Counter(dim(x) for x,_ in rows)=={0:1,1:31,2:155,3:155,4:31,5:1},'subspaces')
    M=15; tests=0
    for Mp,W in rows:
        if dim(Mp)!=2 or Mp==M:
            continue
        L=Mp&M
        require(dim(L)+dim(W)==2,'projection rank')
        for U,Ubar in rows:
            rhs=dim(Ubar&W)+(0 if miss_line else dim(U&L))
            require(dim(U&Mp)<=rhs,'incidence competitor')
            if dim(U&Mp)>=dim(U&M):
                require(dim(U&M)<=rhs,'competing lost directions')
            tests+=1
    return tests


def macaulay(degree=7,grid=33,combos=8,normcap=36864,cofactor=True):
    require(grid>2**5 and combos>=8 and cofactor,'avoidance and leading coefficient')
    # At Y=1 and U=0 the deformed leading rows must biject to all monomials.
    cols=Counter()
    for indices in combinations(range(degree+5),5):
        cuts=(-1,*indices,degree+5); powers=tuple(b-a-1 for a,b in zip(cuts,cuts[1:]))
        require(max(powers)>=2,'Macaulay coverage')
        j=next(i for i,k in enumerate(powers) if k>=2)
        base=tuple(k-2*(i==j) for i,k in enumerate(powers))
        cols[tuple(k+2*(i==j) for i,k in enumerate(base))]+=1
    s=comb(12,5)
    require(len(cols)==s==792 and set(cols.values())=={1}, 'deformed determinant leading term')
    # exp(1) > sum_{i=0}^6 1/i!. No floating-point logarithms.
    low=sum(Q(1,factorial(i)) for i in range(7))
    require(normcap==4**5*6**2 and 4*combos*s < normcap and
            (24**combos*(1+combos*(grid-1)*20*36)*s)**s < low**normcap, 'joint normal height')
    require(24**9*factorial(9)<low**normcap,'rank-nine minor bound')
    # Small analogue with a nonreduced isolated origin and a component at infinity:
    # Q1=x^2, Q2=y*X0. Substitute y=Y X0-U x; use T*Xj^2 perturbations.
    x,a,Y,U,T=sp.symbols('x a Y U T'); y=Y*a-U*x
    quad=[y*a+T*y**2,(1+T)*x**2]
    polys=[sp.Poly(sp.expand(form*m),a,x) for form in quad for m in (a,x)]
    mat=sp.Matrix([[f.coeff_monomial(a**j*x**(3-j)) for j in range(4)] for f in polys])
    det=sp.Poly(mat.det(),T); coeff=next(c for c in reversed(det.all_coeffs()) if c!=0)
    require(sp.expand(coeff)==Y**2,'isolated affine solution multiplicity')
    return s


def tail(cyclic=True,partial=1,pay=True,ncap=True):
    states=0
    for a,b,c in product(range(11),repeat=3):
        if a+b+c>10: continue
        vals=(a,b,c); total=sum(vals)
        for ds in product(*(range(i+1) for i in vals)):
            b0=[vals[i]-ds[i]+ds[(i+1)%3] for i in range(3)]
            costs=[total-vals[i]+ds[i]-(ds[(i+1)%3] if cyclic else 0) for i in range(3)]
            require(sum(costs)==2*total and min(costs)==total-max(b0),'cyclic balance')
            require(3*min(costs)<=2*total and (len(set(b0))==1)==(3*min(costs)==2*total),'minimax equality')
            states+=1
    for j in range(9,300):
        a=Q(1,16*j); d=a/32
        require(Q(2,3)+a/8+a/2+d-partial*a<Q(2,3)-a/32 and Q(1,8*j)==2*a,'partial-block margin')
    tests=0
    for M in range(2,90):
        omega=len(sp.factorint(M))
        for e in range(1,11):
            for width in (1,M//2,M):
                low=width*(e+1)
                counts=Counter(pow(x,e,M) for x in range(low,low+width) if gcd(x,M)==1)
                require(max(counts.values(),default=0)<=(2*e)**omega,'interval unit roots')
                tests+=1
    for beta,gamma in product([Q(1,4),Q(1,10),Q(1,20)],repeat=2):
        K=int(sp.ceiling(100/(beta*gamma))); xi=gamma/(100*K); delta=xi/16
        b=Q(2,3)+xi+2*delta
        require(b-gamma/(4*K)<Q(2,3)-xi/4 and b-gamma/2+2/(beta*K)<Q(2,3)-xi/4,'two block envelopes')
    us=(7,11,13,77,91,143); counts=Counter(prod(pair) for pair in combinations(us,2))
    require(counts[1001]==3 and counts[1001]<=(2**3 if pay else 1),'composite collision')
    for n in (2,3,4):
        products=Counter(prod(p) for p in combinations(us,n))
        require(all(v<=n**sum(sp.factorint(x).values()) for x,v in products.items()), 'multiplicity budget')
    require(ncap and (7*143==11*91==13*77),'subset cap')
    return states,tests


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--archive',type=Path)
    ap.add_argument('--selftest',action='store_true')
    args=ap.parse_args()
    path=args.archive or Path(__file__).resolve().parents[1]/'wave-15r/statements_only.tar'
    raw=path.read_bytes(); docs=archive(raw)
    print('Archive: 41 statement wrappers, 7424 lines, tree', TREE)
    free,printed=graph(True),graph(False)
    require(free=='1b5ecf2100d5a27236648bf3a2eea4d71b80c70c28edf66d1849ee3a451decd4','updated projection')
    print('AND gates / SCC / minimum: free 51/37/21',free,'printed 17/40/28',printed)
    maps(); bmy_local(); slack(); print('BMY: 1200 contacts, 24 towers; last (left,right,genus,extra)',tower())
    geometry(); rows=spaces(); print('Geometry: jet and log characters;',incidence(rows),'incidences;',macaulay(),'Macaulay rows')
    print('Tail: cyclic profiles / unit-root intervals',tail())
    if not args.selftest: return
    attacks={
        'archive':lambda:archive(raw[:-1]),
        'missing file':lambda:literals({n:t for n,t in docs.items() if n!=REL}),
        'wrong receiver':lambda:literals({**docs, SUB:docs[LS]}),
        'relative from absolute':lambda:graph(True,extra=REL),
        'fields log degree lost':lambda:graph(True,extra=FIELDS),
        'all dimensions from elliptic':lambda:graph(True,extra=LS),
        'moving Mordell from a family':lambda:graph(True,extra=EMS),
        'all ranks from five':lambda:graph(True,extra=SUB),
        'free to printed':lambda:graph(False,extra=RAT),
        'ordinary Mordell singleton':lambda:graph(False,pair=False),
        'orphan Dedekind':lambda:graph(True,remove='DedekindConjecture'),
        'left sign':lambda:maps(sign=1), 'right degree':lambda:maps(four=3),
        'lost tame different':lambda:bmy_local(fee=1), 'no halving':lambda:bmy_local(scale=1),
        'wrong gcd':lambda:bmy_local(modulus=8), 'wrong frame':lambda:bmy_local(exponents=(2,1,0)),
        'wrong norm parameter':lambda:bmy_local(mass=1),
        'missing extra different':lambda:tower(extra_fee=0), 'only protected branches':lambda:tower(miss=True),
        'no degree growth':lambda:tower(left_degree=1), 'undersized epsilon budget':lambda:slack(scale=8),
        'degree cap':lambda:slack(cap=12),'Szpiro shift':lambda:slack(sz=39),
        'discard nonsplit factor':lambda:slack(ratio=784), 'Hessian fibre weight':lambda:geometry(vwt=1),
        'Hessian transverse weight':lambda:geometry(hwt=3), 'missing base term':lambda:geometry(base=0),
        'blowup undercharge':lambda:geometry(extra=0), 'ordinary not log':lambda:geometry(log=False),
        'common line omitted':lambda:incidence(rows,True), 'wrong Macaulay degree':lambda:macaulay(degree=6),
        'grid undersized':lambda:macaulay(grid=32), 'rank four budget':lambda:macaulay(normcap=6400),
        'omit next-leg credit':lambda:tail(cyclic=False),'omit no digits':lambda:tail(partial=0),
        'composite injectivity':lambda:tail(pay=False),
    }
    for name,mutant in attacks.items():
        try: mutant()
        except Failure: continue
        raise Failure('surviving mutation: '+name)
    print('PASS:',len(attacks),'/',len(attacks),'mutations rejected; exact finite checks only')


if __name__=='__main__':
    main()
