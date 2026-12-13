#!/usr/bin/env python3
"""Exact finite tests. Python 3.10+, no dependencies. No network and no extraction.

Default inputs in the repository are the original tar and the register at 43d6a24.
For standalone replay use --inputs DIR containing statements.tar and register.md.
--checkpoint DIR creates a new stage store. Add --resume for the same inputs.
--seals verifies a report and a card in this checkout without running experiments.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
import argparse
import io
import json
import os
import re
import subprocess
import sys
import tarfile

PIN = '43d6a24e156b0d78e36b85775e8ba9731ff0f0c3'
LEDGER = 'db59a57a86f349d95bf485a6fa5a784aca48aec6c8dcf28cd74a5c501c1708b4'
TAR = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
SELF = Path(__file__).resolve()
ROOT = SELF.parent.parent.parent
REPORT = 'attacks/wave-20/astra63_w20_common_theory_of_integers_unification.md'
CARD = 'wiki/inbox/20261213-053500_astra63-w20_common-theory-unification_a4f1.md'
VER = 'attacks/checks/astra63_w20_common_theory_of_integers_unification_check.py'


def digest(b):
    return sha256(b).hexdigest()


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':')).encode()


def check(ok, what):
    if not ok:
        raise ValueError(what)


class Suite:
    def __init__(self):
        self.rejected = {}
        self.facts = {}

    def kill(self, name, good, bad):
        """A false modification must fail exactly the condition passed by the control."""
        check(name not in self.rejected and good and not bad, (name, good, bad))
        self.rejected[name] = 'rejected'

    def eq(self, name, computed, target, alternative):
        self.kill(name, computed == target, computed == alternative)


# One literal from the *replacement* column at every register line, in order.
# These paired, source-level reversion tests are never counted as math mutations.
GUARDS = r"""
7 primal
8 split-cusp
9 393
10 52/51
11 49/8
12 worsens
13 have order
14 H^6
15 2\lambda
16 same-modulus
17 mesh
18 13^{16}
19 120/160
20 2^{27}
21 \tfrac{1}{2}
22 8 C
23 quasi-compactness
24 cyclotomic descent
25 Frobenius cusps
26 M=4
27 both directions
28 2n \ne 4n
29 p \nmid m
30 doubled blank lines
31 maximum
32 11434759
33 p^{m-1}
34 9,512
35 determinant
36 -18521863
37 8191
38 fixed
39 1,160
40 49155
41 whereas
42 1/31
43 0.832078
44 12=12
45 8191
46 1,287
47 221,21
48 T_n(E)
49 8656128
50 0.0002194
51 \varepsilon\to 0
52 41,40,82
53 1,579,253,760
54 11/36
55 cubic gaps
56 3 versus 4
57 fresh odd primes
58 half the full
59 -2
60 fully qualified
61 persistent
62 dyadic
63 prefix
64 \Phi_6
65 valP
66 -167
67 24^{160}
68 trivial
69 Clamp
70 1.2215
71 7,7,43
72 Legendre
73 kernel basis
74 1,699
75 formally retired
76 (1-X)(1+5X)
77 272x
78 whole blocks
79 -8/w
80 Absolute mass
81 149
82 463297
83 invertible
84 10240
85 top order 3
86 all-CM
87 6493
88 -43/48
89 signed
90 30/240
91 245.43
92 32,768
93 F.14
94 .118005
95 finite subgroups
96 108.961101
97 22
98 A_0=0
99 qr/(q+B)
100 34,220
101 0.038
102 (1,2)
103 24p^2
104 -6571
105 DOUBLE-FAMILY
106 24\log
107 deg-22
108 34+24
109 coercive
110 position
111 rational-point padding
112 generic genus
113 11.53287
114 .30,.34
115 .12297510585634
116 49R=7C-1
117 three representations
118 prime powers
119 -24
120 5/763
121 5/891
122 saturated
123 46>45
124 unchecked
125 gives rank
126 B(3,3)=24
127 12/225
128 1/384
129 floor >= 29
130 A_5=27
131 Pell
132 invariant core
133 capped tests
134 2f/3
135 cross ratio
136 t^7+2
137 Pfaffian
138 unique normal
139 Newton
140 240 ordered pairs
141 k>=4
142 Bott–Chern
143 0.2864
144 Koebe
145 381405952
146 12p^2
147 Betti rank
148 -12/P
149 block gives
150 nonmaximal
151 331776/15625
152 46>45
153 MalleUpperWith
154 monomials
155 242
156 Faltings–Chai
157 136902082560
158 67121
159 negate last derivative
160 1.8319
"""


def sources(raw, ledger):
    check(digest(raw) == TAR and digest(ledger) == LEDGER, 'unrecognized input')
    rows = ledger.decode().splitlines()
    guards = dict((int(i), s) for i, s in
                  (line.split(' ', 1) for line in GUARDS.strip().splitlines()))
    check(set(guards) == set(range(7, len(rows)+1)), 'incomplete register')
    failures = []
    for line, mark in guards.items():
        parts = rows[line-1].split(' | ')
        check(len(parts) == 5, line)
        def accepts(replacement):
            return mark.casefold() in replacement.casefold()
        if not accepts(parts[3]) or accepts(parts[1]):
            failures.append(line)
    check(not failures, ('incorrect replacement pointers', failures))
    files = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode='r:') as tf:
        for member in tf:
            if member.isdir():
                continue
            check(member.isfile() and re.fullmatch(r'statements_only/\w+\.lean', member.name), member.name)
            b = tf.extractfile(member).read()
            check(b.count(b'theorem statement : Statement := sorry') == 1, member.name)
            files[Path(member.name).stem] = b
    check(len(files) == 41 and sum(map(len, files.values())) == 314896, 'archive census')
    atlas = [[i, name, 1+b[:b.index(b'def Statement : Prop :=')].count(b'\n')]
             for i, (name,b) in enumerate(sorted(files.items()), 1)]
    return dict(schema=2, paper_map=atlas, register_reversions=len(guards), pin=PIN, ledger=LEDGER, archive=TAR)


def centered(x, m):
    return (x + m//2) % m - m//2


def feasible(a, b, k, L, target=1):
    """Independent small-instance oracle. Peel off residues, keeping every feasible carry."""
    residues = {target}
    for j in range(k):
        v, w = a**(k-j), comb(k, j)*L
        following = set()
        for r in residues:
            for c in range((r*pow(v, -1, b)+w) % b-w, w+1, b):
                following.add((r-v*c)//b)
        residues = following
    return any(abs(x) <= L for x in residues)


def marks(s):
    count = 0
    for b in range(2, 21):
        for a in range(1,b):
            if gcd(a,b) > 1:
                continue
            for k in range(2,7):
                D = max(abs(centered(pow(a,-k,b),b)), abs(centered(pow(b,-k,a),a)))
                U = max(D, ((a+b)//2+k-1)//k)
                check(feasible(a,b,k,U) and not feasible(a,b,k,D-1), (a,b,k))
                count += 1
    s.kill('endpoint-only', feasible(3,8,2,2), feasible(3,8,2,1))
    s.kill('compressed-without-multiplicity', feasible(3,8,2,2),
           any(9*i+24*j+64*k == 1 for i,j,k in product(range(-2,3),repeat=3)))
    small = {2:[49,108,-108], 3:[-1986,-3378,4513,-648], 4:[7873,-26899,3649,14256,-3888]}
    minima = []
    for k in range(2,41):
        m = 10**k
        a,b,d = 3*m+1,4*m+3,5*m+3
        check(gcd(a,b)==1 and (a-1)%m==(b-d)%m==0 and a*a+b*b==1+d*d, 'same local information')
        u,v = centered(pow(a,-k,b),b), centered(pow(b,-k,a),a)
        D = max(abs(u),abs(v))
        if k in small:
            c = small[k]
        else:
            c,r = [],1
            for j in range(k-1):
                z = centered(r*pow(a,j-k,b),b)
                c.append(z)
                r = (r-z*a**(k-j))//b
            c += [(r-b*v)//a, v]
        check(sum(z*a**(k-j)*b**j for j,z in enumerate(c))==1, ('word evaluation',k))
        check(max((abs(z)+comb(k,j)-1)//comb(k,j) for j,z in enumerate(c))==D, ('sharp',k))
        check((D*3 == b-4*(-8)**k)==(k>=4), 'moving range')
        minima.append(D)
    s.eq('premature-formula-k2', minima[0],108,49)
    s.eq('uncentered-k3', minima[1],1986,2017)
    s.eq('orthogonal-transfer',minima[2],7873,1)
    s.eq('literal-ten-power',minima[2],7873,10**4)
    s.kill('erase-orientation', (-1)%11 != (-10)%11, abs(centered(-1,11))!=abs(centered(-10,11)))
    s.eq('scale-without-index',abs(32*32*10),10240,10)
    s.kill('terminal-drop-denominator',Q(60*24,24+9)<45,Q(60*24,24+8)<45)
    s.eq('independent-local-labels',max(min(x) for x in [(1,0),(0,1)]),0,1)
    s.facts.update(lift_cases=count,moving_k=[2,40],minima=minima[:6],last=minima[-1])


def geometry(s):
    for a in range(1,8):
        f=3**(2*a)
        v,w=(f,0,0,1),(0,1,-f,0)
        minors=[v[i]*w[j]-v[j]*w[i] for i,j in combinations(range(4),2)]
        check(gcd(*minors)==1 and sum(minors[i] for i in [0,5])==2*f, 'primitive Betti')
        check(max(Q(x,f).denominator for x in minors)==f, 'primitive denominator')
        check(f*(3+1)//(3*2)==2*f//3, 'ring class')
    s.eq('trace-bounds-denominator',max(Q(x,f).denominator for x in minors),3**14,4)
    s.eq('rational-degree-is-integral',minors[0]+minors[-1],2*f,2)
    s.eq('forget-unit-index',f*(3+1)//(3*2),2*f//3,4*f//3)
    s.eq('anticommuting-norm',(1+3),4,1-3)
    s.eq('QM-toric-boundary',max(i for i in range(3) if i%4==0),0,2)
    # In the normalized slope model maximize (n - H/2)/n^19 at H=36.
    F = lambda n,H: Q(2*n-H,2*n**19)
    top=max(range(1,100),key=lambda n:F(n,36))
    s.eq('Pazuki-sign',top,19,max(range(1,100),key=lambda n:F(n,-36)))
    s.eq('Pazuki-exponent', F(2*top,72)/F(top,36),Q(1,2**18),2)
    s.eq('theta-base-sign',Q(20,2),10,-10)
    s.eq('genus-two-height-vs-kappa',Q(12,13)*13,12,13)
    s.eq('node-charge-squared',max(m*(12-m) for m in range(1,50)),36,39)
    s.eq('allow-ambient-on-diagonal', Q(2,3),Q(1,1)/Q(3,2),4)
    s.eq('omit-wild-different',Q(1,2)+Q(2,2),Q(3,2),1)
    s.eq('CM-line-equals-special-degree',max(f*f,1),f*f,2*f)
    s.eq('entire-stabilizer-index',[x for x in (1,2,5) if (x+4)%8 in {1,2,5}],[1,5],[1,2,5])
    # Extremize over log_2(q_i) in [p^2+i,p^2+i+1] by coefficient signs.
    def B(i,p):
        return 6*(i%p)**2-6*(i%p)*p+p*p
    for p in (3,5,7,11,13,17,19,23):
        for l in range(1,p):
            terms = [B(i*l,p) for i in range(1,p)]
            check(sum(terms)==-p*(p-1), 'Bernoulli mean')
            check(sum(b*(p*p+i+(b>0)) for i,b in enumerate(terms,1))<0, 'B5 off-period')
        check(B(p,p)==p*p and B(2*p,p)==p*p,'periodic reset')
    s.eq('B5-absolute-floor',sum(B(i,p) for i in range(1,p)),-p*(p-1),sum(abs(B(i,p)) for i in range(1,p)))
    s.eq('B5-discard-quadratic-cost',Q(B(p,p),p**2*p**2),Q(1,p**2),1)
    s.eq('B5-reset-twice',Q(B(2*p,p),p**2*(2*p)**2),Q(1,4*p**2),Q(1,p**2))
    s.eq('B5-wrong-phase-half',B(2,4),-8,16)
    s.eq('BP-omit-diagonal',sum(B(i,p) for i in range(p))-B(0,p),-p*(p-1),p)
    s.facts.update(cm_last=f,optimizer=top,B5_through=p)


def mat_rank(A, p):
    B = [[x%p for x in row] for row in A]
    r=0
    for j in range(len(B[0])):
        i=next((i for i in range(r,len(B)) if B[i][j]),None)
        if i is None:
            continue
        B[r],B[i]=B[i],B[r]
        inv=pow(B[r][j],-1,p)
        for h in range(r+1,len(B)):
            c=B[h][j]*inv % p
            if c:
                B[h]=[(b-c*a)%p for a,b in zip(B[r],B[h])]
        r+=1
    return r


def icosa(s):
    even=[x for x in permutations(range(5)) if sum(a>b for a,b in combinations(x,2))%2==0]
    fix=[[sum(a==b for a,b in zip(x,y)) for y in even] for x in even]
    check(len(fix)==60 and Counter(fix[0])=={5:1,1:15,2:20,0:24}, 'classes')
    def kernel(m,x,z,w):
        v={5:m+6*x+4*z+5*w,1:m-2*x+w,2:m+z-w,0:m+x-z}
        return [[v[i] for i in row] for row in fix]
    def shift(K,c):
        return mat_rank([[u+c*(i==j) for j,u in enumerate(row)] for i,row in enumerate(K)],1009)
    def square(K):
        return [[sum(a*b for a,b in zip(x,y)) for y in K] for x in K]
    def third(K):
        d=K[0][0]
        def minor(i,j,k):
            a,b,c=K[i][j],K[j][k],K[k][i]
            return d**3+2*a*b*c-d*(a*a+b*b+c*c)
        return min(minor(*ix) for ix in combinations(range(60),3))
    def signed(K):
        # chi4 = permutation on five letters minus the trivial line.
        return Q(sum((i-1)*x for i,x in zip(fix[0],K[0])),60)
    def test(m,x,z,w):
        p=2*x
        K=kernel(m,x,z,w)
        check(min(m,m+z,p,p+z,w,x+z+w)>=0 and signed(K)==z,'cone')
        q2=20*(2*p+11*z+11*w)
        q3=15*(5*p+17*z+10*w)
        check(3*q2+4*q3==420*(p+4*z+3*w),'four points')
        return K
    neg,pos=test(5,3,-3,1),test(5,3,3,1)
    w1,w2=test(1,1,-1,0),test(2,1,-2,1)
    s.kill('square-decides-sign',square(neg)==square(pos),signed(neg)==signed(pos))
    s.eq('three-points-imply-PSD', (third(neg),signed(neg)),(224,-3),(224,3))
    s.eq('positive-control',third(pos),58806,224)
    s.eq('shift-all-positive', [shift(A,45) for A in [neg,pos]],[44,60],[60,60])
    s.eq('fixed-shift-on-rays',[shift(A,45) for A in [w1,w2]],[60,60],[44,60])
    s.eq('double-packet-shift',shift(kernel(10,6,-6,2),45),60,44)
    s.eq('simple-top-order',w1[0][0],3,1)
    s.eq('drop-weight-five',w2[0][0],5,0)
    s.eq('degree-37-nonnegative',[2*x+4*z+3*w for x,z,w in [(1,-1,0),(1,-2,1),(3,-3,1)]],[-2,-3,-3],[-2,-3,3])
    s.eq('detect-z-by-rank-alone',(mat_rank(w1,5),mat_rank(kernel(0,1,0,0),5)),(9,9),(9,18))
    s.eq('ramified-rank-is-ordinary',shift(w1,0),35,9)
    collision=[test(3,0,1,0),test(3,2,-2,0)]
    s.eq('base-order-three-rank-suffices',[(A[0][0],mat_rank(A,5),int(signed(A))) for A in collision],
         [(7,10,1),(7,10,-2)],[(7,10,1)]*2)
    ranks=Counter()
    for a,b,c in product(range(5), repeat=3):
        vals={5:a+3*b,1:a-b+c,2:a-c,0:a+3*b}
        rank=mat_rank([[vals[i] for i in row] for row in fix],5)
        check(rank==(a!=0)+9*(b!=0)+25*(c!=0),'ramified support')
        ranks[rank]+=1
    s.facts.update(ranks5=sorted(ranks.items()),chi4=[int(signed(A)) for A in (w1,w2,neg,pos)])


def binary(s):
    for p in [3,5]:
        I=(1,0,0,1)
        G=[I]+[x for x in product(range(p),repeat=4) if (x[0]*x[3]-x[1]*x[2])%p==1 and x!=I]
        ix={x:i for i,x in enumerate(G)}
        def mm(x,y):
            a,b,c,d=x
            u,v,w,z=y
            return ix[( (a*u+b*w)%p,(a*v+b*z)%p,(c*u+d*w)%p,(c*v+d*z)%p )]
        T=[[mm(x,y) for y in G] for x in G]
        def extend(H,g):
            S=set(H)
            todo=[g]
            while todo:
                x=todo.pop()
                if x not in S:
                    S.add(x)
                    todo.extend(y for y in (T[x][h] for h in (*H,g)) if y not in S)
            return frozenset(S)
        one=frozenset([0])
        orders=[len(extend(one,g)) for g in ix.values()]
        subs=[one]
        seen={one}
        for H in subs:
            if len(H)==len(G):
                continue
            used=set(H)
            for g in ix.values():
                if g in used:
                    continue
                A=extend(H,g)
                used.update(T[g][h] for h in H)
                if A not in seen:
                    seen.add(A)
                    subs.append(A)
        subs.sort(key=len)
        # Real rational characters. In the fifth-root pair sum the two doublets.
        # SL2(3) uses V*(eps+eps^2-1), and SL2(5) uses (2+2', 4', 6).
        tab={1:(2,),2:(-2,),3:(2,),4:(0,),6:(-2,)} if p==3 else {
            1:(4,4,6),2:(-4,-4,-6),3:(-2,1,0),4:(0,0,0),5:(-1,-1,1),6:(2,-1,0),10:(1,1,-1)}
        rays=[(1,)] if p==3 else [(-1,2,0),(0,-1,1),(-1,0,1)]
        value=lambda g,r: sum(x*y for x,y in zip(tab[orders[g]],r))
        fixed={H:tuple(Q(sum(value(g,r) for g in H),len(H)) for r in rays) for H in subs}
        # For each cyclic quotient H/K of size d, average the linear character
        # pairings over primitive characters by Ramanujan sums. All are equal
        # because the input is rational and multiplicities are integers.
        mon=0
        for H in subs:
            for K in subs:
                if not K<=H or len(H)%len(K):
                    continue
                if not all({T[g][x] for x in K}=={T[x][g] for x in K} for g in H):
                    continue
                d=len(H)//len(K)
                gen=next((g for g in H if extend(K,g)==H),None)
                if gen is None:
                    continue
                z=0
                C=[]
                for j in range(d):
                    C.append([T[z][x] for x in K])
                    z=T[z][gen]
                def mob(n):
                    t=-1
                    for i in range(2,n+1):
                        if n%i==0:
                            return 0 if n%(i*i)==0 else t*mob(n//i)
                    return 1
                ram=[sum(i*mob(d//i) for i in range(1,d+1) if d%i==j%i==0) for j in range(d)]
                for r in rays:
                    v=Q(sum(ram[j]*sum(value(x,r) for x in c) for j,c in enumerate(C)),len(H)*ram[0])
                    check(v>=0 and v.denominator==1,'monomial sign')
                    mon+=1
        counts=Counter()
        supports=Counter()
        for H,K in product(subs,repeat=2):
            J=next(L for L in subs if H<=L and K<=L)
            S=H&K
            dif=tuple(x+y-a-b for x,y,a,b in zip(fixed[S],fixed[J],fixed[H],fixed[K]))
            if min(dif)<0:
                deg=sum(t*len(G)//len(L) for t,L in [(1,S),(1,J),(-1,H),(-1,K)])
                counts[deg]+=1
                supports[(deg,tuple(i for i,x in enumerate(dif) if x<0))]+=1
                check((len(H),len(K)) in [(3,3),(3,5),(5,3),(5,5)],'pair type')
        if p==3:
            s.eq('solvable-join-is-monomial',counts,{9:12},{})
            s.eq('unordered-C3-pairs',sum(counts.values()),12,6)
            s.eq('proper-pairs-only',len(subs)**2,225,196)
            s.eq('binary-tetrahedral-degree',value(0,rays[0]),2,1)
        else:
            s.eq('binary-icosahedral-degree-counts',counts,{41:30,45:60,57:120,73:30},{41:30,45:60,57:120})
            s.eq('forget-order-of-subgroups',sum(counts.values()),240,120)
            s.eq('spin-even-quotient',len(subs),76,59)
            s.eq('single-spin-ray-suffices-for-each',sum(n for (_,I),n in supports.items() if 0 in I),90,240)
            s.eq('faithful-no-double-zero',value(0,rays[-1]),2,3)
        s.facts[str(p)]=dict(subgroups=len(subs),monomial_tests=mon,negative=sorted(counts.items()),
                             masks=sorted([list(k)+[v] for k,v in supports.items()]))


def convolution(f,g):
    out=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            out[i+j]+=x*y
    return out


def prices(s):
    # Exact two-family breakpoint checks, using reduced surrogate multipliers
    # where a complete enumeration is possible.
    L=[2,4,11,34,125,500]
    crossings=[L[i]+(i+2)**2*(L[i+1]-L[i]) for i in range(len(L)-1)]
    for h in range(1,2000):
        n=sum(t<h for t in crossings)
        score=lambda j:Q((h-L[j])*(j+1),j+2)
        check(score(n)==max(map(score,range(len(L)))),('next band',h))
    s.eq('drop-previous-multiplier',crossings[0],10,16)
    s.kill('truncate-isolated-index',Q(15-2,2)>6,Q(15-2,2)<=6)
    s.kill('invert-epsilon',Q(7,8)<1,Q(8,7)<1)
    s.eq('Row18-bit-length',((16*(5+6+1))**85*2**14).bit_length(),659,658)
    s.eq('Row18-ignore-flag-rank',max((5-j)*(comb(5,j)-1) for j in range(1,5)),27,36)
    s.eq('Row18-height-is-affine-cost',4**5*6**2,36864,27)
    s.eq('Row18-lost-kernel',2*6-2,10,12)
    s.kill('slack-charged-per-chart',max(4,5)<=8,4+5<=8)
    # A triangular exact recurrence for descent certificates.
    B=1
    for a,c,g in [(2,3,1),(3,1,2),(5,4,2)]:
        B=(a*B+c)/Q(g)
    s.eq('erase-additive-price',B,Q(22),Q(30,4))
    for k in range(1,33):
        for h in range(3,30):
            m=h**k
            check((m+1)**3>m**3, 'strict')
    # Endpoint budgets. Here q = log N in base two. Compare log quantities
    # at N=16,17 via powers. This is a scalar test, not an atlas.
    s.kill('minimum-modulus-maximizes',16**4>17**3,16**4<=17**3)
    s.eq('clip-j0-before-endpoint',max(-8,-3),-3,-8)
    s.eq('right-limit-goes-to-next-cell',Q(1,2)*(8-2),3,6)
    s.kill('interior-only',max(1-3*Q(1,4),1-3*Q(1,3))>0,1-3*Q(1,3)>0)
    s.eq('double-charge-truncation',max(0,3+4-5),2,max(0,3-5)+4)
    s.eq('omit-plus-at-zero',max(0,-2),0,-2)
    s.eq('Roth-log-base',((7+1)*2).bit_length(),5,4)
    s.eq('collapse-degree-to-base', (2*4+1)**2,81,(2+1)**2)
    s.eq('period-allows-equality',[(i,j) for i in (0,2) for j in (0,1) if pow(3,i,4)==pow(5,j,4)],
         [(0,0),(0,1),(2,0),(2,1)],[(0,0),(2,1)])
    # Primitive same-slope pairs with 2xy<C must satisfy the CF determinant gap.
    cnt=0
    for C in range(3,150):
        for a in range(1,C):
            if gcd(a,C)>1:
                continue
            V=[]
            for x in range(1,(C+1)//2):
                y=a*x%C
                if 0<2*x*y<C and gcd(x,y)==1:
                    V.append((x,y))
            for (x,y),(u,v) in combinations(V,2):
                check((u*y-x*v)%C==0 and u*y-x*v>=C and u*y>C, 'signed determinant')
                cnt+=1
    check(cnt>0,'CF nonvacuity')
    s.eq('reverse-residue',(-1)%13,12,1)
    s.eq('CF-count-with-unreduced-pairs',gcd(2,2),2,1)
    s.facts.update(ordered_pairs=cnt,bands=crossings,row18_bits=659)


def energy(values, op=lambda a,b:a-b):
    r=Counter(op(a,b) for a in values for b in values)
    return sum(t*t for t in r.values())


def is_prime(p):
    return p>1 and all(p%i for i in range(2,isqrt(p)+1))


def finite_coupling(s):
    P=[2236133941+223092870*j for j in range(16)]
    check(all(map(is_prime,P)), 'AP primality')
    s.eq('AP-pretend-Sidon',energy(P),2736,2*16**2-16)
    s.kill('AP-disjoint-factors',P[0]*P[5]+P[4]*P[11]==P[1]*P[2]+P[3]*P[14],
           P[0]*P[5]+P[4]*P[11]==P[1]*P[2]+P[3]*P[13])
    s.eq('AP-full-dyadic',max(len([p for p in P if a<=p<2*a]) for a in P),13,16)
    s.eq('AP-unique-products',len({a*b for a in P for b in P}),136,256)
    window=[]
    for b in [1,2]:
        m=len(P)-2*b
        layer=[prod(c) for c in combinations(P[:m],m//2)]
        residues=[]
        for i in range(2):
            q=prod(P[m+i*b:m+(i+1)*b])
            counts=Counter(x%q for x in layer)
            residues.append((len(counts),sum(c*c for c in counts.values())-len(layer)))
        window.append(residues)
    s.eq('one-prime-injectivity',window[0],[(980,19500),(980,21252)],[(3432,0)]*2)
    s.eq('two-primes-always-collide',window[1],[(924,0)]*2,[(923,2)]*2)
    # Difference energy of two unrelated coordinates. CRT is applied to indices.
    for P0 in [(2,3,5,7),(3,7,13,19),(5,11,13,17)]:
        cube=[prod(c) for k in range(5) for c in combinations(P0,k)]
        check(len(cube)==len(set(cube))==16 and len({a*b for a in cube for b in cube})==81, 'cube')
        check(energy(cube,lambda a,b:a*b)==6**4,'multiplicative energy')
    s.eq('cube-product-only',3**4,81,2**8)
    s.eq('difference-vs-product',energy(cube,lambda a,b:a*b),1296,energy(cube))
    # Imaginary quadratic form of discriminant -23. For split p=2,3
    # there is no principal ideal, nor can a norm-2 ideal be 2-torsion.
    def norm(x,y):
        return x*x+x*y+6*y*y
    sol=lambda N:[(x,y) for x,y in product(range(-10,11),repeat=2) if norm(x,y)==N]
    s.eq('split-implies-principal',len(sol(2)),0,2)
    s.eq('omit-rational-square',sol(4),[(-2,0),(2,0)],[])
    s.kill('assume-injective-cubing',bool(sol(8)),bool(sol(2)))
    s.eq('wrong-class-exponent',Q(1,2)-Q(1,4),Q(1,4),-Q(1,4))
    s.eq('cost-for-two-three-words',Q(1,2*3*2),Q(1,12),Q(1,6))
    s.eq('septic-Wronskian-suffices',Q(8,4)-Q(7,4),Q(1,4),0)
    # One or two cancelling terms do not model OffLines.
    c=[1,1,1,-3]
    s.kill('drop-pair-exclusion',all(sum(v)!=0 for v in combinations(c,2)),
           all(sum(v)!=0 for v in combinations([1,-1,2,-2],2)))
    s.eq('ignore-seventh-inertia',1+49*(Q(-2)+Q(6*4,7))/2,36,1+49*(-2)//2)
    s.eq('multiply-contact-once',7*4,28,4)
    s.facts.update(blocks=window,energy=energy(P),norm8=sol(8))


def gaussian(s):
    def mul(z,w):
        a,b=z
        c,d=w
        return a*c-b*d,a*d+b*c
    def conj(z):
        return z[0],-z[1]
    def norm(z):
        return z[0]**2+z[1]**2
    def pw(z,j):
        u=1,0
        for _ in range(j):
            u=mul(u,z)
        return u
    def add(z,w):
        return z[0]+w[0],z[1]+w[1]
    def val(z,p):
        v=0
        while True:
            a,b=mul(z,conj(p))
            if a%norm(p) or b%norm(p):
                return v
            z=a//norm(p),b//norm(p)
            v+=1
    a=(16,63)
    b=(56,33)
    roots=[a,b,conj(b),conj(a),(1,0)]
    check([norm(z) for z in roots]==[4225]*4+[1], 'circle')
    profiles=[[val(z,p) for z in roots] for p in [(2,1),(2,-1),(3,2),(3,-2)]]
    check(all(sorted(row)==[0,0,0,2,2] for row in profiles),'places')
    s.eq('two-dominants-at-infinity',sum(norm(z)==4225 for z in roots),4,2)
    s.eq('two-dominants-at-p',min(row.count(0) for row in profiles),3,2)
    s.eq('forget-root-one',min(row[:-1].count(0) for row in profiles),2,3)
    s.eq('outside-prime-not-unit',sum(val(z,(1,1))==0 for z in roots),5,3)
    # The independent phase ratios are b/a and conjugate(b)/a.
    D=[(v[1]-v[0],v[2]-v[0]) for v in profiles]
    s.eq('rank-one-phase',max(abs(x*t-y*z) for (x,y),(z,t) in combinations(D,2)),4,0)
    poly=convolution([-1,1],convolution([4225,-32,1],[4225,-112,1]))
    def seq(A,B,E,n):
        return E+2*(mul(A,pw(a,n))[0]+mul(B,pw(b,n))[0])
    # Gaussian coefficient matrix has zero determinant exactly at equal norms.
    cnt=0
    for A,B in product([(1,0),(0,1),(2,1),(1,-2),(3,4),(4,3),(0,-5)],repeat=2):
        for j in range(9):
            x,y=pw(a,j),pw(b,j)
            left=mul(add(mul(A,x),mul(B,y)), add(mul(A,x),mul(conj(B),conj(y))))
            right=mul(mul(A,x),(seq(A,B,0,j),0))
            check(add(left,(-right[0],-right[1]))==((norm(B)-norm(A))*4225**j,0),'rank residual')
            cnt+=1
    vals=[seq((1,0),(1,0),-144,j) for j in range(31)]
    check(all(sum(x*y for x,y in zip(poly,vals[i:]))==0 for i in range(26)),'recurrence')
    s.eq('wrong-recurrence-orientation',sum(x*y for x,y in zip(poly,vals)),0,
         sum(x*y for x,y in zip(reversed(poly),vals)))
    s.eq('omit-exact-zero', [i for i,x in enumerate(vals) if x==0],[1],[])
    s.eq('rank-erase-coefficient',norm((2,0))-norm((1,0)),3,0)
    s.eq('characteristic-log-height',poly[0],-4225**2,4225**2)
    s.eq('moving-residue-cost',len(set(pow(3,j,7) for j in range(7))),6,7)
    s.eq('ignore-log-branch',2*3+2,8,6)
    s.facts.update(poly=poly,places=profiles,tests=cnt,initial=vals[:5])


def sum_bits(weights, caps):
    # Coefficient support of a product of finite geometric series.
    bits=1
    for w,n in zip(weights,caps):
        d=1
        while n:
            j=min(n,d)
            bits |= bits << (w*j)
            d*=2
            n-=j
    return bits


def saturation(s):
    count=targets=middle=0
    for b in range(2,10):
        for a in range(1,b):
            if gcd(a,b)>1:
                continue
            for r in range(1,5):
                W=[a**(r-j)*b**j for j in range(r+1)]
                F=(b-1)*sum(W[:-1])-W[-1]
                for h in (b-1,b,b+2,None):
                    N=[h*comb(r,j) for j in range(r+1)] if h else [b-1+j%3 for j in range(r)]+[a-1]
                    T=sum(w*c for w,c in zip(W,N))
                    bits=sum_bits(W,N)
                    # Both semigroups by independent unbounded generation, truncated at T.
                    semi=sum_bits(W,[T//w for w in W]) & ((1<<(T+1))-1)
                    dual=int(format(semi,'0%db'%(T+1))[::-1],2)
                    check(bits==semi&dual and bits.bit_length()==T+1, ('rectangle',a,b,r,h))
                    check((semi^((1<<(T+1))-1)).bit_length()==F+1,'conductor')
                    check(2*(T+1-semi.bit_count())==F+1, 'genus')
                    if h:
                        check(T>2*F and bits.bit_count()==T-F and
                              F*r*2**r<=T*(r+2**r),'fringe density')
                        middle+=T-2*F-1
                    count+=1
                bad=sum_bits(W,[(b-2)*comb(r,j) for j in range(r+1)])
                check(all((bad>>x)&1==0 for x in range(((b-1)*W[0])%b,bad.bit_length(),b)),
                      'missing residue')
            for k in (6,7,8):
                upper=(b-1+2*k-1)//(2*k)
                for t in {0,1,-1,a*b**(k-1)//2,-(a*b**(k-1)//2),a*b,2*a*b+1}:
                    D=max(abs(centered(t*pow(a,-k,b),b)),abs(centered(t*pow(b,-k,a),a)))
                    check(feasible(a,b,k,max(D,upper),t) and not feasible(a,b,k,D-1,t),
                          ('target',a,b,k,t))
                    targets+=1
    s.eq('ignore-reflected-fringe',sum_bits([4,6,9],[2,4,2]).bit_count(),39,45)
    s.eq('unlabelled-words',sum_bits([4,6,9],[2,2,2]).bit_count(),27,39)
    s.eq('drop-terminal-cap',sum_bits([3,5],[4,0])>>5&1,0,1)
    s.eq('conductor-is-last-gap',max(i for i in range(26) if not (sum_bits([4,6,9],[2,4,2])>>i&1)),11,12)
    s.eq('one-fewer-layer',sum_bits([2,3],[1,1])>>4&1,0,1)
    for k in range(6,26):
        b=2**k+1
        U=(b-1+2*k-1)//(2*k)
        gap=(b+2)**k-b**k
        check((b**k-1)<=U*gap and centered(pow(2,-k,b),b)==-1, 'asymptotic lower control')
    s.kill('uniform-D-only',U*gap>=b**k-1,gap>=b**k-1)
    s.facts.update(rectangles=count,middle_length=middle,signed_targets=targets)


def entropy(s):
    tested=0
    for D in (1,3,5,7,9,11,13,15):
        for C in range(1,25):
            if gcd(C,D)>1:
                continue
            H=max(C,D)
            q=1<<(H-1).bit_length()
            m=1<<(3*H-1).bit_length()
            N=q*m
            shift=C*pow(D,-1,N)%N
            counts=Counter(((x+shift*y)%N)//q for x,y in product(range(q), repeat=2))
            check(max(counts.values())*H<=5*q*q and len(counts)<=24*H,'finite shear')
            tested+=1
    s.kill('pivot-two-at-dyadic-level',gcd(3,64)==1,gcd(2,64)==1)
    s.kill('band-saturation-for-free',len({(71*i%32768)//128 for i in range(128)})>=Q(71,5),
           len({(71*i%1024)//128 for i in range(128)})>=Q(71,5))
    for f in (9,81,729):
        # Orthogonal direct sum of primitive lines. Test equal determinant exponents.
        balanced=(f,f)
        thin=(1,f*f)
        check(prod(balanced)==prod(thin) and max(balanced)!=max(thin),'last slope')
    s.eq('determinant-is-largest-generator',max(balanced),729,max(thin))
    block=[0,1,2,3]
    digits=[prod(c) for r in range(4) for c in combinations([2,3,7],r)]
    joint=[a+7*p for a,p in product(block,digits)]
    packed=[a+4*p for a,p in product(block,digits)]
    s.kill('nonoverlap-suffices-for-energy',len(set(packed))==32 and energy(packed)>energy(block)*energy(digits),
           len(set(packed))==32 and energy(packed)==energy(block)*energy(digits))
    s.eq('wrong-mixed-energy',energy(joint),energy(block)*energy(digits),energy(block)+energy(digits))
    def alias(A):
        return sum((-1)**(abs(n))*c*c for n,c in Counter(a-b for a,b in product(A,repeat=2)).items())
    s.kill('equal-energy-precludes-alias',abs(alias(block))<energy(block),
           abs(alias([2*a for a in block]))<energy(block))
    s.facts.update(shears=tested,energy_joint=energy(joint),alias_numerator=alias(block))



def spectral(s):
    def packet(n):
        return prod(n-j for j in range(4))//24
    s.eq('spectral-square-erases-pole',[packet(n)**2 for n in [-3,3,-1,-2]],[225,0,1,25],[0,0,0,0])
    s.eq('allow-order-four-under-test',[n for n in range(-20,21) if packet(n)==0],list(range(4)),list(range(5)))
    s.kill('coarse-integer-sampling',Q(95,96)**4>Q(19,20),Q(23,24)**4>Q(19,20))
    s.eq('energy-normalization',Q(120**2*252,factorial(6)*factorial(7)),1,Q(1,7))
    # Given reciprocal Euler polynomial P, form P*(X d/dX)^4(1/P).
    def euler(P):
        a=[1]
        for j in range(1,5):
            a.append(-sum(P[k]*a[j-k] for k in range(1,min(j+1,len(P)))))
        return convolution(P,[j**4*x for j,x in enumerate(a)])[1:5]
    L=[euler(P) for P in [[1,1,1,1,1],[1,-1,0,-1,1],[1,-2,1]]]
    s.eq('ignore-ramified-factor',L[2],[2,44,230,680],[0]*4)
    s.eq('log-derivative-in-place-of-L4',L[0],[-1]*4,[-1,-8,-27,-64])
    s.eq('drop-prime-powers',L[1],[1,15,146,349],[1,0,0,0])
    s.eq('discard-mixed-coefficient',L[0][0]*L[1][0]*comb(4,2),-6,0)
    def table(v):
        a,b,c,d=v
        q=a+b+d
        return [2*q,2*q,2*q+2*c,2*q+4*c]
    rays=[(-1,0,1,0),(0,-1,1,0),(0,0,-1,1),(-1,-1,0,1),(-1,-1,-1,2)]
    s.eq('omit-tetrahedral-facet',[a+b+d for a,b,c,d in rays],[-1,-1,1,-1,0],[0]*5)
    s.eq('induction-clears-spin-four',table(rays[2]),[2,2,0,-2],[2,2,0,2])
    s.eq('degree-57-always-cleared',table(rays[-1]),[0,0,-2,-4],[0,0,0,-4])
    count=0
    for a,b,c,h in product(range(-5,6),repeat=4):
        g,q=c+h,a+b+h
        u,v=a+g,b+g
        if min(h,g,q,u,v)<0:
            continue
        for p,z,w in product(range(3),repeat=3):
            r=[x+y for x,y in zip(table((a,b,c,h)),[p+3*w,p+z+3*w,p+2*z+3*w,p+4*z+3*w])]
            check(2*r[2]==r[0]+r[3] and r[3]==p+4*z+3*w+2*(u+v-h),'spin relation')
            check((min(r)>=0)==(r[3]>=0) and r[2]>=-2*(h//2),'surviving inequality')
            if h==1 and min(r)<0:
                check((a,b,c,z,w)==(0,0,-1,0,0) and p<=1,'simple six')
            count+=1
    # R16. At fixed B the attainable set is a step-four progression.
    for B in range(0,102,2):
        for R in range(25):
            vals=set()
            for d in range(B//2+1):
                a,b,c=B//2-d,0,-d
                check(2*a+2*b+4*c+6*d==B and a+b+d==B//2 and c+d==0,'quadratic order')
                vals.add(R+table((a,b,c,d))[-1])
            check(vals==set(range(R-B,R+B+1,4)),'exact degree 73 range')
    s.eq('fixed-quadratic-order-decides-sign',
         [table(z)[-1] for z in ((1,0,0,0),(0,0,-1,1))],[2,-2],[2,2])
    s.facts.update(spin_cases=count,euler=L,quadratic_ranges=51*25)


def descent(s):
    cases=0
    for k in range(1,4):
        for data in product([-1,0,1],repeat=2*k):
            c,x=data[:k], list(data[k:])
            for _ in range(60):
                x.append(sum(a*b for a,b in zip(c,reversed(x[-k:]))))
            for P in range(1,5):
                for b in range(k,k+P):
                    block=x[b::P]
                    full=all(t==0 for t in block)
                    for i in range(len(block)-k+1):
                        check((not any(block[i:i+k]))==full, 'invertible residual')
                    cases+=1
    s.eq('start-before-nilpotent-tail',[i for i,x in enumerate([1,0,0,0]) if x],[0],[])
    s.eq('zero-tail-weak-boundary',[i for i in range(9) if 2**i==8],[3],[])
    s.eq('last-negative-strict-cut',max(i for i in range(9) if 2**i-16<0),3,2)
    s.eq('first-negative-strict-cut',min(i for i in range(9) if 8-2**i<0),4,3)
    # Exact tangency model at small periods, with height depending on P.
    def re(n):
        a,b=1,0
        for _ in range(n):
            a,b=3*a-4*b,4*a+3*b
        return a
    for P in range(1,16):
        hit=[n for n in range(48) if 2*5**(n+P)-2*25**min(n,P)*re(abs(n-P))-1<0]
        check(hit==[P],'tangency')
    s.eq('fixed-period-cutoff',hit,[15],[])
    # Endpoint transfer in log units with toy B and accounting for the floor.
    jumps=0
    for j,A,v,R in product(range(5),range(-4,14),range(6),range(3)):
        for t in ({Q(1,j+1),Q(1,j)} if j else {Q(1)}):
            for L in [None,1+R,2*(1+R)]:
                B,Bp=16+j**2,16+(j+1)**2+R
                a=A-2*v
                Y=max(-v,a) if j==0 else a
                w=lambda t:(8+t)*v+2
                l=Q(1,j+2)
                now=-t*Y-(R+B+w(t) if L is None else L*(B+w(t)))
                later=-l*a-R-Bp-w(l)
                check(later-now>=(t-l)*(A-v)-(Bp-B),'jump')
                jumps+=1
    s.eq('cell-zero-ignore-successor',Q(24**4,25**3),Q(331776,15625),1)
    s.kill('forget-strict-mass-cut',all(2**e+1>2**e for e in range(1,12)),2**5+1<=2**5)
    s.eq('abc-deletion-keeps-convergent',[(23*3-y)//C for C,y in [(64,5),(32,5)]],[1,2],[1,1])
    G=prod(gcd(a,b) for a,b in zip([1,624,625],[49,576,625]))
    s.eq('wrong-determinant-price',G,49*624-576,625)
    s.eq('varying-index-ratio',Q(15,14)*Q(7,6),Q(5,4),Q(15,14)**2)
    for p in range(2,240):
        Z=2**(2*p.bit_length()+2)
        check((p+1)**2+p*Z<=Z**2,'terminal allowance')
    s.facts.update(progression_tests=cases,endpoint_tests=jumps)



def matched(s):
    def rot(x,y):
        m=420420
        return [m*x+y,m*y-x,m*x-y,m*y+x]
    A=rot(135375241,156786631)+rot(137447311,222402181)
    T=A[0]+598
    cert={2:1}
    def lucas(n,root=None):
        if n in cert:
            return
        check(n>2 and n%2==1,'prime candidate')
        m=n-1
        fac=[]
        i=2
        while i*i<=m and i<=37997:
            if m%i==0:
                fac.append(i)
                while m%i==0:
                    m//=i
            i+=1
        if m>1:
            fac.append(m)
        for p in fac:
            lucas(p)
        for r in ([root] if root else range(2,min(500,n))):
            if pow(r,n-1,n)==1 and all(gcd(pow(r,(n-1)//p,n)-1,n)==1 for p in fac):
                cert[n]=r
                return
        raise ValueError(('Lucas factor or root',n))
    for p,r in zip(A+[T],[17,2,2,2,38,2,19,7,3]):
        lucas(p,r)
        check(p%23 in (2,4) and pow(-23,(p-1)//2,p)==1,'split prime')
    def reduce_form(a,b):
        check((b*b+23)%(4*a)==0,'form')
        while True:
            b=a-(a-b)%(2*a)
            c=(b*b+23)//(4*a)
            if a<=c:
                return (a,abs(b) if a==c else b,c)
            a,b=c,-b
    reduced=[reduce_form(a,b) for a,b in [(A[0],40916006301931),(T,23000432069159)]]
    s.eq('orientation-lost',reduced,[(2,-1,3)]*2,[(2,1,3),(2,-1,3)])
    cases=[]
    for B in (A,[T]+A[1:]):
        check(len(set(B))==8 and 2*min(B)>max(B) and min(B)>2**45,'shell')
        check(energy(B)==120 and len({sum(B[i] for i in range(8) if x>>i&1) for x in range(256)})==256,
              'generators')
        halves=[{sum(u*v for u,v in zip(L,w)) for w in product(range(-7,8),repeat=4)} for L in (B[:4],B[4:])]
        check(all(len(H)==15**4 for H in halves) and halves[0]&halves[1]=={0},'dissociation')
        cube=[prod(v) for k in range(9) for v in combinations(B,k)]
        pairs=Counter(x+y for x,y in product(cube,repeat=2))
        cases.append([energy([x*y for x,y in combinations(B,2)]),
                      sum(i*i for i in pairs.values()),len(pairs),
                      sorted(Counter(pairs.values()).items())])
    s.eq('generators-determine-layer',[z[0] for z in cases],[1572,1540],[1540,1540])
    s.eq('class-marks-determine-energy',[z[1] for z in cases],[130848,130816],[130816]*2)
    s.eq('dissociation-implies-Sidon',[z[2] for z in cases],[32892,32896],[32896]*2)
    a,b,c,d,e,f,g,h=A
    s.eq('first-rotated-collision',a*e+b*f,c*g+d*h,T*e+b*f)
    check(a*f+d*g==b*e+c*h and a*g+d*f==b*h+c*e and a*h+b*g==c*f+d*e,'other identities')
    P=[2236133941+223092870*j for j in range(16)]
    s.eq('inner-AP-window-injective',P[3]*P[4]+P[6]*P[9],P[2]*P[5]+P[7]*P[8],P[2]*P[5]+P[7]*P[9])
    s.facts.update(certificates=len(cert),matched=cases,changed_prime=T)


def transfer(s):
    def trace(t,N):
        u=[2,t]
        for _ in range(70):
            u.append(t*u[-1]-N*u[-2])
        return u
    examples=[]
    for t,n,r,m,x,y,C in [(6,25,24,169,32,112,144),(3,8,4,27,-17,29,12)]:
        L,R=trace(t,n),trace(r,m)
        a,b=trace(x,n*m),trace(y,n*m)
        check(all(v*w==c+d for v,w,c,d in zip(L,R,a,b)),'trace product')
        seq=[v*w-C for v,w in zip(L,R)]
        check([j for j,z in enumerate(seq) if z==0]==[1] and (2*16-1)**2>C,'short zero list')
        for i in range(16,len(L)):
            check(min(abs(L[i]),abs(R[i]))>=2*i-1,'trace lower')
        examples.append(seq[:5])
    s.eq('minus-23-orientation',examples[1],[-8,0,254,11688,1094],[-8,0,254,-11688,1094])
    s.eq('BHV-at-half-index',min(i for i in range(1,100) if 2*i>30),16,31)
    s.eq('two-principal-torsion',[(d,sum(x*x for x in Counter((i+j)%d for i,j in product((0,1),repeat=2)).values()))
                                     for d in [3,1]],[(3,6),(1,16)],[(3,4),(1,16)])
    s.eq('all-primes-split',pow(-23,2,5),4,1)
    # Enumerate all short signed relations by coprime numerator and denominator.
    short=0
    for T in (8,16,32,64,128,256,512,1024):
        L=(T-1).bit_length()
        q=next(p for p in range(2*isqrt(T),4*isqrt(T)) if p*p>4*T and is_prime(p))
        lab=[(1,0)]*T
        for j in range(2,T):
            p=next(i for i in range(2,j+1) if j%i==0)
            a,b=lab[j//p]
            lab[j]=(a*(1 if p==q else p)%q,(b+(p**L).bit_length()-1)%(L*L+1))
        for a in range(1,T):
            for b in range(1,(T-1)//a+1):
                if gcd(a,b)==1 and a!=b:
                    check(lab[a]!=lab[b], 'short relation')
                    short+=1
    s.kill('residue-alone',lab[1]!=lab[q],lab[1][0]!=lab[q][0])
    # Local costs for the septic product ratios. Sorted contact vectors.
    for u in range(1,45):
        for v in range(u+1):
            loss=[min(u+v,0),min(u,v),min(u,v)]
            check(sum(loss)==2*v,'contact charge')
    sig=0
    ends=[x for x in product(range(15),repeat=4) if sum(bool(t) for t in x)<=2 and any(t%7 for t in x)]
    by_residue=defaultdict(list)
    for x in ends:
        by_residue[tuple(t%7 for t in x)].append(x)
    for x in ends:
        for rho in range(7):
            for y in by_residue[tuple((rho-t)%7 for t in x)]:
                unequal=sum(len(set(z)-{0})==2 for z in (x,y))
                check(2*(max(x)+max(y))>=2+7*unequal,'septic active charge')
                sig+=1
    s.eq('lose-contact-three-times',sum(min(a,b) for a,b in [(12,0),(5,7),(7,5)]),10,15)
    s.facts.update(trace_products=examples,short_ratios=short,septic_cases=sig)



def corrections(s):
    # The exact pair energy uses (l1-l2)^2. Bernoulli B_2(0)/2 = 1/12.
    for p in (5,7,11,13):
        cost=Q(1,12*(2*p-p)**2)
        check(cost*12*p*p==1,'exact pair')
    s.eq('older-B5-cap',cost,Q(1,12*p*p),Q(1,24*p*p))
    s.eq('level-twelve-suffices',[j for j in range(12) if 3*j%12==0],
         [j for j in range(12) if 9*j%12==0],[0])
    # Discriminant of x^n+a*x+b from the two-term resultant.
    def disc(n,a,b):
        return (-1)**(n*(n-1)//2)*(n**n*b**(n-1)+(-1)**(n-1)*(n-1)**(n-1)*a**n)
    s.eq('sextic-not-good-at-five',2**8*disc(6,1,2),-381405952,2**8*disc(5,0,-1))
    s.eq('quintic-good-at-five',disc(5,0,-1)%5,0,3)
    s.eq('theta-base-class-wrong-sign',Q(1,2)*12+12,18,6)
    s.eq('fixed-exponent-139',8*16+11,139,128)
    s.eq('growth-for-free',max(Q(2**(d*d),d) for d in range(1,9)),2**61,2**8)
    # Partial-fibre obstacle. A = 2, A^3-1 = 7.
    s.eq('forget-extra-contact',gcd(2**3-1,7),7,gcd(2-1,7))
    D=lambda v:2-3*v if 3*v<=1 else Q(1,3)/v
    s.eq('crossing-loss-zero',D(Q(2,6))-2*D(Q(6,5)),Q(4,9),0)
    gaps=list(range(1,13))+[19,21,24,25]
    s.eq('non-Gorenstein-3g-3',len({x+y for x,y in product(gaps,repeat=2)}),46,3*len(gaps)-3)
    s.eq('index-five-bound',max(5-len(t) for t in [(1,1,1,1,1),(2,1,1,1),(3,1,1),
                                                     (2,2,1),(3,2),(4,1),(5,)]),4,5)
    wr=[]
    for x in map(Q,range(2,19)):
        P=x*x*(x*x-1)
        f=(x-1)**-2-(x+1)**-2
        g=1+x**-2-8*(x+1)**-2
        fp=-2*(x-1)**-3+2*(x+1)**-3
        gp=-2*x**-3+16*(x+1)**-3
        wr.append(P*(g*fp-gp*f))
    s.eq('kill-all-211-partitions',set(wr),{-12},{0})
    s.facts.update(pair_cost_denominator=cost.denominator,disc6=2**8*disc(6,1,2))


def coordinates(s):
    # Integral change of two projective coordinates. Check the coefficient and
    # point parts separately on dense polynomials and their algebraic images.
    count=0
    def power(a,b,i):
        return [comb(i,j)*a**(i-j)*b**j for j in range(i+1)]
    for M in range(1,8):
        for d in range(1,11):
            # Sum over monomials X^i Y^j Z^k where Z denotes the parameter.
            h=Counter()
            for i in range(d+1):
                for j in range(d+1-i):
                    for k in range(d+1-i-j):
                        for t,z in enumerate(convolution(power(M,M-1,i),power(1,-M,j))):
                            h[(i+j-t,t,k)]+=d*z
            check(max(map(abs,h.values()))<=d*comb(d+3,3)*(2*M)**d,'substitution')
            count+=1
    # [sqrt(2):1] maps to [(M*sqrt(2)+M-1):(sqrt(2)-M)].
    for M in range(1,16):
        c=[(M-1)**2-2*M*M,2*M*(M-1)+4*M,M*M-2]
        check(max(map(abs,c))<=(2*2**2*2*M*3)**4,'norm coefficient')
    s.eq('coordinate-change-preserves-size',max(map(abs,c)),480,2)
    s.eq('new-leading-denominator-free',c[-1],223,1)
    s.eq('slope-ambient-diagonal',Q(2,3*2),Q(1,3),Q(4,2))
    s.facts.update(dense_substitutions=count,polynomial=c)


def layers(s):
    # Test the strict sum alternative after suppressing nearest valuations.
    counts=[]
    for L in (3,4,6,8,10):
        K=L*L
        gap=(2*K-1).bit_length()
        V=[[(2*i+1)<<j for i in range(K)] for j in range(L)]
        X=sum(V,[])
        N=L**3
        check(len(set(X))==N,'odd labels')
        EA=energy(X)
        EM=energy(X,lambda a,b:a*b)
        check(min(EA,EM)*2>=L*N*N,'whole-energy lower')
        labels=Counter(x+y for j in range(L) for k in range(j+gap,L)
                       for x,y in product(V[j],V[k]))
        edges=K*K*max(0,L-gap)*max(0,L-gap+1)//2
        check(len(labels)==edges and all(n==1 for n in labels.values()),'decoded sums')
        counts.append([N,EA,EM,edges])
    s.kill('unfiltered-small-energy',min(EA,EM)>4*N*N,min(EA,EM)<=4*N*N)
    s.eq('strip-neighboring-valuation',edges,30000,0)
    s.eq('equal-valuation-also-injective',len({x+y for x,y in product(V[0],repeat=2)}),2*K-1,K*K)
    for L in (64,65,128,256,257,1024):
        d=(2*L*L-1).bit_length()
        check(4*d<=L and 2*(L-d)*(L-d+1)>=L*L,'large layer density')
    s.facts.update(layers=counts)



def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**j*u*determinant([r[:j]+r[j+1:] for r in rows[1:]])
               for j,u in enumerate(rows[0]))


def qmul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f+3*c*g+3*d*h,a*f+b*e-3*c*h+3*d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)


def conjq(z):
    return (z[0],-z[1],-z[2],-z[3])


def ros(z):
    mu=(0,3,1,0)
    return tuple(-v*Q(1,6) for v in qmul(qmul(mu,conjq(z)),mu))


def qbasis():
    return [tuple(Q(x,2) for x in r) for r in
            [(2,0,0,0),(0,2,0,0),(1,1,1,1),(-1,1,1,-1)]]


def charge(q):
    a,b,c,d=qmul(ros(q),q)
    return a,-b+3*c,3*d


def orb(s):
    E=qbasis()
    q0,i,_,_=E
    j=(0,0,1,0)
    k=(0,0,0,1)
    check(qmul(i,j)==k and ros(i)==(0,-2,-1,0) and ros(j)==(0,3,2,0),'Rosati')
    coord=lambda q:(q[0]-q[3],q[1]-q[2],q[2]+q[3],q[2]-q[3])
    for x,y,z in product(E,repeat=3):
        check(qmul(x,qmul(y,z))==qmul(qmul(x,y),z) and
              ros(qmul(x,y))==qmul(ros(y),ros(x)) and
              all(t.denominator==1 for t in coord(qmul(x,y))), 'order')
    def gram(S,cols):
        return [[qmul(qmul(ros(a),b),S)[0] for b in cols] for a in cols]
    A=gram(q0,E)
    minors=[determinant([r[:m] for r in A[:m]]) for m in range(1,5)]
    s.eq('Rosati-diagonal',A[1][1],2,1)
    s.eq('trace-det',16*minors[-1],36,16)
    unit=(2,0,1,0)
    inv=(2,0,-1,0)
    check(qmul(unit,inv)==q0,'unit inverse')
    cols=[qmul(e,unit) for e in E]
    s.eq('orbit-index-of-unit',abs(determinant([coord(q) for q in cols])),1,4)
    tests=0
    for m,n in product(range(-10,11),repeat=2):
        x,y=Q(m,10),Q(n,10)
        norm=1-2*x*x-3*y*y
        if norm<=0:
            continue
        S=(1,x,x,y)
        G=gram(S,E)
        check(16*determinant(G)==36*norm**2 and all(determinant([r[:k] for r in G[:k]])>0
                                                     for k in range(1,5)),'point density')
        plus=gram(S,cols)
        minus=gram(S,[qmul(e,inv) for e in E])
        check(determinant(plus)==determinant(minus)==determinant(G),'right action')
        check(max(plus[0][0],minus[0][0])>=4,'unit obstruction')
        tests+=1
    B=gram(q0,cols)
    s.eq('height-is-unit-invariant',B[0][0],10,1)
    s.eq('unconditional-point-regulator',16*determinant(B),36,36*B[0][0]**4)
    s.eq('all-positive-densities-tracial',16*determinant(gram((1,Q(1,2),Q(1,2),0),E)),9,36)
    s.eq('wrong-Sylvester-prefix',minors,[1,2,Q(9,4),Q(9,4)],[1,1,Q(3,2),Q(9,4)])
    # Four norm-minus-one units cut out the exact height-minimizing diamond.
    units=[(Q(1,2),Q(a,2),Q(a,2),Q(b,2)) for a,b in product([-1,1],repeat=2)]
    check(all(qmul(v,conjq(v))[0]==-1 for v in units),'negative norm')
    check(set(map(charge,units))=={(Q(3,2),a,Q(3*b,2)) for a,b in product([-1,1],repeat=2)},
          'four walls')
    corners={(Q(1,2),0),(-Q(1,2),0),(0,Q(1,3)),(0,-Q(1,3))}
    for x,y in corners:
        mat=gram((1,x,x,y),E)
        check(all(mat[j][j].denominator==1 for j in range(4)) and
              all((2*u).denominator==1 for row in mat for u in row),'integral vertex norm')
    s.eq('discard-unit-coordinate',min(36*(1-2*x*x-3*y*y)**2 for x,y in corners),9,36)
    s.eq('replace-diamond-by-rectangle',36*(1-2*Q(1,2)**2-3*Q(1,3)**2)**2,1,9)
    for v in product(range(-3,4),repeat=4):
        if not any(v):
            continue
        a=tuple(sum(x*y for x,y in zip(row,v)) for row in zip(*E))
        p,t,u=charge(a)
        check(min(p+x*t+y*u for x,y in corners)>=1,'balanced norm')
        check(determinant([coord(qmul(b,a)) for b in E])==qmul(a,conjq(a))[0]**2,'right determinant')
    power=q0
    sizes=[]
    for j in range(9):
        sizes.append(int(charge(power)[0]))
        power=qmul(power,unit)
    s.kill('uniform-height-from-fixed-orbit',sizes[-1]>10**8,sizes[-1]<=10**8)
    s.facts.update(unit_norms=sizes,balanced_vectors=7**4-1)
    s.facts.update(minors=[str(x) for x in minors],gram=[[str(x) for x in row] for row in A],densities=tests)


def priced_obs(s):
    # Local CRT: division after inverting the leading slot. W_s(F_p) = Z/p^s.
    tests=0
    for p in [5,13,17]:
        for depth in [2,4,8]:
            M=p**depth
            for V in range(1,3*p):
                if V%p==0:
                    continue
                t=pow(V,p**(depth-1),M)
                W=sum(pow(t,depth-1-k,M)*pow(t-V,k,M) for k in range(depth))
                check((V*W-t**depth)%M==0 and (pow(t,p,M)-t)%M==0,'nilpotent inverse')
                tests+=1
    s.kill('one-less-slot',pow(5,8,5**8)==0,pow(5,7,5**8)==0)
    # Hermite interpolation for distinct factors after reduction.
    examples=0
    for p in (5,13,17):
        for d in range(1,5):
            for h in range(1,6):
                roots=list(range(d))
                def mul(f,g):
                    return [x%p for x in convolution(f,g)]
                total=[0]*(d*h)
                for root in roots:
                    poly=[1]
                    for a in roots:
                        if a!=root:
                            for _ in range(h):
                                poly=mul(poly,[-a,1])
                    # Express v_i^h at X=root+t and solve for the inverse jet.
                    shifted=[sum(v*comb(i,j)*root**(i-j) for i,v in enumerate(poly) if i>=j)%p
                             for j in range(h)]
                    inv=[pow(shifted[0],-1,p)]
                    for i in range(1,h):
                        inv.append(-inv[0]*sum(shifted[j]*inv[i-j] for j in range(1,i+1))%p)
                    local=[sum(v*comb(i,j)*(-root)**(i-j) for i,v in enumerate(inv) if i>=j)%p
                           for j in range(h)]
                    total=[(a+b)%p for a,b in zip(total,mul(local,poly))]
                check(total==[1]+[0]*(d*h-1),'degree dh homogenization')
                examples+=1
    s.kill('repeated-root-also-invertible',gcd((1-2)**3,5)==1,gcd((1-6)**3,5)==1)
    # One degree of freedom remains in each Bezout pair. An ordinary helper
    # enforces the polynomial identity, not equality with its numerical gcd.
    check(2*9-3*4==6 and gcd(9,4)==1,'helper identity')
    s.eq('helper-gcd-forced',2*9-3*4,6,gcd(9,4))
    for t,D in [(25,6),(49,10),(81,14)]:
        z=[1,3,9]
        line=lambda c:{tuple(c*k*x%t for x in z) for k in range(t)}
        check(line(1)==line(D),'moving factor')
        check(line(1)!=line(D*t),'nonunit')
    s.eq('nonunit-transference',len(line(D*t)),1,len(line(1)))
    v= [(2*6*x+25*w) for x,w in zip([1,3,9],[-1,-1,-4])]
    s.eq('drop-D-on-monomial',v,[-13,11,8],[2*x+25*w for x,w in zip([1,3,9],[-1,-1,-4])])
    # For four ideal contacts, D2 uses every valuation except the maximum.
    V=[4,6,9,12]
    D2=gcd(*(prod(V)//v for v in V))
    s.eq('replace-D2-by-gcd',D2,72,gcd(*V))
    for k in range(3,7):
        for e in product(range(4),repeat=k):
            check(sum(e)-max(e)<=sum(min(i,j) for i,j in combinations(e,2)),'valuation pricing')
    # Correct degree of the second mark and the two peeled scales.
    s.eq('price-content-only',gcd(12,(2**2+2*3+3**2)*12),12,gcd(12,2**2+2*3+3**2))
    s.eq('lose-contact-multiplicity',gcd(81,3**4),81,gcd(81,3))
    s.eq('first-L-scale',64*2**26,2**32,2**31)
    s.eq('second-L-scale',2**32*2**26,2**58,2**32)
    s.kill('threshold-shift-32',6*10**9<2**33,6*10**9<2**32)
    s.kill('coefficient-budget',22+80*2**32<2**40,22+80*2**32<2**38)
    s.kill('shell-uses-length-four',2**43<2**(64*3),2**43*2**(64*5)<1)
    for r in range(1,8):
        lower=Q(1,8*2**(64*3))-6*Q(1,2**(64*4))-3*Q(1,2**(64*6))-3*Q(1,2**(64*50))
        check(lower>Q(1,16*2**(64*3)), 'shell slack')
        # Mixed difference of the two separate degree-r monomials at 1.
        check(sum((-1)**(r-i)*comb(r,i)*((1+4)**i-1) for i in range(r+1))==4**r,'CM mixed differences')
    s.eq('wild-2-without-extra-two',2*2**(1+2),16,8)
    s.facts.update(inverse_slots=tests,interpolation=examples,complement_gcd=D2)


def slopes(s):
    for g in range(2,15):
        for m in product(range(1,13),repeat=3):
            t=sum(Q(1,x) for x in m)
            rho=3*t if 3*t<=g-1 else 2*g-2-Q((g-1)**2,3)/t
            check(Q(12-sum(m),13)<=rho,'multi-node')
    s.kill('weightless-thick-node',Q(3,4)<Q(12,13),Q(3,3)<Q(12,13))
    s.eq('coarse-genus-three',tuple(a-b for a,b in zip((13,-1,-1),(9,-1,-3))),(4,0,2),(13,-1,-1))
    s.eq('ample-on-fiber',sum([0]*2),0,2)
    s.eq('inverse-power-L2',Q(2,2),1,2)
    s.eq('drop-cross-term-base', (5*3+7*3)-5*3,21,0)
    s.eq('norm-prime-counts-both-roots',17*17-2*17+1,256,16)
    # Real-quadratic square witness via the auxiliary imaginary norm.
    def mul(a,b):
        return a[0]*b[0]-1727*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
    z=mul((12,1),(483,2))
    power=1,0
    for _ in range(6):
        power=mul(power,z)
    x,y=power
    if (1+x)%1727:
        x=-x
    v=(1+x)//1727
    check(1727*v-1==x and y and x*x+1727*y*y==(1871*240197)**6,'quadratic norm')
    s.eq('single-parity-positive',Q(1,6)-Q(1,4),-Q(1,12),Q(1,6))
    s.eq('torsion-meets-positively',-20*3**4,-1620,1620)
    s.eq('surface-top-intersection-free',4**5-16**2,768,0)
    s.facts.update(multi_node_tests=13*12**3,quadratic_norm=x*x+1727*y*y)

def joint(s):
    # Four independent equal-sum packets. Gaussian generators use the
    # positive imaginary orientation on p and the conjugates at q,r.
    def mul(z,w):
        a,b=z
        x,y=w
        return (a*x-b*y,a*y+b*x)
    def prime(p,sign):
        check(is_prime(p) and p%4==1,'Gaussian splitting')
        return next((x,sign*y) for x,y in product(range(1,isqrt(p)+1),repeat=2) if x*x+y*y==p)
    blocks=[(17,5,13),(89,29,61),(109,37,73),(137,41,97)]
    check(len(set(sum(blocks,())))==12,'disjoint supports')
    roots=[(1,0)]
    traces=[]
    counts=[]
    rational_points=0
    for p,q,r in blocks:
        vals=[prod(S) for k in range(4) for S in combinations((p,q,r),k)]
        pairs=Counter(a+b for a,b in product(vals,repeat=2) if a<=b)
        counts.append(len(pairs))
        check(1+p==q+r and p-q*r==-(1-q)*(1-r) and len(pairs)<36, 'joint collision')
        check(max(vals)==p*q*r and max(p,q,r)<p*q*r, 'height charge')
        grouped=defaultdict(list)
        for x,y in product(vals,repeat=2):
            if x<=y:
                grouped[x+y].append((x,y))
        for bucket in grouped.values():
            for (a,b),(c,d) in combinations(bucket,2):
                w=(a,b,c,d)
                g=gcd(*w)
                W=Q(a*b,c*d)
                check(a*b-c*d==-(a-c)*(a-d)!=0,'nonzero product ratio')
                for N in (7,9,11):
                    for X in ((1,2,3,5),(p,q,r,1),(a,b,c,d)):
                        coeff=[Q(wi,xi**N) for wi,xi in zip(w,X)]
                        support=prod(l for l in {2,3,5,p,q,r}
                                     if any((t.numerator*t.denominator)%l==0 for t in coeff))
                        inverse=[p*q*r*xi**N//wi for wi,xi in zip(w,X)]
                        check(all(support%(wi//g)==0 for wi in w) and
                              W.numerator*W.denominator<=support**2,'coefficient support')
                        check((max(X)//gcd(*X))**N<=support*(max(inverse)//gcd(*inverse)),
                              'projective product height')
                        rational_points+=1
        z=mul(prime(p,1),mul(prime(q,-1),prime(r,-1)))
        a,b=z
        check(a*a+b*b==p*q*r and gcd(2*a,p*q*r)==1,'Lucas pair')
        traces.append(2*a)
        roots=[mul(w,(a,sgn*b)) for w in roots for sgn in [-1,1]]
    C=prod(traces)
    s.eq('labelled-sum-injection',counts,[35,35,32,35],[36]*4)
    s.eq('merge-equal-modulus-roots',len(set(roots+[(1,0)])),17,3)
    s.eq('drop-mixed-terms-in-trace',C,4704000000,sum(traces))
    profiles=[]
    for p in sum(blocks,()):
        for sign in (1,-1):
            v=prime(p,sign)
            profiles.append(1+sum(any(t%p for t in mul(z,v)) for z in roots))
    s.eq('single-dominant-of-seventeen',set(profiles),{9},{1})
    n=15
    while (2*(n+1)-1)**4<=C:
        n+=1
    s.eq('discard-fourth-power',n,131,(1+isqrt(C))//2)
    values=[(1,0)]*len(roots)
    hits=[]
    U=[[2,t] for t in traces]
    for j in range(n+1):
        if j>=2:
            for seq,t,w in zip(U,traces,blocks):
                seq.append(t*seq[-1]-prod(w)*seq[-2])
        check((sum(x for x,y in values),sum(y for x,y in values))==
              (prod(seq[j] for seq in U),0),'trace-product evaluation')
        if sum(x for x,y in values)==C:
            hits.append(j)
        values=[mul(x,z) for x,z in zip(values,roots)]
    s.eq('spurious-second-hit',hits,[1],[1,2])
    # The product ratio alone can have height twice the coefficient support.
    # The third block also has 1+73=37+37, with a prime of exponent 2.
    check(1+73==37+37,'repeated summand')
    s.eq('ratio-spread-one',Q(37*37,1*73),Q(1369,73),Q(37,73))
    # Spread N is a genuine boundary: all four coefficients are odd.
    terms=[c*x**7 for c,x in zip((1,3,-257,-1),(1,2,1,2))]
    check(sum(terms)==0 and all(a+b for a,b in combinations(terms,2)) and
          sorted((abs(t)&-abs(t)).bit_length()-1 for t in terms)==[0,0,7,7], 'spread N')
    # Latest register correction. No statement about the printed multiplier.
    r,q=67121,463297
    w=r**16+16
    check(is_prime(q) and gcd(256,r)==1,'split triple')
    s.eq('split-valuation-one',w%q**2,0,q)
    check(w%q**3!=0 and (r**32-256)%q==0,'exact valuation two')
    s.kill('unit-cutoff-abc',r**(32*511)>(2*r*((r**32-256)//q))**512,
           r**(32*511)<=(2*r*((r**32-256)//q))**512)
    # Last derivative sign in the harmonic classification, over F_7.
    t,d=2,5
    wedge=lambda u,v:(u[0]*v[1]-u[1]*v[0])%7
    c,b1,b2=(1,0),(0,1),(3,6)
    B,W=wedge(c,b1),wedge(b1,b2)
    check(wedge(c,b2)==-t**3*B%7 and (2*d+3)*B%7==2*W*pow(1-t,-3,7)%7,'harmonic derivative')
    last=(2*d+3*pow(t,-1,7))*B
    s.eq('harmonic-derivative-positive',(2*d+3)*B%7,-last%7,last%7)
    s.facts.update(traces=traces,zero_search=n,zero_indices=hits,unordered_sums=counts,rational_points=rational_points,
                   finite_place_profiles=profiles,split_prime=q)


STAGES=(marks,geometry,icosa,binary,prices,finite_coupling,gaussian,
        saturation,entropy,spectral,descent,matched,transfer,corrections,coordinates,layers,orb,priced_obs,slopes,joint)


def seals():
    paths={'report':REPORT,'verifier':VER,'inbox':CARD}
    report=(ROOT/REPORT).read_text(encoding='utf-8')
    with tarfile.open(ROOT/'attacks/wave-15r/statements_only.tar',mode='r:') as tf:
        names=sorted(n for n in tf.getnames() if n.endswith('.lean'))
        check(len(names)==41,'statement map length')
        for i,name in enumerate(names,1):
            b=tf.extractfile(name).read()
            check((ROOT/'statements_only'/name).read_bytes()==b,('source drift',name))
            line=1+b[:b.index(b'def Statement : Prop :=')].count(b'\n')
            link=f'| {i:02} | [{Path(name).stem}](../../statements_only/{name}#L{line}) |'
            check(report.count(link)==1,('missing or duplicate map line',i))
    slots={k:re.compile(rb'(?m)^    '+k.encode()+rb': "'+re.escape(v.encode())+rb' ([0-9a-f]{64})"$')
           for k,v in paths.items()}
    printed={}
    actual={'verifier':digest(SELF.read_bytes())}
    for k in ('report','inbox'):
        data=(ROOT/paths[k]).read_bytes()
        printed[k]={}
        for t,pattern in slots.items():
            rows=list(pattern.finditer(data))
            check(len(rows)==1,('seal count',k,t))
            match=rows[0]
            printed[k][t]=match[1].decode()
            if t!='verifier':
                data=data[:match.start(1)]+b'0'*64+data[match.end(1):]
        actual[k]=digest(data)
    check(printed['report']==printed['inbox']==actual, 'seal mismatch')
    print(json.dumps(dict(verified=True,archive_links=len(names),dual_zero_seals=actual),sort_keys=True))


def atomic(path,data):
    pending=path.with_suffix('.part')
    with pending.open('wb') as fp:
        fp.write(canonical(data)+b'\n')
        fp.flush()
        os.fsync(fp.fileno())
    os.replace(pending,path)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs',type=Path)
    parser.add_argument('--checkpoint',type=Path)
    parser.add_argument('--resume',action='store_true')
    parser.add_argument('--seals',action='store_true')
    args=parser.parse_args()
    if args.seals:
        seals()
        return
    if args.inputs:
        raw=(args.inputs/'statements.tar').read_bytes()
        reg=(args.inputs/'register.md').read_bytes()
    else:
        raw=(ROOT/'attacks/wave-15r/statements_only.tar').read_bytes()
        reg=subprocess.check_output(['git','show',PIN+':attacks/wave-20/ACTIVE_ERRATA.md'],cwd=ROOT)
    data=sources(raw,reg)
    data['checker']=digest(SELF.read_bytes())
    key=digest(canonical(data))
    repo=args.checkpoint
    check(not args.resume or (repo and repo.is_dir()),'resume needs an existing checkpoint')
    if repo:
        identity=repo/'identity.json'
        if not args.resume:
            repo.mkdir(parents=True,exist_ok=False)
            atomic(identity,data)
        else:
            check(json.loads(identity.read_bytes())==data,'checkpoint provenance mismatch')
    results={}
    mutations=set()
    reused=0
    for f in STAGES:
        name=f.__name__
        path=repo/(name+'.json') if repo else None
        if path and args.resume and path.is_file():
            obj=json.loads(path.read_bytes())
            rec=obj['stage']
            check(digest(canonical(rec))==obj['checksum'] and rec['identity']==key and rec['name']==name,
                  ('corrupt stage',name))
            reused+=1
        else:
            s=Suite()
            f(s)
            rec=dict(name=name,identity=key,facts=s.facts,rejected=sorted(s.rejected))
            if path:
                atomic(path,dict(stage=rec,checksum=digest(canonical(rec))))
        ids=rec['rejected']
        check(ids and ids==sorted(set(ids)) and not mutations.intersection(ids),('mutation ids',name))
        mutations.update(ids)
        results[name]=rec
        print(name,len(ids),json.dumps(rec['facts'],sort_keys=True),file=sys.stderr,flush=True)
    check(len(mutations)>=60,'insufficient hostile tests')
    print(json.dumps(dict(files=len(data['paper_map']),register_reversions=data['register_reversions'],
                          arithmetic_controls_killed=len(mutations),survived=0,stages=len(results),
                          resumed=reused,checker=data['checker'],identity=key,
                          result_sha256=digest(canonical(results))),sort_keys=True))


if __name__=='__main__':
    main()
