#!/usr/bin/env python3
"""Wave 20 geometric round four: exact witnesses, not proofs of the paper theorems.
From repository root: python3 -B attacks/checks/astra63_w20_spar4_prym_genus3_higherg_bmy_check.py --selftest
For a detached copy pass --repo PATH. No network, shell commands or archive extraction.
"""
import argparse
import ast
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from io import BytesIO
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb, gcd, isqrt, lcm, prod
from pathlib import Path
import tarfile
import sympy as S


def check(value, message):
    if not value:
        raise AssertionError(message)


def pins(repo):
    raw = (repo / 'attacks/wave-15r/statements_only.tar').read_bytes()
    check(len(raw) == 346624 and sha256(raw).hexdigest() ==
          'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8', 'archive bytes')
    markers = {
        'EffectiveMordellSharp': [(79, 'SmoothPlane'), (100, 'fieldTerm'), (103, 'Mordell'), (105, '2 ^ 420')],
        'BogomolovMiyaokaYau': [(209, 'Real.log a'), (245, 'if 3 * s'), (247, 'sInf'), (248, '1 / q.1.2'),
                               (271, 'RankEq'), (280, 'BoundsWith'), (283, 'detDegree'), (287, 'tau C l'),
                               (288, '2 * g + 1'), (313, 'ComputableBounds')],
        'EffectiveSubspace': [(29, 'Fin.cons 1 l'), (33, 'leftHandSide'), (38, 'Frames'), (50, 'singleBound'),
                              (65, 'finrank ℚ K'), (66, 'singleBound'), (68, '4 ^ r * (r + 1) ^ 2')],
        'VojtaConjecture': [(22, 'Bounded'), (218, 'Atlas'), (312, 'exceptional'), (316, 'IsModulus'),
                           (325, 'truncatedCount'), (343, 'logRoot F'), (385, 'vojtaExplicit')],
        'LangSilvermanConjecture': [(53, 'InLogLattice'), (90, 'relFaltingsHeight'), (330, 'Embedding.canon'),
                                    (335, 'Below'), (339, 'Eventually'), (340, 'relFaltingsHeight'),
                                    (341, 'Semistable'), (355, 'Generates'), (377, 'HeightGap')],
        'AbcInequalityFields': [(19, 'logarithmicRadical'), (45, 'SharpInequalityAt'), (47, 'discr F'),
                                (57, 'SharpInequalityAllDegrees'), (68, 'SharpInequalityFixedDegree')]}
    with tarfile.open(fileobj=BytesIO(raw), mode='r:') as t:
        regular = [m for m in t if m.isfile()]
        check(len(regular) == 41 and sum(m.size for m in regular) == 314896, 'member inventory')
        for name, marks in markers.items():
            src = t.extractfile('statements_only/' + name + '.lean').read().decode().splitlines()
            for i, token in marks:
                check(token in src[i - 1], f'{name}:{i} {token}')
    for name, digest in [
        ('spar3_nonhyperelliptic_and_marked_rw', '98b2255c1f584c1a47ff170aead62ed8829c9a1599b7aedab4f7f3d1ef1ec971'),
        ('radical_census_rf_and_e12_langsilverman', '1f6b94cfe093a82fd82d5f797649fd9cbf0f3bf4febf5eb6b7ffbfed32f45d75'),
        ('spar2_bmy_cluster1_collapse_vojta_iter_and_tail', 'ba9d30f88939623fc3ba4842812ebd96eb9dba59887b478e2ca21c9935c694fa')]:
        path = repo / ('attacks/wave-20/astra63_w20_' + name + '.md')
        check(sha256(path.read_bytes()).hexdigest() == digest, 'predecessor ' + name)
    return sum(map(len, markers.values()))


def horn(repo, promote=False, lose_slope=False):
    # Read four literal strings as data only. Do not execute the earlier verifier.
    src=(repo/'attacks/checks/astra63_w20_spar2_bmy_cluster1_collapse_check.py').read_bytes()
    check(sha256(src).hexdigest()=='cc4389d85cd9aa6b42d681cecf164f3361c30a4087ac2936c48b7dd62c89735e', 'rule source')
    text={s.targets[0].id:ast.literal_eval(s.value) for s in ast.parse(src).body
          if isinstance(s,ast.Assign) and isinstance(s.targets[0],ast.Name)
          and s.targets[0].id in {'ROWS','COMMON','FREE','PRINT'}}
    rows={n:(int(l),r) for n,l,r in (line.split() for line in text['ROWS'].splitlines())}
    nodes=set(rows)
    with tarfile.open(repo/'attacks/wave-15r/statements_only.tar','r:') as tf:
        check(nodes=={Path(m.name).stem for m in tf if m.isfile()} and len(nodes)==41, 'vertex labels')
        for n,(l,_) in rows.items():
            lines=tf.extractfile('statements_only/'+n+'.lean').read().decode().splitlines()
            check(lines[l-1].startswith('def Statement : Prop :=') and
                  'theorem statement : Statement := sorry' in lines[l:], 'wrapper '+n)
    def digest(edges):
        return sha256(json.dumps(sorted([sorted(x),y] for x,y in edges),separators=(',',':')).encode()).hexdigest()
    def close(seed,edges):
        out=set(seed)
        while True:
            fresh={y for x,y in edges if x<=out}-out
            if not fresh:
                return out
            out|=fresh
    out=[]
    for mode,bmy in [('FREE',False),('FREE',True),('PRINT',False)]:
        free=mode=='FREE'
        edges={(frozenset(t[:-1]),t[-1]) for key in ('COMMON',mode) for t in map(str.split,text[key].splitlines())}
        if bmy:
            edges.update((frozenset({'BogomolovMiyaokaYau'}),h) for h in
                         ('AbcInequalityRationals','SzpiroConjecture','SzpiroConjectureSharp'))
        check(digest(edges)==({(True,False):'c00987fac5cfc7fc0154fe5b8d0c4bd341eec90ca1c0624fcae9a607d4f0369a',
                               (True,True):'1b5ecf2100d5a27236648bf3a2eea4d71b80c70c28edf66d1849ee3a451decd4',
                               (False,False):'09ef11b98b78fa5db327fb3d62a9d683a33385fc5baa41160a36551301747d46'}[free,bmy]), 'old projection')
        sub='EffectiveSubspace'
        if (free and not lose_slope) or promote:
            edges.add((frozenset({'VojtaConjecture'}),sub))
        check(all(x and x<=nodes and y in nodes for x,y in edges), 'rule labels')
        basis={f for f,(_,c) in rows.items() if c in ('B' if free else 'BP')}
        if free:
            basis.remove(sub)
        blocks=[{f,'MordellPlaneCurves'} if not free and f=='EffectiveMordell' else {f} for f in basis]
        check(sum(map(len,blocks))==len(set.union(*blocks)), 'disjoint mandatory blocks')
        check(all(not (close(nodes-B,edges)&B) for B in blocks), 'block complement')
        check(close(basis,edges)==nodes, 'full forward closure')
        check(len(edges)==(52 if bmy else 49 if free else 17) and len(basis)==(20 if free else 28), 'projection size')
        out.append((len(edges),len(basis),digest(edges)))
    return out


def prym(skip_complement=False, drop_incidence=False):
    labels = set()
    for mask in range(1, 255):
        if mask.bit_count() % 2 == 0:
            labels.add(mask if skip_complement else min(mask, mask ^ 255))
    check(Counter(min(t.bit_count(), 8 - t.bit_count()) for t in labels) == {2: 28, 4: 35}, 'Prym labels')
    x = S.Symbol('x')
    for b in (2, 4):
        A = prod(x - i for i in range(b))
        B = prod(x - i for i in range(b, 8))
        check(S.resultant(A, B, x) != 0 and S.discriminant(A * B, x) != 0, 'distinct marks')
        check(((b - 2) // 2, (6 - b) // 2) == ((0, 2) if b == 2 else (1, 1)), 'product genera')
    whole = frozenset(range(4))
    pairs = [frozenset(a) for a in combinations(range(4), 2)]
    parts = {frozenset((a, whole - a)) for a in pairs}
    flags = [(a, i) for a in pairs for i in a]
    for i, j in combinations(range(4), 2):
        def move(x):
            return {i: j, j: i}.get(x, x)
        def transport(a):
            return frozenset(map(move, a))
        def defects(items, action):
            return sum(action(a) != a for a in items) // 2
        defects_list = [defects(whole, move), defects(parts, lambda u: frozenset(map(transport, u))),
                        defects(pairs, transport), defects(flags, lambda t: (transport(t[0]), move(t[1])))]
        if drop_incidence:
            defects_list[-1] = 2 * defects_list[-2]
        check(defects_list == [1, 1, 2, 5], 'transposition flags')
        check([1 - d + 5 * h for d, h in zip((4, 3, 6, 12), defects_list)] == [2, 3, 5, 14], 'genera')
    return len(labels)


def rho(G, s):
    return 3*s if 3*s <= G else 2*G - Q(G*G, 3*s)


def price(G, b, k, e):
    return 1 - Q(1, e) + rho(G, Q(b, e*k)) / (2*G*e)


def signatures(bound=32, bridge=4):
    profiles = set()
    cnt = 0
    for m in range(3, bound + 1):
        for a in combinations_with_replacement(range(1, m), 4):
            if sum(a) % m or gcd(m, *a) != 1:
                continue
            E = [m // gcd(m, u) for u in a]
            L = 2*m - sum(gcd(m, u) for u in a)
            if not L:
                continue
            check(L >= 2 and L % 2 == 0, 'genus')
            G = L // 2
            qs = [m // gcd(m, a[0] + a[j]) for j in (1, 2, 3)]
            check((2*lcm(*qs)) % m == 0 and m <= 2*max(qs)**3, 'large cusp')
            us = [Q(1, 2) - Q(1, e) for e in E]
            K = m*(1 - sum(Q(1, e*e) for e in E))
            check(sum(us)*m == L and K == L - m*sum(x*x for x in us), 'determinant')
            Al = []
            for j, q in enumerate(qs, 1):
                other = [i for i in range(1, 4) if i != j]
                c = bridge if E[0] == E[j] == 2 or all(E[i] == 2 for i in other) else 1
                b = Q(m, c)
                # Compute the stable reciprocal sum independently via both components.
                sides = [[0, j], other]
                bridge_sides = 0
                for h, l in sides:
                    D = gcd(m, a[h], a[l])
                    n, connections = m // D, m // (q*D)
                    two_g = 2 + n - n//E[h] - n//E[l] - connections
                    check(two_g >= 0 and two_g % 2 == 0, 'component genus')
                    bridge_sides += int(two_g == 0 and connections == 2)
                check(bridge_sides <= 1, 'both sides contracted')
                factor = 1 + bridge_sides
                nodes = m // (q*factor)
                check(Q(nodes*q, factor) == b, 'stable reciprocal')
                check(Q(nodes*factor, q) == Q(m, q*q), 'total thickness')
                alpha = Q(G*G, 3*b*L)
                check(alpha >= Q(1, 36), 'minimum loss')
                Al.append(alpha)
                profiles.add((G, b, q))
            check(K/L + sum(Al) <= 1, 'signature slack')
            check(G*sum(Q(m, q*q) for q in qs) <= (2*G+3)*K, 'boundary comparison')
            cnt += 1
    for G, b, q in profiles:
        for k in range(1, 17):
            e = q // gcd(q, k)
            alpha = Q(G, 6*b)
            p = price(G, b, k, e)
            gap = Q(max(0, G*e*k - 3*b)**2, 3*b*2*G*e*e*k)
            check(p == 1 - alpha*k + gap and p >= 1 - Q(k, q), 'affine price')
    return cnt, len(profiles)*16


def elliptic_step(left_extra=1, cap=4):
    x = S.symbols('x')
    f = x**2*(3-2*x)
    check(S.expand(1-f-(1-x)**2*(1+2*x)) == 0 and S.expand(S.diff(f, x) - 6*x*(1-x)) == 0, 'cubic passport')
    E = x*(x-1)*(2*x+1)
    check(S.discriminant(E, x) != 0 and E.subs(x, S.Rational(3, 2)) == 3, 'elliptic origin')
    cards = []
    for poly in (f, 1-f):
        indices = []
        for a, k in S.roots(poly, x).items():
            indices += [2*k] if E.subs(x, a) == 0 else [k, k]
        cards.append(sorted(indices))
    cards.append([2*S.degree(f, x)])
    check(cards == [[1, 1, 4], [2, 4], [6]], 'passports')
    check(sum(t-1 for inds in cards for t in inds) == 12, 'elliptic Belyi')
    total = Q(0)
    for j, inds in enumerate(cards):
        def payment(k):
            return price(1, Q(3, 2), k, 1) if j == 1 else price(1, 6, k, 6//gcd(6, k))
        a = Q(1, 9) if j == 1 else Q(1, 36)
        for k in range(1, 145):
            check(payment(k) <= 1 - a*gcd(k, cap), 'contact cap')
        for k in inds:
            check(payment(k) == 1 - a*k, 'affine at packet')
            check(all(payment(k*t) <= payment(k) for t in range(1, 49)), 'multiple contact')
            total += 4*payment(k)
    check(2*price(1, Q(3, 2), 6, 1) == Q(3, 4) > Q(2, 3), 'cyclic-six failed cap')
    C = (24*Q(5, 6) - total + 3*Q(35, 36) - left_extra)/2
    check((total, C, 1/C, Q(71, 72)/C) == (20, Q(23, 24), Q(24, 23), Q(71, 69)), 'fourth branch different')
    for d0, gamma, ra, l, rb in product(range(1, 9), range(5), range(8), range(1, 10), range(4)):
        s = d0 + 2 - 2*gamma + ra
        if s >= 3:
            check(l + 2 - 2*gamma + rb - s + ra == l - d0 + rb, 'two Riemann-Hurwitz counts')
    return cards, 1/C, Q(71, 72)/C


def towers(limit=9, split=True, ternary_ones=6, charge=True):
    # Full passports on normalized fibre products. Count all words, not only
    # distinct left degrees. Triple-step initial map is a cubic over the w-line.
    w=S.Symbol('w')
    F=S.cancel((w**4-1)/(w-1))
    check(S.discriminant(F,w)!=0 and F.subs(w,1)==4, 'ternary elliptic cover')
    init={(0,1):3,(1,3):1,(2,3):1}
    new={2:{(1,4):1,(2,4):1},3:{(0,3):9,(0,1):ternary_ones,(1,4):9,(2,4):9}}
    ram={2:((2,),(2,),(1,1)),3:((3,),(3,),(3,))}
    degrees=set()
    def prove(old,d,l,depth):
        check(all(sum(k*c for (j,k),c in old.items() if j==i)==l for i in range(3)), 'packet counts')
        check(old[0,1]>=3, 'three simple zeros')
        m=sum(old.values())
        twice_genus=l+2-m
        R=twice_genus+1-d
        check(twice_genus>=0 and twice_genus%2==0 and R>=0, 'tower genus and different')
        cost=Q(0)
        for (j,k),count in old.items():
            b,e=(Q(3,2),1) if j==1 else (6,6//gcd(6,k))
            p=price(1,b,k,e)
            check(p==1-Q(k,6*b), 'tower affine window')
            cost+=p*count
        C=(l*Q(5,6)-cost+3*Q(35,36)-(R if charge else 0))/d
        check(1/C==Q(12*d,12*d-1) and (1-Q(1,36*d))/C==Q(36*d-1,36*d-3), 'sharp tower slopes')
        degrees.add(d)
        count=1
        if depth:
            for t in (2,3):
                pkt=Counter({key:v*l for key,v in new[t].items()})
                for (j,k),c in old.items():
                    for e in ram[t][j]:
                        g=gcd(e,k)
                        pkt[0,k//g]+=c*(g if split else 1)
                count+=prove(pkt,d*t,l*(4 if t==2 else 36),depth-1)
        return count
    count=prove(init,1,3,limit)
    check(count==2**(limit+1)-1 and len(degrees)==comb(limit+2,2), 'word and degree counts')
    return count,len(degrees),max(degrees)


def transfers(pole_lcm=True, move_scale=1, step_loss=2, wrong_lambda=False):
    x, r, w, t, v = S.symbols('x r w t v')
    F4 = x**4 + w**4 - 1
    D8 = w**4 - x**3 - 1
    for f in (F4, D8):
        check(S.groebner([f, S.diff(f, x), S.diff(f, w)], x, w).contains(S.Integer(1)), 'smooth affine quartic')
    check(S.discriminant(x**3+1, x) == -27, 'cubic branch')
    xi=(1+S.sqrt(-3))/2
    lam=xi if wrong_lambda else 1-xi
    check(S.expand(((1+xi)*t-1)**3+1-(1+xi)**3*t*(t-1)*(t-lam))==0, 'fourth branch placement')
    # The point at infinity has nonzero Z derivative on D8, X derivative on F4.
    for f, point in ((w**4-x**3*t-t**4, {x:1, w:0, t:0}), (x**4+w**4-t**4, {x:1, t:0})):
        check(any(S.diff(f, z).subs(point).is_number and S.diff(f, z).subs(point) != 0 for z in (x,w,t)), 'infinity gradient')
    for k in range(1, 129):
        e = 4//gcd(4,k)
        pole = lcm(e, e) if pole_lcm else e*e
        check(1-Q(1, pole) == 1-Q(gcd(4,k), 4), 'simultaneous Kummer pole')
        for j in (1, 3, -3, -1, 5, -7):
            check(4//gcd(4, j*k) == e, 'odd exponent inertia')
        d = 2//gcd(2,k)
        check(Q(gcd(4,d*k//2),d) >= Q(gcd(4,k), 2), 'step contact')
    for b, c in product(range(4, 98, 2), range(9)):
        canonical = Q(3*b+2*c-8, 4)
        check(canonical-Q(3*(b-3)+2*c, 4) == Q(1, 4), 'fourth mark subtraction')
    for N, indices in [(16, (4,4,4)), (12, (3,4,12))]:
        check(N*(1-sum(Q(1,j) for j in indices)) == 4, 'triangle canonical degree')
    A = -(r-1)**2/(4*r)
    B = 1-((r-S.I)/(r+S.I))**4
    check(S.cancel((1-A)-(r+1)**2/(4*r)) == 0, 'left map')
    check(S.cancel(B-8*S.I*r*(r**2-1)/(r+S.I)**4) == 0, 'right map')
    check(S.expand(S.discriminant(r**2+(4*x-2)*r+1, r)-16*x*(x-1)) == 0, 'left discriminant')
    C,u,vv,w0 = [Q(1,2)]*4
    for n in range(1, 65):
        C,u,vv,w0 = 2*C-2+2*vv+2*w0, u/step_loss, u/2, u
        check(C+u+vv+w0 == 2 and C == 2-Q(2, 2**n), 'state invariant')
        check(2/C == Q(2**n, 2**n-1) and (u,vv,w0) == (Q(1,2**(n+1)),)*2+(Q(1,2**n),), 'slopes')
    s = S.sqrt(3)
    X = (2-x)/(x+1)
    W = s*move_scale*w/(x+1)
    check(S.cancel((W**4-X**3-1)-9*D8/(x+1)**4) == 0, 'D8 involution')
    check(S.cancel((2-X)/(X+1)-x) == S.cancel(s*W/(X+1)-w) == 0, 'involution square')
    u0 = w/(x+1+s)
    v0 = (x+1-s)/(x+1+s)
    check(S.cancel(W/(X+1+s)-u0) == S.cancel((X+1-s)/(X+1+s)+v0) == 0, 'elliptic coordinates')
    RHS = (1-v**2)*(2-s+(2+s)*v**2)
    check(S.cancel(16*s*u0**4 - RHS.subs(v,v0) - 16*s*D8/(x+1+s)**4) == 0, 'D8 quotient')
    check(S.expand(v**4*RHS.subs(v, 1/v) - (v**2-1)*((2-s)*v**2+2+s)) == 0, 'second quotient')
    return 64


def sol_variant(extra=2, dyadic=2, scale=4):
    z,u,v,x=S.symbols('z u v x')
    A=(1-u)**2/(2*(1+u**2))
    check(S.cancel(1-A-(1+u)**2/(2*(1+u**2)))==0, 'real quadratic chart')
    check(S.expand(S.discriminant(2*z*(1+u**2)-(1-u)**2,u)-16*z*(1-z))==0, 'quadratic twist')
    check(S.expand((1-u)*(1+u)*(1+u**2)-(1-u**4))==0, 'second-root saving')
    # Degree four final root, not two independent fourth roots, after a step.
    check(Q(5,4)+dyadic+3<=7, 'first defect constant')
    for n in range(1,65):
        a=Q(1,2**n)
        p1,p2=1-a,1-extra*a
        check(min(p1,p2)>=0 and 4*(1-a)-p1-p2==2-a, 'two extra contacts')
        check((1-a)+(2-a)+dyadic<=5, 'iterated defect constant')
        check(a/4/2==Q(1,2**(n+3)), 'defect credit')
    # Duplication on the j=0 factor. The map has degree four after
    # bringing the displayed degree-four rational function to projective form.
    check(S.cancel((3*x**2)**2/(4*(x**3+1))-2*x-x*(x**3-8)/(4*(x**3+1)))==0, 'duplication')
    check(S.resultant(x*(x**3-8),4*(x**3+1),x)!=0, 'no cancellation')
    U=scale*u**2/v**4
    V=4*u*(1+u**4)/v**6
    check(S.rem(S.cancel((V**2-U**3-4*U)*v**12),v**4+u**4-1,v)==0, 'square abscissa')
    check(S.expand((1+S.I)**4)==-4, 'quartic twist')
    for e in (2,3):
        zero=Q(1,4) if e==2 else Q(1,3)
        check(e*(1-zero-Q(1,2)-Q(1,4*e))==Q(1,4), 'elliptic radical margin')
    return 64


def modular(drop_diag=False):
    I = (1,0,0,1)
    def canonical(x, n):
        return min(tuple(z % n for z in x), tuple(-z % n for z in x))
    def mul(x, y, n):
        a,b,c,d=x
        e,f,g,h=y
        return canonical((a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h), n)
    def inv(x,n):
        a,b,c,d=x
        return canonical((d,-b,-c,a), n)
    def elements(n):
        return {canonical((a,b,c,d),n) for a,b,c,d in product(range(n), repeat=4) if (a*d-b*c)%n == 1}
    def closure(gens,n):
        found, todo = {I}, [I]
        while todo:
            g=todo.pop()
            for h in gens:
                gh=mul(g,h,n)
                if gh not in found:
                    found.add(gh)
                    todo.append(gh)
        return found
    def comm(x,y,n):
        return mul(mul(x,y,n), inv(mul(y,x,n),n),n)
    def conjugate(g,u,n):
        return mul(mul(g,u,n),inv(g,n),n)
    G={n: elements(n) for n in (2,6,8,12)}
    check([len(G[n]) for n in G] == [6,72,192,576], 'level orders')
    check([1+len(G[n])//12-len(G[n])//(2*n) for n in (6,8,12)] == [1,5,25], 'modular genera')
    A,B=(1,2,0,1),(1,0,-2,1)
    G28={g for g in G[8] if canonical(g,2)==I}
    check(G28==closure([A,B],8) and len(G28)==32, 'level two generators')
    check(comm(A,B,8)==canonical((5,0,0,5),8), 'Fermat commutator')
    check(len({comm(a,b,8) for a in G28 for b in G28})==2, 'Fermat maximal abelian')
    check(all(len(closure([a],8))<=4 for a in G28), 'exponent four')
    G6der=closure({comm(a,b,6) for a in G[6] for b in G[6]},6)
    V4={a for a in G6der if canonical(a,2)==I}
    check(len(G6der)==12 and len(V4)==4 and all(mul(a,a,6)==I for a in V4), 'cusp translations')
    ker={g for g in G[12] if canonical(g,6)==I}
    check(len(ker)==8 and all(mul(k,k,12)==I for k in ker), 'level twelve kernel')
    N=(1,6,0,1)
    parabolic=closure([(1,1,0,1)],6)
    fibers={}
    for g in G[12]:
        cusp=min(mul(g,h,6) for h in parabolic)
        v=(g[0]%2,g[2]%2)
        k=conjugate(g,N,12)
        if drop_diag and v==(1,1):
            k=mul(N,(1,0,6,1),12)
        fibers.setdefault(v,{}).setdefault(cusp,set()).add(k)
    check(len(fibers)==3 and all(len(d)==4 for d in fibers.values()), 'three groups of four cusps')
    inertia=[]
    for data in fibers.values():
        es=set().union(*data.values())
        check(len(es)==1, 'common inertia on a level two cusp')
        inertia.extend(es)
        a=next(iter(data))
        check({min(mul(mul(v,a,6),h,6) for h in parabolic) for v in V4}==set(data), 'V4 orbit')
    check(closure(inertia,12)==ker, 'independent cusp inertia')
    check(all(conjugate((1,2,0,1),k,12)==k for k in ker), 'order-three action')
    return [len(G[n]) for n in G], [len(x) for x in fibers.values()]


def exterior(k, weak=False, unsigned=False):
    # Non-coordinate presentation: span the k-1 retained M lines plus one outside.
    r=6
    items=tuple(range(r))
    cols=list(combinations(items,k))
    mat=S.Matrix([[pow(i+1,j) for j in items] for i in items])
    check(mat.det()!=0 and (k-1)*(r-k)>k, 'strict gap')
    target=S.Matrix([mat[:k,list(c)].det() for c in cols])
    equations=[]
    for missing,extra in product(range(k),range(k,r)):
        U=[j for j in range(k) if j!=missing]+[extra]
        pl={c:mat[U,list(c)].det() for c in cols}
        contractions=0 if weak else k-2
        for C in combinations(items,contractions):
            for D in combinations(items,2*k-contractions):
                row=[]
                for J in cols:
                    rem=tuple(t for t in J if t not in C)
                    if len(rem)!=k-contractions or not set(rem)<=set(D):
                        row.append(0)
                        continue
                    other=tuple(t for t in D if t not in rem)
                    flips=sum(x>y for x in C for y in rem)+sum(x>y for x in rem for y in other)
                    row.append(pl[other]*(1 if unsigned else (-1)**flips))
                if any(row):
                    equations.append(row)
    eq=S.Matrix(equations)
    check((eq*target).is_zero_matrix, 'exterior signs')
    rank=eq.rank()
    check(rank==comb(r,k)-1, 'one-dimensional section')
    return rank


def height_test(budget=4):
    for r in range(2,65):
        for k in range(1,r):
            z=comb(r,k)-1
            # Two independent estimates on the constant and the H-coefficient.
            check(max(z*(r*r+r),z*(r-1))<=budget**r*(r+1)**2, 'normal budget')
    check(4**5*6**2==36864 and 4**6*7**2==200704, 'small ranks')


def jets(ignore_third=False, scalar_only=False, erase_normal=False):
    u,v,w,a,b=S.symbols('u v w a b')
    args=u,v,w
    pairs=[(u**2,u**3),(u**2,v**2),(u*v,u*w),(u**2+v**2+w**2,u**2+2*v**2+3*w**2)]
    cards=[]
    for i,(f,g) in enumerate(pairs):
        h1,h2=(S.hessian(t,args) for t in (f,g))
        gauss=(a*h1+b*h2).rank() if scalar_only else h1.col_join(h2).rank()
        singular=S.expand((a*h1+b*h2).det())==0
        if i==2:
            check(gauss==3 and singular, 'singular pencil')
        row=S.Matrix([[1,u,v,w,f,g]])
        c=[]
        mat=S.zeros(0,6)
        choices=[]
        for j in range(3 if ignore_third else 4):
            ops=list(combinations_with_replacement(args,j))
            pieces=[(op,row.diff(*op) if op else row) for op in ops]
            old=mat.rank()
            mat=mat.col_join(S.Matrix.vstack(*(l for _,l in pieces)))
            c.append(mat.rank()-old)
            choices.append(list(combinations(pieces,c[-1])))
            if mat.rank()==6:
                break
        check(sum(c)==6, 'jet flag')
        weight=sum(j*t for j,t in enumerate(c))
        cards.append((gauss,tuple(c),weight))
        # Include every derivative choice, not one selected scalar Hessian.
        for axis in args:
            def order(t):
                return min(j for (j,),_ in S.Poly(t,axis).terms())
            m=sum(order(t) for t in row)
            lines=[]
            for blocks in product(*choices):
                picked=[z for block in blocks for z in block]
                det=S.expand(S.Matrix.vstack(*(l for _,l in picked)).det())
                if det!=0:
                    count=sum(op.count(axis) for op,_ in picked)
                    lines.append((order(det),0 if erase_normal else count))
            check(bool(lines), 'nonzero jet tensor')
            for den in range(1,10):
                for num in range(den+1):
                    bound=min(den*ord0+num*count for ord0,count in lines)
                    check(bound>=num*m, 'adapted valuation')
    check(cards==[(1,(1,3,1,1),8),(2,(1,3,2),7),(3,(1,3,2),7),(3,(1,3,2),7)], 'Gauss table')
    return cards


def log_chart(forget_exceptional=False):
    # Monomial u=x^a*y^b. The primitive log column is (a,b), and
    # d u / (x^(a-1) y^(b-1)) = a*y dx + b*x dy.
    x,y=S.symbols('x y')
    for a,b in product(range(1,6),repeat=2):
        t=x**a*y**b
        row=[S.cancel(z*S.diff(t,z)/t) for z in (x,y)]
        check(row==[a,b], 'primitive logarithmic column')
        for i,j in product(range(5),repeat=2):
            if i+j:
                # Ordinary primitive form contributes i+j to the multiplier,
                # reduced input components can pay for the removed factors.
                for protect in product((0,1),repeat=2):
                    hits=sum(e*(n>0) for e,n in zip(protect,(i,j)))
                    zero=sum((1-e)*n for e,n in zip(protect,(i,j)))
                    if forget_exceptional and i*j:
                        zero=0
                    check((a*i+b*j>0)<=zero+hits, 'base truncation support')
    return 25*24*4


def different(tame_only=False):
    def vp(n,p):
        count=0
        while n%p==0:
            count+=1
            n//=p
        return count
    for p in (2,3,5,7):
        for e in range(1,257):
            # Absolute different for T^e-p, and valuation classes for a
            # general Eisenstein derivative. This attains the wild upper bound.
            terms=[j-1+e*vp(j,p) for j in range(1,e+1)]
            check(len({t%e for t in terms})==e, 'derivative residues')
            upper=e-1+(0 if tame_only else e*vp(e,p))
            check(terms[-1]<=upper and p**vp(e,p)<=e, 'wild different')
    return 4*256


def prime_packet(p, offset=0):
    # Prove primality by the Pocklington criterion, including the large prime.
    # No reliance on probable-prime answers above the deterministic range.
    def certified(n, factors):
        F=prod(q**a for q,a in factors.items())
        if (n-1)%F or F*F<=n:
            return False
        if pow(2,n-1,n)!=1:
            return False
        for q in factors:
            if not any(pow(b,n-1,n)==1 and gcd(pow(b,(n-1)//q,n)-1,n)==1 for b in range(2,25)):
                return False
        return True
    primes=[]
    for i in range(1,p):
        bits=p*p+i
        # For small bit counts also allow elementary trial division.
        if bits<=16:
            q=next(n for n in range(2**bits+1,2**(bits+1),2) if all(n%j for j in range(2,isqrt(n)+1)))
        else:
            h=(bits+1)//2+1
            q=next(1+(1<<h)*j for j in range(1<<(bits-h),1<<(bits+1-h)) if certified(1+(1<<h)*j,{2:h}))
        check(2**bits<q<2**(bits+1), 'prime windows')
        primes.append(q)
    R=prod(primes)
    A=R**p
    h=(p+1)//2
    B=R**h
    # Offsets found once by search in the progression 1 mod B.
    n=A+({3:11,5:59,7:3269}[p]+offset)*B+1
    check(A<n<2*A and certified(n,{q:h for q in primes}), 'auxiliary prime')
    return primes,R,A,n


def tate_units(wrong_depth=False):
    # A fully specified local unit test, independent of the global existence proof.
    p=3
    trials=0
    for i,q in enumerate((1031,2053),1):
        for c in range(1,17):
            # Unit c represents the inverse unit of the Tate parameter.
            u=next(z for z in range(1,10) if pow(z,p,q)*pow(c,i,q)%q!=1)
            b=int(S.n_order(pow(u,p,q)*pow(c,i,q)%q,q))
            U=next((u+t*q)**p*c**i for t in range(2)
                   if pow((u+t*q)**p*c**i,b,q*q)!=1)
            for j in (0,1,2):
                m=b*q**j
                k=(0 if wrong_depth else 1)+j
                check(pow(U,m,q**(k+1))!=1 and (pow(U,m,q**k)-1)%q**k==0, 'Tate unit depth')
                trials+=1
    return trials


def split_family(p, coalesce=False, sign=-1, keep_zero=False):
    primes,R,A,N=prime_packet(p)
    if coalesce:
        N=A
    disc=N*(N-4*A)
    check(disc<0 and disc%N==0 and disc%(N*N)!=0 and gcd(A,N)==1, 'quadratic discriminant')
    T=2*A-N
    for q in primes:
        check(T%q!=0 and (A*A)%(q**(2*p))==0 and (A*A)%(q**(2*p+1))!=0, 'split valuations')
        check((T*T-4*A*A)%q==pow(T,2,q), 'split residue')
    t,a=S.symbols('t a')
    delta=-t*(1+432*t)
    c6=-1-864*t
    check(S.expand(c6**2-1-sign*1728*delta)==0, 'c6 identity')
    check(S.rem((864*t+1)**2-(1-1728*a),432*t**2+t+a,t)==0, 'field of good model')
    for q in (2,3):
        check(432%q==0 and 864%q==0, 'simple Hensel derivative')
    for l in range(1,p):
        residues=sorted((l*i)%p for i in range(0 if keep_zero else 1,p))
        check(residues==list(range(1,p)), 'nonzero components')
        avg=sum(Q(i*i,p*p)-Q(i,p)+Q(1,6) for i in residues)/(p-1)
        check(avg==-Q(1,6*p), 'Bernoulli average')
        check(avg+Q(p-1,6*(p*p+1))<0, 'uniformly negative away from p')
    for q in primes:
        check((q-1)//gcd(q-1,p)>1 and gcd(p*(q-1),q)==1, 'unit lift')
    return p,tuple(primes),N.bit_length()


def mutations(repo):
    cases=[
        ('block complement', lambda:horn(repo,promote=True)),
        ('full forward closure', lambda:horn(repo,lose_slope=True)),
        ('Prym labels', lambda:prym(skip_complement=True)),
        ('transposition flags', lambda:prym(drop_incidence=True)),
        ('stable reciprocal', lambda:signatures(bound=6,bridge=1)),
        ('fourth branch different', lambda:elliptic_step(left_extra=0)),
        ('contact cap', lambda:elliptic_step(cap=6)),
        ('packet counts', lambda:towers(2,split=False)),
        ('packet counts', lambda:towers(1,ternary_ones=5)),
        ('sharp tower slopes', lambda:towers(1,charge=False)),
        ('simultaneous Kummer pole', lambda:transfers(pole_lcm=False)),
        ('fourth branch placement', lambda:transfers(wrong_lambda=True)),
        ('D8 involution', lambda:transfers(move_scale=2)),
        ('state invariant', lambda:transfers(step_loss=3)),
        ('two extra contacts', lambda:sol_variant(extra=1)),
        ('first defect constant', lambda:sol_variant(dyadic=3)),
        ('square abscissa', lambda:sol_variant(scale=2)),
        ('independent cusp inertia', lambda:modular(drop_diag=True)),
        ('wild different', lambda:different(tame_only=True)),
        ('exterior signs', lambda:exterior(2,unsigned=True)),
        ('one-dimensional section', lambda:exterior(3,weak=True)),
        ('normal budget', lambda:height_test(budget=1)),
        ('jet flag', lambda:jets(ignore_third=True)),
        ('singular pencil', lambda:jets(scalar_only=True)),
        ('adapted valuation', lambda:jets(erase_normal=True)),
        ('base truncation support', lambda:log_chart(forget_exceptional=True)),
        ('auxiliary prime', lambda:prime_packet(3,offset=1)),
        ('quadratic discriminant', lambda:split_family(3,coalesce=True)),
        ('c6 identity', lambda:split_family(3,sign=1)),
        ('nonzero components', lambda:split_family(3,keep_zero=True)),
        ('Tate unit depth', lambda:tate_units(wrong_depth=True)),
    ]
    for expected,fn in cases:
        try:
            fn()
        except AssertionError as err:
            if str(err)!=expected:
                raise
        else:
            raise AssertionError('accepted mutation: '+expected)
    return len(cases)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,help='repository root when checking a detached copy')
    parser.add_argument('--selftest',action='store_true',help='also check targeted negative controls')
    args=parser.parse_args()
    base=args.repo if args.repo else Path(__file__).resolve().parents[2]
    print('archive markers:',pins(base),' predecessor digests: 3')
    print('scenario only: gates, minima and hashes for free, free+BMY, printed:',horn(base))
    print('B1 Prym labels:',prym(),' Recillas defects: 1 1 2 5')
    print('B2 signatures and price checks:',signatures())
    print('B2 elliptic passports and slopes:',elliptic_step())
    print('B2 words, left degrees, maximum:',towers())
    print('B3 steps:',transfers(),' real-chart defect steps:',sol_variant(),' wild derivative tests:',different())
    print('B3 modular groups, cusp fibres:',modular())
    height_test()
    print('B4 ranks k=2,3,4:',[exterior(k) for k in (2,3,4)],' log charts:',log_chart())
    print('B4 Gauss rank, jet increments and weight:',jets())
    for p in (3,5,7):
        print('B5 p, primes, certified auxiliary bit length:',split_family(p))
    print('B5 local Tate unit powers:',tate_units())
    if args.selftest:
        print('mutations rejected at specified guards:',mutations(base))
    print('PASS: exact finite checks only')


if __name__=='__main__':
    main()
