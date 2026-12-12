#!/usr/bin/env python3
"""Independent exact tests for W20-BIG1-6PRO T1; Python 3.11+, PARI/GP, SymPy.

Run with --selftest. No submission code is imported. Optional --evidence DIR
compares the complete fresh receipt, code manifest, ZIP and actual Euler table
with this calculation. DIR contains initial.sha256, pristine/, fresh/, replay.exit
and the ZIP. Optional --checkpoint DIR caches the expensive GP text results in
a trusted, private work directory. Omit it for a cold run. No arithmetic result
here implies a universal conjecture or verifies an imported theorem.
"""
import argparse
import ast
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
import zipfile

import sympy as sp

P = 41959
ARCHIVE = '7065310beb41f5bc578a9bf0ebf926f4c6c3d043e3aeb3ec5f2b8b122b16ca6a'
REPORT = 'f7fd53848d268b10a4a1dbd807b391c6a5452354ab778aa8729e69448cbea6ee'
INITIAL = '7a452b64ade2864534a2cb111c5a2ed5cbcafcb46e0f686ddcade196c36da4e9'


def require(ok, why):
    if not ok:
        raise AssertionError(why)


def digest(b):
    return sha256(b).hexdigest()


def gp(src, cache=None):
    # GP in batch mode may exit successfully after an error. Demand a sentinel
    # and a clean stderr as well as exit 0. Use only literal numeric vectors.
    text = src + '\nprint("END_OK");\nquit\n'
    key = digest(text.encode())
    if cache:
        cache.mkdir(parents=True, exist_ok=True)
        path = cache / (key + '.txt')
    if cache and path.exists():
        raw = path.read_text()
    else:
        r = subprocess.run(['gp', '-qf', '-s', '1G'], input=text, text=True,
                           capture_output=True, check=True)
        require(not r.stderr, r.stderr[:2000] + r.stdout[-400:])
        raw = r.stdout
        require(raw.endswith('END_OK\n'), 'GP incomplete')
        if cache:
            path.write_text(raw)
    require(raw.endswith('END_OK\n'), 'truncated checkpoint')
    return [ast.literal_eval(line) for line in raw.splitlines()[:-1]]


# Fourier dual, not a Manin-symbol or modular-degree computation.
# Restrict the entire integral coefficient lattice to the Atkin block.  The
# primary projector starts at 1-(S+2)^e, with e killing the invertible part
# modulo p (Jordan blocks included), then three precision doublings.
HECKE = r'''
check(b)=if(!b,error("Fourier certificate"));
{packet(T,A,F,d)=
 my(V=matid(d),U,S,H,B,X,Y,v,Z,D,m,J,E,W,C,R,q,t,I=matid(16),a=322105);
 for(j=1,3,V=V*matker((T[j]-A[[2,7,181][j]+1]*matid(d))*V));
 check(matsize(V)==[89,16]);
 U=vector(3,j,matsolve(V,T[j+3]*V)); S=U[2]-U[3];
 q=x^10+8*x^9-96*x^8-500*x^7+4135*x^6+8562*x^5-86370*x^4+27864*x^3+662403*x^2-1335484*x+700269;
 check(charpoly(S)==(x-3)*(x-1)*(x+2)*(x+5)*(x^2+5*x+1)*q && polisirreducible(q));
 check(subst(q,x,1)%3 && subst(q,x,-2)%5==0 && subst(deriv(q),x,-2)%5);
 for(j=1,4,t=[-5,-2,1,3][j]; W=matker(S-t*I);
   check(vector(3,k,matsolve(W,U[k]*W)[1,1])==[[3,-1,4],[0,2,4],[-3,-4,-5],[0,2,-1]][j]));
 W=matker(S^2+5*S+I);check(matsize(W)==[16,2] && (U[3]-4*I)*W==0*W && (U[1]-S-2*I)*W==0*W);
 B=(F*V)~; B=B*denominator(B); H=mathnf(B); v=matsolve(H,B[,2]);
 X=matsolve(H,U[1]~*H);Y=matsolve(H,(U[3]~-4*I)*H); Z=matsolve(H,(S~+2*I)*H);
 check(denominator([X,Y,Z,v])==1);
 forprime(p=3,5,
   m=p^8; J=Mod(Z,m); E=I-J^(p^4*lcm(vector(16,k,p^k-1)));
   for(i=1,3,E=E^2*(3*I-2*E));check(E^2==E);D=Mod(lift(E),p);
   W=if(p==3,Mat([E*v,E*J*v,E*J^2*v]),Mat([E*v,E*X*v,E*Y*v,E*X^2*v]));
   R=matindexrank(Mod(lift(W),p))[1];check(#R==matrank(D) && #R==if(p==3,3,4));
   if(p==3,check(E*(J^3-9*J)==0*E);print([p,#R]),
     C=Mat([E*X*Y*v,E*Y^2*v]);
     W=vecextract(lift(W),R,"..");C=vecextract(lift(C),R,"..");
     check(matdet(W)%p); C=lift(Mod(matsolve(W,C),m));
     check(C==lift(Mod([0,0;-69610*a,-140252*a;0,-5;69610,140252],m)));
     print([p,#R,C[4,1],C[4,2],lift(-Mod(C[2,2],m)/C[4,2])])));
}
{analyze(N,B,model,ps)=
 my(E=ellinit(model),M=mfinit([N,2],0),d=mfdim(M),F=mfcoefs(M,B),A=concat([0],ellan(E,B))~,T,K=matid(d),I=K,L,H,pr,U=List(),V,J,idx=N);
 forprime(p=2,N,if(N%p==0,idx=idx*(p+1)/p));
 check(ellglobalred(E)[1]==N && idx==6*B && denominator(F)==1 && matsize(F)==[B+1,d]);
 T=mfheckemat(M,ps); L=matsolve(F,A); check(F*L==A);
 for(j=1,#ps, check(T[j]*L==A[ps[j]+1]*L);
   K=K*matker((T[j]~-A[ps[j]+1]*I)*K);listput(U,matsize(K)[2]));
 check(matsize(K)==[d,1]); H=mathnf(F~); pr=K/(L~*K)[1];
 print([N,d,B,denominator(matsolve(H,pr)),Vec(U),vector(5,i,ellap(E,[3,5,7,11,13][i])),abs(E.disc)]);
 if(N==2534,packet(T,A,F,d),
   V=I;for(j=1,3,V=V*matker((T[j]-A[ps[j]+1]*I)*V));
   print(vector(3,j,matrank((T[3+j]-A[ps[3+j]+1]*I)*V))));
}
analyze(2534,728,[1,-8194,0,14336,0],[2,7,181,3,5,11]);
analyze(3360,1536,[0,-1,0,-6378750,6202979352],[11,13,17,3,5,7]);
'''


def check_hecke(rows):
    f, t3, t5, g, split = rows
    require(f[:5] == [2534, 89, 728, 1125, [45, 23, 16, 2, 2, 1]], 'Frey 2534')
    require(g[:5] == [3360, 48, 1536, 480, [8, 2, 2, 1, 1, 1]], 'Frey 3360')
    require(split == [1, 1, 0], 'wild separators')
    require(f[-1] == 2**22 * 7**2 * 181**4 and f[5][:2] == [0, 2], 'semistable')
    require(g[-1] == 2**6 * 3**14 * 5**8 * 7**2 and g[5][-1] == -6, 'wild')
    for ell, p, tr in [(3, 5, f[5][1]), (5, 3, f[5][0]), (7, 13, g[5][-1])]:
        require(pow(tr**2-4*p, (ell-1)//2, ell) == ell-1, 'residual irreducibility')
    require(t3 == [3, 3] and t5 == [5, 4, 69610, 140252, 322105], 'local basis')
    return t5[2:]


def val(n, p):
    q = Q(n)
    if not q:
        return float('inf')
    a, b, v = q.numerator, q.denominator, 0
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v


def weights(c, f, a, k):
    # Rational representatives, used only for unit/valuation identities.
    require((a*a+a-5) % 5**8 == 0 and a % 25 == 5 and c % 25 == 10 and f % 5 == 2,
            'Hensel data')
    a, e = 5**k * a, 5**(k+1)
    b = Q(c*(e-c*a), f-c*c)
    pts = [(0, 0), (0, -e), (a, 0), (b, c*(b-a))]
    B = sp.Matrix([[1, x, y, x*x] for x, y in pts])
    for x, y in pts:
        require(x*(y-c*(x-a)) == y*(y+e)-f*x*(x-a) == 0, 'intersection')
    inv = B.inv()
    lengths = [-min(val(t, 5) for t in inv[:, j]) for j in range(4)]
    require(lengths == [2*k+3, 2*k+2, 2*k+2, 2*k+3], 'branch idempotents')
    for M, target in [(B, [0, k+1, k+1, 2*k+3]),
                      (sp.Matrix([[c*a, 0], [f*a, e]]), [k+1, k+2])]:
        for j in range(1, M.rows+1):
            choices = list(combinations(range(M.rows), j))
            require(min(val(M.extract(i, h).det(), 5) for i in choices for h in choices)
                    == sum(target[:j]), 'determinantal divisors')
    require([min(val(x, 5), val(y, 5)) for x, y in pts[1:]] == [k+1, k+1, k+2],
            'pairwise')
    require(len({x+y for x, y in pts}) == 4 and
            val(prod(x+y for x, y in pts[1:]), 5)-lengths[0] == k+1, 'cofactor loss')


def carrier(weight=2):
    # Use the abstract basis. Reducing the ambient matrices loses a basis
    # vector in characteristic two. Check all powers by direct multiplication.
    for p in (2, 3, 5, 7):
        for a, b, c, d in product(range(p), repeat=4):
            r, s, t, z = 1, 0, 0, 0
            for _ in range(p):
                r, s, t, z = r*a % p, (r*b+s*a) % p, (r*c+t*a) % p, (r*d+z*a+weight*s*c) % p
            require((r, s, t, z) == (a, 0, 0, 0), 'scalar projection')
        E, X = sp.diag(1, 0), sp.Matrix([[0, 1], [0, 0]])
        require(((E+X)**p - E**p - X**p) % p == X, 'Peirce obstruction')
    # Split presentation of the two conjugate embeddings of Q(i) at 5.
    # Left action i, right action conjugate i; neither idempotent is rational.
    image = sp.diag(2, 3)
    require((image**2+sp.eye(2)) % 5 == sp.zeros(2) and
            ((3*sp.eye(2)-image)*X-X*(3*sp.eye(2)-image)) % 5 == X, 'twisted bimodule')
    # Suborder in the real seventh cyclotomic field: identify coordinates 0,1.
    require(pow(13, 2, 7) == 1 and {2**k % 7 for k in (1, 2, 3)} == {1, 2, 4},
            'split conductor')
    require(len([i for i in range(13) if (i**3+i*i-2*i-1) % 13 == 0]) == 3,
            'three distinct residue slots')
    a = (0, 0, 1)
    require(all(a[i] != a[(i+1) % 3] for i in (1, 2)), 'order not stable')
    # All odd primes admit scalar projection on a second integral algebra:
    # u^2=v^2=uv=w, vu=0, left and right radical products with w zero.
    # Its exceptional fibre has Q8 as the full unit group.
    def star(x, y):
        b, c, d = x
        e, f, g = y
        return b ^ e, c ^ f, d ^ g ^ (b*e) ^ (b*f) ^ (c*f)
    U = list(product((0, 1), repeat=3))
    require(Counter(star(v, v) for v in U) == {(0, 0, 0): 2, (0, 0, 1): 6} and
            star(U[2], U[4]) != star(U[4], U[2]), 'exceptional Q8')


K = [[-6058, -14054, -14943, 11182, 30202],
     [36746, 20321, 23968, -4244, 3299],
     [34397, -754, 31299, -19260, -23112],
     [998, -2353, 2905, -2230, -2676],
     [-1834, 372, -1975, 1155, 1386]]
HC = [3, 13, -15, -18, -1, 1]

# GP uses its own extension fields, factors and full 5 x 5 determinants, not
# the submitted principal minor formula or its residue polynomials.
SPIN = 'K=[' + ';'.join(','.join(map(str, r)) for r in K) + r'''];
h=x^5-x^4-18*x^3-15*x^2+13*x+3; P=41959;
f=x^6+54*x^5+937*x^4+4572*x^3-24918*x^2-286363*x-674486;
print([isprime(P),polsturm(h),poldisc(h),polgalois(h)[1],nfdisc(f),sqrtint(poldisc(f)/nfdisc(f)),polisirreducible(f)]);
{spin(p)=
 my(n=#polrootsmod(h,p),d,g,A,M,D,B,s,q,U=0,v=0,num=0,cl);
 if(n==1,return([p,1,4,0])); d=if(n==0,5,if(n==2,3,1));
 g=ffgen([p,d],'a); A=polrootsmod(h,g);
 if(d==5,A=vector(5,j,A[1]^(p^(j-1))));
 M=matrix(5,5,i,j,A[i]^(j-1));D=matdet(M);
 if(D!=P && D!=-P,error("orientation"));
 cl=if(d==1,0,if(d==3,2,if(D==P,3,4)));
 if(D!=P,M=vecextract(M,[2,1,3,4,5],"..")); B=M*K/P;
 for(mask=0,15,
    s=vector(5,i,if(i==5,(-1)^hammingweight(mask),(-1)^bittest(mask,i-1)));
    q=matdet(matid(5)+B*matdiagonal(s));U+=q;
    if(q!=0,num++;if(!v,v=if(issquare(-q),1,-1),if(issquare(-q)!=(v==1),error("Kummer")))));
 if(!v || U!=32,error("charts")); [p,cl,if(v==1,d,2*d),num];
}
forprime(p=3,10000,print(spin(p)));
'''


def det_ring(M):
    # Division-free determinant by row expansion, for nonfields as well.
    if len(M) == 1:
        return M[0][0]
    return sum((-1)**j*x*det_ring([r[:j]+r[j+1:] for r in M[1:]])
               for j, x in enumerate(M[0]))


def quotient(modulus, coeff):
    """Tiny polynomial ring modulo a monic polynomial and integer modulus."""
    d = len(coeff)

    class R:
        def __init__(self, a):
            if isinstance(a, R):
                self.t = a.t
            else:
                self.t = tuple(x % modulus for x in (a if isinstance(a, (list, tuple))
                                                      else [a]+[0]*(d-1)))

        def __add__(self, other):
            return R([a+b for a, b in zip(self.t, R(other).t)])

        __radd__ = __add__

        def __mul__(self, other):
            t = [0]*(2*d-1)
            u = R(other).t
            for i, a in enumerate(self.t):
                for j, b in enumerate(u):
                    t[i+j] += a*b
            for i in range(2*d-2, d-1, -1):
                for j, c in enumerate(coeff):
                    t[i-d+j] -= c*t[i]
            return R(t[:d])

        __rmul__ = __mul__

        def __pow__(self, k):
            return prod([self]*k, start=R(1))

    return R


def h(x):
    return sum(c*x**i for i, c in enumerate(HC))


def local_spin(frame=K, twist=-1):
    C = sp.zeros(5)
    C[:, 4] = -sp.Matrix(HC[:5])
    for i in range(4):
        C[i+1, i] = 1
    G = sp.Matrix(5, 5, lambda i, j: (C**(i+j)).trace())
    mat = sp.Matrix(frame)
    require(mat.det() == P**4 and mat.T*G*mat == P**2*sp.eye(5), 'isometry')
    # The volume involution is not integral on the original trace-zero lattice.
    basis = sp.Matrix([[1, 0, 0, 0], [-5, -37, -100, -729], [0, 1, 0, 0],
                       [0, 0, 1, 0], [0, 0, 0, 1]])
    require(G[0, :]*basis == sp.zeros(1, 4), 'trace zero')
    for gram, d in [(basis.T*G*basis, P), (sp.eye(4)+sp.ones(4), 1)]:
        ij = list(combinations(range(4), 2))
        minors = sp.Matrix([[gram.extract(i, j).det() for j in ij] for i in ij])
        wedge = sp.Matrix([[sp.LeviCivita(*(i+j)) for j in ij] for i in ij])
        T = wedge*minors
        require(T*T == 5*d*d*sp.eye(6) and
                sp.ilcm(*[v.q for M in (sp.eye(6)/2-T/(10*d), T/(5*d)) for v in M]) == 10*d,
                'projector denominators')

    def determinants(rr):
        M = [[x**j for j in range(5)] for x in rr]
        B = [[P*int(i == j)+sum(M[i][k]*frame[k][j] for k in range(5))
              for j in range(5)] for i in range(5)]
        return det_ring(M), det_ring(B)

    # Lift each element of the Frobenius orbit one bit at a time, via a
    # complete residue search. Only mod 32 is needed after dividing by four.
    R = quotient(32, HC[:5])
    T = R([0, 1, 0, 0, 0])
    orbit = []
    for j in range(5):
        a = T**(2**j)
        for m in (2, 4, 8, 16):
            candidates = [a+m*R(b) for b in product(range(2), repeat=5)]
            a, = [x for x in candidates if all(t % (2*m) == 0 for t in h(x).t)]
        orbit.append(a)
    require(len({tuple(v % 2 for v in a.t) for a in orbit}) == 5, 'inert at 2')
    D, _ = determinants(orbit)
    require(D.t == R(-P).t, 'dyadic 5-cycle orientation')
    orbit[0], orbit[1] = orbit[1], orbit[0]
    D, U = determinants(orbit)
    require(D.t == R(P).t, 'dyadic orientation')
    gamma = (pow(P, -5, 32)*U).t
    require(min(val(a, 2) for a in gamma) == 2, 'dyadic valuation')
    u = R([twist*(a//4) for a in gamma])
    norm = sp.Matrix([(u*T**i).t for i in range(5)]).det() % 8
    require(norm == 5, 'dyadic unramified nonsplit class')

    # Different uniformizer from the submitted calculation: t^3=P*kappa
    # EXACTLY. Lift clustered roots digit by digit through t^19. The scaled
    # determinant then needs no cancellation hypothesis or division in a DVR.
    a, b, c = 37657, 25097, 29769
    c3 = sum(HC[j]*int(sp.binomial(j, 3))*a**(j-3) for j in range(3, 6))
    kappa = -((h(a)//P)*pow(c3, -1, P)) % P
    require(kappa == 36258 and val(h(a), P) == 1, 'tame Eisenstein factor')
    R = quotient(P**8, [-P*kappa, 0, 0])
    T = R([0, 1, 0])

    def digit(x, i):
        require(all(3*val(u, P)+j >= i for j, u in enumerate(x.t)), 'DVR precision')
        return (x.t[i % 3]//P**(i//3))*pow(kappa, -(i//3), P) % P

    roots = []
    for s, z in [(a, 1), (a, 1546), (a, pow(1546, 2, P)), (b, 0), (c, 0)]:
        x = s+z*T
        e = 2 if z else 0
        deriv = sum(i*HC[i]*x**(i-1) for i in range(1, 6))
        iv = pow(digit(deriv, e), -1, P)
        for i in range(2 if z else 1, 20):
            x += (-digit(h(x), i+e)*iv % P)*T**i
        require(digit(h(x), 19+e) == 0, 'lifted root')
        roots.append(x)
    D, U = determinants(roots)
    if digit(D, 3)*kappa % P != 1:
        roots[0], roots[1] = roots[1], roots[0]
        D, U = determinants(roots)
    require(digit(D, 3)*kappa % P == 1, 'tame orientation')
    unit = twist*digit(U, 13)*kappa**5 % P
    require(unit == 32021 and pow(unit, (P-1)//2, P) == P-1, 'tame residue')
    return (norm, unit)


# Z[phi], phi^2 = phi+1. All characters here are real.
ONE, ZERO = (1, 0), (0, 0)


def times(x, y):
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c+b*d


def total(rows):
    a = b = 0
    for c, d in rows:
        a += c
        b += d
    return a, b


def scale(x, n):
    return n*x[0], n*x[1]


def conjugate(x):
    return x[0]+x[1], -x[1]


def euler(rows):
    require(rows[0] == [1, 5, P**2, 60, P**4, 6151, 1], 'quintic and sextic')
    primes = [[2, 4, 10, 0]]+rows[1:]
    require([r[0] for r in primes] == list(sp.primerange(10001)), 'primes')
    counts = Counter(o for p, cl, o, n in primes)
    require(counts == {1: 9, 2: 12, 3: 198, 4: 316, 5: 285, 6: 187, 10: 222}, 'orders')
    a = [ZERO]*10001
    a[1] = ONE
    records = []
    for p, cl, o, n in primes:
        require((n == 0 if p == 2 or cl == 1 else 1 <= n <= 15), 'chart coverage')
        tr = scale([(2, 0), ZERO, (-1, 0), (0, -1), (-1, 1)][cl], (-1)**(o+1))
        records.append((p, cl, o, list(tr), list(conjugate(tr))))
        # Euler transform: in increasing order use a[p*m]=tr*a[m]-a[m/p]
        # as the new prime is introduced. Coprime cofactors enter exactly once.
        for m in range(1, 10000//p+1):
            a[p*m] = total((times(tr, a[m]), scale(a[m//p], -1) if m % p == 0 else ZERO))
    require([p for p, cl, o, *_ in records if o == 1] ==
            [1381, 1489, 1571, 1709, 2837, 4483, 6521, 6607, 6661], 'split')
    return records, list(map(list, a))


def group():
    # Enumerate SL(2,5), with indexed multiplication, and its subgroup lattice
    # by adjoining one generator in each right coset successively.
    mats = [(a, b, c, d) for a, b, c, d in product(range(5), repeat=4) if (a*d-b*c) % 5 == 1]
    idx = {m: i for i, m in enumerate(mats)}
    G = frozenset(range(len(mats)))
    one, z = idx[1, 0, 0, 1], idx[4, 0, 0, 4]
    mul = [[idx[(a*w+b*y) % 5, (a*x+b*t) % 5, (c*w+d*y) % 5, (c*x+d*t) % 5]
            for w, x, y, t in mats] for a, b, c, d in mats]
    inv = [row.index(one) for row in mul]

    def closure(gens):
        seen = {one}
        todo = [one]
        while todo:
            x = todo.pop()
            for y in gens:
                u = mul[x][y]
                if u not in seen:
                    todo.append(u)
                    seen.add(u)
        return frozenset(seen)

    cy = [closure([x]) for x in G]
    order = list(map(len, cy))
    sub = {frozenset([one]): ()}
    todo = list(sub)
    while todo:
        H = todo.pop()
        left = set(G-H)
        while left:
            x = min(left)
            left.difference_update(mul[h][x] for h in H)
            gs = sub[H]+(x,)
            L = closure(gs)
            if L not in sub:
                sub[L] = gs
                todo.append(L)
    maxima = [H for H in sub if H < G and not any(H < B < G for B in sub)]
    require(Counter(map(len, maxima)) == {24: 5, 20: 6, 12: 10}, 'maximals')
    require(all(any(B <= H for H in maxima) for B in sub if B < G), 'proper coverage')
    conj = [{mul[mul[y][x]][inv[y]] for y in G} for x in G]
    ref = conj[idx[1, 1, 0, 1]]

    def trace(x):
        o = order[x]
        if o in (5, 10):
            y = x if o == 5 else mul[z][x]
            return scale((0, -1) if y in ref else (-1, 1), (1 if o == 5 else -1))
        return {1: 2, 2: -2, 3: -1, 4: 0, 6: 1}[o], 0

    def powers(x):
        t = [one]
        for _ in range(60):
            t.append(mul[x][t[-1]])
        require(t[60] == one, 'exponent')
        return t

    pw = [powers(x) for x in G]
    chars = []
    for x in G:
        a = trace(x)
        b = conjugate(a)
        s = [ONE, a]
        for _ in range(4):
            s.append(total([times(a, s[-1]), scale(s[-2], -1)]))
        chars.append([ONE, a, b, s[2], conjugate(s[2]), times(a, b), s[3], s[4], s[5]])
    require(all({y for y in G if trace(y) == trace(x)} == conj[x] for x in G), 'classes')

    def decompose(H, func):
        vals = [total(times(chars[x][k], func(x)) for x in H) for k in range(9)]
        require(all(not b and a % len(H) == 0 for a, b in vals), 'character lattice')
        return tuple(a//len(H) for a, b in vals)

    require([decompose(G, lambda x: chars[x][i]) for i in range(9)] ==
            [tuple(int(i == j) for j in range(9)) for i in range(9)], 'orthogonality')
    w = [trace(pw[x][5]) for x in G]
    adams = [decompose(G, lambda x: trace(pw[x][k])) for k in (1, 7, 5, 3, 9, 15)]
    require([sum(i*i for i in v) for v in adams] == [1, 1, 2, 2, 2, 3] and
            len(set(adams)) == 6 and adams[2] == (0, 0, 0, 0, 0, 0, -1, 0, 1), 'Adams')
    require([all(trace(pw[x][k]) == trace(x) for x in G if order[x] == 6)
             for k in (1, 7, 5, 3, 9, 15)] == [True]*3+[False]*3, 'local test')
    for H in maxima:
        if len(H) in (12, 24):
            require(all(w[x] == trace(x) for x in H), 'tetrahedral or order 12')
        if len(H) == 24:
            require(decompose(H, trace) == (0, 1, 1, 0, 0, 0, 0, 0, 1), 'J10')
        if len(H) in (12, 20):
            ker = next(cy[x] for x in H if order[x] == len(H)//4)
            require(all(mul[mul[y][x]][inv[y]] in ker for y in H for x in ker), 'normal')
            t = next(x for x in H if order[x] == 4)
            coset = {mul[pw[t][k]][x]: k for k in range(4) for x in ker}
            require(len(coset) == len(H), 'C4 quotient')
            if len(H) == 20:
                require(all(w[x] == ([2, 0, -2, 0][coset[x]], 0) for x in H), 'quartic')
            else:
                # All irreducible characters real; use Re(linear character).
                require(decompose(H, lambda x: ([1, 0, -1, 0][coset[x]], 0)) ==
                        (0, 0, 0, 0, 0, 0, 1, 0, 1), 'H10')
    for g in G:
        if order[g] == 6:
            require(decompose(cy[g], lambda x: scale(trace(x), Q(1, 2))) ==
                    (0, 1, 1, 0, 0, 0, 1, 0, 2), 'H20')
    # Quotient size, quotient exponent (both narrow and ordinary), and
    # discriminant exponent from fixed cosets under a generator of inertia.
    rows = {1: (1, 1, 1, 1, 0), 5: (1, 1, 1, 1, 2), 6: (4, 4, 2, 2, 4),
            10: (4, 4, 2, 2, 6), 12: (10, 10, 5, 5, 8), 15: (4, 2, 4, 2, 10),
            20: (2, 2, 1, 1, 12), 30: (4, 4, 2, 2, 20), 60: (2, 2, 1, 1, 40)}
    count = Counter()
    for H in sub:
        if z not in H:
            continue
        d = 120//len(H)
        count[d] += 1
        inertia = {x for x in H if order[x] == 3}
        comms = {mul[mul[x][y]][inv[mul[y][x]]] for x in H for y in H}
        data = []
        for kill in (set(), {z}):
            N = closure(comms | inertia | kill)
            data.extend([len(H)//len(N), max(len(cy[x])//len(cy[x] & N) for x in H)])
        fixed = 6*len(inertia)//len(H)
        require(tuple(data+[2*(d-fixed)//3]) == rows[d], 'class quotients')
        if d == 15:
            require(Counter(order[x] for x in H) == {1: 1, 2: 1, 4: 6}, 'Q8')
        if d == 6:
            require(any(len(A) == 10 and A < H and z in A for A in sub), 'D10 tower')
    require(sum(count.values()) == 59, 'projective subgroups')
    witness(chars, pw, conj)
    return len(sub), len(maxima), sum(count.values())


def witness(chars, pw, conj):
    # A separate formal pole vector, not the Adams character. Test all
    # symmetric powers by a recurrence followed by exact finite differences.
    reps = sorted({min(c) for c in conj})
    theta = {x: total([ONE, scale(chars[x][1], -1), chars[x][3], chars[x][8]]) for x in reps}

    def pairing(values):
        a, b = total(scale(times(theta[x], values[x]), len(conj[x])) for x in reps)
        require(b == 0 and a % 120 == 0, 'witness integer')
        return a//120

    for i in range(9):
        for j in range(9):
            v = pairing({x: times(chars[x][i], chars[x][j]) for x in reps})
            require(v >= sum(r[i]*r[j] for r in ([1, -1]+[0]*7, [0, 1, 0, -1]+[0]*5)),
                    'self-square cone')
    for ir in range(1, 9):
        d = chars[pw[0][0]][ir][0]
        seq = {}
        for x in reps:
            # Newton identity n h_n = sum p_j h_{n-j}, accelerated by
            # exponent 60: only 60 partial sums for each class are needed.
            hs = [ONE]
            sums = [ONE]+[ZERO]*59
            for k in range(1, 60*(d+2)):
                a, b = total(times(chars[pw[x][(k-j) % 60]][ir], sums[j]) for j in range(60))
                require(a % k == b % k == 0, 'symmetric traces')
                hs.append((a//k, b//k))
                sums[k % 60] = total([sums[k % 60], hs[-1]])
            seq[x] = hs
        for r in range(60):
            vals = [pairing({x: seq[x][r+60*(j+int(r == 1))] for x in reps}) for j in range(d+1)]
            for _ in range(d):
                require(vals[0] >= 0, 'binomial coefficient')
                vals = [b-a for a, b in zip(vals, vals[1:])]
            require(vals == [0], 'degree')
    require(-Q(1, 512)+24*(Q(1, 3**9)+Q(1, 8*3**8)) == -Q(929, 3359232), 'kernel')


def chart_control():
    r = [26, 40, 45, 75, 89]
    for roots, n in [(r, 14), (r[::-1], 15)]:
        M = sp.Matrix([[u**i for i in range(5)] for u in roots])
        require(all(h(u) % 137 == 0 for u in roots) and M.det() % 137 == P % 137, 'orientation')
        O = M*sp.Matrix(K)*pow(P, -1, 137) % 137
        gammas = [(sp.eye(5)+O*sp.diag(*s)).det() % 137
                  for s in product((1, -1), repeat=5) if prod(s) == 1]
        require(sum(bool(q) for q in gammas) == n and sum(gammas) % 137 == 32 and
                all(pow(int(-q), 68, 137) == 136 for q in gammas if q), 'chart diagnostic')


def gm(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def span(columns):
    a = {0}
    for col in columns:
        a |= {v ^ col for v in a}
    return a


def lin(cols, mask):
    t = 0
    while mask:
        bit = mask & -mask
        t ^= cols[bit.bit_length()-1]
        mask -= bit
    return t


GBASE = [(0, 1), (1, 1), (3, 0), (2, 1), (2, -1)]
RBASE = [-1, 2, 3, 5]


def gaussian_units():
    # Enumerate units and their squares modulo 8 = associate of (1+i)^6,
    # one digit beyond the Hensel threshold, instead of trial square roots.
    units = [(a, b) for a, b in product(range(8), repeat=2) if (a+b) % 2]
    table = {}
    for m in range(8):
        y = ONE
        for j, g in enumerate((GBASE[0], GBASE[2], GBASE[3])):
            if (m >> j) & 1:
                y = gm(y, g)
        for u in units:
            a, b = gm(y, gm(u, u))
            require(table.setdefault((a % 8, b % 8), m) == m, 'dyadic cosets')
    require(set(table) == set(units), 'dyadic exhaustion')
    return table


UNITS = gaussian_units()


def rat(x, p):
    require(x != 0, 'zero square class')
    if p == 0:
        return int(x < 0)
    v = val(x, p)
    t = x//p**v
    if p == 2:
        return (v & 1)+2*((t//2) & 1)+4*(((t*t-1)//8) & 1)
    return (v & 1)+2*int(pow(t, (p-1)//2, p) != 1)


def gaussian(z, p):
    a, b = z
    if not p:
        return 0
    if p == 2:
        v = 0
        while (a+b) % 2 == 0:
            a, b = (a+b)//2, (b-a)//2
            v ^= 1
        return v+2*UNITS[a % 8, b % 8]
    if p == 3:
        v = min(val(a, 3), val(b, 3))
        return (v & 1)+2*int(((a*a+b*b)//9**v) % 3 == 2)
    require(p == 5, 'split prime')
    t, m = 2, 5
    while (a*a-b*b*t*t) % m == 0:
        m *= 5
        t = (t-(1+t*t)*pow(2*t, -1, m)) % m
    return rat(a+b*t, 5)+4*rat(a-b*t, 5)


def delta(x):
    r = tuple(x-a if a != x else 5*x**4-30**4 for a in (0, 30, -30))
    return (*r, (x, -30))


def local(t, p):
    return sum(rat(x, p) << (3*k) for k, x in enumerate(t[:3])) + (gaussian(t[3], p) << 9)


def global_mask(t):
    mask = 0
    for j, x in enumerate(t[:3]):
        if x < 0:
            mask |= 1 << (4*j)
        x = abs(x)
        for i, q in enumerate(RBASE[1:], 1):
            while x % q == 0:
                x //= q
                mask ^= 1 << (4*j+i)
        require(x == 1, 'rational support')
    z = t[3]
    for j, (a, b) in enumerate(GBASE[1:], 1):
        n = a*a+b*b
        while True:
            x, y = gm(z, (a, -b))
            if x % n or y % n:
                break
            z = (x//n, y//n)
            mask ^= 1 << (12+j)
    require(sum(u*u for u in z) == 1, 'Gaussian support')
    return mask | (int(bool(z[1])) << 12)


def descent(drop=None):
    generators = [tuple(q if i == j else 1 for i in range(3))+(ONE,)
                  for j in range(3) for q in RBASE]+[(1, 1, 1, g) for g in GBASE]
    norms = [1, 2, 4, 8]*3+[0, 2, 0, 8, 8]
    S = {i for i in range(1 << 17) if lin(norms, i) == 0}
    counts = [len(S)]
    bases = {}
    known = [global_mask(delta(x)) for x in [0, 30, -30, 60, -15]]
    for p, d in [(0, 1), (2, 5), (3, 3), (5, 4)]:
        cols = [local(g, p) for g in generators]
        image = {0}
        basis = []
        for x in [0, -30, 30]+[s*k for k in range(1, 601) for s in (1, -1)]:
            y2 = x**5-30**4*x
            if y2 and rat(y2, p):
                continue
            a = local(delta(x), p)
            if a not in image:
                basis.append(x)
                image |= {i ^ a for i in image}
                if len(basis) == d:
                    break
        require(len(basis) == d, 'local image not full')
        bases[p] = basis
        if p == drop:
            image = span([local(delta(x), p) for x in basis[:-1]])
        require(len(image) == 2**d, 'missing local witness')
        S = {i for i in S if lin(cols, i) in image}
        counts.append(len(S))
    require(counts == [8192, 4096, 128, 32, 32], 'Selmer upper bound')
    require(span(known) == S and len(S) == 32, 'saturation')
    positive = set()
    for i in S:
        # All three rational coordinates of the class of a point are scaled by 30.
        t = tuple(prod(q for k, q in enumerate(RBASE) if ((i >> (4*j) ^ 14) >> k) & 1)
                  for j in range(3))
        if min(t) > 0:
            positive.add(t)
    require({a for a, b, c in positive} == {1, 2, 15, 30}, 'positive classes')
    for a, b, c in positive:
        if a in (1, 2):
            D = 15 if a == 1 else 3
            require(isqrt(b*c*D)**2 == b*c*D, 'quartic class')
    return counts, bases, sorted(positive)


def jacobian(p):
    require(p % 4 == 3, 'quadratic extension')
    n1 = 1
    n2 = 1
    for x in range(p):
        z = 30*(x**5-x) % p
        n1 += 1 if z == 0 else 2*int(pow(z, (p-1)//2, p) == 1)
        for y in range(p):
            t = (x, y)
            a, b = gm(gm(t, t), gm(gm(t, t), t))
            z = ((a-x)**2+(b-y)**2) % p
            n2 += 1 if not z else 2*int(pow(z, (p-1)//2, p) == 1)
    return n1, n2, (n1**2+n2)//2-p


ELL = r'''
v=[-1,-4,4,-25,9,900];
for(i=1,#v,E=ellinit([v[i],0]);R=ellrank(E);print([v[i],R[1],R[2],elltors(E)[1]]));
'''


def isogeny_classes(b):
    # For a primitive pair at least one variable is a unit. Divide by its
    # fourth power and run through both charts of the local projective line.
    possible = {s*int(u) for u in sp.divisors(abs(b)) if sp.mobius(u)
                for s in ([1, -1] if b < 0 else [1])}
    for m in (64, 81, 625):
        squares = {i*i % m for i in range(m)}
        fourth = {i*i % m for i in squares}
        possible = {d for d in possible if any((d+(b//d)*t) % m in squares or
                                               (d*t+b//d) % m in squares for t in fourth)}
    return sorted(possible)


def geometry():
    require(jacobian(7) == (8, 78, 64) and jacobian(11) == (12, 150, 136), 'torsion')
    er = gp(ELL)
    require([r[1:3] for r in er] == [[0, 0]]*3+[[1, 1]]*3 and
            [r[-1] for r in er[:3]] == [4, 4, 4], 'elliptic descents')
    for b, r, *_ in er:
        require(len(isogeny_classes(b))*len(isogeny_classes(-4*b)) == 4*2**r,
                'elementary isogeny upper bound')
    for b, x, y in [(-25, Q(25, 4), Q(75, 8)), (9, Q(4), Q(10)),
                    (900, Q(225, 4), Q(3825, 8))]:
        require(x**3+b*x == y*y and (x.denominator > 1 or
                ((3*x*x+b)/(2*y))**2-2*x == Q(49, 400)), 'non-torsion witness')
    for a, b, d, B in [(4, 1, 5, -25), (4, -1, 3, 9), (16, -1, 15, 900)]:
        require(-4*d*d*a*b == 16*B, 'isogeny scaling')
    t, u = sp.symbols('t u')
    require(sp.expand(30*t**2*(4*t**4+1)*(4*t**4-1)/15-((2*t**2)**5-2*t**2)) == 0,
            'quartic map')
    require(sp.cancel((-1/u)**5+1/u-(u**5-u)/u**6) == 0, 'automorphism')
    n, d = 1, 1
    for _ in range(20):
        n, d = 3*n+4*d, 2*n+3*d
        require(gcd(n, d) == 1 and n*n == 2*d*d-1 and n*n > d*d, 'sharpness')
    # At u=a/b>1, test whether (30 b^3 v)^2 is an integer square.
    # Negative u are recovered by the involution, which preserves height.
    hits = set()
    for b in range(1, 2001):
        for a in range(b+1, 2001):
            if gcd(a, b) == 1:
                m = 30*a*b*(a**4-b**4)
                if isqrt(m)**2 == m:
                    hits.add((a, b))
    require(hits == {(2, 1)}, 'bounded height search')
    return er


OLD = r'''
{old(N)=
 my(m=mfinit([N,2],0),F=lift(mfcoefs(m,1536)*mfsplit(m,1)[1]),A=concat([0],ellan(ellinit([0,-1,0,-6378750,6202979352]),1536))~,v,q,H=List());
 for(j=1,matsize(F)[2],v=F[,j];if(v==A,next);
  if(N==1120,v=v-4*vector(1537,k,if((k-1)%3==0,v[(k-1)/3+1],0))~);
  q=abs(content(v-A));if(gcd(q,105)>1,listput(H,[N,q,Vec(F[2..14,j])])));
 print(Vec(H));
}
old(1120);old(3360);
for(i=1,2,E=ellinit([[1,12058654,0,364773376,0],[1,-8190,0,-47250000,0]][i]);print([ellglobalred(E)[1],vector(6,j,valuation(E.disc,[2,3,5,7,11,23][j]))]));
'''


def check_old(rows):
    a, b, high, low = rows
    require(len(a) == 1 and a[0][:2] == [1120, 7] and a[0][2][:5] == [1, 0, 3, 0, 1], 'old 7')
    require(sorted((v, tuple(c[10:])) for _, v, c in b) ==
            [(10, (6, 0, 4)), (12, (-4, 0, 6))], 'wild rational partners')
    require(high == [53130, [34, 4, 12, 6, 4, 2]] and low == [53130, [8, 6, 12, 2, 4, 4]],
            'matched models')


def resolvent(records):
    # Verify the full S5 orbit polynomial by CRT and a coefficient bound,
    # without symbolic symmetrization. Each cyclic edge sum has modulus
    # <= 5*19^2 at infinity by Cauchy's bound on roots of the quintic.
    from itertools import permutations
    x = sp.Symbol('x')
    f = x**6+54*x**5+937*x**4+4572*x**3-24918*x**2-286363*x-674486
    q = sp.Poly(f*f.subs(x, -18-x), x)
    require(q.sqf_part() == q, 'resolvent distinctness')
    bound = 1806**12+max(abs(a) for a in q.all_coeffs())
    modulus = 1
    for p, cl, *_ in records:
        if cl:
            continue
        rr = [i for i in range(p) if h(i) % p == 0]
        require(len(rr) == 5, 'split roots')
        poly = [1]
        for tail in permutations(rr[1:]):
            if tail[0] > tail[-1]:
                continue
            cycle = (rr[0],)+tail
            u = sum(cycle[j-1]*cycle[j] for j in range(5))
            poly = [(x-u*y) % p for x, y in zip(poly+[0], [0]+poly)]
        require(poly == [a % p for a in q.all_coeffs()], 'pentagon CRT')
        modulus *= p
    require(modulus > bound, 'CRT range')


def cross_checks():
    # Exact quality inequalities via rational atanh tails (argument <=1/3
    # after powers of two).  Check both independent comparison levels too.
    def interval(v):
        def reduced(x):
            y = (x-1)/(x+1)
            a = 2*sum(y**j/j for j in range(1, 41, 2))
            return a, a+2*y**41/(41*(1-y*y))
        e = v.bit_length()-1
        return tuple(e*u+w for u, w in zip(reduced(Q(2)), reduced(Q(v, 2**e))))
    for a, b, r, digit in [(7, 181**2, 2534, 13265882735), (1, 4374, 210, 15678872644),
                           (121, 48234375, 53130, 16259905201), (15625, 48384, 53130, 10171207213)]:
        require(gcd(a, b) == 1 and prod(sp.factorint(a*b*(a+b))) == r, 'radical')
        L, U = interval(a+b)
        l, u = interval(r)
        require(digit*u < 10**10*L and 10**10*U < (digit+1)*l, 'quality')
    x = sp.Symbol('x')
    beta = x**3+6*x**2+9*x-3
    alpha = -3*x**2-9*x
    require(sp.rem(alpha**2-27*x, beta, x) == sp.rem(alpha**3+81*alpha+243, beta, x) == 0
            and sp.discriminant(beta, x) == -7*3**4, 'ternary cubic')
    require(sp.rem((3*x**2-1)**2-12*x*(x**3-x), 3*x**4-6*x*x-1, x) == 0, 'flex')
    require({Q(a-b, d-c) for a, b, c, d in product([-1, 0, 1], repeat=4) if a != b and c != d}
            == {Q(1), Q(-1), Q(2), Q(-2), Q(1, 2), Q(-1, 2)}, 'height zero')
    for n in (1, 2, 5, 9):
        B = 3*sp.eye(n)
        for i in range(n-1):
            B[i, i+1] = -1
        A = sp.diag(0, sp.zeros(n).row_join(B).col_join(B.T.row_join(sp.zeros(n))))
        require(A.rank() == 2*n and abs(A.charpoly(x).as_expr().coeff(x, 1)) == 3**(2*n),
                'spectral size vs rank')


def compare_packet(packet, computed):
    primes, coeffs = computed
    records = [(r['p'], r['A5_class'], r['binary_order'], r['trace_r'], r['trace_rprime'])
               for r in packet['records']]
    require(records == primes, 'binary prime/character mismatch')
    require(packet['Dirichlet_coefficients_r_basis_1_phi'] == coeffs, 'Euler recurrence')


def receipt(tasks, schedule, hashes):
    require(len(tasks) == 103 and set(tasks) == set(schedule), 'schedule')
    for name, r in tasks.items():
        s = schedule[name]
        require(r['status'] == 'PASS' and r['exit_code'] == 0 and r['script'] == s['script'] and
                r['arguments'] == s['extra'] and r['script_sha256'] == hashes[s['script']], name)


def evidence(root, computed):
    import tarfile
    file = root/'W20_BIG1_6PRO_complete.zip'
    base = root/'fresh'
    require(file.stat().st_size == 21632257 and digest(file.read_bytes()) == ARCHIVE, 'ZIP')
    hashes = {}
    with zipfile.ZipFile(file) as z:
        names = set(z.namelist())
        manifest = json.loads(z.read('MANIFEST.json'))['members']
        require(len(names) == len(z.namelist()) == 517 and
                names-set(manifest) == {'MANIFEST.json', 'START_HERE.txt'}, 'manifest scope')
        for path, rec in manifest.items():
            b = z.read(path)
            hashes[path] = digest(b)
            require(len(b) == rec['bytes'] and hashes[path] == rec['sha256'], 'member hash')
        require(hashes['deliverables/W20_BIG1_6PRO_report.md'] == REPORT, 'report')
        schedule = json.loads(z.read('reports/final_scheduled_tasks.json'))
        release = json.loads(z.read('reports/final_release_verification.json'))['programs']
        require(set(schedule) == set(release) and all(v['sha256'] == hashes[v['script']]
                and v['script'] == schedule[k]['script'] for k, v in release.items()), 'release')
        packet = 'certificates/analytic_binary_frobenius_10000.json'
        compare_packet(json.loads(z.read(packet)), computed)
    initial = (root/'initial.sha256').read_bytes()
    require(digest(initial) == INITIAL, 'initial snapshot')
    wanted = {p for p in hashes if p in ('source_manifest.json', 'reproduce.py') or
              (Path(p).parts[0] in ('agents', 'certificates', 'source', 'input') and
               Path(p).suffix in {'.py', '.cpp', '.lean', '.tar'})}
    require(len(wanted) == 164 and initial.decode().splitlines() ==
            [hashes[p]+'  fresh/'+p for p in sorted(wanted, key=Path)], 'source-only selection')
    for p in wanted:
        require(hashes[p] == digest((base/p).read_bytes()), 'fresh input changed')
    with tarfile.open(base/'input/statements_only.tar') as t:
        files = [m for m in t if m.isfile()]
        require(len(files) == 41 and sum(m.size for m in files) == 314896, 'input size')
        require(all(t.extractfile(m).read() == (base/'source'/Path(m.name).name).read_bytes()
                    for m in files), 'tar fidelity')
    survey = json.loads((base/'agents/cartographer_inventory.json').read_text())
    require(survey['totals'] == dict(files=41, lines=7424, bytes=314896, sorry=41,
            declarations=1162, duplicate_declaration_groups=184) and
            all(survey['absent_labels'].values()), 'lexical scan receipt')
    for f in survey['files']:
        lines = (base/'source'/f['file']).read_text().splitlines()
        require(all('\n'.join(lines[t['start']-1:t['end']]) == t['text']
                    for t in f['declarations']), 'lexical binding')
    raw = (base/'reproduction_logs/receipt.json').read_bytes()
    r = json.loads(raw)
    require((root/'replay.exit').read_text().strip() == '0' and r['status'] == 'PASS' and
            not r['skip_hecke_rebuild'] and not r['failed_or_blocked'] and r['passed'] == 103,
            'replay status')
    receipt(r['tasks'], schedule, hashes)
    require({p.stem for p in (base/'reproduction_logs').glob('*.log')} == set(schedule), 'logs')
    for script, n, d, primes in [('cartographer_hecke_referee', 728, 89, [2, 7, 181]),
                                 ('algebraic_wild_hecke_referee', 1536, 48, [2, 3, 5, 7])]:
        v = json.loads((base/'agents'/(script+'_output.json')).read_text())
        require(v['independent_cusp_correspondences_checked'] == n and v['cyclic_rank'] == d and
                v['bad_prime_operators_checked'] == primes and
                gcd(*map(int, v['independent_Bareiss_maximal_minors'])) == 1, 'lattice receipt')
    compare_packet(json.loads((base/packet).read_bytes()), computed)
    print('REPLAY', r['passed'], r['started_utc'], r['finished_utc'], digest(raw),
          'EULER', digest((base/packet).read_bytes()))
    return r['tasks'], schedule, hashes


def mutations(hrows, spin, computed, proof):
    import copy
    rejected = []

    def must_fail(name, fn, *args):
        try:
            fn(*args)
        except AssertionError:
            rejected.append(name)
        else:
            raise RuntimeError('accepted mutation: '+name)

    must_fail('unweighted-at-2', carrier, 1)
    for i, j, v in [(0, 3, 375), (3, 3, 240), (0, 2, 727), (2, 2, 69611), (4, 2, 1)]:
        a = copy.deepcopy(hrows)
        a[i][j] = v
        must_fail('Hecke-'+str(i)+'-'+str(j), check_hecke, a)
    must_fail('wrong-Hensel-root', weights, 69610, 140252, 322110, 1)
    must_fail('wrong-twist', local_spin, K, 1)
    k = copy.deepcopy(K)
    k[0][0] += 1
    must_fail('frame', local_spin, k)
    a = copy.deepcopy(spin)
    a[1][2] = 6 if a[1][2] == 3 else 3
    must_fail('binary-sign', euler, a)
    primes, coeffs = computed
    for name in ['label', 'prime-square']:
        rows = [dict(p=p, A5_class=c, binary_order=o, trace_r=t, trace_rprime=u)
                for p, c, o, t, u in primes]
        new = copy.deepcopy(coeffs)
        if name == 'label':
            rows[0]['trace_r'] = rows[0]['trace_rprime']
        else:
            new[4][0] += 1
        must_fail(name, compare_packet, dict(records=rows, Dirichlet_coefficients_r_basis_1_phi=new), computed)
    for p in (2, 3, 5):
        must_fail('drop-basis-'+str(p), descent, p)
    if proof:
        for key, value in [('status', 'BLOCKED'), ('script_sha256', '0'*64), ('exit_code', 1)]:
            tasks, schedule, hashes = copy.deepcopy(proof)
            tasks['root_integral_hecke_reproduce'][key] = value
            must_fail('receipt-'+key, receipt, tasks, schedule, hashes)
    print('REJECTED', len(rejected), ', '.join(rejected))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--checkpoint', type=Path)
    ap.add_argument('--evidence', type=Path)
    ap.add_argument('--selftest', action='store_true')
    args = ap.parse_args()
    carrier()
    cross_checks()
    print('CARRIER, QUALITY, LOCAL IDENTITIES OK')
    hr = gp(HECKE, args.checkpoint)
    c, f, a = check_hecke(hr)
    for k in range(13):
        weights(c, f, a, k)
    old = gp(OLD, args.checkpoint)
    check_old(old)
    print('FOURIER', hr, 'OLD/NEW', old[:2], 'WEIGHTS 0..12')
    print('LOCAL SPIN', local_spin(), 'GROUP (subgroups, maximal, projective)', group())
    spin = gp(SPIN, args.checkpoint)
    computed = euler(spin)
    resolvent(computed[0])
    chart_control()
    print('FROBENIUS', len(computed[0]), 'COEFFICIENTS', len(computed[1])-1,
          digest(json.dumps(computed, separators=(',', ':')).encode()))
    print('DESCENT', descent(), 'ELLIPTIC', geometry())
    proof = evidence(args.evidence, computed) if args.evidence else None
    if args.selftest:
        mutations(hr, spin, computed, proof)
    print('PASS (independent arithmetic' + (' with replay custody)' if proof else ' only)'))


if __name__ == '__main__':
    main()
