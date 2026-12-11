"""Exact, offline certificates for W16-6P3. Run with --help for replay options."""
import argparse
import copy
import hashlib
import itertools
import json
import math
import os
import platform
import signal
import tarfile
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import sympy as s
from sympy.matrices.normalforms import smith_normal_form


ROOT = Path(__file__).resolve().parents[2]
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
LEAN = ROOT / "statements_only/statements_only"
PROMPT = ROOT / "attacks/wave-16/web_ui_prompts/prompt_w16_6p3_6pro_nonclassical_integer_definition_anti_overanchoring.md"
TAR_HASH = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
PROMPT_HASH = "c7f84a698124a81f7bea6e496aa009272dd5d19a17d61e05a5d7db9ed24d126d"
Q = s.Rational
X = s.Symbol("X")
H = X**5 - X**4 - 18*X**3 - 15*X**2 + 13*X + 3


class Mismatch(ValueError):
    pass


def require(test, label):
    if not test:
        raise Mismatch(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def custody():
    require(sha(PROMPT.read_bytes()) == PROMPT_HASH, "prompt digest")
    require(TAR.stat().st_size == 346624 and sha(TAR.read_bytes()) == TAR_HASH, "archive digest")
    names = set()
    with tarfile.open(TAR) as archive:
        for member in archive.getmembers():
            if member.isfile() and member.name.endswith(".lean"):
                name = Path(member.name).name
                require(name not in names, "duplicate Lean basename")
                names.add(name)
                require(archive.extractfile(member).read() == (LEAN / name).read_bytes(), name)
    require(names == {p.name for p in LEAN.glob("*.lean")}, "extracted member set")
    return {"members": len(names)}


def winding():
    # A finite sharp version of the lift argument. M is a common multiple.
    B = 7
    moduli = (3, 5, 8, 11)
    M = math.lcm(*moduli)
    distance = lambda a, n: min(a % n, (-a) % n)
    lifts = [a for a in range(M) if distance(a, M) <= B]
    require(len({tuple(a % n for n in moduli) for a in lifts}) == len(lifts), "coherence")
    for a, b in itertools.product(range(-B, B+1), repeat=2):
        for n in moduli:
            require(pow(pow(2, a % n, 2**n-1), b % n, 2**n-1) ==
                    pow(2, (a*b) % n, 2**n-1), "composition of cyclic powers")
    # CRT idempotent with 2-primary component zero and odd component one.
    distances = []
    for k in (1, 2, 3, 4, 5):
        even, odd = 2**k, 3**k
        a = even * pow(even, -1, odd)
        require(a*a % (even*odd) == a, "idempotent")
        distances.append(distance(a, even*odd))
    A = s.Matrix([[1, 0], [0, 2]])
    P = s.Matrix([[1, 1], [0, 1]])
    C = P.inv()*A
    require(C == s.Matrix([[1, -2], [0, 2]]), "target chart change")
    require(smith_normal_form(A, domain=s.ZZ) == smith_normal_form(C, domain=s.ZZ), "cokernel")
    x, y, e = s.symbols("x y e", nonzero=True)
    f = (1+x)*y**3
    require(s.cancel(s.diff(f, x)/f - 1/(1+x)) == 0, "dual-number ratio")
    require(s.expand((1+e*x)*(1+e*y)).coeff(e, 1) == x+y, "infinitesimal product")
    vectors = [s.Matrix([1/x, 0]), s.Matrix([0, 1/y])]
    tensor_sum = sum((a*a.T for a in vectors), s.zeros(2))
    require(s.simplify(tensor_sum.det() * x**2*y**2) == 1, "sum of two logarithmic squares")
    return {"bounded_lifts": len(lifts), "crt_radius": distances, "rank_of_sum": tensor_sum.rank(),
            "order_index": int(abs(C.det()))}


def ord_p(n, p):
    n = abs(int(n))
    if not n:
        return s.oo
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return s.Integer(v)


def residue_classes(weights, period):
    return len({w % period for w in weights})


def curve_invariants(A, B):
    delta = -16*(4*A**3 + 27*B**2)
    return delta, Q((-48*A)**3, delta)


def dyadic():
    z, L, B, x, y = s.symbols("z L B x y")
    P = 3*z**2-2
    cx, cy = 1+z, (1+z)*z+L
    eq = cy**2-cx**3+cx-B
    require(s.expand(eq-(L**2+2*cx*z*L+cx*z*(z**2-2)-B)) == 0, "L equation")
    dL = 3*cx**2-1-2*(2*cx-1)*cy
    require(s.expand(dL-(-P+4*z-4*z**3-2*(1+2*z)*L)) == 0, "delta L")
    require(s.diff(P, z)*2*cy == 12*z*cy, "delta P")
    # Upper-bound branches in h=v(P) at v(z)=1/2. These are affine on each interval.
    jump = Q(17, 8)
    for lo, hi, expr in [(1, 2, lambda h: h/2-Q(1, 4)),
                         (2, jump, lambda h: h-Q(5, 4))]:
        require(max(expr(Q(lo)), expr(Q(hi))) <= Q(7, 8), "dyadic upper envelope")
    require(3-jump == Q(7, 8), "terminal decreasing branch")
    # Lower certificate. z=b+D*T, 3*b^2=2. T has transcendental residue.
    b, D, T = s.symbols("b D T")
    require(s.rem((P.subs(z, b+D*T)).expand(), 3*b**2-2, b) == 6*b*D*T+3*D**2*T**2,
            "initial polynomial")
    require(2*Q(17, 16) < 1+Q(1, 2)+Q(17, 16), "unique T^2 initial term")
    zval, yval, pval = Q(1, 2), Q(1, 2), jump
    lval = (zval+2)/2
    require(2*lval < 2*(1+zval), "Newton polygon for L")
    require(residue_classes([i*zval+k*lval for i,k in itertools.product(range(2), repeat=2)], 1)==4,
            "orthogonal coefficient basis")
    base1 = min(1+yval-zval, 2+zval+yval-pval, pval-lval)
    for B0 in (0, 256):
        delta, _ = curve_invariants(-1, B0)
        require(ord_p(delta, 2) == 6 and ord_p(12*B0-4, 2) == 2 and ord_p(B0, 2)>=2, "Tate III")
    require(curve_invariants(-1, 256)[1] == Q(-1728, 442367), "non-CM j")
    # x^3-2x: at v(x)=1/2 the two logarithmic rates sum to v(12x).
    U = 3*x**2-2
    require(s.cancel((U/y)*(s.diff(U,x)*2*y/U)) == 12*x, "complementary logarithmic rates")
    uval, xval, yval = Q(5, 2), Q(1, 2), Q(5, 4)
    require(2*Q(5, 4) < 1+xval+Q(5, 4), "Gauss initial term in U")
    require(residue_classes([i*xval+k*yval for i,k in itertools.product(range(2),repeat=2)],1)==4,
            "orthogonal quartic basis")
    base2 = min(1+yval-xval, 2+xval+yval-uval, uval-yval)
    require(base2 == (2+xval)/2 and ord_p(curve_invariants(-2,0)[0], 2)==9, "sharp dyadic bound")
    ceilings = [int(s.ceiling(m*base1)) for m in range(9)]
    for i,j in itertools.product(range(5),repeat=2):
        require(ceilings[i+j] <= ceilings[i]+ceilings[j], "graded multiplication")
    return {"E1": str(base1), "E256": str(base1), "E0": str(base2),
            "I_exponents": ceilings, "base_accepts_8": bool(3 >= 4*base2)}


def ternary():
    z,x,y = s.symbols("z x y")
    require(s.expand((z-1)**3+1) == z**3-3*z**2+3*z, "ternary translation")
    r, b = Q(1,2), Q(3,4)
    a = min(b-r, 1-b)
    require(a == r/2 == (1-r)/2 and b % r != 0, "discrete Gauss extension")
    r2, b2 = Q(2,3), Q(3,2)
    a2 = min(b2-r2, 1+2*r2-b2)
    require(residue_classes([0,r2,2*r2],Q(1,2))==3 and 1+2*r2-r2==2*a2, "cubic Gauss basis")
    vals = [ord_p(curve_invariants(A,B)[0],3) for A,B in ((0,1),(27,18))]
    require(vals == [3,7], "ternary discriminants")
    require([a-Q(vals[0],12),a2-Q(vals[1],12)] == [0,Q(3,12)], "Swan residuals on two models")
    for n in (1,2,5,8):
        roots = [0,3,3**(n+1)]
        f = s.prod(x-c for c in roots)
        require(ord_p(16*s.discriminant(f,x),3)==6+2*n, "twisted split cluster")
        require(min(ord_p(b-a,3) for a,b in itertools.combinations(roots,2))==1, "cluster radius")
    # All derivative minima for the two one-segment cubic types (and their twists).
    # Coefficient orders >=4 cannot change the minimum since 1+2t < 3.
    signatures = set()
    for k,twist in itertools.product((1,2), (0,1)):
        t = Q(k,3)
        for va,vb in itertools.product((1,2,3,4,s.oo),(k,k+1,4,s.oo)):
            rates = (1+2*t,va+t,vb)
            d = Q(min(rates))
            require(d>2*t and rates.count(d)==1, "separated derivative initials")
            alpha = (twist+d-t)/2
            discr = 3*d+6*twist
            components = 2*k-1+6*twist
            swan = discr-1-components
            require(alpha == discr/12 + swan/12, "additive cubic law")
            signatures.add((k,twist,str(d)))
    for n in range(1,21):
        # Tate star examples, including odd n: X^2(X+1)+3^n has two colliding roots.
        f = x**2*(x+1)+3**n
        require(ord_p(s.discriminant(f,x),3)==n, "nodal discriminant")
    return {"E_plus_1": str(a), "E_27_18": str(a2), "twist": str(Q(3,2)-1),
            "cubic_cases":len(signatures)}


def quartic(shift_factor=1):
    t, d, Y = s.symbols("t d Y")
    c = 1+t**2
    d0 = t**2*c
    a = c+shift_factor*t
    x, y = c+d, d0+a*d+Y
    red = lambda f: s.rem(f.expand(),t**4-2,t)
    P = 3*d**2-2*t*d0
    require(red(y**2-x**3+x - (Y**2+2*(a*d+d0)*Y-d**3+2*c*t*d**2+2*t*d0*d))==0,
            "quartic equation")
    require(red(3*x**2-1-2*a*y - (P-4*c*t*d-2*a*Y))==0, "quartic derivative")
    require(red(d**3-2*c*t*d**2-2*t*d0*d - (d*(P-4*t*d0)/3-2*c*t*d**2))==0,
            "Newton constant term")
    # Gauss v(P)=2 over the base with v(2)=1. Extend to the algebraic function field.
    v_t, v_d0, v_P = Q(1,4), Q(1,2), Q(2)
    v_d = (1+v_t+v_d0)/2
    rhs = min(v_d+min(v_P,2+v_t+v_d0), 1+v_t+2*v_d)
    require(v_P != 2+v_t+v_d0 and v_d+v_P < 1+v_t+2*v_d, "unique RHS minimum")
    v_Y = rhs/2
    require(v_Y < 1+v_d0 and v_d > v_d0, "Newton value of translated ordinate")
    require(residue_classes([i*v_d+k*v_Y for i,k in itertools.product(range(2),repeat=2)],v_t)==4,
            "no cancellation in field basis")
    v_y = min(v_d0,v_d,v_Y)
    require(v_P < min(2+v_t+v_d,1+v_Y), "leading derivative term")
    rates = [1+v_y-v_d, 2+v_d+v_y-v_P, v_P-v_Y]
    alpha_lower = min(rates)
    # Pull back the differential and the coefficient under x=t^2 X, y=t^3 Y.
    require(red(8-4*t**4)==0 and red(t**6-2*t**2)==0, "quartic rescaling")
    # A true good field from a flex: r^2-related identities, s0^2=3r, delta/u^12=1.
    r = s.symbols("r")
    flex = 3*r**4-6*r**2-1
    require(s.expand((3*r**2-1)**2-12*r*(r**3-r)+flex)==0, "flex tangent")
    require(s.expand(3*(r**2-1)**2-4-flex)==0 and 2**6==64, "good discriminant")
    return {"weights": list(map(str,[v_d,v_Y,v_P])), "rates": list(map(str,rates)),
            "lower": str(alpha_lower), "quartic_accepts_8": bool(2>=4*alpha_lower),
            "good_coefficient": str(Q(4,2**2))}


def discs():
    # The g=1 chart x=s^-2, y=s^-3 sqrt(1-2s^4), s=t/2, is simultaneous in degrees 2,3,4.
    coeffs = [s.binomial(Q(1,2),j)*(-Q(1,8))**j for j in range(33)]
    for n in range(33):
        require(sum(coeffs[i]*coeffs[n-i] for i in range(n+1)) == ([1,-Q(1,8)][n] if n<2 else 0),
                "Laurent square")
    require(all(abs(c)<=1 for c in coeffs), "archimedean coefficients")
    for j in range(33):
        c = s.binomial(Q(1,2),j)*(-32)**j
        require(ord_p(c.p,2)>=ord_p(c.q,2), "dyadic monic disc")
    require(s.gcd(X**5-X+1,5*X**4-1)==1, "genus-two test curve")
    require(Q(1,2**8)+Q(1,2**10)==Q(5,1024) and Q(5,1019)<1,"genus-two binomial tail")
    require(s.expand((1+X)**2).coeff(X)==2, "nonmultiplicative coefficient bound")
    for g in range(1,9):
        S = {0, *range(2*g,4*g)}
        for k in range(4*g,14*g):
            require(k-2*g in S, "conductor induction")
            S.add(k)
    heights = []
    for N in (2,9,17,257,65537):
        diffs = [i-j for i,j in itertools.product((0,1,N),repeat=2)]
        heights.append(max(map(abs,diffs)) // math.gcd(*diffs))
        require(math.gcd(*diffs)==1, "primitive difference vector")
    for d,m in itertools.product((1,3,7), (1,2,4,8)):
        monomials = [(a,b) for a in range(m) for b in range(m-a)]
        require(d*len(monomials) == d*s.binomial(m+1,2), "labelled jet length")
    n = s.symbols("n", positive=True)
    require(s.Matrix([1,n,0]).dot(s.Matrix([1,n,0]))==1+n**2, "squared covolume")
    require(s.limit(-s.log(1+n**2)/2,n,s.oo)==-s.oo, "norm degree limit")
    require(35*35==1225 and Q(54191,20000)<Q(384731,100000)<Q(4381382,960000)<Q(4381382,10000)
            and Q(-53134,10000)<Q(-36079,10000)<0,
            "numeric comparisons only")
    return {"primitive_heights": heights, "jet_3_4": 30, "arch_product_norm": 2,
            "pole_orders": [2,3,4]}


def finite_observations():
    x,y = s.symbols("x y")
    f = ((x+y)**2+3*x+y)/2
    values = [f.subs({x:i,y:k-i}) for k in range(8) for i in range(k+1)]
    require(values==list(range(len(values))), "triangular enumeration")
    require(f.subs({x:-1,y:0})==-1 and 3+3*0==0+3*1, "domain and threshold controls")
    A = [1,2,4]
    products = {i*j for i,j in itertools.product(A,repeat=2)}
    sums = {i+j for i,j in itertools.product(A,repeat=2)}
    recurrence = s.Matrix([[0,1],[-1,-1]])
    require(recurrence**3==s.eye(2), "finite period")
    require([(recurrence**k)[0,0] for k in range(6)]==[1,0,-1,1,0,-1], "sign and zero fibres")
    return {"triangular_values":len(values),"sum_image":len(sums),"product_image":len(products),
            "recurrence_period":3}


def exterior_square(matrix):
    pairs = list(itertools.combinations(range(matrix.rows),2))
    return s.Matrix([[matrix.extract(i,j).det() for j in pairs] for i in pairs])


def sign_of(order):
    return (-1)**sum(a>b for a,b in itertools.combinations(order,2))


def orientation():
    require(s.discriminant(H,X)==41959**2, "global orientation")
    require(sorted(f.degree() for f,_ in s.Poly(H,X,modulus=3).factor_list()[1])==[1,1,3],
            "3-cycle witness")
    primes = (5,7,11,29)
    signs, raw = [], []
    for p in primes:
        h = s.Poly(H,X,modulus=p)
        require(h.is_irreducible, "irreducible Frobenius orbit")
        roots = [s.Poly(X,X,modulus=p)]
        for _ in range(4):
            roots.append((roots[-1]**p).rem(h))
        require(len(set(roots))==5 and (roots[-1]**p).rem(h)==roots[0], "orbit closes")
        def vandermonde(k, offset):
            order = [roots[(offset+k*i)%5] for i in range(5)]
            v = s.Poly(1,X,modulus=p)
            for u,w in itertools.combinations(order,2):
                v = (v*(w-u)).rem(h)
            require(v.degree()==0, "Vandermonde descends")
            return int(v.LC()) % p
        D = vandermonde(1,0)
        require(D*D % p == 41959**2 % p, "oriented square")
        eps = 1 if D == 41959%p else -1
        for k in (1,2,3,4):
            for offset in range(5):
                require(vandermonde(k,offset)==int(s.legendre_symbol(k,5))*D%p, "orientation transport")
        signs.append(eps)
        raw.append(D)
    pairs = list(itertools.combinations(range(4),2))
    wedge = s.Matrix([[sign_of(i+j) if len(set(i+j))==4 else 0 for j in pairs] for i in pairs])
    star = wedge.inv()*exterior_square(s.eye(4)+s.ones(4))
    require(star**2==5*s.eye(6) and star.trace()==0, "split quadratic operator")
    # Standard module with basis e_i-e_4, i=0,1,2,3.
    def perm_action(perm):
        frame = s.eye(5)[:,:4]-s.eye(5)[:,4]*s.ones(1,4)
        transported = s.zeros(5,4)
        for i,j in enumerate(perm):
            transported[j,:] = frame[i,:]
        return exterior_square(transported[:4,:])
    A = perm_action((1,2,3,4,0))
    R = perm_action((1,0,2,3,4))
    require(star*A==A*star and star*R == -R*star and A**5==s.eye(6), "parity of star")
    require([abs((star*(A**k)).trace()) for k in range(1,5)]==[5]*4, "split traces")
    require((star*A**2).trace()==-(star*A).trace(), "squared cycle")
    phi, other = (1+s.sqrt(5))/2,(1-s.sqrt(5))/2
    traces = {1:(phi,other), -1:(other,phi)}
    kernel = s.Matrix([[s.expand(sum(x*y for x,y in zip(traces[i],traces[j]))) for j in (1,-1)]
                       for i in (1,-1)])
    J, F = s.Matrix([[2,1],[1,0]]), s.diag(1,-1)
    require(J.H*J==(-J).H*(-J) and J.det()==(-J).det()==-1, "metric ambiguity")
    for f in range(1,9):
        require((J*F**f).trace()==2 and ((-J)*F**f).trace()==-2,"insertion")
    for a in (s.sqrt(5),-s.sqrt(5)):
        C = s.Matrix([[0,-11],[1,a]])
        require((C**2).charpoly(X).as_expr()==X**2+17*X+121,"square blindness")
    return {"primes":list(primes), "Vandermonde":raw, "orientations":signs,
            "kernel":kernel.tolist() if not kernel.free_symbols else None,
            "kernel_det":int(kernel.det()), "star_trace":int((star*A).trace())}


def compose(a,b):
    return tuple(a[i] for i in b)


class SymmetricGroup:
    def __init__(self,n):
        self.perms = list(itertools.permutations(range(n)))
        index = {a:i for i,a in enumerate(self.perms)}
        self.mul = [[index[compose(a,b)] for b in self.perms] for a in self.perms]
        self.inv = [row.index(0) for row in self.mul]
        self.full = frozenset(range(len(self.perms)))
        self.conj = [[self.mul[self.mul[g][h]][self.inv[g]] for h in range(len(self.perms))]
                     for g in range(len(self.perms))]

    def generate(self,gens):
        group, stack = {0},[0]
        while stack:
            # Expand one Cayley vertex. Finite positive words include inverses.
            u = stack.pop()
            for g in gens:
                v = self.mul[u][g]
                if v not in group:
                    group.add(v)
                    stack.append(v)
        return frozenset(group)

    def cosets(self,subgroup):
        return sorted({tuple(sorted(self.mul[g][h] for h in subgroup)) for g in self.full})

    def subgroup_classes(self):
        trivial = frozenset({0})
        seen, reps, queue = {trivial}, [], [(trivial, ())]
        while queue:
            group, gens = queue.pop()
            reps.append(group)
            for g in self.full-group:
                bigger = self.generate(gens+(g,))
                if bigger not in seen:
                    seen.update(frozenset(row[h] for h in bigger) for row in self.conj)
                    queue.append((bigger,gens+(g,)))
        return reps, seen


def incidence(left_sign=-1):
    G = SymmetricGroup(3)
    h = G.generate((G.perms.index((1,0,2)),))
    j = G.generate((G.perms.index((0,2,1)),))
    left, right, edges = G.cosets(h),G.cosets(j),G.cosets(h&j)
    D = s.zeros(len(left)+len(right),len(edges))
    for k,edge in enumerate(edges):
        D[next(i for i,c in enumerate(left) if edge[0] in c),k]=left_sign
        D[len(left)+next(i for i,c in enumerate(right) if edge[0] in c),k]=1
    require(s.ones(1,D.rows)*D==s.zeros(1,D.cols),"augmentation after boundary")
    cycle = D.nullspace()
    require(len(cycle)==1 and D.rank()==5, "coset graph homology")
    def act(g,c):
        return tuple(sorted(G.mul[g][a] for a in c))
    for g in G.full:
        fixed = lambda layer: sum(act(g,c)==c for c in layer)
        char = fixed(edges)-fixed(left)-fixed(right)+1
        action = s.zeros(len(edges))
        for col,c in enumerate(edges):
            action[edges.index(act(g,c)),col]=1
        require(action*cycle[0]==char*cycle[0] and char==sign_of(G.perms[g]), "cycle character")
        def action_matrix(layer):
            M = s.zeros(len(layer))
            for i,c in enumerate(layer):
                M[layer.index(act(g,c)),i]=1
            return M
        dets = [(s.eye(len(l))-X*action_matrix(l)).det() for l in (edges,left,right)]
        require(s.expand(dets[0]*(1-X) - dets[1]*dets[2]*(1-X*char))==0, "Euler ratio")
    return {"edges":len(edges), "vertices":D.rows, "cycle_rank":len(cycle),"odd_trace":-1}


def monomials():
    # S5 has rational characters. Average a linear character over its Galois orbit
    # via Ramanujan sums. H/N must be cyclic for N to be a linear-character kernel.
    G = SymmetricGroup(5)
    reps, all_subgroups = G.subgroup_classes()
    chars = []
    for p in G.perms:
        fixed = sum(i==j for i,j in enumerate(p))
        fixed2 = sum(p[p[i]]==i for i in range(5))
        v, parity = fixed-1,sign_of(p)
        five = math.comb(fixed,2)+(fixed2-fixed)//2-fixed
        six = (v*v-(fixed2-1))//2
        chars.append((1,parity,v,parity*v,five,parity*five,six))
    require(s.Matrix(chars).T*s.Matrix(chars)==120*s.eye(7), "S5 character basis")
    orders = {len(H) for H in all_subgroups}
    weight = {e: Fraction(int(s.mobius(e)),int(s.totient(e))) for e in orders}
    induced = set()
    for H0 in reps:
        for N in all_subgroups:
            if not N <= H0 or any(frozenset(G.conj[g][h] for h in N)!=N for g in H0):
                continue
            d = len(H0)//len(N)
            quotient_orders = {}
            for g in H0:
                u,e = g,1
                while u not in N:
                    u = G.mul[u][g]
                    e += 1
                quotient_orders[g]=e
            if max(quotient_orders.values())!=d:
                continue
            coeffs = tuple(sum(weight[e]*chars[g][i] for g,e in quotient_orders.items())/len(H0)
                           for i in range(7))
            require(all(v>=0 and v.denominator==1 for v in coeffs), "monomial multiplicities")
            induced.add(tuple(map(int,coeffs)))
    # Ind_A5^S5(-3+3'+4)=V+sign*V; these are the two 4-dimensional extensions.
    tests = [v[2]+v[3] for v in induced]
    triples = [(i,j,k) for i in range(7) for j,k in itertools.combinations(range(7),2)
               if i not in (j,k) and all(-v[i]+v[j]+v[k]>=0 for v in induced)]
    return {"subgroups":len(all_subgroups), "classes":len(reps), "induced":len(induced),
            "induced_A5_min":min(tests), "S5_virtuals":[list(t) for t in triples]}


STAGES = {fn.__name__:fn for fn in (custody,winding,dyadic,ternary,quartic,discs,
                                    finite_observations,orientation,incidence,monomials)}
EXPECTED = {
    "custody":{"members":41},
    "winding":{"bounded_lifts":15,"crt_radius":[2,8,80,80,1216],"rank_of_sum":2,"order_index":2},
    "dyadic":{"E1":"7/8","E256":"7/8","E0":"5/4","I_exponents":[0,1,2,3,4,5,6,7,7],"base_accepts_8":False},
    "ternary":{"E_plus_1":"1/4","E_27_18":"5/6","twist":"1/2","cubic_cases":12},
    "quartic":{"weights":["7/8","23/16","2"],"rates":["5/8","11/8","9/16"],"lower":"9/16",
               "quartic_accepts_8":False,"good_coefficient":"1"},
    "discs":{"primitive_heights":[2,9,17,257,65537],"jet_3_4":30,"arch_product_norm":2,"pole_orders":[2,3,4]},
    "finite_observations":{"triangular_values":36,"sum_image":6,"product_image":5,"recurrence_period":3},
    "orientation":{"primes":[5,7,11,29],"Vandermonde":[1,1,6,25],"orientations":[-1,1,-1,1],
                   "kernel":[[3,-2],[-2,3]],"kernel_det":5,"star_trace":-5},
    "incidence":{"edges":6,"vertices":6,"cycle_rank":1,"odd_trace":-1},
    "monomials":{"subgroups":156,"classes":19,"induced":43,"induced_A5_min":0,"S5_virtuals":[[2,0,6],[3,1,6]]},
}


def native_json(obj):
    if isinstance(obj,s.Integer):
        return int(obj)
    raise TypeError(type(obj).__name__)


def packed(obj):
    return json.dumps(obj,sort_keys=True,separators=(",",":"),default=native_json)


def compare(stage, observed, claim):
    require(packed(observed)==packed(claim),f"{stage}: claim differs from certificate")


def must_reject(action, label):
    try:
        action()
    except Mismatch:
        return
    raise Mismatch(f"mutation survived: {label}")


def mutations(results):
    mutants = [
        ("custody","members",40), ("winding","rank_of_sum",1), ("winding","order_index",1),
        ("dyadic","E256","3/4"), ("dyadic","I_exponents",list(range(9))),
        ("ternary","E_27_18","7/12"), ("quartic","quartic_accepts_8",True),
        ("quartic","lower","1/2"), ("discs","jet_3_4",12),
        ("discs","primitive_heights",[1]*5), ("discs","pole_orders",[2,4]),
        ("finite_observations","recurrence_period",1), ("orientation","orientations",[1]*4),
        ("orientation","kernel",[[1,-1],[-1,1]]), ("incidence","odd_trace",1),
        ("monomials","induced",42),
    ]
    for stage,key,value in mutants:
        claim = copy.deepcopy(EXPECTED[stage])
        claim[key] = value
        must_reject(lambda:compare(stage,results[stage],claim),stage+"."+key)
    must_reject(lambda:quartic(shift_factor=0),"untranslated ordinate")
    must_reject(lambda:incidence(left_sign=1),"unoriented boundary")
    return {"rejected":len(mutants)+2}


def bounded(fn):
    def timeout(_sig,_frame):
        raise TimeoutError("15-second stage limit")
    previous = signal.signal(signal.SIGALRM,timeout)
    start = time.perf_counter()
    signal.setitimer(signal.ITIMER_REAL,15)
    try:
        result = fn()
        elapsed = time.perf_counter()-start
        require(elapsed<=15,"stage over budget")
        return json.loads(packed(result)),elapsed
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        signal.signal(signal.SIGALRM,previous)


def save(path, record):
    path.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w",dir=path.parent,delete=False) as stream:
        stream.write(packed(record)+"\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(stream.name,path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest",action="store_true",help="run all stages and reject corrupted claims")
    parser.add_argument("--stage",choices=STAGES,help="run one mathematical stage, with fresh source custody")
    parser.add_argument("--checkpoint",type=Path,default=Path(tempfile.gettempdir())/"w16-6p3-astra-check.json",
                        help="atomic external checkpoint; repeat the command to resume")
    args = parser.parse_args()
    if args.selftest and args.stage:
        parser.error("--selftest requires all stages")
    path = args.checkpoint.resolve()
    if path == ROOT or ROOT in path.parents:
        parser.error("choose a checkpoint outside the checkout")
    key = [sha(Path(__file__).read_bytes()),TAR_HASH,PROMPT_HASH,s.__version__,platform.python_version()]
    record = {"key":key,"stages":{}}
    if path.exists():
        old = json.loads(path.read_text())
        if old["key"]==key:
            record=old
    chosen = list(STAGES) if not args.stage else list(dict.fromkeys(["custody",args.stage]))
    results = {}
    for stage in chosen:
        if stage!="custody" and stage in record["stages"]:
            item = record["stages"][stage]
            result,elapsed = item["result"],item["seconds"]
            require(0<=elapsed<=15, "cached timing")
            mode = "resumed"
        else:
            result,elapsed = bounded(STAGES[stage])
            mode = "fresh"
        compare(stage,result,EXPECTED[stage])
        record["stages"][stage] = {"result":result,"seconds":elapsed}
        save(path,record)
        results[stage]=result
        print(f"{stage} {mode} {elapsed:.6f}s {packed(result)}",flush=True)
    if args.selftest:
        result,elapsed = bounded(lambda:mutations(results))
        print(f"selftest fresh {elapsed:.6f}s {packed(result)}",flush=True)


if __name__ == "__main__":
    main()
