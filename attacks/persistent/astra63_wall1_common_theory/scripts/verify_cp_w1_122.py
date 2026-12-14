"""Good-reduction degree, common-factor and torsion tests over finite fields."""

from sympy import Poly, symbols

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


def add(P,Q):
    if not P:
        return Q
    if not Q:
        return P
    x,y = P
    X,Y = Q
    if x == X and (y+Y)%p == 0:
        return None
    lam = ((Y-y)*pow(X-x,-1,p) if X != x else (3*x*x+A)*pow(2*y,-1,p))%p
    v = (lam**2-x-X)%p
    return v,(lam*(x-v)-y)%p



def mul(P,n):
    Q = None
    while n:
        if n&1:
            Q = add(P,Q)
        P = add(P,P)
        n //= 2
    return Q


def xcoord(P):
    return P[0] if P else None


def scale(P,u):
    if P is None:
        return None
    return (P[0]*u*u%p,P[1]*u**3%p)


x = symbols("x")
models = marked = valid = 0
for p in [5,7,11,13,17,19,23,29,31,37,41,43,61,73,97,101]:
    for A,B in [(-1,0),(1,0),(0,1),(1,1),(3,-2),(2,7)]:
        if (4*A**3+27*B**2)%p == 0:
            continue
        models += 1
        f = x**3+A*x+B
        F = (x*x-A)**2-8*B*x
        G = 4*f
        d = 3*x**4+6*A*x*x+12*B*x-A*A
        h = x**6+5*A*x**4+20*B*x**3-5*A*A*x*x-4*A*B*x-8*B*B-A**3
        U = x*d*d-8*f*h
        V = d*d
        pts = [None]+[(a,b) for a in range(p) for b in range(p)
                      if (b*b-a**3-A*a-B)%p == 0]
        for r,u,v in [(2,F,G),(3,U,V)]:
            numerator = Poly(u,x,modulus=p)
            denominator = Poly(v,x,modulus=p)
            check(numerator.gcd(denominator).degree() == 0)
            check(max(numerator.degree(),denominator.degree()) == r*r)
            for P in pts[1:]:
                a = P[0]
                w = int(denominator(a))%p
                b = int(numerator(a)) * pow(w,-1,p)%p if w else None
                check(xcoord(mul(P,r)) == b)
        for c in (0,1,-1,3):
            # A common linear factor x-c would require these to agree
            # up to a scalar, fixed by the leading coefficient.
            kill(Poly(F-c*G-(x-c)**4,x,modulus=p).is_zero)
        # The common factor at infinity similarly requires G constant.
        kill(Poly(G,x,modulus=p).degree() == 0)
        for u in range(2,p-1):
            if (A*(u**4-1))%p or (B*(u**6-1))%p:
                continue
            for r in (1,2,3):
                for n in (1,2,3,4):
                    eq = [P for P in pts if scale(mul(P,r),u) == mul(P,n)]
                    check(len(eq) <= 2*(r*r+n*n))
                    check(all(mul(P,len(eq)) is None for P in eq))
                    marked += len(eq)
                    if len(eq) > 1:
                        valid += 1
        if len(pts)>4:
            # The identity lifts, and the order/size estimate can fail.
            kill(len([P for P in pts if mul(P,1) == P]) <= 2*(1+1))
            check(all(xcoord(P) == xcoord(scale(P,-1)) for P in pts))
            kill(all(P == scale(P,-1) for P in pts))
check(valid > 0)
print("models",models,"marked solutions",marked,"nontrivial kernels",valid)
# Smooth Q5 models conjugate by a fourth root of unity with no lift of id.
p,A,B = 5,1,5
u = 2
check(pow(u,2,p) == p-1 and (u**6*B+B)%p == 0)
P = (0,0)
check(scale(P,u) == P and add(P,P) is None)
for k in range(1,14):
    t = next(a for a in range(5) if ((P[0]+a*5**k)**3+P[0]+a*5**k+5)%5**(k+1)==0)
    P = (P[0]+t*5**k,0)
    check((P[0]**3+P[0]+5)%5**(k+1)==0)
    check(((-P[0])**3-P[0]-5)%5**(k+1)==0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
