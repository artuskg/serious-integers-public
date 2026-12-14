"""Exact conjugate separators, trace-linear polynomials and common reciprocal jets."""
from itertools import product
from math import comb, gcd
from sympy import Poly, expand, symbols, ZZ, QQ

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


T,X,Y,W = symbols('T X Y W')


def trace_coeff(f,d):
    # Sum over t^d=2 using the power traces.
    return sum(c*d*2**(i//d) for (i,),c in Poly(f,T).terms() if i%d == 0)


def flat(f, degree, base, s):
    # Expand only the required orders. The point is in Q[T]/(T^degree-2).
    terms = Poly(f,X,Y,W).terms()
    mod = Poly(T**degree-2,T,domain=QQ)
    def red(f):
        return Poly(f,T,domain=QQ).rem(mod).as_expr()
    maxdeg = [max(m[i] for m,c in terms) for i in range(3)]
    powers = []
    for b,e in zip(base,maxdeg):
        powers.append([1])
        for _ in range(e):
            powers[-1].append(red(b*powers[-1][-1]))
    for a in product(range(s), repeat=3):
        if sum(a) >= s:
            continue
        value = 0
        for m,c in terms:
            if any(u<v for u,v in zip(m,a)):
                continue
            term = c
            for i in range(3):
                term *= comb(m[i],a[i])*powers[i][m[i]-a[i]]
            value += term
        yield a,red(value)


models = coeffs = 0
for n in (2,3):
    for d in range(2,n*n+1):
        a,b = (d%n,d//n)
        f,g = X**n-Y, X**a*Y**b-2
        # Column-wise differences. Substitution at the common anchor uses its field relation.
        f1 = sum(X**j*T**(n-1-j) for j in range(n))
        g1 = Y**b*sum(X**j*T**(a-1-j) for j in range(a))
        g2 = T**a*sum(Y**j*T**(n*(b-1-j)) for j in range(b))
        D = expand(f1*g2+g1)
        check(expand(D.subs({X:T,Y:T**n})-d*T**(d-1)) == 0)
        check(expand(f1*(X-T)-(Y-T**n)-f)==0)
        check(expand(g1*(X-T)+g2*(Y-T**n)-g+T**d-2)==0)
        det0 = d*T**(d-1)
        for s in (2,3):
            if s==3 and d>5:
                continue
            inv = (T/(2*d))**s
            P = trace_coeff(D**s,d)
            factor = W*sum((1-P*W)**j for j in range(s))
            def section(y):
                return expand(trace_coeff(y*D**s,d)*factor)
            y = (T+1)**2+2
            z = 2*T-1
            poly = section(y)
            check(Poly(poly,X,Y,W,domain=ZZ).degree(W) <= s)
            check(Poly(poly,X,Y,W).total_degree() <= 2*s*s*(2*n-1)+s)
            v = section(z)
            for prime in (2,3,5,7):
                q = prime**s
                check(expand(section(y+q*z)-poly-q*v)==0)
                check(all(c%q==0 for c in Poly(section(y+q*z)-poly,X,Y,W).coeffs()))
            for idx,val in flat(poly,d,(T,T**n,inv),s):
                if sum(idx):
                    check(val==0)
                else:
                    check(Poly(val-y,T,domain=QQ).rem(Poly(T**d-2,T,domain=QQ)).is_zero)
                coeffs+=1
            # Truncation at s-1 rather than s fails in the pure reciprocal direction.
            reduced = expand(trace_coeff(y*D**s,d)*W*sum((1-P*W)**j for j in range(s-1)))
            bad = dict(flat(reduced,d,(T,T**n,inv),s))
            kill(bad[(0,0,s-1)]==0)
            # Multiplication by J^s on the power basis has determinant up to sign
            # (d^d 2^(d-1))^s.  At 2 it cannot have a right inverse even modulo 2.
            norm = (d**d*2**(d-1))**s
            kill(gcd(norm,2)==1)
            check(gcd(norm,11)==1)
            kill(expand(poly.subs(W,0)) != 0)
            # In characteristic 2 the Frobenius polynomial X^2-T has zero derivative.
            kill(not Poly((X**2-T).diff(X),X,T,modulus=2).is_zero)
            models += 1
print("trace sections and exact Taylor coefficients",models,coeffs)
for r in range(1,65):
    for n in (2,3,8,100):
        m = r*(n-1)+n
        check(m <= 2*r*n)
        check(2*m+2 <= 3*m)
        check(1+3*r*m <= 7*r*r*n)
        check(r*(2*n-1)-1 < 2*r*n)
        kill(r*(2*n-1) < r*n)
    # 256 d^2 (r+1)(r+2) <= exp(10r) by (5/2)^10 > 256*4*2*3.
    check(256*2**(2*r)*(r+1)*(r+2)*2**(10*r) <= 5**(10*r))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
