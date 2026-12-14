"""Integral jets, disjoint block minima, full Taylor transport and exact budgets."""
from math import comb, gcd
from fractions import Fraction as Fr
from itertools import product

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


def jets(coeff, x, J):
    return [sum(v*comb(i,j)*x**(i-j) for i,v in enumerate(coeff) if i >= j)
            for j in range(J+1)]


def row(t,b,beta,m,n):
    # X^m (X^t (X+b)^beta)^n
    return [0]*(m+t*n)+[comb(beta*n,i)*b**(beta*n-i) for i in range(beta*n+1)]


def v(n, p):
    if n == 0:
        return 10000
    a = 0
    while n % p == 0:
        a += 1
        n //= p
    return a


cases = broken = missing = 0
for J,p,s in product((2,3,4,5),(2,3,5),(1,2)):
    j = J//2
    T = 6*J+1
    n = T-3*J
    for x in (6,10,15,30):
        z = x-p**s
        for t,b,beta,m in ((2,2,1,0),(0,-1,3,1),(1,0,0,2),(1,1,2,5)):
            coeff = row(t,b,beta,m,n)
            full = jets(coeff,z,J)
            target = jets(coeff,x,j)
            for r in range(j+1):
                q = sum(comb(i,r)*full[i]*(x-z)**(i-r) for i in range(r,J+1))
                check(v(q-target[r],p) >= s*(J+1-r))
                wrong = sum(comb(i,r)*full[i]*(x-z)**(i-r) for i in range(r,j+1))
                if v(wrong-target[r],p) < s*(J+1-r):
                    kill(v(wrong-target[r],p) >= s*(J+1-r))
                    broken += 1
            local = x**t*(x+b)**beta
            check(gcd(*target) % abs(local)**(n-j) == 0)
            unpriced = abs(local)**(n-j)*(1+abs(b))**(beta*j)*(1+abs(x))**(m+(t+beta)*j)
            observed = max(abs(t0) for t0 in target)
            check(observed <= comb(n,j)*unpriced)
            check(observed <= 2**n*unpriced)
            if observed > unpriced:
                missing += 1
                kill(observed <= unpriced)
                if missing == 1:
                    print("missing binomial witness",J,p,s,x,t,b,beta,m,n,observed,unpriced)
            cases += 1
check(broken > 100)
check(missing > 0)
print("integral rows, premature narrowing, omitted choices",cases,broken,missing)
# Opposite archimedean minimizers on the two real embeddings of a quadratic field.
# (a,b) represents a+b sqrt(2), ordered by exact comparison of squares.
def sign(a,b):
    if a*b >= 0:
        return (a+b > 0)-(a+b < 0)
    return (1 if a > 0 else -1)*(1 if a*a > 2*b*b else -1)


def mul(x,y):
    a,b = x
    c,d = y
    return a*c+2*b*d,a*d+b*c


unit = (1,0)
for t in range(1,51):
    unit = mul(unit,(1,1))
    a,b = unit
    check(abs(a*a-2*b*b) == 1)
    check(sign(4*a*b,0)>0)
    keep = mul((a,-b),(a,-b))
    check(sign(keep[0]-1,keep[1])<0)
    kill(sign(keep[0]-1,keep[1]) >= 0)
for C in (16,100,10**4,10**10):
    k = 10**6*C*C
    rho = Fr(1,10**4*C)
    for d0 in (2, C//2,C):
        check(Fr(d0)-Fr(24,100)-(1-4*rho)*(d0-Fr(1,100)) <= -Fr(1,5))
        check((k*C+1)*Fr(1,k**4)+Fr(1,k)+C*2*k*Fr(1,k**4) < Fr(1,100))
        check(1/rho <= k)
        kill(Fr(d0)-Fr(24,100)-(1-4*rho)*(d0-Fr(1,4)) < 0)
# Two finite alternatives, each with a different maximal prime order.
for a,b in product(range(1,11), repeat=2):
    check(gcd(2**a,3**b) == 1)
    kill(max(2**a,3**b) >= 2**a*3**b)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
