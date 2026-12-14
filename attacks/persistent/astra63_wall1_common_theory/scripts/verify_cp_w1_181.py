"""Marked-line interfaces at variable field degree, norm exclusions and large T."""
from itertools import product
from fractions import Fraction as F
from math import comb, gcd
from sympy import Poly, symbols, primerange, factorint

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


def val(m,p):
    assert m
    n=0
    while m%p==0:
        m//=p
        n+=1
    return n


def radical(X,Y,marks):
    S=set()
    for a,b in marks:
        z=a*X+b*Y
        assert z
        for p in factorint(abs(z)):
            if val(z,p)>val(gcd(X,Y),p)+val(gcd(a,b),p):
                S.add(p)
    return S


pts=0
for r in range(3,8):
    marks=[(0,1)]+[(1,-i) for i in range(r-1)]
    forms=[((i+3)**2*a,(i+3)**2*b) for i,(a,b) in enumerate(marks)]
    for X,Y in product(range(1,40),range(1,19)):
        if gcd(X,Y)>1 or any(a*X+b*Y==0 for a,b in marks):
            continue
        S=radical(X,Y,marks)
        check(S==radical(70*X,70*Y,forms))
        check(S==radical(Y,X,[(b,a) for a,b in marks]))
        pts+=1
check(radical(5,32,[(0,1),(1,0),(1,-1)])=={2,3,5})
kill(set(factorint(comb(32,5)))=={2,3,5})
# Gaussian denominator and contacts. Avoid exactly the primes obstructing
# a common integral reciprocal at all primes above a rational prime.
eligible=excluded=0
for x,y in [(2,3),(1,2),(3,1),(7,5),(9,11)]:
    norm=x*x+y*y
    for p in primerange(2,200):
        for h in (2,4,7):
            M=p**h
            if gcd(norm,M)==1:
                u,v=x*pow(norm,-1,M),-y*pow(norm,-1,M)
                check((x*u-y*v)%M==1 and (y*u+x*v)%M==0)
                eligible+=1
            else:
                kill(any((x*u-y*v)%p==1 and (x*v+y*u)%p==0
                         for u,v in product(range(p),repeat=2)))
                excluded+=1
# Factorial floor support is bounded independently of the degree.
for a in range(3,10):
    m=2**(2*a-1)
    if a<9:
        check(comb(2*m,m)>=2**m)
    for p in primerange(2,2*m+1):
        t=p
        e=0
        while t<=2*m:
            e+=(2*m)//t-2*(m//t)
            t*=p
        check(p**e<=2*m)
    check(sum(1 for p in primerange(2**a,2*m+1))>=m//(2*a)-2**a)
print("primitive points and unit/exclusion cases",pts,eligible,excluded)
# Exact translated coefficients of X^D for D of amplification size.
def at(D,x,k,M):
    return comb(D,k)*pow(x,D-k,M)%M


translated=0
for H,u,p,s,J in product((9,33),(1,2,3,5,12),(3,7,13),(2,3),(2,4,7)):
    T=H**u
    D=10*T
    M=p**(s*(J+1-J//2))
    x=2+p**s
    for r in range(J//2+1):
        y=sum(comb(i,r)*at(D,2,i,M)*pow(x-2,i-r,M) for i in range(r,J+1))
        check(y%M==at(D,x,r,M))
        alt=sum(comb(i,r)*at(D,2,i,M)*pow(x-2,i-r,M) for i in range(r,J//2+1))
        if alt%M!=y%M:
            kill(alt%M==at(D,x,r,M))
        translated+=1
print("large-exponent translated coefficients",translated)
for C in (400*64**2,10**20,10**80):
    rho=F(1,10**4*C)
    for d0 in (2,C//2,C):
        check(d0-F(24,100)-(1-4*rho)*(d0-F(1,100))<=-F(1,5))
        kill(d0-F(24,100)-(1-4*rho)*(d0-F(1,4))<0)
for r,N in product(range(3,20),(1,2,7,8,20,1000)):
    l=(2*r-1).bit_length()
    E=128*r*N
    check(4*E*l+3==512*r*N*l+3)
    check(2**l>=2*r)
    kill(2**(l-1)>=2*r)
check(512*3*8*3+3==36867)
x=symbols("x")
for p,k in product((2,3,5),(1,2,3)):
    D=p**k
    check(Poly((x+1)**D-x**D-1,x,modulus=p).is_zero)
    kill(Poly((x**D).diff(x),x,modulus=p).degree()==D-1)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
