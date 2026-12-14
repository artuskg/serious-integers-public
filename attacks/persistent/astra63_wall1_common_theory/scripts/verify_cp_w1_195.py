"""Charge the loss only to contact in excess of a primitive hit."""
from itertools import combinations, product
from math import gcd, prod
from fractions import Fraction as F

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


def vp(x,p):
    assert x
    v=0
    while x%p==0:
        v+=1
        x//=p
    return v


def primes(n):
    q=2
    while n>1:
        if n%q==0:
            yield q
            while n%q==0:
                n//=q
        q+=1
rounds = points = overlaps = 0

def score(E,V):
    j=(V+2*E-1)//(2*E)
    e,h=divmod(V,j)
    b=max(0,E*(e-1)-e)
    check(1<=e<=2*E and j*e<=V)
    check((e==1)==(V==1))
    check(j*b>=(E-2)*(V-1))
    check(j*b<=E*V)
    if j>1:
        check(E*(j-1)+(E-1)*h<=V-2)
    return j*b


for E in list(range(4,85))+[127,163,257,700,7193]:
    for V in list(range(1,16*E+1))+[E**k+i for k in (3,9,24) for i in range(-4,5)]:
        b=score(E,V)
        if V in (2,2*E+1):
            check(b==(E-2)*(V-1))
            kill(b>(E-2)*(V-1))
        rounds+=1
    V=3*E+2
    j=V//E
    e=V//j
    kill(j*(E*(e-1)-e)>=(E-2)*(V-1))
print("rounded orders",rounds)
for r in (3,5,16,100,10**5):
    for N in (1,2,7,8,300,10**8):
        E=4*N+3
        H=10*r*r*E**6
        z=F(1,N)
        check((E-2)*z>=4+F(2,E))
        check((1-F(2,E))*(2+z)==2+F(1,E*N))
        check((1-F(2,E))*((2+z)*H-2*r*r)-(r*E+2*r*r) >= (2+F(3,2*E**2))*H)
        check((1+5*r*E**2+2*E+2)*E**4<=H)
        check((4*r*E**2+r*E+2*r*r)*E**4<=H)
        kill((1-F(2,E-1))*(2+z)>2)
check(25*F(163,1000)>=4+F(2,27))
kill(24*F(1,6)>4)
# Includes determinants divisible by 2 and 3, and nonprimitive coefficients.
marks = [(1,0),(0,1),(1,1),(1,-1),(2,4),(3,-6)]
for A,B in product(range(-31,32),range(1,22)):
    z=[a*A+b*B for a,b in marks]
    if 0 in z:
        continue
    det=[abs(a*d-b*c) for (a,b),(c,d) in combinations(marks,2)]
    D=prod(det)
    G=gcd(A,B)
    for p in primes(abs(prod(z))):
        g=vp(G,p)
        c=[vp(gcd(a,b),p) for a,b in marks]
        v=[vp(x,p)-g-ci for x,ci in zip(z,c)]
        check(min(v)>=0)
        for E in (7,11,27):
            V=max(v)
            if V:
                check(score(E,V)>=(E-2)*(sum(v)-1-vp(D,p)))
        check(sum(v)-max(v)<=vp(D,p))
        if sum(v)>max(v):
            kill(sum(v)==max(v))
            overlaps+=1
        check(sum(vp(x,p) for x in z)-len(z)*g-max(v)<=vp(D,p)+sum(c))
    # Archimedean point bound in multiplicative form for each pair.
    for (i,j),delta in zip(combinations(range(len(z)),2),det):
        check(max(abs(A),abs(B))*delta<=12*max(abs(z[i]),abs(z[j])))
    points+=1
print("integer points",points,"positive overlaps",overlaps)
# At several weighted places with a single outlier each, local minima matter.
for r in range(3,21):
    a = [[100 if i==j else 1 for i in range(r)] for j in range(r)]
    m = sum(max(row) for row in a)
    check(m==100*r)
    check(sum(map(sum,a))-m==r*(r-1))
    kill(max(sum(col) for col in zip(*a))==m)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
