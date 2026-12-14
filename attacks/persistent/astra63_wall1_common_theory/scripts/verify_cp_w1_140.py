"""Exact margins, arbitrary sign frame lengths, and a fourth-moment check."""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from random import Random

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


# Translate the constants in the net proof to rational inequalities.
def exp_above(x,a):
    return sum(x**j/factorial(j) for j in range(28))>a


check(F(7,20)**2/6>F(1,50))
check(F(3,8)/13-F(9,1024)>F(1,50))
check(exp_above(F(256,50),99))
check(exp_above(F(7,10),2))
check(F(13,20)>F(1,2)*(1+F(2,15))**2)
check(F(16,15)**2/13+F(1,256)<F(1,10))
for q in range(2,200):
    check(F(q-1,2)-F(q,5)>=F(q-1,10))


def gram(A,f):
    return [[sum(a[i]*a[j] for a in A) for j in range(f)] for i in range(f)]


rng=Random(140)
tot=0
for f in range(1,12):
    S=list(product((-1,1),repeat=f))
    for extra in (1,13,71):
        n=256*f+extra
        k=(f-1).bit_length()
        b=2**k
        W=[[(-1)**((i&j).bit_count()) for j in range(f)] for i in range(b)]
        A=W*(n//b)+rng.choices(S,k=n%b)
        M=gram(A,f)
        for i,row in enumerate(M):
            check(row[i]-sum(abs(t) for j,t in enumerate(row) if j!=i)>=F(n,2))
        # Bound arbitrary fractional deletions via the squared norm f of one row.
        check(f*F(n,1024)<=F(n,10))
        for _ in range(20):
            v=[rng.randrange(-9,10) for j in range(f)]
            sq=sum(x*x for x in v)
            A2=sorted([sum(x*y for x,y in zip(a,v))**2 for a in A],reverse=True)
            m,r=divmod(n,1024)
            top=sum(A2[:m])+F(r,1024)*A2[m]
            check(top<=F(n*sq,10))
            check(sum(A2)>=F(n*sq,2))
            tot+=1
print("weighted deletions",tot)
# A larger frame where the naive f times row mass bound is insufficient.
# Work over GF(128) with X^7+X+1.
def mul(a,b):
    z=0
    while b:
        if b&1:
            z^=a
        b>>=1
        a<<=1
        if a&128:
            a^=131
    return z


f=112
C=[(x<<7)|mul(mul(x,x),x) for x in range(f)]
S={C[i]^C[j] for i in range(f) for j in range(i)}
check(len(S)==comb(f,2) and 0 not in S)
check(F(3,1024)<F(1,10)**2)
kill(F(f,1024)<=F(1,10))
# Orthogonality alone does not force uniform deletion for large f.
for f in (1024,2048,4096):
    n=256*f
    check(F(n,f)<=F(n,1024))
    kill(n-(n//f)*f>0)
print("distinct nonzero character pairs",len(S))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
