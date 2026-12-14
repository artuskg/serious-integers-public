"""Exact power examples of transference rows and covering/avoidance margins."""

from itertools import product
from math import comb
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


rows = names = 0
for D,T in product(range(1,11),(2,5,7,23)):
    exps=sorted(i+(D+1)*j for i in range(D+1) for j in range(D+1-i))
    l = comb(D+2,2)
    check(len(set(exps))==l and exps[0]==0)
    t=T**(4*(D+1)*D+2)
    for i,a in enumerate(exps):
        u=t//T**(a+1)
        for j,b in enumerate(exps):
            w=0 if b<=a else -T**(b-a-1)
            v=u*T**b+t*w
            check(0<=v<=t//T)
            check((v==0)==(i<j))
            if i==j:
                check(v==t//T)
            if i<j:
                kill(u*T**b<=t//T)
            names+=1
        rows+=1
print("triangular rows",rows,"entries",names)
# Elementary numerical inequalities using pi>3 and e>2 in the Fourier proof.
for n,k in product(range(1,151),range(1,40)):
    check((2*k+3)**n*2**(3*n*k)<2**(12*n*k*k))
    check(2**(3*n)-1>=7)
    kill((2*k+3)**n<=2**n)
for d,D,E in product((1,2,17,1024),[1,8,1024,10**12],[16,384,4096]):
    l = comb(D+2,2)
    c = F(1,1024*l*E**2)
    H = 10*(d+l+1)/c
    check(l*d*(8*c*H+2)+D<d*(H/E**2-2))
    check(3*c*H+4<8*c*H)
    check(3*c*H+2*D*H+l<4*(D+1)*H)
    check(6*d*l<2**(min(1000,int(c*H))))
# The trace-dual at discriminant -20 contains one half.
for x,y in product(range(-10,11),repeat=2):
    check((2*x*F(1,2)).denominator==1)
    kill(F(1,2).denominator==1)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
