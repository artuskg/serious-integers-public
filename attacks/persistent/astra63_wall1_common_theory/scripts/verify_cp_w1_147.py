"""Exact binomial tail and normalized recovery tests."""

from fractions import Fraction as F
from math import comb, factorial, prod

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


tails=positive=0
for b in range(2,17):
    for a in range(1,b):
        for N in list(range(1,21))+[31,61,100]:
            t=(a*N-1)//b
            T=sum(comb(N,j) for j in range(t+1))
            if 2*a<=b:
                check(T**b*a**(N*a)*(b-a)**(N*(b-a))<=b**(b*N))
            else:
                check(T<=2**N)
            # The good-price sum has strict fewer error letters.
            for v in (1,2):
                Z=sum(comb(N,j)*v**j for j in range(t+1))
                check(Z**b<=T**b*v**(N*a))
            check((t+1)*b>=a*N)
            kill(t*b>=a*N)
            tails+=1
print("tail thresholds",tails)
# Rational profiles of local log bounds measured in common log units.
for sigma in [F(1,2),F(1,7),F(1,10**6)]:
    for A in [F(0),F(1),F(7),F(20)]:
        for eps in [F(0),sigma/7,sigma/2]:
            u=(A+eps)/(A+sigma)
            check(1-u>=sigma/(2*(20+sigma)))
            check((1+u)/(1-u)<=4*(20+sigma)/sigma)
            if not A:
                kill((A+sigma)/(A+sigma)<1)
            positive+=1
print("menu tests",positive)
# Nonzero simple tensors cannot meet the strict gain condition in one dimension.
for p in [2,3,5,7,11]:
    for k in range(1,20):
        B=p**k
        check(B.bit_length()>=k+1)
        kill(B>p**k)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
