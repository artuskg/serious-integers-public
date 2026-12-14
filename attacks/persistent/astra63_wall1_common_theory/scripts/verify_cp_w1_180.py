"""Layered schedule, explicit power, tower margins and the lower bound for each width."""
from math import comb, factorial
from fractions import Fraction as F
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


profile=0
for s,u in product((2,3,4,8,20,64,100,256),(1,2,5,30,200,10**9)):
    layers=[1]+[comb(u+s-i,s-i) for i in range(1,s+1)]
    w=sum((j-i)*layers[i]*layers[j] for j in range(s+1) for i in range(j))
    check(sum(layers)==1+comb(u+s,s-1))
    check(sum(layers)-layers[1]==1+comb(u+s-1,s-2))
    check(w*factorial(s-1)*factorial(s-2)>=(u+1)**(2*s-3))
    check(w<=4*s*(u+2)**(2*s-3))
    if s>=64:
        C=400*s*s
        R=C**20*(u+2)**(2*s-3)
        inva=4*10**4*C*4096*(C+4)
        check((2*F(10**4*inva,3)+2)*128*s*w<=R)
        check(3*s*inva<=C**7)
        check(w*(3*s*inva).bit_length()<=R)
    profile+=1
# A previous exponent 2s-4 cannot majorize the leading adjacent pair as u grows.
for s in (2,3,4,5,8):
    u=(10*factorial(s))**3
    pair=comb(u+s-1,s-1)*comb(u+s-2,s-2)
    kill(pair<=4*s*(u+2)**(2*s-4))
for s in list(range(64,129))+[512,1000]:
    z=25*(2*s-3)
    # Upper bound in bits on 100 C^500 7^z eta^z.
    check(7+3*z+(500+z)*2**(2*s)<=2**(3*s))
    check(3*2**(3*s)+1<2**(4*s))
    check(5*7**z<=2*8**z)
    kill(5*7**z<=2*7**z)
    check(7+3*z+(500+z)*2**(2*s)<=(600+60*s)*2**(2*s))
    check(30*s+9*(2**s)*s<=2**(2*s))
for R in (10**6,2**40,10**100):
    B=2*R**24
    check(B>R**24)
    check(16*F(2,3)>8)
    check(128*F(2,3)*R**25>80*R**25)
    check(128*F(7,10)*R**25+10+24*R.bit_length()<=100*R**25)
    kill(128*F(2,3)*R**25<=80*R**24)
for L in range(16,300):
    # e^(L/2) >= (3/2)^L, an exact rational lower bound.
    check(F(3,2)**L>=8*L)
    check(F(3,2)**L>=L+1)
    check(F(2,1)/(8*L)<=F(3,4)/(2*L))
# Crossover tests in root space. No tower evaluated.
switches=0
for z in (25,75,125):
    for base in (1,3,10,100):
        for j in range(1,250):
            g=max(F(base),F(j,11))
            u=(4*g.numerator+g.denominator-1)//g.denominator
            check(4*g<=u<=4*g+1)
            check(u+2<=7*g)
            check((u+2)**z<=(7*g)**z)
            check(80*(8*g)**z>=200*(7*g)**z)
            check(F(1,u)<=1/(4*g))
            if g!=base:
                switches+=1
                kill(F(1,u)>=1/g)
print("profiles and active growth cases",profile,switches)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
