"""Jet group budget, growth and two-sided constants using rational exponent comparisons."""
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
mixed=set()
for s,u in product((2,3,4,8,20,64,100,256),(1,2,5,30,200,10**9)):
    v=u+1
    Y=(u+s+1)**(s-1)
    w=v+s-1+sum((s-i-j)*comb(v+i-1,i)*comb(s-1,j)
                for i in range(s) for j in range(s-i))
    check(w*factorial(s-1)>=(u+1)**(s-1))
    check(w<=2*s*Y)
    check(w>=comb(v+s-2,s-1))
    if s>=64:
        C=400*s*s
        R=C**8*Y**2
        B=C**16*Y**2
        inva=4*10**4*C*4096*(C+4)
        kap=F(10**4*inva,3)
        invlam=128*s*w
        invgamma=F(2*inva*invlam,3)
        Cm=2*(kap+1)*invlam
        invzeta=100*(C+1)
        logV=s*(3*inva).bit_length()
        check(inva<=C**4 and kap<=C**5)
        check(invlam<=C*Y)
        check(invgamma<=C**5*Y)
        check(Cm<=C**7*Y)
        check(logV<=C**2 and invzeta<=C**2)
        check(2**(s+4)<=Y)
        check(max(10**6,24*s,4*s*Y**2,2**(s+4)*w,4096*(C+4),
                  inva,invlam,kap,invzeta,logV,Cm)<=R)
        check(10**5*s*w*R.bit_length()<=B)
        check(10**10*Cm*(invzeta+logV)*invgamma<=B)
        check(32*C**6*F(2,3)>=128*(kap+1))
        check(128*C**6*B*F(2,3)>=80*C**22*Y**2)
        check(128*C**6*B*F(7,10)+14+B.bit_length()<=100*C**22*Y**2)
        mixed.add(C*Y>=10**10*Cm*(invzeta+logV)*invgamma)
        kill(C*w>=10**10*Cm*(invzeta+logV)*invgamma)
    profile+=1
check(mixed=={False,True})
for s in (2,3,4,5,8,32):
    u=(10*factorial(s))**3
    top=comb(u+s-1,s-1)
    kill(top**2<=4*s*(u+2)**(2*s-3))
for s in list(range(64,129))+[512,1000]:
    z=2*s-2
    check(7+3*z+(22+z)*2**(2*s)<=2**(3*s))
    check(3*2**(3*s)+1<2**(4*s))
    check(5*6**z<=2*8**z)
    kill(5*6**z<=2*6**z)
    check(4*s+2<=2**(2*s))
    check(2*s-2<25*(2*s-3))
for L in range(16,300):
    # e^(L/2) >= (3/2)^L, an exact rational lower bound.
    check(F(3,2)**L>=8*L)
    check(F(3,2)**L>=L+1)
    check(F(2,1)/(8*L)<=F(3,4)/(2*L))
# Crossover tests in root space. No tower evaluated.
switches=0
for z in (126,150,200):
    s=z//2+1
    kill(5+s+1<=6*F(12,11))
    for base in (s,s+2,2*s,4*s):
        for j in range(1,250):
            g=max(F(base),F(j*s,57))
            u=(4*g.numerator+g.denominator-1)//g.denominator
            check(4*g<=u<=4*g+1)
            check(u+s+1<=6*g)
            check((u+s+1)**z<=(6*g)**z)
            check(80*(8*g)**z>=200*(6*g)**z)
            check(F(1,u)<=1/(4*g))
            if g!=base:
                switches+=1
                kill(F(1,u)>=1/g)
print("profiles and active growth cases",profile,switches)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
