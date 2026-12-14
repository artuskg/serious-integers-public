"""One coarse-output width function, checking powers and ceilings without towers."""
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
        r=u+s
        t=r+1
        M=(2*t-1).bit_length()
        B=C**16*t**(s+1)*M
        inva=4*10**4*C*4096*(C+4)
        kap=F(10**4*inva,3)
        invlam=128*s*w
        invgamma=F(2*inva*invlam,3)
        Cm=2*(kap+1)*invlam
        invzeta=100*(C+1)
        N=8*s*s*r*w*inva
        Cplus=Cm*(r+s)/w
        logV=1+(s+r)*(2*s*w*inva).bit_length()+s*r*N.bit_length()
        check(inva<=C**4 and kap<=C**5)
        check(invlam<=C*Y)
        check(invgamma<=C**5*Y)
        check(Cm<=C**7*Y)
        check(logV<=C**2*t*M and invzeta<=C**2)
        check(Cplus<=C**7*t)
        check(N<=C**6*t*Y)
        check(w*r*(r+s)*factorial(s-1)>=(u+1)**(s+1))
        check(2**(s+4)<=Y)
        check(max(N,10**6,24*s,4*s*Y**2,2**(s+4)*w,4096*(C+4),
                  inva,invlam,kap,invzeta,logV,Cm)<=R)
        check(10**5*s*w*R.bit_length()<=B)
        check(10**10*Cplus*(invzeta+logV)*invgamma<=B)
        check(32*C**6*F(2,3)>=128*(kap+1))
        check(128*C**6*B*F(2,3)>=80*C**22*t**(s+1)*M)
        check(128*C**6*B*F(7,10)+14+B.bit_length()<=100*C**22*t**(s+1)*M)
        kill(C*w>=10**10*Cplus*(invzeta+logV)*invgamma)
    profile+=1

for s in (2,3,4,5,8,32):
    u=(10*factorial(s))**3
    top=comb(u+s-1,s-1)
    kill(top**2<=4*s*(u+2)**(2*s-3))
for s in list(range(64,129))+[512,1000]:
    z=s+1
    check(10+3*z+(22+z+1)*2**(2*s)<=2**(3*s))
    check(3*2**(3*s)+1<2**(4*s))
    check(25*6**z<=8**z)
    kill(25*6**z<=6**z)
    check(4*s+2<=2**(2*s))
    check(s+1<2*s-2)
for L in range(16,300):
    # e^(L/2) >= (3/2)^L, an exact rational lower bound.
    check(F(3,2)**L>=8*L)
    check(F(3,2)**L>=L+1)
    check(F(2,1)/(8*L)<=F(3,4)/(2*L))
# Exact logarithm bounds using bit length and a rational interval for log 2.
switches=0
for z in (65,100,104,136):
    s=z-1
    for base in (s,2*s,3*s,4*s):
        for j in range(1,250):
            g=max(F(base),F(j*s,57))
            u=(4*g.numerator+g.denominator-1)//g.denominator
            check(4*g<=u<=4*g+1)
            t=u+s+1
            M=(2*t-1).bit_length()
            check(t<=6*g)
            low=(2*g.numerator//g.denominator).bit_length()-1
            high=(2*g.numerator//g.denominator).bit_length()
            check(M<=6*F(2,3)*low)
            check(100*t**z*M<=1000*(6*g)**z*F(2,3)*low)
            check(80*(8*g)**z*F(2,3)*low>=2000*(6*g)**z*F(7,10)*high)
            kill(80*(6*g)**z*F(2,3)*low>=2000*(6*g)**z*F(7,10)*high)
            if g!=base:
                switches+=1
                kill(F(1,u)>=1/g)
for z in (65,103,300):
    for i in range(1,90):
        g=F(i+5,3)
        t=F(2*i+7,3)
        check(t>=g)
        check(t**z/g**z>t/g)
        # The logarithm factor is strictly increasing in this range.
        kill((t/g)**(z-1)>=(t/g)**z)
print("profiles and active root cases",profile,switches)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
