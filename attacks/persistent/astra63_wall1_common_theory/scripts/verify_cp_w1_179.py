"""Layer widths, exact comparison margins and amplification with T much larger than H."""
from fractions import Fraction as F
from itertools import product
from math import comb, ceil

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


tuples=floors=wide=0
for s,u,C,rho,zeta in product([2,3,5,10,60],[1,3,9,100],[1,31,2**10],
                              [F(1,9),F(1),F(2**31)],[F(1),F(1,2**50)]):
    v=[1]+[comb(u+s-i,s-i) for i in range(1,s+1)]
    W=sum((j-i)*v[i]*v[j] for j in range(s+1) for i in range(j))
    check(W>=u+1)
    a=min(F(1),rho/(4096*C))/4
    beta=3*a
    lam=F(1,128*s*W)
    kappa=10000/beta
    Cm=2*(kappa+1)/lam
    logv=W*(ceil(3*s/a)).bit_length()
    R=ceil(max(10**6,24*s,W,1/lam,kappa,1/a,Cm,logv,4096*C,1/zeta))
    B=R**24+1
    check(R>=Cm and R>=logv)
    check(beta*lam*B>=8)
    check(B>=2*W*4096*s*R.bit_length())
    c0=beta*lam/10000
    t=c0/(100*(1005+Cm))
    e=t*t/6
    check(c0>=F(1,R**3) and t>=F(1,R**5) and e>=F(1,R**11))
    check(200*t*t<=c0)
    check(2*Cm*logv+2*Cm+1<=48*c0*B)
    width=2*Cm+4
    lc=1+4*width*(20+zeta/2)/(zeta/2)
    check(lc+width+width*logv+2*width+2<85*e*B)
    kill(lc+width+width*logv<85*e)
    for n in (300,1024,10**5+3):
        for j in (0,1,n-1):
            T=n*(W+2*s)+j
            q=4096*C*T//n
            check(q>=max(2*s,W))
            check(q*n>=2048*C*T and q*n<=R*T)
            check((a+beta)*n*q<=rho*T)
            if rho<=1:
                kill((a+beta)*n*(q+1)<=rho*T)
            floors+=1
    tuples+=1
# dyadic upper bounds with X rescaled to check the large-T uniform algebra.
for X in (4,8,20,100):
    H=2**(200*X)
    for u in [1,2,5,30,100]:
        T=H**u
        h=T*H
        j=2**(100*X)
        # Allow log r up to T. Test log entry count and Euclidean correction.
        check(4*X*T+2*T+1000*X+3<=10*X*T)
        check((100*X+10*j*X*T)*8*2**X<=2*h)
        check(5*X*T<h)
        check(j*(2**50+1)*2**X*8<=2**(150*X))
        if u>1:
            kill(4*X*T<=4*X*H)
        wide+=1
for X in (10,20,60):
    g=2**(490*X-1)
    y=F(10,2**(490*X))
    check(F(5,1)/g==y)
    check(2**(101*X)*4*2**X*y*(1+490*X)<1)
print("profiles",tuples,"quotients",floors,"wide amplifications",wide)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
