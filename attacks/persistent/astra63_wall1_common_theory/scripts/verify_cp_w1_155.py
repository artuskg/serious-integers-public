"""Exact interfaces between the sign code, packet apertures, height scales and marked position."""

from fractions import Fraction as F
from math import comb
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


scale = floors = 0
for s,C,rho,zeta in product([2,3,5,9,13],[1,17,1024],[F(1,7),F(1,2),F(4),F(2**25)],[F(1),F(1,2**40)]):
    W = comb(s+2,3)
    a = min(F(1),rho/(4096*C))/4
    beta = 3*a
    lam = F(1,128*s*W)
    kappa = F(10000,1)/beta
    C_v = (8*s*s/a)**W
    t0 = (kappa+1)/lam
    r = 1+F(1,8*s)
    Cm = F(1)
    while Cm<t0:
        Cm*=r
    U = F(s*(4*s*s+3*s+2),3)
    R = max(10**6,24*s,(2*U)**s,W,1/a,kappa,1/zeta,C_v,Cm,1/lam,4096*C)
    R = (R.numerator+R.denominator-1)//R.denominator
    check(lam*Cm>=kappa+1 and lam*Cm/r<kappa+1)
    check(F(1,R)<=a<=F(1,4))
    check(beta<=1 and beta>=F(1,R))
    check(lam>=F(1,R) and beta*lam*R**3>8)
    c0 = beta*lam/10000
    t = c0/(100*(1005+Cm))
    e0 = t*t/6
    check(c0>=F(1,R**3) and t>=F(1,R**5) and e0>=F(1,R**11))
    check(200*t*t<=c0)
    check(2*Cm*R+2*Cm+1<48*c0*R**7)
    upper = 2*Cm+4
    lc = 1+4*upper*(20+zeta/2)/(zeta/2)
    check(lc+upper+upper*R+2*upper+2<85*e0*R**16)
    kill(t*t/6>=c0)
    scale+=1
    # Check all remainders around a quotient boundary without evaluating towers.
    for n in (257,1024,65537):
        J = max(n*W,2*n)
        for b in (0,1,n-1,n,n+1):
            T = J+b
            q = 4096*C*T//n
            check(q>=W and q*n>=2048*C*T and q*n<=R*T)
            check((a+beta)*n*q<=rho*T)
            check((a+(1-a)*beta)*n*q<=rho*T)
            if rho<=1:
                kill((a+beta)*n*(q+1)<=rho*T)
            floors+=1
print("scale tuples",scale,"floor tests",floors)
# Horizontal binomial split in integer quarter-units. Replacing the threshold
# by half would leave too small an exponent in the stated common-loss branch.
for b in range(1,167):
    for u in range(b+1):
        if 4*u>=3*b:
            check(4*u>=3*b and 2*u>=b)
        else:
            check(4*(b-u)>b)
            check(10000*(b-u)>2500*b)
        if b%4==0 and u==b//2:
            kill(4*u>=3*b)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
