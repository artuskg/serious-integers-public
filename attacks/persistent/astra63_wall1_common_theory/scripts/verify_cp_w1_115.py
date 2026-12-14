"""Both archive thresholds, local coefficient intervals and period comparisons."""
from fractions import Fraction as Q
from math import log, pi
from random import Random
from subprocess import run
from sympy import primerange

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


# Integrate through the period lattice on rational short models and
# complex normalized Legendre models. dA is ordinary plane area.
gp = r"""default(realprecision,110);
area(E)={my(w=ellperiods(E));abs(imag(conj(w[1])*w[2]))};
lens(k,u)={my(r=2.^(-k),c=r/2+u*(min(1,1/(2*r))-r/2),z=r*(c+I*sqrt(1-c^2)),E=ellinit([0,-1-z,0,z,0]),h=log(max(1,abs(E.j))),W=area(E),t=-log(r),F=-log(W)/2-log(abs(E.disc))/12);print([W>=Pi*(1+t)/80,W<=100*Pi*(1+t),abs(h-2*t)<=11,abs(F-h/12+log(1+h)/2)<=5,abs(log(W/(1+h)))<=7])};
for(k=0,80,for(u=0,6,lens(k,u/6)));
qcurve(a,b)={my(E=ellinit([a,b]),g=gcd(E.disc,E.c4^3),W=area(E),j=E.j,J=log(max(1,abs(j))),h=log(max(abs(numerator(j)),denominator(j))),F=-log(W)/2-log(g)/12,L=ellminimalmodel(E,&z),G=-log(W)/2-log(abs(z[1])),A=log(abs(L.disc))/12-log(denominator(j))/12);print([abs(F-h/12+log(1+J)/2)<=5,F>=h/24-6,F<=h/12+5,G>=F-10^(-75),abs(G-F-A)<10^(-75),abs(area(L)-W*z[1]^2)<10^(-75)])};
for(a=-12,12,for(b=-10,10,if(4*a^3+27*b^2,qcurve(a,b))));
forprime(p=5,601,qcurve(-p^2,0));
"""
out = run(["gp","-f","-q"],input=gp,text=True,capture_output=True,check=True)
if out.stderr:
    raise ValueError(out.stderr[:1200])
rows = out.stdout.splitlines()
check(len(rows) == 567+sum(4*a**3+27*b*b != 0
                          for a in range(-12,13) for b in range(-10,11))
      +len(list(primerange(5,602))))
for i,row in enumerate(rows):
    check(row == str([1]*(5 if i < 567 else 6)))
print("PARI complex and rational models",len(rows))
check(log(300*pi) < 7 and log(960/pi) < 7)
check(3.5+(11+log(16))/12 < 5)
check(log(12)/2-11/24 < 1)
kill(log(12)/2-11/24 < 1/2)
for i in range(49):
    for j in range(49):
        beta = min(Q(i,4),Q(j,6))
        m = min(i//4,j//6)
        a = beta-m
        check(int(beta) == m)
        if a:
            check(Q(1,6) <= a <= Q(5,6))
        if 3*i == 2*j:
            check(a in (0,Q(1,2)))
            if a:
                kill(a == 0)
for e in range(1,65):
    for v2,v3 in ((e,0),(0,e)):
        check(Q(5,6)+v2+Q(v3,2) <= 2*e)
        if e == 1:
            kill(Q(5,6)+v2+Q(v3,2) <= e)
rng = Random(115)
for d in (1,2,3,5,11,25,101,100003):
    for _ in range(2200):
        h,C = [rng.choice((0,10**rng.uniform(-6,36))) for _ in range(2)]
        B = h*rng.random()
        rad = B*rng.random()
        T = 1+h+C
        gap_lo = max(0,(C-log(6))/6)
        gap_hi = 5*C/6+B/2+2*log(6)
        for F in (h/24-6,h/12+5):
            below = max(1,d*(C+rad),F)
            check(T/256 <= below <= 16*d*T)
            for gap in (gap_lo,gap_hi):
                ground = max(1,F+gap)
                check(T/256 <= ground <= 16*T)
kill(100*log(101) <= 16*(1+log(101)))
kill(max(1,log(1728)/12+5) >= (1+log(1728)+10**5)/256)

print(f"PASS {checks} exact or numerical checks, {kills} adversarial mutations killed")
