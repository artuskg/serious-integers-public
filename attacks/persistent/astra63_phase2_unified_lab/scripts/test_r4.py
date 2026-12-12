#!/usr/bin/env python3
"""Additional exact witnesses for Round 4. No point sampling of a putative L-function."""
from math import prod,factorial,gcd
from fractions import Fraction as F
from verify_r3 import ck,reject,load

def exp_lo(x):
    a=F(1);s=a
    for i in range(1,41):a=a*x/i;s+=a
    return s

def sharp(a):
    d,b,n,j,t,w,h,e,_,_=a['ladder']
    def prob(q):return sum(2*count/exp_lo(F(2*q*q,10*D)) for count,D in [(b,e),(n-b,t)])
    # q is radius in thousandths, e and t are upward bounds scaled by 100000.
    x=0;y=10000
    while y-x>1:
        m=(x+y)//2
        if prob(m)<1:y=m
        else:x=m
    ck(prob(y)<1 and prob(x)>=1,'split bound')
    return y

def require_equal(a,b):ck(a==b,'transfer mismatch')

def run(mut=False):
    out={k:sharp(a) for k,a in load('cores_r4.json').items()}
    print('two-group radius upper E3',out)
    # [x^n](1-x)^alpha at an integer r<n is zero; its derivative is nonzero.
    for n in (20,40,80,160):
        for r in range(1,14):
            for slope in (F(r),F(2*r+1,2)):
                exact=(-1)**n*slope*prod(r-j for j in range(n) if j!=r)/factorial(n)
                formula=(-1)**(r+1)*slope*factorial(r)*factorial(n-1-r)/factorial(n)
                require_equal(exact,formula)
                if mut and n==80 and r==5:reject('resonant-slope-'+str(slope),require_equal,exact,0)
    # Exactly unit, exponentially small test phases in rational examples.
    for k in range(1,65):
        e=F(1,2**k);a=-2*e**2/(1+e**2);b=2*e/(1+e**2)
        require_equal((1+a)**2+b*b,F(1));require_equal(a*a*b-b*(a*a-b*b)/2,4*e**3/(1+e**2)**2)
        if mut and k==64:
            reject("linearized-phase-norm",require_equal,1+4*e*e,F(1))
            reject("degenerate-phase",require_equal,a*a*b-b*(a*a-b*b)/2,F(0))
    # Formal quadratic model for two conjugate slit contributions.
    for a in range(-4,5):
        for b in (-7,-4,-1,1,4,7):
            for u,v in ((0,1),(1,0),(3,-8),(-1,9)):
                x=F(1,1000);F1=2*u;F2=4*(a*u-b*v)
                f=lambda t:t*F1+t*t*F2/2
                require_equal((f(-2*x)-4*f(-x))/(2*x),F1)
                require_equal((f(-2*x)-2*f(-x))/(x*x),F2)
                require_equal((2*a*F1-F2)/(4*F(b)),v)
    if mut:
        # A positive real perturbation may miss a purely imaginary leading term.
        reject('drop-second-derivative',require_equal,4*(3*0-7*1),0)
        reject('same-neighbour-twice',require_equal,(F(1,10)**2-2*F(1,10)**2),2*F(1,10)**2)
        for k,v in out.items():reject('split-radius-'+k,require_equal,v,v-1)
    return out
if __name__=='__main__':run()
