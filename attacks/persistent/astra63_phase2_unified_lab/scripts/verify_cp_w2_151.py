"""Support and size of the divisor majorant in the quadratic expansion."""
from fractions import Fraction as F
from math import gcd,lcm
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def rep(p,e,j,excluded):
    # Local exponents of b,c,a,v in b^2 c a v^2.
    if j==0:
        return 0,0,0,0
    if excluded:
        return 0,0,1,0
    if e==0:
        return (0,1,0,0) if j==1 else (1,0,0,0)
    v=min(j//2,e)
    return (j-2*v)//2,0,j%2,v


def verify():
    for p in (3,5,17):
        for e in range(4):
            for chi in (-1,0,1):
                for delta in (0,1):
                    for excluded in (False,True):
                        g=[F(1)]
                        if not excluded:
                            g+=[F(0)]*(2*e+1)
                            g[1]=F(delta,p)
                            for k in range(1,e+1):
                                g[2*k]=F(p-1,p)*(p-1)*p**(k-1)
                            g[2*e+1]+=F(p-1,p)*chi*p**e
                        for j in range(len(g)+1):
                            h=(g[j] if j<len(g) else 0)-(chi*g[j-1] if j else 0)
                            if h==0:
                                continue
                            b,c,a,v=rep(p,e,j,excluded)
                            check(j==2*b+c+a+2*v and 0<=v<=e and 0<=c<=1 and 0<=a<=1,
                                  "factorization including terminal even exponent")
                            check(a==0 or e>0 or excluded,"exceptional radical")
                            check(abs(h)*p**c<=3*p**v,"coefficient size")
    for m in (3,5,15,35,105):
        for t in (-5,2,3,13):
            for z in range(1,9):
                r=sum((4*k*k-t*z*z)%m==0 for k in range(m))
                check(r<=sum(m%d==0 for d in range(1,m+1)),"squarefree root bound")
    for a in (1,2,3,6,15):
        for v in (1,2,6,12):
            count=sum(z%a==0 and z%v==0 for z in range(1,1000))
            check(count==999//lcm(a,v),"common square-part divisor")

# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered'}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__ == "__main__":
    verify()
    mutations("verify", [
        ("miss final square slot", "v=min(j//2,e)", "v=j//2"),
        ("linear loss absent", "(0,1,0,0)", "(0,0,1,0)"),
        ("force disjoint factors", "999//lcm(a,v)", "999//(a*v)"),
        ("miss repeated roots", "r<=sum(m%d==0 for d in range(1,m+1))", "r<=1"),
    ])
    print("PASS CP-W2-151 finite controls")
