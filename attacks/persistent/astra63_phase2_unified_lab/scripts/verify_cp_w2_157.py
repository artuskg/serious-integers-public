"""Primitive exclusions as two squarefree selectors and exact coefficient bounds."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def symbol(n,p):
    return 0 if not n%p else (1 if pow(n,(p-1)//2,p)==1 else -1)


def root_counts(p,D,n):
    out=[1]
    roots=[0]
    q=1
    for _ in range(n):
        roots=[r+j*q for r in roots for j in range(p) if ((r+j*q)**2-D)%(p*q)==0]
        out.append(len(roots))
        q*=p
    return out


def local(p,chi,e):
    L=[F(0)]*(2*e+3)
    L[1]=F(1,p)
    for j in range(1,e+1):
        L[2*j]=F(p-1,p)*(p-1)*p**(j-1)
    L[2*e+1]+=F(p-1,p)*chi*p**e
    L[2*e+2]-=F(p-1,p)*int(chi==0)*p**e
    rows={}
    for a,b in product((0,1),repeat=2):
        g=[(-1)**a*(v if not b else -F(int(j==1),p)) for j,v in enumerate(L)]
        g[0]=F(int((a,b)==(0,0)))
        rows[a,b]=[v-(chi*g[j-1] if j else 0) for j,v in enumerate(g)]
    return rows


def verify():
    for p,e in product((3,5,7,11),range(4)):
        neg=next(n for n in range(2,p) if symbol(n,p)<0)
        for t in (1,neg,p):
            chi=symbol(t,p)
            rows=local(p,chi,e)
            R=root_counts(p,t*p**(2*e),2*e+2)
            for A,B in product((0,1),repeat=2):
                rec=0
                for j in range(2*e+3):
                    rec=chi*rec+sum(row[j]*A**a*B**b for (a,b),row in rows.items())
                    target=F(1) if not j else (1-A)*(F(p-1,p)*(R[j]-R[j-1])+F(int(j==1)*(1-B),p))
                    check(rec==target,'selector convolution on every local flag')
            for (a,b),row in rows.items():
                # Bound weighted norm by its even part plus the odd part times sqrt(p).
                even=sum(abs(v)/p**(j//2) for j,v in enumerate(row) if j%2==0)
                odd=sum(abs(v)/p**(j//2) for j,v in enumerate(row) if j%2==1)
                if b:
                    check(2*(even*even+odd*odd/p)<=4*F(1,p**3),'k selector saving')
                elif a and not e:
                    check(2*(even*even+odd*odd/p)<=16*F(1,p),'generic n selector')
                else:
                    check(2*(even*even+odd*odd/p)<=64*(e+1)**2,'square part coefficients')
    for a in (1,3,15,21,105):
        for Z in (1,7,73):
            s=sum(gcd(a,z) for z in range(1,Z+1))
            check(s<=Z*sum(a%d==0 for d in range(1,a+1)),'square part overlap')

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
        ("omit interaction", "(-1)**a*(v if not b else -F(int(j==1),p))", "(-1)**a*(v if not b else -F(int(j==1)*(1-a),p))"),
        ("remove p from selector", "L[1]=F(1,p)", "L[1]=F(1)"),
        ("drop terminal odd-valuation jump", "int(chi==0)*p**e", "0"),
        ("forget primitive part", "rec=chi*rec+sum", "rec=rec+sum"),
        ("miss repeated roots", "(p-1)*p**(j-1)", "(p-1)*p**j"),
        ("wrong overlap", "gcd(a,z) for z", "a for z"),
    ])
    print("PASS CP-W2-157 finite controls")
