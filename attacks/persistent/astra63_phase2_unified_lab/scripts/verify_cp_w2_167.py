"""Exact sample regrouping, complementary supports and exponent margins."""
from fractions import Fraction as F
from math import gcd,isqrt
from collections import Counter
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def split(n):
    z=max(j for j in range(1,isqrt(abs(n))+1) if not n%(j*j))
    return n//(z*z),z


def verify():
    lhs=Counter()
    rhs=Counter()
    R,S=9,160
    for r in range(R,4*R):
        for s in range(-S,S+1):
            if not s or (s>0 and isqrt(s)**2==s): continue
            t,z=split(r*r*s)
            lhs[t,z]+=1
    for v in range(1,isqrt(S)+1):
        for t in range(-(S//(v*v)),S//(v*v)+1):
            if t in (0,1) or split(t)[1]!=1: continue
            for z in range(R*v,4*R*v,v):
                rhs[t,z]+=1
    check(lhs==rhs,'nonprincipal signed regrouping')
    for q,r,A,E in product(range(1,50),range(2,27),(1,3),(2,7)):
        g=gcd(q,r*r)
        cap=150
        lim=min(cap,A*E*g*g)
        for err in (0,1,5,8,17,51,100):
            W=q+err
            if q<=lim and err<=lim: continue
            if W<cap:
                check(A*E*g*g<=W,'minor support restriction')
                check(F(A**4*g**6,W**4)<=F(1,E**4),'cutoff compensation')
    for P in (13,19,39,64):
        for q in range(2,93):
            ds=[d for d in range(1,P+1) if q%d==0]
            big=sum(gcd(q,r*r) for r in range(1,128) if gcd(q,r*r)<=P)
            cap=sum(d*sum(not r*r%d for r in range(1,128)) for d in ds)
            check(big<=cap,'fixed-height divisor majorant')
    delta=F(1,10000)
    check(3*delta-32*delta/5<-3*delta,'outer frequency margin')
    check(F(1,200)*(1+2*delta)+3*delta+F(1,4)-F(2,5)<-F(1,8),'high frequency margin')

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
        ("force squarefree quotient", "if t in (0,1) or split(t)[1]!=1", "if t in (0,1)"),
        ("omit multiplicity", "range(R*v,4*R*v,v)", "range(R*v,4*R*v)"),
        ("narrow the useful arcs", "lim=min(cap,A*E*g*g)", "lim=min(cap,A*E*g)"),
        ("forget repeated rational factors", "if q%d==0", "if q%d==0 and isqrt(d)**2!=d"),
        ("weaken frequency margin", "32*delta/5", "8*delta/5"),
    ])
    print("PASS CP-W2-167 finite controls")
