#!/usr/bin/env python3
"""CP-W2-100. Periodic zero-mean primitive and BV rotation errors on linear segments."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    g=[F(1),F(-1),F(0),F(1),F(-1)]
    mean=sum(g)/len(g)
    def shift(x,k):
        return g[(x-k)%len(g)]
    for k in (1,2,4):
        def diff(x):
            return g[x%len(g)]-shift(x,k)
        check(sum(diff(j) for j in range(5))==0,'mean removal')
        def P(x):
            return sum(g[(x-i)%5] for i in range(1,k+1))
        for j in range(-11,18):
            check(P(j+1)-P(j)==diff(j),'periodic primitive')
            check(abs(P(j))<=k,'mesh primitive size')
        # Integral over one time unit mapped to an integer number of linear bins.
        slopes=[3,-2,-4,1,3]
        C=[F(1),F(-1,3),F(1,5),F(1),F(-1)]
        mult=[F(c,a) for a,c in zip(slopes,C)]
        for jumps in ((0,0,0,0,0),(0,1,1,3,2),(-2,5,-1,0,0)):
            s=0
            exact=0
            ledger=0
            terms=[]
            for i,d in enumerate(slopes):
                u=s+jumps[i]
                v=u+d
                integral=sum(diff(j) for j in range(min(u,v),max(u,v)))/abs(d)
                exact+=C[i]*integral
                terms.append((P(u),P(v)))
                s+=d
            ledger=mult[-1]*terms[-1][1]-mult[0]*terms[0][0]
            for j in range(1,len(slopes)):
                ledger+=(mult[j-1]-mult[j])*terms[j][0]
                ledger+=mult[j-1]*(terms[j-1][1]-terms[j][0])
            check(ledger==exact,'jump-corrected integral')
            cost=k*(abs(mult[0])+abs(mult[-1])+sum(abs(a-b) for a,b in zip(mult,mult[1:])))
            rot=2*max(map(abs,mult))*sum(abs(a-b) for a,b in zip(jumps,jumps[1:]))
            check(abs(exact)<=cost+rot,'bounded variation estimate')
    return 'signed speeds, periodic primitive, multiplier changes and phase jumps'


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

if __name__ == '__main__':
    print('Verified',verify())
    mutations('verify',[
        ('uncentered primitive','return g[x%len(g)]-shift(x,k)','return g[x%len(g)]'),
        ('reversed rotation','(x-k)%len(g)','(x+k)%len(g)'),
        ('lose speed sign','F(c,a)','F(c,abs(a))'),
        ('ignore phase jumps','ledger+=mult[j-1]*','ledger+=0*mult[j-1]*'),
        ('drop endpoint','mult[-1]*terms[-1][1]','0*mult[-1]*terms[-1][1]'),
    ])
    print('PASS CP-W2-100 finite controls')
