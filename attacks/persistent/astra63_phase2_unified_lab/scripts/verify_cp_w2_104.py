#!/usr/bin/env python3
"""CP-W2-104. Costs of a common reading and inverse-index energy at a retained prefix."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def diff(x,y):
    return x[0]-y[0],x[1]-y[1]


def sq(x):
    return x[0]*x[0]+x[1]*x[1]


def verify():
    signals=[(1,1),(0,0),(1,0),(-1,0),(-2,3),(F(3,5),F(-4,5))]
    for a,b,x in product(signals,repeat=3):
        r=sq(diff(x,a))
        s=sq(diff(x,b))
        z=sq(diff(a,b))
        check(max(r,s)>=F(1,4)*z,'shared radius lower bound')
        mid=tuple(F(u+v,2) for u,v in zip(a,b))
        check(r+s==F(1,2)*z+2*sq(diff(x,mid)),'joint energy')
        check(sq(diff(a,mid))==F(1,4)*z,'midpoint')
        for tau in (F(1,3),F(1),F(7,3)):
            if max(r,s)<=tau*tau:
                check(z<=4*tau*tau,'joint tolerance')
    for U,Y in ((3,24),(7,81),(10,139)):
        moments={j:((j*j)%7,(-j)%5) for j in range(1,Y+1)}
        energy=sum(F(sq(moments[j]),j*j) for j in range(1,Y+1))
        left=sum(F(sq(moments[j]),j*j) for j in range(1,4*U))
        weight=sum(F(1,j) for j in range(4*U,Y+1))
        right=sum(F(1,j)/weight*F(sq(moments[j]),j) for j in range(4*U,Y+1))
        check(energy==left+weight*right,'logarithmic reweighting')
    # Gram for A,B,V,T beyond the retained prefix. T has zero first trace there.
    diag=[1,1,2,0]
    target=[[0,2,3,1],[2,0,3,1],[3,3,0,2],[1,1,2,0]]
    for j,k in product(range(4),repeat=2):
        v=sum(w*(int(i==j)-int(i==k))**2 for i,w in enumerate(diag))
        check(v==target[j][k],'high-band distances')
    return 'quadratic costs, common tolerance, prefix split and contrast matrix'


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
        ('double energy price','F(1,2)*z+2','z+2'),
        ('halve radius','z<=4*tau*tau','z<=tau*tau'),
        ('off-by-one split','range(1,4*U)','range(1,4*U+1)'),
        ('remove one weight','F(sq(moments[j]),j) for','F(sq(moments[j]),1) for'),
        ('virtual as genuine','diag=[1,1,2,0]','diag=[1,1,1,0]'),
    ])
    print('PASS CP-W2-104 finite controls')
