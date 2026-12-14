#!/usr/bin/env python3
"""CP-W2-089. Reduced-fraction occupation, collinear ray and congruence layers."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def pointlist(X,Y,center,width,q,residues):
    data=[]
    for m in range(X,Y):
        if m%q not in residues:
            continue
        low=m*(center-width/2)
        high=m*(center+width/2)
        for a in range(-((-low.numerator)//low.denominator),
                       high.numerator//high.denominator+1):
            if gcd(m,a)==1:
                data.append((m,a))
    return data


def verify():
    # Compare an interval lifting the origin on the circle to direct modular distance.
    for c,w in ((F(0),F(1,13)),(F(97,100),F(1,10)),(F(13,29),F(1,101))):
        data=pointlist(9,81,c,w,1,{0})
        direct={(m,a) for m in range(9,81) for a in range(m) if gcd(m,a)==1
                  and min((F(a,m)-c)%1,(c-F(a,m))%1)<=w/2}
        check({(m,a%m) for m,a in data}==direct and len(direct)==len(data),
              'circle lift and primitivity')
        parts=[pointlist(9,81,c,w,6,{r}) for r in range(6)]
        check(sum((sum((F(1,m*m) for m,a in part),F(0)) for part in parts),F(0))
              ==sum(F(1,m*m) for m,a in direct),'residue partition')
        for j in (9,18,36):
            dyad=[(m,a) for m,a in data if j<=m<2*j]
            check(len(dyad)<=1+4*j*j*w,'dyadic spacing')
            for (m,a),(n,b) in combinations(dyad,2):
                check(abs(F(a,m)-F(b,n))>=F(1,m*n),'distinct determinants')
    # At this very small scale the line of (7,3) contains many lattice points.
    ray=pointlist(1,257,F(3,7),F(1,10000),1,{0})
    check(ray==[(7,3)],'a primitive line has one forward point')
    # Exact normalized area after applying (m,a) -> (m,(a-c*m)/w).
    for w in (F(1,7),F(1,13),F(1,111)):
        for u,v in ((11,13),(10,20)):
            polygon=[(u,-F(u,2)),(v,-F(v,2)),(v,F(v,2)),(u,F(u,2))]
            area=sum(x*b-y*a for (x,y),(a,b) in
                     zip(polygon,polygon[1:]+polygon[:1]))/2
            covolume=1/w
            check(area/covolume==w*(v*v-u*u)/2,'slanted wedge normalization')
    return 'modular distance, congruence partition, reduced rays and wedge area'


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
    print('Verified', verify())
    mutations('verify', [
        ('drop common-factor restriction','if gcd(m,a)==1:','if True:'),
        ('ignore residue restriction','if m%q not in residues:', 'if False:'),
        ('lose lower edge','low=m*(center-width/2)','low=m*center'),
        ('invert lattice determinant','covolume=1/w','covolume=w'),
    ])
    print('PASS CP-W2-089 finite controls')
