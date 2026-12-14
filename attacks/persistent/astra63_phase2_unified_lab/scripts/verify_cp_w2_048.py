#!/usr/bin/env python3
"""CP-W2-048. Exact arithmetic, independent of other files. Python standard library."""
from pathlib import Path
from itertools import product, permutations
from math import comb, factorial, isqrt
import sys
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from math import gcd


def require(predicate, detail):
    if not predicate:
        raise ValueError(detail)


def normalize(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, (list, tuple)):
        return [normalize(a) for a in x]
    if isinstance(x, dict):
        require(all(type(k) is str for k in x), 'non-string key')
        return {k: normalize(v) for k, v in x.items()}
    require(type(x) in (str, int, bool), ('non-exact receipt entry', type(x)))
    return x


def encode(x):
    return (json.dumps(normalize(x), sort_keys=True, separators=(',', ':'), ensure_ascii=True)
            + '\n').encode('ascii')


def commitment(x):
    return sha256(encode(x)).hexdigest()


class Audit:
    def __init__(self):
        self.tests = Counter()
        self.excluded = Counter()

    def check(self, name, predicate):
        require(predicate, ('test', name, self.tests[name]))
        self.tests[name] += 1

    def reject(self, name, would_pass):
        require(not would_pass, ('missed negative control', name, self.excluded[name]))
        self.excluded[name] += 1

    def receipt(self, data):
        require(self.tests and self.excluded, 'no controls')
        return normalize(dict(results=data, checks=dict(self.tests),
                              negative_controls=dict(self.excluded)))


def mul(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c


def conj(z):
    return z[0],-z[1]


def scaled(k,z):
    return k*z[0],k*z[1]


def total(terms):
    x=y=0
    for a,b in terms:
        x+=a
        y+=b
    return x,y


def mag(z):
    return z[0]**2+z[1]**2


def quarter(n):
    return ((1,0),(0,1),(-1,0),(0,-1))[n%4]


def inv(z):
    return scaled(1/F(mag(z)),conj(z))


def distance(x,b,n):
    return min((x-b)%n,(b-x)%n)


def arcs(n,marks,r):
    return {x for b in marks for x in range(n) if distance(x,b,n)<=r}


def poisson(a):
    for den in (8,16,48,96):
        for step in (-1,0,1):
            rho=F(1,den)
            r=1-rho*(1+F(step,4))
            for j in range(-den,den+1):
                x=F(j,den)
                z=((1-x*x)/(1+x*x),2*x/(1+x*x))
                num=total(((1,0),scaled(r,z)))
                div=total(((1,0),scaled(-r,z)))
                P=mul(num,inv(div))
                a.check('circle',mag(z)==1)
                a.check('poisson',P[0]*mag(div)==1-r*r and P[0]>0)
                a.check('radial_derivative',2*r/mag(div)<=4*P[0]/rho)
                dist=mag(total(((1,0),scaled(-1,z))))
                a.check('denominator',mag(div)==(1-r)**2+r*dist)
                if dist<=rho*rho:
                    a.check('near',P[0]*rho>=F(1,8))
                if dist:
                    a.check('far',P[0]*dist<=4*rho)
                if j:
                    a.reject('wrong_involution',mul(num,div)[0]==P[0])
    for n in (43,67,101):
        for radius in (1,2,3):
            for first in (0,5,n-2):
                marks=(first,(first+1)%n,(first+4*radius)%n)
                outer=arcs(n,marks,4*radius)
                inner=arcs(n,marks,radius)
                summed=sum(len(arcs(n,(b,),4*radius)) for b in marks)
                a.reject('overcount',len(outer)==summed)
                a.check('wrap',(first-4*radius)%n in outer)
                pieces=sum(x not in inner and (x-1)%n in inner for x in range(n))
                a.check('segments',pieces*(2*radius+1)<=len(inner))
                for x in inner:
                    a.check('cover',arcs(n,(x,),2*radius)<=outer)
                for x in range(n):
                    d=min(distance(x,b,n) for b in marks)
                    if d>=8*radius:
                        a.check('distant',all(2*distance(x,y,n)>=d for y in outer))


def signs(a):
    # Expand exp D two ways. E'=D'E controls every coefficient independently.
    zero=(0,0)
    for n in (4,7,11):
        D=[zero]+[(F((5*j+1)%7-3,5*j),F(1-2*(j%2),3*j)) for j in range(1,n+1)]
        p=[(1,0)]+[zero]*n
        q=p[:]
        for h in range(1,n+1):
            q=[total(mul(q[k-j],D[j]) for j in range(1,k+1)) for k in range(n+1)]
            p=[total((u,scaled(F(1,factorial(h)),v))) for u,v in zip(p,q)]
        for j in range(1,n+1):
            dp=total(scaled(k,mul(D[k],p[j-k])) for k in range(1,j+1))
            a.check('log_derivative',scaled(j,p[j])==dp)
        for base,t,shift in product(range(4),range(4),(-3,-1,1,2)):
            direct=total(mul(z,quarter((base-t)*j)) for j,z in enumerate(p))
            dual=total(mul(conj(z),quarter((t-base)*(j-shift))) for j,z in enumerate(p))
            a.check('reflection',dual==mul(conj(direct),quarter((base-t)*shift)))
            phase=mul(direct,inv(dual))
            a.check('unit',mag(phase)==1)
            if (base-t)*shift%2:
                a.reject('zero_mode_reversal',dual==mul(conj(direct),quarter((t-base)*shift)))
            if direct[1]:
                a.reject('raw_modulus',direct==conj(direct))
            # Reconstruct on a single Fourier mode before cancellation.
            for r in (0,1,3):
                left=total(mul(mul(z,quarter(base*j)),quarter(t*(2*r-j)))
                           for j,z in enumerate(p))
                right=total(mul(mul(conj(z),quarter(base*(shift-j))),
                                quarter(t*(2*r+j-shift))) for j,z in enumerate(p))
                a.check('forward',left==mul(quarter(2*r*t),direct))
                a.check('dual',right==mul(quarter(2*r*t),dual))
                a.check('relative_phase',left==mul(phase,right))


def localization(a):
    for b in (5,7,11,19):
        for j in range(0,7*b+1):
            for sign in (-1,1):
                delta=b//4 if sign>0 else 0
                shift=sign*j-delta
                for u in (-2*b+1,-b,0,b,2*b-1):
                    for r in (0,1,b//2):
                        v=u+shift+2*r
                        a.check('shift_box',abs(v-sign*j)<=6*b)
                        cutoff=lambda x:max(0,2*b-abs(x))
                        a.check('clip_shift',abs(cutoff(v)-cutoff(u+2*r))
                                <=min(2*b,j+delta))
                        a.check('clip_product',abs(cutoff(v)-cutoff(u))<=min(2*b,j+delta+2*r))
                        if abs(shift)>=4*b and u==0 and r==0:
                            a.reject('ignore_shift',cutoff(v)==cutoff(u))
    for b in (100,211,499):
        L=80*b
        for A in (L//8,L//3,L-3*b,L,L+L//3):
            J=2*max(A,2*L-A)+4*b
            for y in (A-b,A,A+b):
                for r,t,delta,j in product((0,b//5),(-b//5,b//5),(-b//4,b//4),(J+1,J+3,J+21)):
                    q=y+r+t
                    a.check('direct_buffer',j-2*q>=b+(j-J))
                    a.check('dual_buffer',j-4*L+2*q-2*delta>=b+(j-J))
                    a.check('degree',2*L<=J<=4*L)
                if A==L and y==A-b:
                    a.reject('no_margin',2*L-4*L+2*y>0)


def run_stripmask():
    a=Audit()
    poisson(a)
    signs(a)
    localization(a)
    return a.receipt(dict(max_den=96,max_circle=101,series_degree=11,largest_width=499))


EXPECTED = {'stripmask': '55baf2b10a21bdf3645058de4cd8a4ae9d789731ebe226896865dd7a77f77d78'}
MUTATIONS = [('angular cosine', 'stripmask', '(1-x*x)/(1+x*x)', '(1+x*x)/(1+x*x)'), ('cayley numerator', 'stripmask', 'num=total(((1,0),scaled(r,z)))', 'num=total(((1,0),scaled(-r,z)))'), ('conjugate denominator', 'stripmask', '1/F(mag(z)),conj(z)', '1/F(mag(z)),z'), ('radial coefficient', 'stripmask', '1-r*r and', '1-r and'), ('lost distance', 'stripmask', '(1-r)**2+r*dist', '(1-r)**2+dist'), ('derivative width', 'stripmask', '4*P[0]/rho', '4*P[0]*rho'), ('near scale', 'stripmask', 'P[0]*rho>=', 'P[0]*rho**2>='), ('far scale', 'stripmask', 'P[0]*dist<=4*rho', 'P[0]*dist<=rho**2'), ('angle wrap', 'stripmask', 'min((x-b)%n,(b-x)%n)', 'abs(x-b)'), ('insufficient enlargement', 'stripmask', 'outer=arcs(n,marks,4*radius)', 'outer=arcs(n,marks,2*radius)'), ('alternating seams', 'stripmask', '(x-1)%n in inner', '(x-2)%n in inner'), ('factorial', 'stripmask', 'F(1,factorial(h))', 'F(1,h)'), ('logarithmic derivative', 'stripmask', 'scaled(k,mul(D[k]', 'scaled(j,mul(D[k]'), ('phase orientation', 'stripmask', 'quarter((base-t)*j)', 'quarter((t-base)*j)'), ('zero frequency', 'stripmask', '(t-base)*(j-shift)', '(t-base)*(j+shift)'), ('conjugate power', 'stripmask', 'mul(conj(z),quarter((t-base)', 'mul(z,quarter((t-base)'), ('relative inverse', 'stripmask', 'phase=mul(direct,inv(dual))', 'phase=mul(dual,inv(direct))'), ('direct sign', 'stripmask', '2*r-j', '2*r+j'), ('opposite sign', 'stripmask', '2*r+j-shift', '2*r-j-shift'), ('reflected center', 'stripmask', 'base*(shift-j)', 'base*(shift+j)'), ('full reversed motion', 'stripmask', 'v=u+shift+2*r', 'v=u-shift+2*r'), ('drop translation', 'stripmask', 'j+delta+2*r', 'j+delta'), ('missing safety band', 'stripmask', '2*max(A,2*L-A)+4*b', '2*max(A,2*L-A)+2*b'), ('direct reserve', 'stripmask', 'j-2*q', 'j-2*q-2*b'), ('opposite reserve', 'stripmask', 'j-4*L+2*q', 'j-4*L-2*q')]


def main():
    checks = excluded = killed = 0
    for name, expected in EXPECTED.items():
        result = globals()['run_'+name]()
        actual = commitment(result)
        if '--details' in sys.argv:
            print(encode(result).decode(), end='')
        require(actual == expected, (name, actual))
        nc = sum(result['checks'].values())
        nn = sum(result['negative_controls'].values())
        checks += nc
        excluded += nn
        print(name, actual, nc, nn)
    # Compile isolated single changes to the calculation. Each must be
    # detected by a mathematical assertion or change the exact result.
    kernel = Path(__file__).read_text().split('\nEXPECTED = ', 1)[0]
    for label, name, old, new in MUTATIONS:
        require(kernel.count(old) == 1 and old != new, ('mutation anchor', label))
        env = {'__name__': 'mutant'}
        exec(compile(kernel.replace(old, new), label, 'exec'), env)
        try:
            bad = env['run_'+name]()
        except ValueError:
            killed += 1
        else:
            require(commitment(bad) != EXPECTED[name], ('mutation survived', label))
            killed += 1
    print('PASS', checks, 'checks', excluded, 'negative controls', killed, 'mutations killed')


if __name__ == '__main__':
    main()
