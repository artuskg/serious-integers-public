#!/usr/bin/env python3
"""CP-W2-097. Short mixed moments with time averaging and prime deletions."""
from itertools import product
from collections import Counter
from math import gcd
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def coeffs(labels,k,m):
    out=Counter({1:1})
    for _ in range(k):
        a=Counter()
        for n,c in out.items():
            for p,z in labels.items():
                if gcd(m,p)==1:
                    a[n*p]+=c*z
        out=a
    return out


def verify():
    signals={2:1,3:-2,5:3,7:1}
    for m in (347,350,385):
        for r,s in ((0,0),(1,1),(1,2),(0,3),(2,0)):
            A=coeffs(signals,r,m)
            B=coeffs(signals,s,m)
            check(7**(r+s)<m,'short products')
            mid=sum(x*B[n] for n,x in A.items())
            check((r==s or mid==0),'degree diagonal')
            # e^{-it log p} replaced by a multiplicative quarter-turn clock.
            def clock(n):
                w=0
                for p,z in signals.items():
                    while n%p==0:
                        w+=z
                        n//=p
                return 1j**(-w)
            T=(0,1,3)
            C={}
            for n,k in product(A,B):
                C[n,k]=A[n]*B[k]*sum((clock(n)*clock(k).conjugate())**t for t in T)
            G=0
            V=0
            for (n,k),(u,v) in product(C,repeat=2):
                z=C[n,k]*C[u,v].conjugate()
                if (n*v-k*u)%m==0:
                    G+=z
                if n*v==k*u and n!=k:
                    V+=z
            check(G-len(T)**2*mid**2==V,'centered finite Gram')
            check(V.imag==0 and V.real>=0,'variance sign')
            if r+s==2 and r==s:
                check(mid==sum(z*z for p,z in signals.items() if gcd(p,m)==1),
                      'deleted diagonal')
    # Repeated-prime correction in the complex fourth moment.
    A=coeffs(signals,2,347)
    D=sum(x*x for x in signals.values())
    check(sum(a*a for a in A.values())==2*D*D-sum(x**4 for x in signals.values()),
          'repeated-prime correction')
    return 'degree diagonal, unequal lengths, time kernel, nonunits and repeated primes'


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
        ('keep nonunits','if gcd(m,p)==1:', 'if True:'),
        ('wrong ratio','if (n*v-k*u)%m==0:', 'if (n*k-v*u)%m==0:'),
        ('forget centering','G-len(T)**2*mid**2','G'),
        ('drop repeated prime','2*D*D-sum(x**4 for x in signals.values())','2*D*D'),
    ])
    print('PASS CP-W2-097 finite controls')
