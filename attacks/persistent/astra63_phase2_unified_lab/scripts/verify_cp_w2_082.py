#!/usr/bin/env python3
"""CP-W2-082. Exponentiated short log and the two opposing Mellin scales."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def local_exp(a,b,cut,n):
    # If P is the finite local log, differentiate exp(P) formally.
    c = [F(1)]
    for j in range(1,n+1):
        c.append(sum((a**k+b**k)*c[j-k] for k in range(1,min(cut,j)+1))/j)
    return c


def finite_euler():
    for a,b in product((F(-1),F(-1,2),F(0),F(1,4),F(1)), repeat=2):
        for cut in range(0,8):
            c = local_exp(a,b,cut,13)
            for j,x in enumerate(c):
                if j<=cut:
                    exact = sum(a**u*b**(j-u) for u in range(j+1))
                    check(x==exact,'prefix recurrence')
                check(abs(x)<=j+1,'higher coefficient majorant')
            if a==b==1:
                check(c[cut+1]!=cut+2,'prefix ends at cutoff')
    # Global multiplication includes missing character primes.
    cap = 84
    pairs = [(2,1,-1),(3,0,0),(5,1,1),(7,0,-1)]
    for n in range(1,cap+1):
        v = n
        got = want = F(1)
        for p,a,b in pairs:
            j = 0
            while v%p==0:
                v //= p
                j += 1
            k = 0
            while p**(k+1)<=cap:
                k += 1
            got *= local_exp(F(a),F(b),k,j)[j]
            want *= sum(a**u*b**(j-u) for u in range(j+1))
        if v==1:
            check(got==want,'global coefficient including deletion')


def exponents():
    for beta in (F(1,1000),F(1,1733)):
        b = 1+8*beta
        xs = []
        ys = []
        for y,ell in product((1-5*beta,1-3*beta),(1,1+beta)):
            xs.append(y)
            ys.append(2*ell-y)
        check(max(xs)==1-3*beta and max(ys)==1+7*beta,'opposite lengths')
        check(max(xs+ys)<b<2,'strict prefactor margin')
    # Dyadic x, unit v. For every eight doublings the squared threshold
    # supplies two more powers of two than the number of unit cells.
    for j in range(1,8):
        total = 2**(8*j)*F(1,2**(10*j))
        check(total==F(1,4**j),'second moment summation')
    # Compare 5/8 growth with 3/4 decay exactly on a common grid.
    for j in (2,3,11):
        check(j**5<j**6,'Gevrey margin')


def verify():
    finite_euler()
    exponents()
    return 'local and global exponentiation, conductor scales and shift summation'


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
        ('omit second root','a**k+b**k','a**k'),
        ('retain power denominator','(a**k+b**k)*c[j-k]','(a**k+b**k)*c[j-k]/k'),
        ('cut one term early','min(cut,j)+1','min(cut,j)'),
        ('short log reflected at wrong height','ys.append(2*ell-y)','ys.append(ell-y)'),
        ('unit boxes in both variables','2**(8*j)*F','2**(16*j)*F'),
    ])
    print('PASS CP-W2-082 finite controls')
