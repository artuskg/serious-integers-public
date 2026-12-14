#!/usr/bin/env python3
"""CP-W2-083. Reflected gluing on the two sides and removal of a pole group."""
from math import prod
from pathlib import Path
from fractions import Fraction as F


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def cmul(z,w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def conjugate(z):
    return (z[0],-z[1])


def invert(z):
    h = z[0]**2+z[1]**2
    return (z[0]/h,-z[1]/h)


def cprod(*terms):
    w = (F(1),F(0))
    for z in terms:
        w = cmul(w,z)
    return w


def glue():
    root = (F(3,5),F(4,5))
    W = cmul(root,root)
    for u in range(-5,6):
        # C^(s/2) at the line, up to the common positive modulus.
        c = (F(1-u*u,1+u*u),F(2*u,1+u*u))
        for q in range(1,5):
            raw = (F(1-q*q,1+q*q),F(2*q,1+q*q))
            inv = cprod(root,invert(cmul(c,raw)))
            for sign in (-1,1):
                norm = (F(3*sign),F(0))
                plus = cprod(raw,inv,norm)
                opp = cprod(W,conjugate(c),conjugate(c),conjugate(raw))
                minus = cprod(opp,conjugate(inv),norm)
                check(plus==minus,'corrected value across the line')
                check(cprod(c,plus)==cprod(root,norm),'restored line ray')


def collapsed_group():
    # Work on points at fixed distance r from the representative, with
    # atom displacement at most e, checking the ratio replacement.
    for rr in (F(1),F(1,8),F(1,32)):
        for e in (rr/4,rr/1000,rr/10**7):
            for m in ((2,-1,-1),(3,-2,1),(-2,3,0),(-1,0,-1)):
                sites = [-e,F(0),e/2]
                for v in (-rr,rr):
                    R = prod((v-a)**k for a,k in zip(sites,m))
                    n = sum(m)
                    J = sum(map(abs,m))
                    err = abs(1-v**n/R)
                    check(err<=2**J*J*e/rr,'whole-group replacement')
                    if n>=0:
                        check(v**n/R==prod((1-a/v)**(-k) for a,k in zip(sites,m)),
                              'holomorphic replacement exponent')


def margin():
    # Discrete exponents in units of beta. The larger of the two growth
    # rates still leaves a decaying cross term.
    for h in (1,2,3,5,9):
        high = F(1,2**(10*h))
        growth = max(2**(8*h),F(1,2**(3*h)))
        check(growth*high<=F(1,4**h),'exponential comparison margin')
    check(sum(F(1,2**k) for k in range(4,9))<F(1,4),'tail budget')


def verify():
    glue()
    collapsed_group()
    margin()
    return 'exact line phases, cluster replacement and side exponent margin'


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
        ('missing conductor','W,conjugate(c),conjugate(c),','W,conjugate(c),'),
        ('wrong side correction','opp,conjugate(inv),norm','opp,inv,norm'),
        ('opposite root','W = cmul(root,root)','W = conjugate(cmul(root,root))'),
        ('collapse orders separately','n = sum(m)','n = sum(map(abs,m))'),
        ('no exponential gap','2**(10*h)','2**(8*h)'),
    ])
    print('PASS CP-W2-083 finite controls')
