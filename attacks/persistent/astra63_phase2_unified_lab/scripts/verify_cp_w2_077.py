#!/usr/bin/env python3
"""CP-W2-077. Direct Laurent coefficients and finite pigeonhole clusters."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, prod
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def generalized(n,k):
    if n >= 0:
        return comb(n,k)
    return (-1)**k*comb(-n+k-1,k)


def truncated(factors, degree):
    result = [F(1)]+[F(0)]*degree
    for shift,n in factors:
        b = [generalized(n,j)*shift**j for j in range(degree+1)]
        result = [sum(result[i]*b[j-i] for i in range(j+1))
                  for j in range(degree+1)]
    return result


def local_residue(atoms, center, power):
    n = -atoms[center]
    if n<=0:
        return 0
    # At center u the analytic factors are (u-v+z)^m and (2+u+z)^power.
    offsets = [(center-v,m) for v,m in atoms.items() if v!=center]
    offsets.append((F(2)+center,power))
    prefactor = prod(delta**m for delta,m in offsets)
    return prefactor*truncated([(1/delta,m) for delta,m in offsets], n-1)[-1]


def circle_residue(atoms,power):
    # Independent Laurent expansion in 1/z of the entire rational test.
    k = sum(atoms.values())+power+1
    if k<0:
        return 0
    labels = [(-u,m) for u,m in atoms.items()]+[(F(2),power)]
    return truncated(labels,k)[k]


def norm_test():
    for orders in ((-2,1,1),(-3,-1,5),(-2,2,-1),(-4,1,1)):
        for e in (F(1,10),F(1,1000),F(1,10**6)):
            a = {-e:orders[0],F(0):orders[1],2*e:orders[2]}
            for j in range(5):
                local = sum(local_residue(a,u,j) for u in a)
                whole = circle_residue(a,j)
                check(local==whole,'full signed class Laurent coefficient')
                if sum(orders)>=0:
                    check(abs(whole)<=10000*e, 'nonnegative class tends to zero')
            if orders==(-2,2,-1):
                check(circle_residue(a,0)==1,'stable negative order')
            if orders==(-2,1,1):
                check(circle_residue(a,0)==-4*e,'close pair sign')
    # A pair of simple poles flanking two zeros can have large individual
    # residues despite arbitrarily small total integral.
    for e in (F(1,10**3),F(1,10**6)):
        a = {F(0):-1,e**4:-1,-e:1,2*e:1}
        check(abs(local_residue(a,F(0),0))>=1/e**2, 'large single residue')
        check(abs(circle_residue(a,0))<=2*e,'aggregate residue')


def clustering():
    fine = F(1,10**9)
    a = {F(0):-2, fine:1, F(1,3):-1, F(1,3)+fine:2, F(2,3):-1}
    pairs = [abs(x-y) for x,y in combinations(a,2)]
    upper = F(1,3)
    for j in range(1+len(pairs)):
        small = upper/100
        if all(not (small < d <= upper) for d in pairs):
            break
        upper = small/2
    else:
        raise AssertionError('empty pair-distance interval')
    groups = {tuple(sorted(y for y in a if abs(y-x)<=small)) for x in a}
    check(sum(len(g) for g in groups)==len(a),'equivalence partition')
    for g in groups:
        check(max(g)-min(g)<=small,'class width')
        check(all(abs(x-y)>upper for x in g for y in a if y not in g),'clear collar')
    negative = sorted(sum(a[u] for u in g) for g in groups if sum(a[u] for u in g)<0)
    check(negative==[-1,-1], 'signed negative classes')


def verify():
    norm_test()
    clustering()
    return 'local and global Laurent calculations, close cancellation and gap selection'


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
        ('moduli before grouping','sum(local_residue(a,u,j) for u in a)',
         'sum(abs(local_residue(a,u,j)) for u in a)'),
        ('collapsed positive order','k = sum(atoms.values())+power+1',
         'k = max(0,sum(atoms.values()))+power+1'),
        ('ignore multiple poles','n = -atoms[center]', 'n = min(1,-atoms[center])'),
        ('count pole sites only','sum(a[u] for u in g)<0','min(a[u] for u in g)<0'),
        ('zero collar','abs(y-x)<=small','abs(y-x)<=0'),
    ])
    print('PASS CP-W2-077 finite controls')
