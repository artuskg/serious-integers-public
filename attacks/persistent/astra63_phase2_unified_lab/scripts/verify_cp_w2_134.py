"""CP-W2-134. Four-factor multiplicative energy and low-rank Laurent tests."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod,gcd
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def refine(a,b):
    y=list(b)
    M=[]
    for u in a:
        row=[]
        for j in range(4):
            x=gcd(u,y[j])
            row.append(x)
            y[j]//=x
            u//=x
        M.append(row)
    return M


def verify():
    d=defaultdict(list)
    for v in product(range(4,9),repeat=4):
        d[prod(v)].append(v)
    groups=set()
    equal=sum(len(v)**2 for v in d.values())
    for vs in d.values():
        for a,b in product(vs,repeat=2):
            mat=refine(a,b)
            check(tuple(map(prod,mat))==a and tuple(map(prod,zip(*mat)))==b,
                  'row and column products')
            groups.add(tuple(tuple(row) for row in mat))
    check(len(groups)==equal,'multiplicative injection')
    # The nine interior bins and seven margins determine all bins.
    seen={}
    for H in groups:
        logs=[[v.bit_length()-1 for v in row] for row in H]
        key=tuple(sum((row[:3] for row in logs[:3]),[])+
                  [sum(row) for row in logs]+[sum(v) for v in list(zip(*logs))[:3]])
        check(key not in seen or seen[key]==logs,'nine free bins')
        seen[key]=logs
    for a,b,c in product(range(-3,4),repeat=3):
        # Laurent powers on one circle with radius 1/sqrt(3) on both nonconstants.
        A=Q(a*a)
        B=Q(b*b+c*c)
        exact=(A+B/3)**2+2*A*(b+c)**2/3+Q(2*(b*c)**2,9)
        check(exact<=(A+B)**2,'single circle contraction')
    terms={(0,0):1,(1,0):-2,(1,-1):3,(0,-1):1,(-1,1):-1}
    coeff=defaultdict(int)
    res=defaultdict(int)
    m=65537
    for (i,j),a in terms.items():
        for (k,l),b in terms.items():
            coeff[i+k,j+l]+=a*b
            res[(pow(2,i+k,m)*pow(3,j+l,m))%m]+=a*b
    check(sum(u*u for u in coeff.values())==sum(u*u for u in res.values()),
          'fourth norm exact at long modulus')
    check(sum(u*u for u in coeff.values())<=3**4*sum(u*u for u in terms.values())**2,
          'tensor bound')
    print('energy',equal,'free-bin keys',len(seen),'signed Laurent fourth',sum(u*u for u in res.values()))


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

if __name__=='__main__':
    verify()
    mutations('verify',[
        ('no column updating','y[j]//=x','y[j]//=1'),
        ('lost row sums','[sum(row) for row in logs]','[0 for row in logs]'),
        ('remove contraction','(A+B/3)**2','(A+B)**2'),
        ('shortened modulus','m=65537','m=7')])
    print('PASS CP-W2-134 finite controls')
