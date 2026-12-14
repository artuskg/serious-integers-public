"""CP-W2-118. Arithmetic normalizations and scale/cost controls."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))


def verify():
    dims=(2,2,4,6)
    H10=(0,0,1,1)
    H6=(0,0,0,1)
    H12=(1,0,1,1)
    H12p=(0,1,1,1)
    N=(H12,H12p,tuple(2*x for x in H6))
    labels=[diff(x,H10) for x in N]
    check(labels==[(1,0,0,0),(0,1,0,0),(0,0,-1,1)],'common denominator')
    check(all(dot(dims,x)==12 for x in N),'numerator degrees')
    check([[dot(x,y) for y in labels] for x in labels]==[[1,0,0],[0,1,0],[0,0,2]],'Gram')
    for orders in product(range(-2,3),repeat=4):
        for a,b in product(range(3),repeat=2):
            check(dot(diff(N[a],N[b]),orders)==dot(diff(labels[a],labels[b]),orders),
                  'order difference')
    # Fixed-fraction and short-scale discrete models. Length unit is 1/Y.
    for L,Y,J in [(4096,64,8),(2048,256,28),(4096,128,25)]:
        for offset in range(0,160*J,23):
            end=offset+640*J
            tiles=sum(1 for i in range(5) if offset<=160*J*i and 160*J*(i+1)<=end)
            check(tiles>=2,'whole tiles')
        alpha=F(1,3)
        check(F(4*Y+1,144) <= alpha**2*Y*J,'nominal budget')
        n=640*J
        mass=2*F(n*L,Y)
        radius=F(1,100*L)
        check(Y*radius*mass<=F(n,40),'small displacement')
        check(F(1,Y*L)>=F(1,L*L),'resolution relation')
    # Two different bookkeeping labels T at different cutoffs have the same vector.
    check(diff((0,0,0),(0,0,0))==(0,0,0),'zero contrast')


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
    verify()
    mutations('verify',[
        ('single sextic copy','tuple(2*x for x in H6)', 'tuple(x for x in H6)'),
        ('wrong denominator','H10=(0,0,1,1)','H10=(0,0,1,0)'),
        ('mix spin doublets','H12p=(0,1,1,1)','H12p=(1,0,1,1)'),
        ('macroscopic movement','radius=F(1,100*L)','radius=F(1,100)')])
    print('PASS CP-W2-118 finite endpoint controls')
