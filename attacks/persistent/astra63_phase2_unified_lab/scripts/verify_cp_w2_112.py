"""CP-W2-112. Prefix tree, filter supports and affine direction controls."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def split(w,level,blocks,leaves):
    if not w:
        return
    total = sum(a for _,a in w)
    blocks[level] = blocks.get(level,0) + total
    l=0
    for k,(i,x) in enumerate(w):
        if 2*(l+x)>=total:
            break
        l+=x
    children = w[:k], w[k+1:]
    check(all(2*sum(x for _,x in a)<=total for a in children), 'mass halving')
    leaves[level] = leaves.get(level,0)+x
    for a in children:
        split(a,level+1,blocks,leaves)
    return children[0],i,children[1]


def decompose(w,n):
    if not w:
        return []
    left,i,right = split(w,0,{}, {})
    if n<=i:
        return decompose(left,n)
    return [[j for j,_ in left]+[i]]+decompose(right,n)


def verify():
    for a in ([1]*31,[1,2,10000,3,4],[3**i for i in range(35)],
              [87,100,3,7,23,1,5,2,3,4,1,99,1000,2]):
        w=list(enumerate(a))
        blocks,leaves={},{}
        split(w,0,blocks,leaves)
        check(max(blocks.values())<=sum(a) and sum(leaves.values())==sum(a),'level mass')
        for n in range(len(a)+1):
            check(sum(decompose(w,n),[])==list(range(n)),'ordered prefixes')
    for J in (1,2,7,23,120):
        base = F(1,16)
        low=base+2*J*F(1,32*J)
        center=F(1,2)
        check(low==F(1,8) and center-low>F(1,4) and center+low<1, 'support clearance')
        check(F(32*J,64*J)**(2*J) == F(1,4)**J, 'far suppression')
    for a,b,c in product(range(-4,5),repeat=3):
        s=a*a+b*b+c*c
        check(s<=a*a+b*b+2*c*c<=2*s,'late Gram')
        l=abs(a)+abs(b)+abs(c)+abs(-a-b-c)
        check(l*l<=12*s,'affine normalization')
    # A prime with positive and negative coefficients cancels on the full set only.
    signed = [1,1,-1,-1]
    check(sum(signed)==0 and max(sum(signed[:i]) for i in range(5))==2,'prefix maximum')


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
        ('count median', 'if 2*(l+x)>=total:', 'if k==len(w)//2:'),
        ('lose pivot label','in left]+[i]', 'in left]+[]'),
        ('band overlaps prefix', 'center=F(1,2)', 'center=F(3,8)'),
        ('virtual treated as null','s<=a*a+b*b+2*c*c', 's<=a*a+b*b')])
    print('PASS CP-W2-112 prefix and band controls')
