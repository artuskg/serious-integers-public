"""CP-W2-114. Nonnegative witnesses and their Stieltjes consequence on finite grids."""
from itertools import product
from fractions import Fraction as F
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def cumsum(x):
    s=0
    out=[]
    for u in x:
        s+=u
        out.append(s)
    return out


def sign(x):
    return 1 if x>=0 else -1


def verify():
    # Exact row-dependent choice of the modulation inside a common envelope.
    z=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,2),(0,0,-2)]
    h=[1,2,1,2,2,1]
    b=[1,-1,1,-2,1,0]
    for v in product(range(-2,3),repeat=3):
        if not any(v):
            continue
        a=[dot(v,t) for t in z]
        s=[sign(t) for t in a]
        check(dot(s,a)==sum(map(abs,a))>0, 'absolute projection')
        for side in (1,-1):
            f=[u+side*t*r for u,t,r in zip(h,s,b)]
            check(min(f)>=0 and sum(f)>0, 'nonnegative tests')
            for error in (F(-1,4),F(0),F(1,4)):
                check(side*(error+side*dot(s,a))>=1,'two margins')
    # Dual tests with zeros at the ends and disjoint positive and negative charges.
    d=[0,1,-2,2,-1,0]
    fplus=[0,1,0,1,0,0]
    fminus=[0,0,1,0,1,0]
    N=cumsum(d)
    for orientation in (-1,1):
        f=fminus if orientation==1 else fplus
        df=[v-u for u,v in zip(f,f[1:])]+[0]
        check(dot(f,d)==-dot(df,N),'summation by parts')
        for slope in product((0,1,2),repeat=5):
            for c in (-7,0,5):
                g=[c+orientation*x for x in cumsum([0]+list(slope))]
                v=[x-y for x,y in zip(N,g)]
                check(orientation*dot(df,v)>=3,'arbitrary monotone trend')
                check(max(map(abs,df))*sum(map(abs,v))>=3,'L1 lower bound')
    check(dot(fplus,d)==3 and dot(fminus,d)==-3, 'mass normalization')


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
    mutations('verify', [
        ('fixed phases','[sign(t) for t in a]', '[1 for t in a]'),
        ('negative test','u+side*t*r','u+2*side*t*r'),
        ('wrong monotonicity','if orientation==1 else','if orientation==-1 else'),
        ('boundary leak','fplus=[0,1,0,1,0,0]','fplus=[1,1,0,1,0,0]')])
    print('PASS CP-W2-114 finite dual tests')
