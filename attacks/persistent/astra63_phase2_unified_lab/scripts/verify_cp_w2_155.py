"""Exact local recurrences, three-array Gram, and primitive Euler factors."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def pair(x,y):
    u,v=x
    a,b=y
    return u*a+5*v*b,u*b+v*a


def verify():
    classes=[(1,[(2,0),(2,0),(2,0)]),(15,[(0,0)]*3),(20,[(-1,0)]*3)]
    for sign in (1,-1):
        classes.append((12,[(F(-1,2),F(sign,2)),(F(-1,2),F(-sign,2)),(2,0)]))
    for i,j in product(range(3),repeat=2):
        g=[sum(n*pair(v[i],v[j])[k] for n,v in classes) for k in (0,1)]
        check(g==[60*int(i==j)*(1+int(i==2)),0],"signed prime pair mean")
    for a,b in product((F(-3,2),-2,-1,0,1,2),repeat=2):
        def rec(x):
            v=[1,x]
            for j in range(20):
                v.append(x*v[-1]-v[-2])
            return v
        c=[x*y for x,y in zip(rec(a),rec(b))]
        den=[1,-a*b,a*a+b*b-2,-a*b,1]
        for k in range(len(c)):
            y=sum(d*c[k-i] for i,d in enumerate(den) if i<=k)
            check(y==int(k==0)-int(k==2),"pair determinant numerator")
    for p in (3,5,13,881):
        x=F(1,p)
        mass=(p-2)*x**2+(p-1)**2*x**4/(1-x)
        check(1+mass==(1-x*x)**2/(1-x),"primitive local mass")
        for ratio in (F(1,2),F(2,3),F(6,5)):
            g=(1-x)*(1+mass*ratio)
            # Mean via discrete first differences of phi*(m)/m times deletion.
            a1=(1-2*x)*ratio
            a2=(1-x)**2*ratio
            check(g==1+(a1-1)*x+(a2-a1)*x*x,"omitted-prime Euler factor")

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

if __name__ == "__main__":
    verify()
    mutations("verify", [
        ("mixed orientation", "F(-sign,2)", "F(sign,2)"),
        ("remove local numerator", "int(k==0)-int(k==2)", "int(k==0)"),
        ("wrong dual factor", "a*a+b*b-2", "a*a+b*b"),
        ("count principal at p", "(p-2)*x**2", "(p-1)*x**2"),
        ("omit deletion at square", "a2=(1-x)**2*ratio", "a2=(1-x)**2"),
    ])
    print("PASS CP-W2-155 finite controls")
