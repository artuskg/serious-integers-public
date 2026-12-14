"""Boxwise summation by parts, hyperbola selection and worst exponent margins."""
from itertools import product
from fractions import Fraction as F
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    for sign in (-1,1):
        for tbound,nbound in ((11,33),(100000,0),(0,53)):
            values={}
            weights={}
            side=(6,5,9)
            points=list(product(*(range(x) for x in side)))
            for i,j,l in points:
                u,v,k=6+i,5+j,l-4
                n=u*v
                D=4*k*k-4*sign*n
                z=max(h for h in range(1,40) if D%(h*h)==0)
                t=D//(z*z)
                values[i,j,l]=((n%17)-8)*(t%7-3) if (
                              t not in (0,1) and (abs(t)<=tbound or n<=nbound)) else 0
                weights[i,j,l]=F(n+k,10+n*n+3*k*k)
            direct=sum(values[p]*weights[p] for p in points)
            total=0
            for i,j,l in points:
                s=sum(v for (a,b,c),v in values.items() if a<=i and b<=j and c<=l)
                diff=sum((-1)**(a+b+c)*weights.get((i+a,j+b,l+c),0)
                         for a,b,c in product((0,1),repeat=3))
                total+=s*diff
            check(total==direct,'three-variable summation by parts')
    y,s,t,b=F(1004,1000),F(1506,1000),F(7,10),F(2,1000)
    check(y*F(301,200)+s/4-F(19,10)<-F(1,100),'high rational scale')
    check(t+s/2-F(3,2)<-F(1,25),'short product')
    check(F(3,2)+2*b<s,'joint squarefree ceiling')
    check(b-F(1,8)<-F(1,10),'large selector')
    for x in (2,5,9,21):
        # h and s model the normalized scales T^2 and S.
        for h,r in product(range(1,3*x*x),range(1,10*x*x)):
            if h*r<=x**3 and r<=4*h:
                check(r*r<=4*x**3,'geometric mean cap')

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
        ("wrong mixed sign", "(-1)**(a+b+c)", "(-1)**(a+b)"),
        ("drop upper face", "a<=i and b<=j and c<=l", "a<=i and b<=j and c<l"),
        ("forget a corner", "weights.get((i+a,j+b,l+c),0)", "weights.get((i+a,j+b,l),0)"),
        ("enlarge high range", "F(1004,1000)", "F(1020,1000)"),
        ("remove scale buffer", "F(1506,1000)", "F(1504,1000)"),
    ])
    print("PASS CP-W2-162 finite controls")
