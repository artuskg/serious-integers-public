"""CP-W2-131. Exact deleted-label and protected-coefficient tests."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from collections import defaultdict
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def direct(pairs):
    out=defaultdict(Q)
    for n,w in pairs:
        out[n]+=w
    return out


def verify():
    # The middle inverse label is missing.  Its weight still shifts the taper.
    P=[3,5,7]
    a=[-1,2,-2]
    X=[Q(1,p) for p in P]
    z=[Q(1,3),Q(1,7),Q(1,5)]
    g=lambda s:(1-s)**2
    terms=[]
    for v in product([0,1],repeat=3):
        n=prod(p**j for p,j in zip(P,v))
        r=prod((-b*y)**j for b,y,j in zip(a,X,v))
        s=sum(q*j for q,j in zip(z,v))
        terms.append((n,v,r,s))
    val=sum(r*w*g(s)*g(t) for n,v,r,s in terms for k,u,w,t in terms if v[1]==u[1])
    def main(h):
        return sum(r*g(s+h*z[1]) for n,v,r,s in terms if not v[1])
    pred=main(0)**2+(a[1]*X[1])**2*main(1)**2
    check(val==pred and val>main(0)**2,'shared missing label')
    # Full products at protected and unprotected labels.
    U=[(1,Q(1)),(3,Q(1,4)),(11,Q(-1,3)),(33,Q(2,7)),(143,Q(1,17))]
    V=direct((m*n,w*r*g(s)) for m,w in U for n,v,r,s in terms)
    protected=[(m,w) for m,w in U if all(m%p for p in P)]
    check(all(V[m]==w for m,w in protected),'coefficient outside band')
    check(V[33]!=dict(U)[33],'coefficient collision')
    check(sum(w*w for w in V.values())>=sum(w*w for m,w in protected),
          'orthogonal positive contribution')
    # A tilted cofactor at a single prime with 2nd or 4th moment.
    for p in [11,31]:
        for trace in [-2,0,1,2]:
            for r in [1,2]:
                for h in [1,2,3]:
                    local=[Q(1),Q(trace*(1-h),p)]
                    a1=Q(1)
                    a2=Q(trace,p)
                    for j in range(2,25):
                        a0,a1,a2=a1,a2,trace*a2/p-a1/(p*p)
                        local.append(a2-trace*h*a1/p)
                    raised=local if r==1 else [sum(local[i]*local[j-i] for i in range(j+1))
                                              for j in range(len(local))]
                    check(raised[1]==r*trace*(1-h)*Q(1,p),'first harmonic')
                    check(all(abs(y)<=50*(i+1)**3*Q(1,p**i) for i,y in enumerate(raised)),
                          'local higher powers')
    print('missing labels, protected product coefficients and moment powers verified')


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
        ('unshifted missing term','g(s+h*z[1])','g(s)'),
        ('omit unit inverse','w*r*g(s)) for m,w','w*r*g(s)*int(n>1)) for m,w'),
        ('miss fourth power','raised=local if r==1','raised=local if r<=2')])
    print('PASS CP-W2-131 finite controls')
