"""Central signs and the two-leg class law, using SL2(F5) itself."""
from itertools import product
from collections import Counter
from math import sqrt, prod
from pathlib import Path


def check(test, why):
    if not test:
        raise AssertionError(why)


def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)


def verify():
    group=[x for x in product(range(5),repeat=4) if (x[0]*x[3]-x[1]*x[2])%5==1]
    I=(1,0,0,1)
    minus=(4,0,0,4)
    u=(1,1,0,1)
    conj={mul(mul(g,u),(g[3],-g[1],-g[2],g[0])) for g in group}
    classes=Counter()
    for x in group:
        y=I
        for d in range(1,6):
            y=mul(y,x)
            if y in (I,minus):
                break
        if d==2:
            continue
        e=1 if y==I else -1
        o=(1 if tuple(e*z%5 for z in x) in conj else -1) if d==5 else 0
        classes[d,e,o]+=1
    weights={}
    for (d,e,o),size in classes.items():
        tr=e*({1:2,3:-1,5:(-1+o*sqrt(5))/2}[d])
        weights[d,e,o]=size*tr**2/120
        ref={1:1/30,3:1/6,5:(3-o*sqrt(5))/20}[d]
        check(abs(weights[d,e,o]-ref)<1e-14, "binary class weights")
    check(len(weights)==8 and abs(sum(weights.values())-1)<1e-14, "mean one")
    # Verify Walsh inversion with both legs and the prohibition on shared primes.
    x=[0.1,-0.17,0.08,0.11]
    t=[1,1,0,0]
    parity=Counter()
    for v in product((-1,0,1), repeat=4):
        weight=prod((z*z if a else 1)/(1+2*z*z) for z,a in zip(x,v))
        bits=tuple(sum(1 for a,b in zip(v,t) if a==leg and b==b0)%2
                   for leg in (1,-1) for b0 in (0,1))
        parity[bits]+=weight
    for signs in product((-1,1),repeat=4):
        measured=sum(m*prod(y**b for y,b in zip(signs,v)) for v,m in parity.items())
        expected=prod((1+z*z*(signs[u]+signs[2+u]))/(1+2*z*z) for z,u in zip(x,t))
        check(abs(measured-expected)<1e-12,"paired Walsh product")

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
        ("forget central sign", "e*z%5", "z%5"),
        ("interchange class sizes", "3:1/6", "3:1/3"),
        ("orientation sign", "-1+o*sqrt", "-1-o*sqrt"),
        ("collapse legs", "signs[2+u]", "signs[u]"),
    ])
    print("PASS CP-W2-137 finite controls")
