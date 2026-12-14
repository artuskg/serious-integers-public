#!/usr/bin/env python3
"""CP-W2-078. Finite grouped orders, robust matching and ordinary-row packing."""
from itertools import combinations
from fractions import Fraction as F
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def match(negative, positive, distance):
    if not negative:
        return 0
    x = negative[0]
    rest = negative[1:]
    best = match(rest,positive,distance)
    for j,y in enumerate(positive):
        if abs(x-y)<=distance:
            best = max(best,1+match(rest,positive[:j]+positive[j+1:],distance))
    return best


def groups():
    groups = [
        {3:-2,4:1},
        {20:-1,21:-2,22:2},
        {37:2,38:-3},
    ]
    external = {-12:3,11:2,29:1,45:4}
    atoms = {**external,**{x:n for c in groups for x,n in c.items()}}
    for n in range(1,4):
        for selection in combinations(groups,n):
            negative = []
            for c in selection:
                check(sum(c.values())<0 and max(c)-min(c)<=2,'group census')
                check(all(abs(x-y)>5 for x in c for y in atoms if y not in c),
                      'group collar')
                negative.extend(x for x,k in c.items() for _ in range(-k))
            positive = [x for x,k in atoms.items() for _ in range(k)]
            deficit = len(negative)-match(negative,positive,5)
            check(deficit==n,'one uncompensated order in every class')
    # A negative class is unchanged by adding an exactly cancelled pair.
    n0 = [3,3]
    p0 = [4]
    check(len(n0)-match(n0,p0,5)==len(n0)+1-match(n0+[5],p0+[5],5),
          'cancelled pair invariance')


def volume():
    # Distinct center selection followed by expansion of observation intervals.
    centers = (1,3,8,10,11,18,26,29,30,40)
    for gap in (1,3,5,8):
        packing = []
        for x in centers:
            if all(abs(x-y)>gap for y in packing):
                packing.append(x)
        for T in (1,3,4):
            observed = {j for x in centers for j in range(x-2*T,x+2*T)}
            covered = {j for y in packing for j in range(y-2*T-gap,y+2*T+gap)}
            check(observed<=covered,'maximal packing covers')
            check(len(observed)<=len(packing)*(4*T+2*gap),'covered volume')
    rows = [(F(1,8),1,0),(F(1,4),2,6),(F(1,8),3,1),(F(1,4),5,3),(F(1,16),50,0)]
    bound = 5
    high = 8
    retained = sum(w*k*v for w,k,v in rows if k<=bound)
    plain = sum(w*v for w,k,v in rows if k<=bound)
    check(retained<=bound*plain,'harmonic to ordinary mass')
    threshold = plain/2
    mass = sum(w for w,k,v in rows if k<=bound and v>=threshold)
    check(F(1)<threshold<F(3) and mass==F(1,2), 'selected rows of values three and six')
    check(mass*high>=plain/2,'row selection')


def verify():
    groups()
    volume()
    return 'negative orders after optimal short matching, packing and row selection'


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
    print('Verified', verify())
    mutations('verify',[
        ('match too far','match(negative,positive,5)','match(negative,positive,15)'),
        ('ignore multiplicities','range(-k)','range(min(1,-k))'),
        ('omit packing expansion','range(y-2*T-gap,y+2*T+gap)','range(y-2*T,y+2*T)'),
        ('skip weight bound','retained<=bound*plain','retained<=plain'),
        ('reverse row selection','v>=threshold','v<threshold'),
    ])
    print('PASS CP-W2-078 finite controls')
