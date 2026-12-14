#!/usr/bin/env python3
"""CP-W2-085. Exact unit phases for an integer counting function and truncations."""
from fractions import Fraction as F
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def signed_counting():
    # Work in R/Z and compute the reflected angle of the two signs explicitly.
    h = {-2:F(1,12),-1:F(1,4),0:F(1,3),1:F(1,4),2:F(1,12)}
    check(sum(h.values())==1,'mass one')
    def cdf(x):
        return sum(c for s,c in h.items() if s<=x)
    for orders in [{-7:2,-1:3,2:1,6:2},
                   {-8:-1,-1:2,0:-3,1:1,9:4},
                   {-10:1,0:4,4:-1,7:-2}]:
        phi = F(2,7)
        n0 = 13
        def phase(j):
            return phi+n0+sum(m for gamma,m in orders.items() if gamma<=j)
        for t in range(-3,4):
            true = sum(w*phase(t-z) for z,w in h.items()) - phi
            direct = sum(m*cdf(t-gamma) for gamma,m in orders.items())
            check((true-direct)%1==0,'global order lift')
            clipped = sum(m*cdf(t-gamma) for gamma,m in orders.items() if abs(gamma)<=5)
            check((true-clipped)%1==0,'complete left exterior turns')
            for v in range(-2,3):
                delta = sum(w*(phase(t+v-z)-phase(t-z)) for z,w in h.items())
                predicted = sum(m*(cdf(t+v-gamma)-cdf(t-gamma)) for gamma,m in orders.items())
                check(delta==predicted,'unwrapped increment')


def spectral_cut():
    # Formal integer Laurent modes of the Euler branch. Differentiation
    # kills the constant, whereas propagation of the log preserves it.
    for length in (4,8,13):
        raw = {j:F((-2)**j,j) for j in range(1,length+1)}
        h = lambda j:max(F(0),1-F(abs(j),length))
        for r in (F(1,3),F(2,3)):
            interior = {j:r**j*z for j,z in raw.items()}
            low = {j:z*h(j)/r**j for j,z in interior.items()}
            check(all(low[j]==raw[j]*h(j) for j in raw),'compact frequency propagation')
            check(low[length]==0 and low[1]!=0,'strict support')
    for n in range(2,30):
        # Reciprocal-scale smoothing tail, summed by the unit count.
        head = sum(F(1,n**4*j**4) for j in range(1,60))
        check(n*head<F(2,n**3),'exterior truncation bound')


def winding():
    # Piecewise affine lifts in turns. On a segment of nonzero integral
    # difference the cosine averages to zero. On a constant segment the
    # initial quarter-turn fixes its value. This keeps the budget exact.
    for initial in (0,1,2,3):
        weights = [(1,1),(3,1),(-1,0),(2,4),(2,2)]
        cosine = (1,0,-1,0)[initial]
        step_cost = target_cost = integral = 0
        for f,g in weights:
            c = cosine if f==g else 0
            step_cost += g*(1-c)
            target_cost += f*(1-c)
            integral += g-f
        check(step_cost-target_cost==integral,'signed winding identity')
        check(step_cost>=0,'positive step bound')


def verify():
    signed_counting()
    spectral_cut()
    winding()
    return 'smooth count turns, signed increments, compact propagation and winding'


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
        ('wrong root sign','for z,w in h.items()) - phi','for z,w in h.items()) + phi'),
        ('absolute orders','sum(m*cdf(t-gamma) for gamma,m in orders.items())',
         'sum(abs(m)*cdf(t-gamma) for gamma,m in orders.items())'),
        ('uncorrected cutoff','if abs(gamma)<=5','if abs(gamma)<=1'),
        ('damp twice','z*h(j)/r**j','z*h(j)*r**j'),
        ('take absolute drift','target_cost += f*(1-c)','target_cost += abs(f)*(1-c)'),
        ('reverse increments','cdf(t+v-gamma)-cdf(t-gamma)','cdf(t-gamma)-cdf(t+v-gamma)'),
    ])
    print('PASS CP-W2-085 finite controls')
