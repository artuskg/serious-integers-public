"""Small Jacobian witnesses, exact jet rank, fibre sizes and adversarial order loss."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import prod

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(map(Q,row))
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = [x/v[j] for x in v]
                break
            v = [x-v[j]*y for x,y in zip(v,pivots[j])]
    return len(pivots)


def digits(u,r,n):
    out = []
    for _ in range(r):
        out.append(u%n)
        u //= n
    return tuple(out)


def spanning(d,n,r):
    # Basis 1,t,...,t^(d-1) in Q[t]/(t^d-2). Multiplying derivatives
    # by the nonzero coordinates makes the jet matrices group by residue.
    by = [[] for _ in range(d)]
    m = r*(n-1)+n
    def rec(prefix,cap):
        if len(prefix) == r:
            w = sum(b*n**i for i,b in enumerate(prefix))
            by[w%d].append([1]+list(prefix))
            return
        for b in range(cap+1):
            rec(prefix+(b,),cap-b)
    rec((),m)
    return [rank(group) for group in by]


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j*t*det([r[:j]+r[j+1:] for r in rows[1:]])
               for j,t in enumerate(rows[0]) if t)


groups = fields = 0
for n,r in ((2,1),(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(4,2),(5,2)):
    for d in range(1,n**r+1):
        ranks = spanning(d,n,r)
        check(ranks == [r+1]*d)
        cols = [[n*int(i==j)-int(i+1==j) for j in range(r)] for i in range(r-1)]
        last = list(digits(d,r,n)) if d<n**r else [0]*(r-1)+[n]
        # Multiply the derivative columns by the corresponding coordinates,
        # then divide rows by their nonzero leading values.
        check(sum(x*n**i for i,x in enumerate(last)) == d)
        check(abs(det(cols+[last])) == d)
        kill(det(cols+[[0]*r]) != 0)
        fields += 1
        groups += len(ranks)
print("power-basis tuples, jet groups",fields,groups)
# With y=x+1 and x^2=2, encode coefficients in 1,x,y,x^2,xy,x^3.
def jet(c):
    a,b,d,e,f,g = c
    return a+d+2*e+2*f,b+d+f+2*g,b+f+6*g,2*e+f,d,f


units = list(zip(*[jet([int(i==j) for i in range(6)]) for j in range(6)]))
check(rank(units)==6)
for L in (2,3,4,5):
    vals = Counter(jet(c)[:2] for c in product(range(L),repeat=6))
    ker = [jet(c)[2:] for c in product(range(1-L,L),repeat=6) if jet(c)[:2]==(0,0)]
    check(sum(vals.values()) == L**6)
    check(max(vals.values()) <= L**rank(ker))
    check(rank(ker)>=3)
    kill(rank(ker)<=2)
    print("side, values, max fibre, short gradient rank",L,len(vals),max(vals.values()),rank(ker))
for d,r,m in product(range(1,32),range(1,9),range(2,10)):
    N = d*(r+1)
    scale = N*2**m
    L = 4*scale
    check((1+2*L*scale)**d * L**(d*(r-1)) < L**N)
    kill((1+2*scale*scale)**d * scale**(d*(r-1)) < scale**N)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
