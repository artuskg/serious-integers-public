"""Decode tensor blocks with rectangular helper columns and check the two position sums."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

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


rng = Random(154)
cases = tails = 0
# pi is the first coordinate. Incoming section (1,z), outgoing (1,u).
# Decoder on row (i,c) uses the identity on target columns plus a product
# of k functionals bottom-u*top, supported on S, and top at other sites.
for p,n in product((3,5,7,11), (2,3,4)):
    for label,cols in enumerate((2,1,3)):
        for c in range(cols):
            for k in range(1,n+1):
                for step in range(20):
                    S = set(rng.sample(range(n),k))
                    z = [rng.randrange(p) for j in range(n)]
                    u = [rng.randrange(p) for j in range(n)]
                    w = [rng.randrange(1,p) for j in range(n)]
                    def decode(v,a):
                        first = int(label==0 and a==c)*prod(t for t,b in v)
                        defect = (a+c+1)*prod(b-u[j]*t if j in S else t
                                              for j,(t,b) in enumerate(v))
                        return (first+defect)%p
                    for a in range(2):
                        actual = decode([(w[j],w[j]*z[j]) for j in range(n)],a)
                        ideal = (int(label==0 and a==c)*prod(w))%p
                        total = 0
                        for mask in range(1<<n):
                            v = [(0,w[j]*(z[j]-u[j])) if mask>>j&1
                                 else (w[j],w[j]*u[j]) for j in range(n)]
                            out = decode(v,a)
                            if mask == 0:
                                check(out==ideal)
                            elif mask.bit_count()<k:
                                check(out==0)
                            else:
                                total+=out
                        check((ideal+total)%p==actual)
                        if total%p:
                            kill(ideal==actual)
                            tails+=1
                        cases+=1
print("decoded entries",cases,"nonzero tails",tails)
# Independent check of marked and mismatched word values, with arbitrary errors.
pairs=0
for p,m in product((5,7,11,13),range(2,33)):
    u,c,b,d,e = [rng.randrange(1,p) for _ in range(5)]
    for j,k in product(range(m),repeat=2):
        if j==k:
            true = (d+e)*u**(m-1)
            ideal = d*u**(m-1)
            grouped = u**(m-1)*e
        else:
            true = b*c*u**(m-2)
            ideal = 0
            grouped = (c*u**(m-2))*b
        check((true-ideal-grouped)%p==0)
        kill((true-ideal)%p==0)
        pairs+=1
print("position pairs",pairs)
# Bound after the larger polygon replaces the four-site width.
for m,n,L in product([100,200,500,1000],[1,2,9,71],[F(1),F(12),F(10**6)]):
    e = F(1,10**m)
    c0 = 400*e
    X = 100*n*L/e
    check(4*e*100*X<=c0*X)
    check(L+4*e+2*L<85*e*X)
    kill(4*e*100*X<=c0*X/2)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
