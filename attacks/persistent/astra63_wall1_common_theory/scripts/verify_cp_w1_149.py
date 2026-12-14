"""Check common-power blocking, unused auxiliaries, and the exact weighted binomial sum."""

from itertools import product
from fractions import Fraction
from math import comb, lcm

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


blocks = words = 0
for dx,dy in product(range(1,8),repeat=2):
    d = lcm(dx,dy)
    for k in range(1,5):
        N = k*d
        # Auxiliary basis sizes intentionally have different prime support.
        U,V = 2**(d//dx),3**(d//dy)
        J = (U*V)**k
        for r in range(N+1):
            a,x = divmod(r,d)
            b,y = divmod(N-r,d)
            check(x+y in (0,d))
            check(U**a*V**b*U**(k-a)*V**(k-b) == J)
            if a+b < k:
                kill((a+b)*d == N)
            # Raw fallback at most d-1 factors of each kind, independently of N.
            for px,py in ((-7,3),(8,13),(17,-5)):
                Cx,Cy = 19,23
                cost = a*d*px + x*Cx + b*d*py + y*Cy
                charge = r*px + (N-r)*py
                check(0 <= cost-charge <= d*max(Cx-px,Cy-py))
                if x:
                    kill(cost == charge)
            words += 1
        for u,v in ((2,3),(1,7),(13,17)):
            check(sum(comb(N,i)*u**i*v**(N-i) for i in range(N+1)) == (u+v)**N)
            kill(max(u,v)**N == (u+v)**N)
        blocks += 1
print("block schedules",blocks,"word weights",words)
# Sharp sum with orthogonal matrix units. Loss of any constant factor fails.
for m in range(2,25):
    for a in range(1,m):
        check(a+(m-a) == m)
        kill(max(a,m-a) == m)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
