"""Integer stress tests for the simultaneous rank and residue alternatives."""

from fractions import Fraction as F
from math import gcd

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


# k = log_4 M. V ranges to the algebraic limit M/(1024 k).
for k in list(range(8,257))+[512,1000,2000,4000]:
    M = 4**k
    m = M-1
    L = M**3
    N = 8*m*m+4*m+1
    check(M*M < N < 8*M*M)
    for V in [F(2), F(M,1024*k),F(M,4096*k)]:
        check(36*k <= M/(16*V))
        check(F(1,64*N*N) >= F(1,4096*M**4) >= F(1,128*M**8))
        # log(4) < 7/5.
        loss = (3*k*F(7,5)+14+F(1,6))/(L-1)
        check(loss <= F(16*k,L) <= 1/(32*V*M**2))
        check(F(1,16*M**2)-V*loss >= F(1,32*M**2))
        check((1/(32*V*M**2))/(4*L*L) == 1/(128*V*M**8))
    check(2*L*m < M**6)
    check(8*m*m < 2*L)
    for b in [1,4*m*m-1,4*M*M]:
        q,r = divmod(L,b)
        pairs = b*q*(q-1)+2*q*r
        check(pairs*8*M*M >= L*(L-1))
        check(b*pairs >= L*(L-b))
        if b == 4*M*M:
            kill(pairs*b >= L*(L-1))
    # Discarding the multiplier by a radical costs at most itself.
    kill(2*L*m <= M**3)
# Simultaneous orbit of an abelian group under a translate.
subgroups = 0
for h in range(2,52):
    for b in range(1,18):
        for a in range(1,b+1):
            if (a*h)%b:
                continue
            image = {a*i%b for i in range(h)}
            s = len(image)
            check(s == b//gcd(b,a))
            check(all((s*t)%b == 0 for t in image))
            if s>1:
                kill(all(t%b == 0 for t in image))
            subgroups += 1
print("subgroup quotients",subgroups)
# Dropping the diagonal cost makes the torsion conclusion unsupported.
for k in range(8,70):
    M = 4**k
    V = F(M,1024*k)
    T = 6*V*k
    gain = T/(16*V*M**2)
    kill(gain <= 16*k*T/M**3)
    kill(0-16*k*T/M**3 > 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
