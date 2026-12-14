"""Count comparison inputs over every fibre of finite elliptic group models."""

from math import gcd
from fractions import Fraction as F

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


# Abstract prime-to-residue torsion in characteristic zero.
# f = diag(a,1), g = diag(1,b) model two projections with
# disjoint cyclic kernels. Test every point of H of order dividing t.
total = lost = 0
for a in range(1,16):
    for b in range(1,12):
        for t in (1,2,3,5,7):
            mod = a*t
            for i in range(t):
                for j in range(t):
                    lifts = {((i+h*t)%mod,(j+k*t)%mod)
                             for h in range(a) for k in range(a)}
                    check(len(lifts) == a*a)
                    bpts = {(a*x%mod,y) for x,y in lifts}
                    check(len(bpts) == a)
                    A = (a*a*i%mod,a*j%mod)
                    B = (a*i%mod,b*a*j%mod)
                    check({(a*x%mod,a*y%mod) for x,y in bpts} == {A})
                    # [a]g = psi f, psi = diag(1,ab).
                    check({(x,a*b*y%mod) for x,y in bpts} == {B})
                    if a > 1:
                        kill(len(bpts) == a*a)
                        # A residue quotient killing a divisor of a
                        # need not keep the a different inputs.
                        p = next(k for k in range(2,a+1) if a%k == 0)
                        reduced = {(x%(mod//p),y%(mod//p)) for x,y in bpts}
                        kill(len(reduced) == a)
                        lost += 1
                    total += 1
print("fibres",total,"nontrivial kernel mutations",lost)
# Quotient by the orbit stabilizer may cost s even when p divides s.
for m in range(1,160):
    for s in range(1,m+1):
        a = m//s
        b = max(1,a-1)
        check(2*s*(a+b) <= 4*m)
        check(F(2*(a*b+a*a),a) == 2*(a+b))
        if s>1:
            kill(2*s*(a+b) <= 2*(a+b))
# Test the lower bound on q/T including the energy denominator.
for k in list(range(8,240))+[1024,3000]:
    M = 4**k
    L = M*M
    V = F(M,1024*k)
    N = 8*(M-1)**2+4*(M-1)+1
    b = 4*M
    check(F(L-b,b*(L-1)) >= F(1,8*M))
    kill(F(L-b,b*(L-1)) >= F(1,4*M))
    loss = (2*F(7,5)*k+14+F(1,6))/(L-1)
    check(loss <= F(16*k,L) <= 1/(32*V*M))
    check((1/(32*V*M))/(4*L*L) == 1/(128*V*M**5))
    check(1/(64*V*N*N) >= 1/(128*V*M**5))
# The signed and marked regimes have matching degree loss.
for d in range(1,400):
    for U in (2,7,100,2**32):
        V = 4*d*U
        for h in (2,3,15,1000):
            M = 2**15*V*h
            check(128*V*M**5 <= 2**165*V**6*h**5)
            check(2**138*h*h*(512*V*V*h)**3 == 2**165*V**6*h**5)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
