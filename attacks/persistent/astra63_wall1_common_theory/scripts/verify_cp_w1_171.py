"""Explicit elliptic transfer constants and the exact subgroup packing cutoff."""
from fractions import Fraction as F
from math import isqrt
from itertools import product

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


check(F(7,8)-F(5,6) == F(1,24))
kill(F(5,6) > F(1,3)+F(1,2))
# X represents the tower, Y a log upper bound. Samples test polynomial identities.
cases = 0
for d in list(range(1,100))+[10000,2**128]:
    for k in (1,d):
        for X in (2**64,2**130,2**200):
            for B,C in product((0,1,d,41*d*d),(0,1,10**10)):
                U = 16*X*k**3
                large = 24*B+81+C
                small = X*k**3*(B+7*k)+9+C
                check(max(large,small,9+C) <= U*(d+B+C))
                V = 4*d*U
                check(V == 64*d*X*k**3)
                u = X.bit_length()-1
                L = 7+u+4*(d-1).bit_length()
                E = 2**205*X**6*d**7*k**18*L**5
                check(2*V <= 2**L)
                check((2*u)**5 <= X)
                check(E <= 2**205*X**7*d**30)
                check(2**71*V**2*L**2 <= E)
                check(3*E >= 16*d*2**165*V**6*L**5)
                kill(3*(E//4) >= 16*d*2**165*V**6*L**5)
                check(2**71*V**2 == 2**83*d*d*X**2*k**6)
                check(2**165*V**6 == 2**201*d**6*X**6*k**18)
                cases += 1
print("field and transfer tuples",cases)
# The seed gap from 36867 to 65536 dominates log2(7+208).
r0 = 16
r1 = 2**r0
seed = 512*3*8*3+3
check(r1 == 65536 and seed == 36867)
check(2**(r1-seed) > 7+208)
check(32-4+1 >= 5)
kill(2**r0 > 205+7*2**seed)
for delta in range(8,51):
    check(2**delta >= 7+208)
    check(2**delta-1 >= delta)
# The strict square-root endpoint for the literal subgroup clause.
for B,t in product((1,2,3,4,5,8,16,31,64,1024,2**56),range(0,150)):
    m = isqrt(B*t)+1
    check((m-1)**2 <= B*t < m*m)
    check(4*m*m > 4*B*t)
    kill(4*(m-1)**2 > 4*B*t)
    if m>1 and (m-1)**2 == B*t:
        kill((m-1)**2 > B*t)
    for rank in (0,1,2,10):
        check(B*m**rank >= B)
        if rank:
            check(B*m**rank > B*(m-1)**rank)
# A combined support is counted once in the local comparison.
for e,f in product(range(1,50),range(1,13)):
    check(f*(1+(e-1)) == f*e)
    if e>1:
        kill(f*e >= f*(1+e))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
