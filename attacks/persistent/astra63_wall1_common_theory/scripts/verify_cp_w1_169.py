"""Exact degree, ceiling, divisor cost, label and column bounds."""
from fractions import Fraction as F
from itertools import product
from math import ceil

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


profiles = totals = 0
for r,N,s in product((3,4,8,17), (1,3,8,57), (2,12,112)):
    E = 128*r*N
    A = 4*E*s**6
    for D in (2*A,2*A**3):
        cap = 5*r*E*E*A
        M = 100*(D+s+cap+1)**2
        C = 4*M
        k = 10**6*C*C
        H = k**4*64
        B = 2+2*(r+2*r*E)+D*(2*D+3)
        check(B < M and 1+B*(2*M*k+2) <= k*k)
        check(2*r*E+r+1 <= C)
        check(H >= E**8*64)
        check(2*r*E*(2*E)+r*E <= cap//A)
        check(A*(2*r*r+r*E)+cap <= 2*cap)
        check(100*(2*cap*64+2*cap*H//k) <= H)
        check((2+F(123*r,E))*A >= (2+F(1,2*E))*A+1)
        check(M*H >= D*(H+2*H//E**4+1)+H+64)
        check(10*M*k < H)
        check(20*(s+1)*(8*k*M+2*(D+1)*(cap//A+4)) < k**4)
        check((2*E+2)*64*E**4 <= H)
        kill(F(2*A)+1 >= (2+F(123*r,E))*A)
        totals += 1
        for e in (2,3,E-1,E,E+1,2*E-1,2*E):
            b = A*(e-1)-e*A//E
            check(0 < b < 2*E*A)
            for num in (0,1,13,31,62,63):
                w = (H+64)*num//(63*e)
                v = H-e*w+F(H,E**4)
                mc = 1+ceil(F(k*(w+32),H))
                my = 1+ceil(v*k/H)
                check(v >= 0 and 0 < mc <= 2*k)
                check(e*mc+my <= k*(1+F(1,4*E)))
                check(b*w*k <= b*mc*H <= b*((w+32)*k+2*H))
                kill(mc*H < k*(w+32))
                profiles += 1
        for num in range(29):
            a = F((H+64)*num,28)
            w = (H+64-a)/E+32
            m = 1+ceil(k*w/H)
            l = 1+ceil(k*(a/H+F(1,E**4)))
            check(m*H >= k*w)
            check(E*m+l <= k*(1+F(1,4*E)))
            check(A*(E-2)*(m*H-k*w) <= 2*H*A*(E-2))
            profiles += 1
print("uniform margins, rounded profile checks",totals,profiles)
# The designated ideal supports are disjoint, while the chosen elements overlap.
for e,n in product(range(1,40),range(1,50)):
    f = [(n,1,2),(2,e,1),(1,1,3)]
    b = (2,3,5)
    t = (7,0,2)
    high = [max(t[i]+b[j]*f[j][i] for j in range(3)) for i in range(3)]
    check(all(high[i] >= t[i]+b[i]*f[i][i] for i in range(3)))
    kill(any(high[i] >= t[i]+sum(b[j]*f[j][i] for j in range(3)) for i in range(3)))
# The dummy high is necessary for the case with no finite contacts.
check(max([37]+[]) == 37)
kill(max([],default=0) == 37)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
