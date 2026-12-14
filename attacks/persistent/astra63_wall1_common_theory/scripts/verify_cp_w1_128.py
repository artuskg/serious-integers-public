"""Arithmetic margins for the joint elliptic transfer. No theorem replay."""

from fractions import Fraction as F
from math import gcd, comb
from sympy import factorint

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


eta = F(1,8)
check(64000/eta == 512000)
check(512000*50 == 25600000)
check(F(7,8)-F(5,6) == F(1,24))
check(1-F(9,8)*F(5,6) == F(1,16))
kill(F(6,5)*F(5,6) < 1)
# r0=16, r1=65536, r2=2^65536. Then r3=2^r2 is > u+4.
check(2**16 == 65536)
check(2**65536 > 25600005)
check(2**5 > 3+4)
# ack(4,4) = r4 - 3. With r3 > u+4, 16*2^u suffices.
check((16-3)*2**6 > 238+3)
kill((1-3)*2**6 > 238+3)
ordered = allsign = 0
for v in range(1,81):
    for u in range(-120,121):
        if u in (0,v) or gcd(u,v)!=1:
            continue
        parts = (u,v-u,-v)
        a,b,c = sorted(map(abs,parts))
        check(a>0 and b>0 and a+b == c and gcd(a,b) == 1)
        check(max(abs(u),v) <= c <= 2*max(abs(u),v))
        fs = [factorint(abs(t)) for t in parts]
        check(set(factorint(a*b*c)) == set().union(*fs))
        hits = 1
        vals = []
        for p in set().union(*fs):
            i,j = fs[0].get(p,0)-fs[2].get(p,0),fs[1].get(p,0)-fs[2].get(p,0)
            vals.append((p,i,j))
            if p>3 and (i<0 or (i>0 and i%3) or (j>0 and j%2)):
                hits *= p
        rad = 1
        for p,i,j in vals:
            rad *= p
        check(rad**6 <= abs(u)**2*abs(v-u)**3*(6*hits)**6)
        if u<0 or u>v:
            allsign += 1
            kill(u>0 and v-u>0)
        ordered += 1
print("primitive marked values",ordered,"requiring sign changes",allsign)
for d in [1,2,3,4,6,10,53,2**27,2**130]:
    for ell in [1,2,3,7,100,2**10]:
        V = 512*d
        L = 7*ell
        check(2**71*V*V*L*L <= 2**95*d*d*ell**2)
        check(2**165*V**6*L**5 <= 2**234*d**6*ell**5)
        for W in [10,1000,2**256]:
            check(2**62*ell*4*d*W <= 2**95*W*d*d*ell**2)
            check(2**138*ell**2*(4*d*W)**3 <= 2**234*W**3*d**6*ell**5)
            if ell<=d:
                check(2**238*W**3*d**7*ell**5 <= 2**238*W**3*d**12)
    for B in [0,1,16,1000,2**90]:
        for C in [0,1,10**22]:
            check(24*B+81+C <= 128*(d+B+C))
            check(36*B+117+C <= 128*(d+B+C))
            for Uk in (1,3,512,2**100):
                h = 18*B+54+16*Uk*(B+7*d)
                check(h+9+C <= 256*Uk*(d+B+C))
                if Uk>=512 and C==0:
                    kill(h+9+C <= 256*(d+B+C))
check(set(factorint(comb(32,5))) == {2,7,29,31})
kill(set(factorint(comb(32,5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
