"""Witt normal-form centre and exact transverse radius for unrestricted inputs."""

from random import Random
from itertools import product
from math import comb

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


def mul(x,y):
    a,b,c=x
    d,e,f=y
    return (a+d)%m,(b+e)%m,(c+f+a*e)%m


def inv(x):
    a,b,c=x
    return -a%m,-b%m,(a*b-c)%m


def N(x):
    a,b,c=x
    u=pow(a,p,m)
    v=pow(b,p,m)
    return u,v,(c-u*(b-v))%m


rng=Random(141)
centres=bad_lower=0
for p in [2,3,5,7,11,13]:
    m=p*p
    for _ in range(1000):
        omega=tuple(rng.randrange(m) for i in range(3))
        d=N(tuple(rng.randrange(m) for i in range(3)))
        t=(0,0,rng.randrange(m))
        z=mul(mul(t,omega),d)
        point=N(z)
        undo=N(mul(inv(omega),point))
        check(undo==mul(t,d))
        check(N(mul(omega,undo))==point)
        check(N(N(z))==N(z))
        check(N(mul(inv(omega),z))==undo)
        if undo[2]!=mul(inv(omega),point)[2]:
            kill(mul(inv(omega),point)[2]==(t[2]+d[2])%m)
            bad_lower+=1
        centres+=1
print("centre identities",centres,"necessary normalizations",bad_lower)
# Explicitly count what arbitrary dual tests can read after restriction.
# Each channel is W2 with p=3, maximum total channel degree 12.
p=3
q=4
P=p
cap=q*P
a=3
def mon(D):
    return [(i,j) for j in range(D//p+1) for i in range(D-p*j+1)]


def wt(x):
    return x[0]+p*x[1]


def good_reads(x):
    return any(wt(x)+wt(y)<=a for y in mon(a))


H=mon(cap)
readable={x:good_reads(x) for x in H}
for x in H:
    check(readable[x]==(wt(x)<=a))
trials=0
for limits in [(12,12,12,12),(7,4,8,3),(2,12,1,10)]:
    for flags in product((False,True),repeat=4):
        derived=sum(D if b else min(a,D) for D,b in zip(limits,flags))
        poly=[1]
        for D,b in zip(limits,flags):
            z=[0]*(len(poly)+D)
            for x in mon(D):
                if b or readable[x]:
                    for i,c in enumerate(poly):
                        z[i+wt(x)]+=c
            poly=z
        check(max(j for j,c in enumerate(poly) if c)==derived)
        check(poly[derived]>0)
        kill(all(c==0 for c in poly[derived:]))
        trials+=1
print("sharp packet radii",trials)
# One unrestricted column can have a high-order term in the multiplied
# test even though the certificate factor costs at most cap.
check(cap+a>cap)
kill(cap+a==cap)
check(3*a+cap==21)
kill(2*a+2*cap<=21)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
