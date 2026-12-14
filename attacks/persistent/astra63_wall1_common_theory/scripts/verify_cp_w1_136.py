"""Witt length two along horizontal curves and anchored Cartier reduction."""

from math import comb
from random import Random
import numpy as np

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


def red(x):
    y=np.zeros(K,dtype=np.int64)
    y[:min(K,len(x))]=x[:K]
    return y%p


def mul(a,b):
    return np.convolve(a,b)[:K]%p


def pw(a,k):
    z=one
    for _ in range(k):
        z=mul(z,a)
    return z


def carry(a,b):
    return sum(-(comb(p,j)//p)*mul(pw(a,j),pw(b,p-j))
               for j in range(1,p))%p


def sub(x,y):
    z=(x[0]-y[0])%p
    return z,(x[1]-y[1]-carry(y[0],z))%p


def times(x,y):
    return mul(pw(x[0],p),y[1])+mul(pw(y[0],p),x[1])


def wmul(x,y):
    return mul(x[0],y[0]),times(x,y)%p


def curve(x,D):
    c=(D-pow(D,p,p*p))//p%p
    u=(D*pw(x,D-1)%p,c*pw(x,(D-1)*p)%p)
    return u,(x,zero),(pw(x,D),zero)


def coeff(f,x,k):
    return sum(int(v)*comb(i,k)*pow(x,i-k,p) for i,v in enumerate(f) if i>=k)%p


def lower(f,a,P):
    # Taylor coefficients in T-a grouped in blocks of length P.
    return [coeff(f,a,P*i) for i in range((len(f)+P-1)//P)]


def taylor(f,x):
    return [coeff(f,x,j) for j in range(len(f))]


rng=Random(136)
curves=blocks=0
for p in [2,3,5,7,11]:
    for D in range(2,14):
        K=p*D+2
        one=red([1])
        zero=red([])
        for a in range(p):
            x=red([a])
            y=red([a,1])
            g=curve(x,D)
            h=curve(y,D)
            u,v,z=[sub(h[i],g[i]) for i in range(3)]
            t=sub(z,wmul(g[0],v))
            normal=(t[1]-mul(pw(u[0],p),v[1]))%p
            check(np.all(t[0][:2]==0))
            check(np.all(t[1][:p]==0))
            check(np.all(normal[:p]==0))
            if a and D%p:
                kill(np.all(z[1][:p]==0))
            curves+=1
    for s in [2,3]:
        P=p**(s-1)
        for j in range(4):
            a=rng.randrange(p)
            f=[rng.randrange(p) for _ in range(3*P+1)]
            g=lower(f,a,P)
            check(g[0]==coeff(f,a,0))
            for x in range(p):
                b=taylor(f,x)
                for h in range(4):
                    row=b[P*h:P*(h+1)]
                    check(coeff(row,a-x,0)==coeff(g,x-a,h))
                    blocks+=1
            # The degree-one test loses the anchor under naive thinning.
            kill(lower([0,1],1,P)==[0])
print("horizontal curves",curves,"Cartier blocks",blocks)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
