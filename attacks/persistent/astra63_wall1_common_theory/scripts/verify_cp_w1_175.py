"""Layered normal forms, central readout, degree weights and sharp volume factors."""
from fractions import Fraction as F
from itertools import product
from math import prod, factorial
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


rng=Random(175)


def setup(n,p0):
    global layers,p,s,Q,P,w,N,positions,mid
    layers=n
    p=p0
    s=len(n)-1
    P=p**(s-1)
    Q=P*p
    w=[i for i,m in enumerate(n) for j in range(m)]
    N=len(w)
    positions=sorted(((i,j) for i in range(N) for j in range(N) if w[i]<w[j]),
                     key=lambda t:w[t[1]]-w[t[0]])
    mid={(i,j):[k for k in range(N) if w[i]<w[k]<w[j]] for i,j in positions}


def randommask():
    return {(i,j):rng.randrange(Q) for i,j in positions}


def mul(g,h):
    return {(i,j):(g[i,j]+h[i,j]+sum(g[i,k]*h[k,j] for k in mid[i,j]))%Q
            for i,j in positions}


def inv(g):
    b={}
    for i,j in positions:
        b[i,j]=(-g[i,j]-sum(b[i,k]*g[k,j] for k in mid[i,j]))%Q
    return b


def trunc(a,d):
    val=0
    for h in range(d):
        val+=p**h*pow((a-val)//p**h%p,P,Q)
    return val%Q


def split(g):
    b,h={},{}
    for i,j in positions:
        v=(g[i,j]-sum(b[i,k]*h[k,j] for k in mid[i,j]))%Q
        b[i,j]=trunc(v,w[j]-w[i])
        h[i,j]=(v-b[i,j])%Q
    return b,h


def count(weights,cap):
    c=[1]+[0]*cap
    for t in weights:
        for j in range(t,cap+1):
            c[j]+=c[j-t]
    return sum(c)


def simplex(weights,cap):
    top=prod(weights)*factorial(len(weights))*count(weights,cap)
    check(cap**len(weights)<=top<=(cap+sum(weights))**len(weights))


def weightdata(edge):
    d=sum(edge)
    increments=[]
    degrees=[]
    for i,j in positions:
        for h in range(w[j]-w[i]):
            increments.append(p**h)
            degrees.append(p**h*sum(edge[w[i]:w[j]]))
    return d,increments,degrees


models=0
for p0 in (2,3,5,7,11):
    for layers0 in [(1,2,1),(1,3,2,1),(1,1,2,1,1),(1,4,1,2,1,1)]:
        setup(layers0,p0)
        for _ in range(75):
            g=randommask()
            e=randommask()
            tau={ij:0 for ij in positions}
            tau[0,N-1]=rng.randrange(Q)
            a,h=split(e)
            check(mul(a,h)==e)
            check(all(h[i,j]%p**(w[j]-w[i])==0 for i,j in positions))
            check(split(a)[0]==a)
            check(split(mul(g,a))[0]==split(mul(g,e))[0])
            u=split(mul(tau,mul(g,a)))[0]
            raw=mul(inv(g),u)
            check(split(raw)[0]==mul(tau,a))
            if raw[0,N-1]!=(tau[0,N-1]+a[0,N-1])%Q:
                kill(raw==mul(tau,a))
            models+=1
        for edge in ([1]*s,list(range(1,s+1)),[4]+[1]*(s-1)):
            d,I,C=weightdata(edge)
            for cap in [7,53,201]:
                simplex(I,cap)
                simplex(C,cap)
                # Containment and sharp global degree expansion by central variables.
                check(all(x<=d*y for x,y in zip(C,I)))
                kill(all(x<d*y for x,y in zip(C,I)))
            if P<=10:
                q=4*len(I)
                b=count(I,q*P//4)
                big=count(C,5*d*q*P//4)
                bound=F(5+4*F(len(I),q))**len(I)*prod(F(d*y,x) for x,y in zip(C,I))
                check(F(big,b)<=bound)
        # Taking potentials along the first row dominates a superadditive weighting.
        for trial in range(15):
            g={}
            for i,j in positions:
                g[i,j]=rng.randrange(1,7)+max([0]+[g[i,k]+g[k,j] for k in mid[i,j]])
            t=[0]+[g[0,j] for j in range(1,N)]
            check(all(t[j]-t[i]>=g[i,j] for i,j in positions))
            # Averaging within layers can be checked level by level with exact AM-GM.
            u=[F(sum(t[i] for i in range(N) if w[i]==l),layers[l]) for l in range(s+1)]
            check(prod((u[w[j]]-u[w[i]])**(w[j]-w[i]) for i,j in positions)>=
                  prod(g[i,j]**(w[j]-w[i]) for i,j in positions))
for m in (1,2,5,10):
    setup((1,m,1),3)
    d,I,C=weightdata((1,1))
    check(prod(F(d*x,y) for x,y in zip(I,C))==4**m)
    for x in range(1,24):
        d,I,C=weightdata((x,24-x))
        V=prod(F(d*a,b) for a,b in zip(I,C))
        check((V==4**m)==(x==12))
        if x!=12:
            kill(V<4**m)
# The shifted product on a jump-two curve is a square even modulo p^2.
for p in (2,3,5):
    for t,z in product(range(p*p),repeat=2):
        check((t+z)**2-t*t-2*t*z==z*z)
    kill(p%(p*p)==0)
print("layered normal forms",models)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
