"""Central translations on Taylor rows over Z[sqrt(2)]."""

from itertools import product
from math import comb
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


def plus(*a):
    return sum(t[0] for t in a),sum(t[1] for t in a)


def mul(x,y):
    return x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0]


def scale(k,v):
    return (k*v[0],k*v[1])


def power(x,k):
    v = (1,0)
    for _ in range(k):
        v = mul(v,x)
    return v


def flat(a,b,s):
    # Through order s-1 at sqrt(2), this polynomial has constant
    # jet a+b*8^(s-1)*sqrt(2) by the inverse square-root expansion.
    F = [0]*(2*s)
    F[0] = a
    for r in range(s):
        t = b*8**(s-1-r)*comb(2*r,r)*(-1)**r
        for l in range(r+1):
            F[1+2*l] += t*comb(r,l)*(-2)**(r-l)
    return F


def row(F,c,t,s):
    V = [(0,0)]*s
    for i,z in enumerate(c):
        X = plus(t,(-i,0))
        for k in range(s):
            V[k] = plus(V[k],*(scale(z*F[l]*comb(l,k),power(X,l-k))
                                for l in range(k,len(F))))
    return V


def tr(v,t):
    return [plus(*(scale(comb(k,j),mul(v[k],power(t,k-j)))
                   for k in range(j,len(v)))) for j in range(len(v))]


rng = Random(130)
colours = matched = wraps = 0
for s in range(2,6):
    D = 8**(s-1)
    for p in (2,3,5,7,17):
        z = p**s
        a,b = 10**45+29,10**42+31
        F = flat(a,b,s)
        G = flat(a%z,b%z,s)
        for m in (2,3,7):
            for _ in range(10):
                c = [rng.randrange(5) for i in range(m)]
                for j in range(m):
                    d = c[:]
                    d[j] = (d[j]+1)%5
                    X = (j,1)
                    V = row(F,c,X,s)
                    W = row(F,d,X,s)
                    diff = [plus(t,scale(-1,u)) for t,u in zip(W,V)]
                    if c[j]<4:
                        check(diff == [(a,b*D)]+[(0,0)]*(s-1))
                        matched += 1
                    else:
                        kill(diff == [(a,b*D)]+[(0,0)]*(s-1))
                        check(diff[0] == (-4*a,-4*b*D))
                        wraps += 1
                    v = row(F,c,(j,0),s)
                    u = row(G,c,(j,0),s)
                    check(all(l[1]==r[1]==0 and (l[0]-r[0])%z==0
                              for l,r in zip(u,v)))
                    # At the unshifted nodes a lift discarded modulo
                    # p^s gives exactly integral differences.
                    tv = tr(v,(z,0))
                    zz = row(F,c,(j+z,0),s)
                    check(all((l[0]-r[0])%z**(s-k)==0
                              for k,(l,r) in enumerate(zip(tv,zz))))
                    check(tr(tr(V,(1,1)),(2,-1)) == tr(V,(3,0)))
                    colours += 1
                    if m==2 and j==0:
                        kill(row([a,b*D],[1],(0,1),s) == [(a,b*D)]+[(0,0)]*(s-1))
check(wraps and matched)
print("colour tests",colours,"matched",matched,"wraps",wraps)
# Direct counts for right multiplication in a three-by-three integer box.
for N in range(2,11):
    for a,b,c in [(1,0,0),(-1,1,0),(0,2,-2),(0,0,1)]:
        n = good = 0
        seen = set()
        for x,y,t in product(range(-N,N+1),range(-N,N+1),range(-N*N,N*N+1)):
            z = x+a,y+b,t+c+x*b
            n += 1
            if abs(z[0])<=N and abs(z[1])<=N and abs(z[2])<=N*N:
                seen.add(z)
                good += 1
        check(len(seen)==good)
        check((n-good)*N <= 3*3*3*max(abs(a),abs(b),abs(c))*n)
        if a or b or c:
            kill(good==n)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
