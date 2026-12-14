"""Diagonal Witt addition, including carries, through twice the top weight."""

from collections import defaultdict
from functools import lru_cache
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


def rows(n,d,p,h):
    if not n:
        if not d:
            yield ()
        return
    for j in range(min(h,d)//p+1):
        for i in range(min(h,d)-p*j+1):
            for w in rows(n-1,d-p*j-i,p,h):
                yield ((i,j),)+w


def local(i,j,p,a,carry):
    # Lower variables x,t and upper variables y,u. Signed diagonal a.
    z={(0,0,0,0):1}
    C=[(r,0,p-r,0,-comb(p,r)//p*a**(p-r))
       for r in range(1,p)] if carry else []
    for step in range(i+j):
        v={}
        terms=([(1,0,0,0,1),(0,0,1,0,a)] if step<i else
               [(0,1,0,0,1),(0,0,0,1,a)]+C)
        for (x,y,t,u),w in z.items():
            for dx,dy,dt,du,c in terms:
                key=x+dx,y+dy,t+dt,u+du
                v[key]=(v.get(key,0)+w*c)%p
        z={key:c for key,c in v.items() if c}
    return z


local=lru_cache(None)(local)


def linear_image(b,A,p,carry=True):
    # A column of the coaction with nonconstant translation.
    v={((),0,0):1}
    for (i,j),a in zip(b,A):
        w=defaultdict(int)
        for (x,y,t,u),c in local(i,j,p,a,carry).items():
            for (m,r,s),z in v.items():
                w[m+((x,y),),r+t,s+u]+=z*c
        v={key:z%p for key,z in w.items() if z%p}
    return {k:v for k,v in v.items() if k[1] or k[2]}


def add_vector(basis,v,p):
    while v:
        x=min(v)
        if x not in basis:
            a=pow(v[x],-1,p)
            basis[x]={y:b*a%p for y,b in v.items()}
            return
        c=v[x]
        for y,b in basis[x].items():
            t=(v.get(y,0)-c*b)%p
            if t:
                v[y]=t
            elif y in v:
                del v[y]


columns=nontrivial=0
for p in [3,5,7]:
    for A in [(1,1,1,1),(1,-1,1,-1)]:
        quotient=[]
        h=2*p-1
        for d in range(2*p+1):
            mons=list(rows(len(A),d,p,h))
            basis={}
            for b in mons:
                v=linear_image(b,A,p)
                check(all(sum(i+p*j for i,j in m)+r+p*s==d for m,r,s in v))
                add_vector(basis,v,p)
                columns+=1
            quotient.append(len(mons)-len(basis))
            dims=sum(c*((d-e)//p+1) for e,c in enumerate(quotient))
            check(dims==len(mons))
            if d>h:
                nontrivial+=1
                check(len(mons)<len(list(rows(len(A),d,p,d))))
        sample=((0,1),(0,0),(0,0),(0,0))
        kill(linear_image(sample,A,p,False)==linear_image(sample,A,p))
print("Witt columns",columns,"degrees above the channel cap",nontrivial)
# Check exact coupled digit capacities in other lengths.
sizes=0
for s,q,p in product(range(1,7),range(2,8),[11,13,17,19]):
    P=p**(s-1)
    h=(q+s-1)*P-sum(p**j for j in range(s))
    low=sum((p-1)*p**(j+l) for j in range(s) for l in range(s-1-j))
    check(h==(q-1)*P+low)
    check(h<=(q+s-2)*P)
    kill(h-1>=(q-1)*P+low)
    sizes+=1
print("digit budgets",sizes)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
