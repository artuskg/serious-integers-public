"""Layer tests for ordinary and clipped mask expansions."""

from itertools import product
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


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def mul(U,i,t):
    for row in U:
        row[i+1]+=t*row[i]


def signed_digit(v,h,w,B):
    if h>=w:
        return 0
    v0=abs(v)//(B**h)
    return (-1 if v<0 else 1)*(v0 if h==w-1 else v0%B)


def word(U,B,L):
    n=len(U)
    out=[]
    for k in range(n-1,0,-1):
        v=[U[i][k]//L**(k-i) for i in range(k)]
        for h in range(k):
            mu=1 if h==0 else B
            a=[signed_digit(t,h,k-i,B) for i,t in enumerate(v)]
            b=[(-1 if a[i]<0 else 1)*B**min(max(h-1,0),k-1-i)
               for i in range(k-1)]+[1]
            p=[b[i]//b[i+1] for i in range(k-1)]
            t=[(a[i]*B**h//mu-b[i])//b[i+1] for i in range(k-1)]
            P=list(reversed(list(enumerate(t))))+list(enumerate(p))
            out+=P+[(k-1,mu)]+[(i,-u) for i,u in reversed(P)]+[(k-1,-mu)]
        out.append((k-1,v[-1]))
    return [(i,t*L) for i,t in out]


def mm(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]


def clip(A,m):
    return [[x%m for x in a] for a in A]


def elem(n,i,t):
    E=eye(n)
    mul(E,i,t)
    return E


def same(A,B,m):
    return clip(A,m)==clip(B,m)


def masks(b):
    for x,z,y in product(range(-b,b+1),range(-b*b,b*b+1),range(-b,b+1)):
        yield [[1,x,z],[0,1,y],[0,0,1]]


def key(g):
    return g[0][1],g[0][2],g[1][2]


def closed_count(X,T):
    idx={key(v) for v in X}
    M=[key(mm(v,T)) for v in X]
    pairs=[g for g in M if g in idx]
    check(len(set(pairs))==len(pairs))
    missed=sorted(idx-set(pairs))
    out=[v if v in idx else missed.pop() for v in M]
    check(not missed and set(out)==idx)
    return len(M)-len(pairs)


rng=Random(135)
moves=matches=loss=0
for s in range(2,7):
    for B in [3,7,10**4]:
        for _ in range(4):
            n=s+1
            U=eye(n)
            for j in range(n):
                for i in range(j):
                    W=B**(j-i)
                    U[i][j]=rng.randrange(-W,W+1)
            P=eye(n)
            F=eye(n)
            G=eye(n)
            for pos,t in word(U,B,1):
                j=rng.randrange(1,5)
                D=mm(mm(F,elem(n,pos,j)),G)
                check(mm(F,G)==P)
                check(mm(D,F)==mm(F,elem(n,pos,j)))
                h=s*(4*s*s+3*s+2)//3
                check(all(abs(D[i][b])<=j*(h*B)**(b-i-1)
                          for b in range(1,n) for i in range(b)))
                # Offsets on the output edge coincide with those on the input.
                out=mm(F,elem(n,pos,t))
                check(mm(D,out)==mm(F,elem(n,pos,j+t)))
                for ell in (5,7):
                    z=ell**s
                    V=clip(F,z)
                    a=mm(V,elem(n,pos,j))
                    b=mm(V,elem(n,pos,j+t%z))
                    check(same(a,mm(D,F),z))
                    check(same(b,mm(D,out),z))
                    c=mm(clip(out,z),elem(n,pos,j+(-t)%z))
                    check(same(c,a,z))
                    kill(same(mm(V,elem(n,pos,j+1)),mm(D,F),z))
                    matches+=2
                if s==2 and B==3:
                    loss+=closed_count(list(masks(2)),D)
                F=out
                G=mm(elem(n,pos,-t),G)
                moves+=1
            check(F==U and mm(U,G)==P)
check(loss>0)
print("moves",moves,"matched residues",matches,"offset losses",loss)
# Actual last-step matching left-multiplies u by the original g.
counts=[0,0]
for b in [1,2]:
    X=list(masks(b+1))
    targets={key(u) for u in X}
    for g in masks(b):
        seen=set()
        previous=counts[0]
        for u in X:
            v=mm(g,u)
            if key(v) in targets:
                for ell in [3,5]:
                    check(same(mm(clip(g,ell**2),clip(u,ell**2)),v,ell**2))
                seen.add(key(v))
                counts[0]+=1
            else:
                counts[1]+=1
        check(len(seen)==counts[0]-previous)
check(min(counts)>0)
print("last step accepted and missed",counts)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
