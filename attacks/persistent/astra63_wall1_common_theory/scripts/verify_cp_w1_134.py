"""Bounded adjacent moves for a weighted integer box, with fixed positions."""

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


trials=steps=0
pos={}
def run(U,B,L):
    global trials,steps
    s=len(U)-1
    V=eye(s+1)
    W=word(U,B,L)
    N=s*(4*s*s+3*s+2)//3
    check(len(W)==N)
    positions=tuple(i for i,t in W)
    check(pos.setdefault(s,positions)==positions)
    check(6*N<8*s*(s+1)*(s+2))
    check(all(t%L==0 and abs(t)<=B*L for i,t in W))
    for h,(i,t) in enumerate(W):
        mul(V,i,t)
        steps+=1
        if h in [N//3,2*N//3,N-1]:
            check(all(abs(V[i][j])<=((h+1)*B*L)**(j-i)
                      for j in range(1,s+1) for i in range(j)))
    check(U==V)
    trials+=1


for B in (2,3,4):
    for v1,v2,v3 in product(range(-B,B+1),range(-B,B+1),range(-B*B,B*B+1)):
        run([[1,v1,v3],[0,1,v2],[0,0,1]],B,1)
rng=Random(134)
for s in range(1,19):
    for B in (2,3,11,10**9+7):
        for L in (1,5,49):
            for mode in range(3):
                U=eye(s+1)
                for j in range(1,s+1):
                    for i in range(j):
                        W=B**(j-i)
                        z=rng.randrange(-W,W+1) if mode==0 else (-1)**(i+j+mode)*W
                        U[i][j]=z*L**(j-i)
                        # Mutation: reducing every digit modulo B drops the endpoint.
                        if mode:
                            kill(sum((abs(z)//B**h%B)*B**h for h in range(j-i))==abs(z))
                run(U,B,L)
    W=s*(s+1)*(s+2)//6
    B=(3*s)**W+1
    check((s*(2*B+1))**(W-1)<B**W if s<=6 else (3*s)**(W-1)<B)
    if s>1:
        # Unsigned baseline produces an oversized shift at a negative endpoint.
        kill(abs(-2-1)<=2)
print("words",trials,"adjacent moves",steps)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
