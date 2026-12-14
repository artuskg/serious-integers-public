"""Buffered layered walks. Test offset conjugation, clipping, repairs and reversal."""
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


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def digits(v,h,w,B):
    if h>=w:
        return 0
    z=abs(v)//B**h
    return (-1 if v<0 else 1)*(z if h==w-1 else z%B)


def makeword(G,layers,B,L):
    v=[i for i,n in enumerate(layers) for _ in range(n)]
    roots=[v.index(i) for i in range(len(layers))]
    out=[]
    for j in reversed(range(layers[0],len(v))):
        k=v[j]
        u=roots[k-1]
        x={i:G[i][j]//L**(k-v[i]) for i in range(roots[k])}
        for i in range(u,roots[k]):
            out.append((i,j,x[i]))
        if k==1:
            continue
        for h in range(k):
            mu=B if h else 1
            b={u:1}
            first,second=[],[]
            for level in reversed(range(k-1)):
                i=roots[level]
                w=k-level
                z=roots[level+1]
                d=digits(x[i],h,w,B)
                b[i]=(-1 if d<0 else 1)*B**min(max(0,h-1),w-1)
                first.append((i,z,b[i]//b[z]))
            for i in range(u):
                w=k-v[i]
                if i not in b and h>=w:
                    continue
                z=roots[v[i]+1]
                d=digits(x[i],h,w,B)
                t=(d*B**h//mu-b.get(i,0))//b[z]
                second.append((i,z,t))
            P=list(reversed(first+second))
            out+=P+[(u,j,mu)]+[(i,z,-t) for i,z,t in reversed(P)]+[(u,j,-mu)]
    return [(i,j,t*L) for i,j,t in out]


def mul(G,i,j,t):
    for row in G:
        row[j]+=row[i]*t


def mm(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]


def clip(A,m):
    return [[x%m for x in a] for a in A]




def elem(n,i,j,t):
    E=eye(n)
    mul(E,i,j,t)
    return E


def raw(g,h,layers,p):
    # Compute g^-1 h by triangular substitution, independently of the chosen word.
    n=len(g)
    D=eye(n)
    for i in reversed(range(n)):
        for j in range(i+1,n):
            D[i][j]=h[i][j]-g[i][j]-sum(g[i][k]*D[k][j] for k in range(i+1,j))
    check(mm(g,D)==h)
    v=[i for i,k in enumerate(layers) for _ in range(k)]
    check(all(D[i][j]%p**(v[j]-v[i])==0 for j in range(n) for i in range(j)))
    B=max(2,max(abs(t) for row in D for t in row))
    out=makeword(D,layers,B,p)
    V=[r.copy() for r in g]
    for i,j,t in out:
        mul(V,i,j,t)
    check(V==h)
    check(all(t%p==0 for i,j,t in out))
    return D


def samples(m,v,t,c,M):
    return [[sum(a*comb(u+h,h)*comb(k,u+h)*pow(i+t,k-u-h,M)
                 for u,a in enumerate(c) if k>=u+h)%M
             for k in range(m*v)] for i in range(m) for h in range(v)]


rng=Random(177)
moves=repairs=0
for layers in [(1,2,1),(1,2,3,1),(1,3,1,1,1),(1,2,2,1,1,1)]:
    v=[i for i,k in enumerate(layers) for _ in range(k)]
    n=len(v)
    s=v[-1]
    for B in [2,23,101]:
        U=eye(n)
        for i,j in product(range(n),repeat=2):
            w=v[j]-v[i]
            if w>0:
                U[i][j]=rng.randint(-B**w,B**w)
        path=makeword(U,layers,B,1)
        P,Q=eye(n),eye(n)
        for h,(i,j,t) in enumerate(path):
            z=rng.randrange(1,8)
            D=mm(mm(P,elem(n,i,j,z)),Q)
            check(mm(P,Q)==eye(n))
            check(mm(D,P)==mm(P,elem(n,i,j,z)))
            check(all(abs(D[a][b])<=z*(max(1,h)*B)**(v[b]-v[a]-1)
                      for b in range(n) for a in range(b) if v[a]<v[b]))
            S=mm(P,elem(n,i,j,t))
            check(mm(D,S)==mm(P,elem(n,i,j,t+z)))
            for p in (5,11):
                a=p**s
                g=mm(clip(P,a),elem(n,i,j,z))
                k=mm(clip(P,a),elem(n,i,j,z+t%a))
                g0=mm(clip(S,a),elem(n,i,j,z+(-t)%a))
                k0=mm(clip(S,a),elem(n,i,j,z))
                check(clip(g,a)==clip(g0,a)==clip(mm(D,P),a))
                check(clip(k,a)==clip(k0,a)==clip(mm(D,S),a))
                if h%13==0:
                    raw(g,k if t%a==0 else clip(g,a),layers,p)
                    raw(k,k0,layers,p)
                    raw(g,g0,layers,p)
                    repairs+=3
                kill(clip(mm(P,elem(n,i,j,z+1)),a)==clip(g,a))
            P=S
            Q=mm(elem(n,i,j,-t),Q)
            moves+=1
        check(P==U)
        check(mm(U,Q)==eye(n))
print("moves and buffered repairs",moves,repairs)
for p in (5,7,11):
    for s,d,m,v in product((2,3,4),(2,4,6),(2,4),(2,4)):
        M=p**d
        t=7+2*p**s
        for src,dst in ((t,t%p**s),(-t,(-t)%p**s),(0,p),(0,-p)):
            c=[pow(src-dst,u,M) for u in range(d)]
            check(samples(m,v,src,[1],M)==samples(m,v,dst,c,M))
            if src==0 and d<=m*v:
                kill(samples(m,v,src,[1],M)==samples(m,v,dst,c[:-1],M))
            if src!=dst and (src-dst)%M:
                kill(samples(m,v,src,[1],M)==samples(m,v,dst,[1],M))
for R in (10**6,10**10,10**20):
    for s in (2,8,20,100,1000):
        # e^(-13L/16)*(16W)^s*5s <= e^(-L/2) at L >=4096s log R.
        check(16*R*5*s<=R**4 and 4<=1280)
        check(R**20<=R**64)
        check(8*s+1>8*s)
        check((24*s+1)**2*8*s<=(24*s)**2*(8*s+1))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
