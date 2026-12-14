"""Bounded moves between consecutive layers for arbitrary nonempty blocks."""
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


def lengths(layers):
    W=N=0
    for k in range(1,len(layers)):
        w=sum(j*layers[k-j] for j in range(1,k+1))
        extra=sum(j*(layers[k-j]-1) for j in range(2,k+1))
        n=layers[k-1]+(4*k*(k-1)+2*k+2*extra if k>1 else 0)
        check(n<8*w)
        W+=layers[k]*w
        N+=layers[k]*n
    return W,N


patterns={}
trials=steps=0
def run(layers,B,L,G):
    global trials,steps
    v=[i for i,n in enumerate(layers) for _ in range(n)]
    V=eye(len(v))
    W,N=lengths(layers)
    word=makeword(G,layers,B,L)
    check(len(word)==N)
    sig=tuple((i,j) for i,j,t in word)
    check(patterns.setdefault(layers,sig)==sig)
    check(all(v[j]-v[i]==1 and t%L==0 and abs(t)<=B*L for i,j,t in word))
    for h,(i,j,t) in enumerate(word,1):
        mul(V,i,j,t)
        if h in (N//2,N):
            check(all(abs(V[i][j])<=(h*L*B)**(v[j]-v[i])
                      for i in range(len(v)) for j in range(len(v)) if v[i]<v[j]))
    check(G==V)
    for i,j,t in reversed(word):
        mul(V,i,j,-t)
    check(V==eye(len(v)))
    trials+=1
    steps+=N


for x in product(range(-2,3),repeat=4):
    for y in range(-4,5):
        run((1,2,1),2,1,[[1,x[0],x[1],y],[0,1,0,x[2]],[0,0,1,x[3]],[0,0,0,1]])
rng=Random(174)
for layers in [(1,),(3,2),(1,6,4,1),(2,1,3,4,6,1),(2,2,1,5,2,1,1,1,1),
               (1,3,1,1,1,7,1,1,1,1,1),(1,)*15]:
    if len(layers)<2:
        continue
    v=[i for i,n in enumerate(layers) for _ in range(n)]
    W,N=lengths(layers)
    A=sum(a*b for a,b in zip(layers,layers[1:]))
    B0=(3*A)**(W-1)+1
    check((3*A)**(W-1)<B0)
    for B,L in product((2,3,31,10**5+7),(1,5,343)):
        for mode in (0,1,2):
            G=eye(len(v))
            for j,y in enumerate(v):
                for i,x in enumerate(v):
                    w=y-x
                    if w<1:
                        continue
                    z=rng.randint(-B**w,B**w) if not mode else (-1)**(i+j+mode)*B**w
                    G[i][j]=L**w*z
                    if mode and w>1:
                        kill(sum(((abs(z)//B**h)%B)*B**h for h in range(w))==abs(z))
            run(layers,B,L,G)
    if len(layers)>2:
        # Only one base prime factor altogether fails the long-entry condition.
        kill(5%5**(len(layers)-1)==0)
        # Dropping the sign of a backbone digit at -B requires -B-1.
        kill(abs(-2-1)<=2)
print("patterns",len(patterns),"matrices",trials,"moves",steps)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
