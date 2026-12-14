"""Adjacent integer moves with exact congruence depth and buffered endpoints."""

from random import Random
from itertools import product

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


def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]


def elementary(n,i,t):
    U = eye(n)
    U[i][i+1] = t
    return U


def mulright(U,i,t):
    for row in U:
        row[i+1] += t*row[i]


def adjacent(U,L):
    n = len(U)
    word = []
    for j in range(n-1,0,-1):
        v = [U[i][j]//(L**(j-i)) for i in range(j)]
        W = ([(i,v[i]-1) for i in reversed(range(j-1))]+
             [(i,1) for i in range(j-1)])
        word += W+[(j-1,1)]+[(i,-t) for i,t in reversed(W)]+[(j-1,v[-1]-1)]
    return [(i,t*L) for i,t in word]


def sup(U):
    return max(abs(t) for row in U for t in row)


def filtered(U,L):
    return all(U[i][j]%L**(j-i)==0 for j in range(len(U)) for i in range(j))


rng = Random(132)
words = steps = 0
for s in range(1,21):
    n = s+1
    for L in (2,3,7,25,11**3):
        for j0 in range(6):
            U = eye(n)
            g = eye(n)
            for j in range(n):
                for i in range(j):
                    U[i][j] = rng.randrange(-10000,10001)*L**(j-i)
                    g[i][j] = rng.randrange(-10000,10001)
            word = adjacent(U,L)
            check(len(word)==2*s*s)
            R = eye(n)
            maxshift = 0
            N = len(word)
            for h,(i,t) in enumerate(word):
                check(t%L==0)
                check(abs(t)<=sup(U)+L)
                mulright(R,i,t)
                steps += 1
                maxshift = max(maxshift,abs(t))
            check(filtered(R,L))
            check(R==U)
            check(mm(g,R)==mm(g,U))
            check(sup(R)<=(1+N*maxshift)**s)
            U[0][-1] += L**(s-1)
            kill(filtered(U,L))
            words += 1
print("words",words,"steps",steps)
# In three-by-three coordinates multiply buffered unipotent elements.
def prod(x,y):
    a,b,c = x
    A,B,C = y
    return a+A,b+B,c+C+a*B


def inv(x):
    a,b,c = x
    return -a,-b,a*b-c


matched = missed = 0
for Q in (3,5,8):
    nodes = set(product(range(-Q,Q+1),range(-Q,Q+1),range(-Q*Q,Q*Q+1)))
    for u in [(1,0,2),(0,1,-1),(3,-2,1)]:
        for a,b in [(1,0),(0,1)]:
            for j in (1,2,3):
                step = (a*j,b*j,0)
                d = (5*a,5*b,0)
                change = prod(prod(u,step),inv(u))
                seen = set()
                for g in nodes:
                    w = prod(g,change)
                    if w not in nodes:
                        missed += 1
                        continue
                    matched += 1
                    seen.add(w)
                    check(prod(w,u)==prod(prod(g,u),step))
                    check(prod(prod(w,u),d)==prod(prod(prod(g,u),d),step))
                check(len(seen)<=len(nodes))
                kill(len(seen)==len(nodes))
check(matched>0 and missed>0)
print("buffer matches",matched,"boundary losses",missed)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
