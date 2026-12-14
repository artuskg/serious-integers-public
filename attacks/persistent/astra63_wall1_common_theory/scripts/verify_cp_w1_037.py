"""Mixed Taylor horizontality, cyclic colour turns and packet rank."""
from itertools import product
from math import comb, prod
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


def idx(r, s):
    return [u for u in product(range(s), repeat=r) if sum(u)<s]


def add(x, y):
    return tuple(a+b for a,b in zip(x,y))


def weight(a, b, x):
    if any(i<j for i,j in zip(a,b)):
        return 0
    return prod(comb(i,j)*t**(i-j) for i,j,t in zip(a,b,x))


for r in range(1,4):
    for s in range(2,6):
        rows = idx(r,s)
        zero = (0,)*r
        check(len(rows) == comb(r+s-1,r))
        t = tuple(range(1,r+1))
        z = tuple(3-2*i for i in range(r))
        for a,b in product(rows,repeat=2):
            check(sum(weight(a,h,t)*weight(h,b,z) for h in rows)
                  == weight(a,b,add(t,z)))
            check(weight(a,b,z) == 0 or a == b or sum(a)>sum(b))
        for a in idx(r,s+3):
            for b in rows:
                tail = {}
                for h in rows:
                    j = sum(h)-sum(b)
                    tail[j] = tail.get(j,0)+weight(a,h,t)*weight(h,b,z)
                for v in range(1,s+1):
                    terms = sum(weight(a,h,t)*weight(h,b,z)
                                for h in idx(r,s+3) if sum(h)-sum(b)==v-1)
                    if v <= s-sum(b):
                        check(terms == tail.get(v-1,0))



# f(X,W) = (6X-X^3) W (2-4W) at (sqrt(2),1/4).
rng = Random(3801)
p = 97
z = next(k for k in range(1,p) if k*k%p==2)
roots = list(product(*[[x for x in range(1,p) if pow(x,m,p)==1]
                       for m in (4,3)]))
check(len(roots)==12)
f = {(1,1):12,(1,2):-24,(3,1):-2,(3,2):4}
slots = idx(2,2)


def paint(colours,t):
    return [sum(colours[j]*c*weight(a,b,t)*pow(h[0],-a[0],p)*pow(h[1],-a[1],p)
                for j,h in enumerate(roots) for a,c in f.items())%p for b in slots]


for index,(x,y) in enumerate(roots):
    t = z*x,y*pow(4,-1,p)
    for turn in range(9):
        cc = [rng.randrange(9) for _ in roots]
        cc[index] = turn
        old = paint(cc,t)
        cc[index] = (cc[index]+1)%9
        after = paint(cc,t)
        diff = [(b-a)%p for a,b in zip(old,after)]
        check(diff == [((1 if turn<8 else -8)*z)%p,0,0])
        if turn == 8:
            kill(diff[0] == z)
    for other,h in enumerate(roots):
        if other == index:
            continue
        aa = [int(j==other) for j in range(len(roots))]
        if h[0] != x and h[1]==y and h[0]+x!=p:
            kill(paint(aa,t)==[z,0,0])
check(comb(32,5)==2**5*7*29*31)


# Osculating packets in a separate small-prime model of one cyclic leg.
def inverse(a):
    k = len(a)
    b = [row+[int(i==j) for j in range(k)] for i,row in enumerate(a)]
    for i in range(k):
        j = next(t for t in range(i,k) if b[t][i]%p)
        b[i],b[j] = b[j],b[i]
        d = pow(b[i][i],-1,p)
        b[i] = [x*d%p for x in b[i]]
        for j in range(k):
            if i != j and b[j][i]:
                b[j] = [(x-b[j][i]*y)%p for x,y in zip(b[j],b[i])]
    return [row[k:] for row in b]


def rank(rows):
    basis = {}
    for w in rows:
        for k in sorted(basis):
            if w[k]:
                w = [(a-w[k]*b)%p for a,b in zip(w,basis[k])]
        if any(w):
            k = next(i for i,a in enumerate(w) if a)
            d = pow(w[k],-1,p)
            basis[k] = [x*d%p for x in w]
    return len(basis)


def card(nodes, v):
    return [[comb(j,i)*pow(x,j,p)%p for j in range(v*len(nodes))]
            for x in nodes for i in range(v)]


def packet(t,u):
    return [[sum(comb(a,i)*comb(i,j)*(-1)**(i-j)
                 for i in range(j,u))*pow(t,a-j,p)%p
             for j in range(u)] for a in range(u,2*u)]


for m, v, u in ((12,2,5),(16,2,7),(24,2,8),(24,3,9)):
    base = [x for x in range(1,p) if pow(x,m,p)==1]
    dest = [3*x%p for x in base]
    left = inverse(card(base,v))
    trans = [[sum(i*j for i,j in zip(a,b))%p for b in zip(*left)]
             for a in card(dest,v)]
    check(rank([w[:] for w in trans]) == m*v)
    f = [packet(x,u) for x in base]
    g = [packet(x,u) for x in dest]
    def discrepancy(r):
        for i,row in enumerate(r):
            for a in range(u):
                yield [(f[j//v][a][b]-g[i//v][a][b])*val%p
                       for j,val in enumerate(row) for b in range(u)]
    reserved = (2*u-1+v-1)//v
    bound = reserved*v*u + 2*(v-1)*m*v
    check(rank(discrepancy(trans)) <= bound)
    identity = [[int(i==j) for j in range(m*v)] for i in range(m*v)]
    kill(rank(discrepancy(identity)) <= bound)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
