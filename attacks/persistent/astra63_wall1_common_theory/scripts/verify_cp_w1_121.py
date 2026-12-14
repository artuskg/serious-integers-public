"""Degree budgets, graph translates and simultaneous abscissa ranks."""

from math import gcd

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


def add(P,Q):
    if not P:
        return Q
    if not Q:
        return P
    x,y = P
    X,Y = Q
    if x == X and (y+Y)%p == 0:
        return None
    lam = ((Y-y)*pow(X-x,-1,p) if X != x else (3*x*x+A)*pow(2*y,-1,p))%p
    v = (lam**2-x-X)%p
    return v,(lam*(x-v)-y)%p



def powers(Q, m):
    if Q is None:
        return [0]*m+[1]
    return [pow(Q[0], j, p) for j in range(m+1)]


def rank(rows, m):
    pivots = {}
    for U, V in rows:
        row = [x*y%p for x in powers(U,m) for y in powers(V,m)]
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                c = pow(row[i], -1, p)
                pivots[i] = [c*t%p for t in row]
                break
            c = row[i]
            row = [(x-c*y)%p for x,y in zip(row,pivots[i])]
        if len(pivots) == (m+1)**2:
            break
    return len(pivots)


graphs = deficient = shifted = 0
for p,A,B,y,n in [(2017,3,225,15,1980),(3001,7,289,17,2970)]:
    P = (0,y)
    check((y*y-B)%p == 0 and (4*A**3+27*B**2)%p != 0)
    orbit = [None]
    for t in range(n):
        orbit.append(add(orbit[-1],P))
    check(orbit[-1] is None and len(set(orbit[:n])) == n)
    for m in range(1,8):
        N = 8*m*m+4*m+1
        for s in (1,2,3,5,6):
            for a in (1,2,3,4):
                u = a+n//s
                if n//gcd(n,u) <= 8*m*m:
                    continue
                rows = [(orbit[i%n],orbit[(i*u)%n]) for i in range(1,N+1)]
                defect = (m+1)**2-rank(rows,m)
                graphs += 1
                expected = max(0,m+1-s*a*a)*max(0,m+1-s)
                check(defect == expected)
                if defect:
                    deficient += 1
                    check(s <= m and (s*a)**2 <= m*m)
                    check((u*s-a*s)%n == 0)
                    if s > 1:
                        shifted += 1
                        kill((u-a)%n == 0)
                        kill(defect == m*max(0,m+1-a*a))
                if m == 1 and a == 2 and s == 1:
                    check(rank(rows[:3],1) == 3)
                    kill(u%n in (1,n-1))
                    kill(rank(rows,1) < 4)
check(shifted > 0 and deficient < graphs)
print("graphs",graphs,"deficient",deficient,"translated deficient",shifted)
for m in range(1,151):
    N = 8*m*m+4*m+1
    check(N-4*m == 8*m*m+1)
    kill(N-1-4*m > 8*m*m)
    for s in range(1,4*m+1):
        v = 2*m//s
        check(2*m*(v+v)*s <= 8*m*m)
        if s <= m:
            a = m//s
            b = max(1,a-1)
            check(s*s*a*b <= m*m and s*a <= m)
            if s == 1:
                kill((2*v)*(2*v) <= m*m)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
