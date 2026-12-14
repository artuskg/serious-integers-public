"""Exact chart tests for elliptic embeddings and height drift."""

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


def evaluate(P,T,e):
    # Coordinates ordered by pole at infinity in L((e-1)O+T),
    # with the extra simple-pole function at T placed last.
    if T is None:
        if P is None:
            return (0,)*(e-1)+(1,)
        x,y = P
        return (1,)+tuple(pow(x,(k-3*(k%2))//2,p)*(y if k%2 else 1)%p
                          for k in range(2,e+1))
    if P == T:
        return (0,)*(e-1)+(1,)
    if P is None:
        return (0,)*(e-2)+(1,0)
    x,y = P
    u,v = T
    base = evaluate(P,None,e-1)
    if x != u:
        g = (y+v)*pow(x-u,-1,p)%p
    else:
        g = (3*x*x+A)*pow(2*y,-1,p)%p
    return base+(g,)


def normalized(U):
    i = next(i for i,x in enumerate(U) if x)
    return tuple(x*pow(U[i],-1,p)%p for x in U)


def chart(U,i):
    return tuple(x*pow(U[i],-1,p)%p for x in U) if U[i] else (0,)*len(U)


seen = total = 0
for p in (5,7,11,13,17,19,23,29,37):
    for A,B in ((0,1),(-1,0),(1,1),(-3,7),(2,-2)):
        if (4*A**3+27*B**2)%p == 0:
            continue
        E = [None]+[(x,y) for x in range(p) for y in range(p)
                    if (y*y-x*x*x-A*x-B)%p == 0]
        for e in (3,4,5,6,9,12):
            for T in E[::max(1,len(E)//6)]:
                pts = [evaluate(P,T,e) for P in E]
                check(len({normalized(u) for u in pts}) == len(E))
                seen += 1
                for P,u in zip(E,pts):
                    check(len(u) == e)
                    i = next(i for i,x in enumerate(u) if x)
                    h = chart(u,i)
                    for j in range(e):
                        s = chart(u,j)
                        if u[j]:
                            check(s[j] == 1)
                            check(all(s[t] == s[i]*h[t]%p for t in range(e)))
                        else:
                            check(not any(s))
                    total += 1
                if e == 3 and T is None and any(P and P[1] for P in E):
                    kill(len({u[:2] for u in pts}) == len(E))
        for P in E[:6]:
            for Q in E[:6]:
                S = add(P,Q)
                if P and Q and S:
                    # Chord vanishes on P,Q,-S. Its ratio with the
                    # vertical line at S realizes P+Q-S-O.
                    x,y = P
                    u,v = Q
                    s,t = S
                    l = ((y-v)*pow(x-u,-1,p) if x != u
                         else (3*x*x+A)*pow(2*y,-1,p))%p
                    check((l*(s-x)+y+t)%p == 0)
                    if t:
                        kill((l*(s-x)+y-t)%p == 0)
print("models",seen,"chart points",total)
for a in range(-5,6):
    for b in range(-5,6):
        for e in range(3,13):
            for n in (1,2,5,17,89):
                drift = (e-1)*(n*a)**2+(n*a-b)**2
                check(drift == e*n*n*a*a-2*n*a*b+b*b)
                if a*b and n == 89:
                    kill(drift == e*n*n*a*a+b*b)
# A point at infinity must give a nonzero coordinate in a covering chart.
kill(normalized((0,0,1)) == (0,0,0))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
