"""Exact local canonical losses, including the dyadic midpoint and contact folding."""
from fractions import Fraction as Q
from math import comb, gcd, prod
from sympy import symbols, expand, factorint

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


def contact(X, V, a, b, p, e):
    r = 0 if a*b % p == 0 else a
    return min(vp(X-r*V, p), e)


def loss(t, e, p):
    base = Q(t*(2*e-t), 4*e)
    if p != 2:
        return base
    if e <= 4:
        if (e, t) == (2, 1):
            return Q(5, 8)
        return min(Q(t, 2), Q(e, 4))
    E = e-4
    r = min(E, max(0, t-2))
    return Q(min(t, 2), 2)+Q(r*(2*E-r), 4*E)


def step(t, e, p):
    if not t:
        return (0, 0)
    if p != 2:
        return (2*t, 2*min(t, e-t))
    if t == e:
        return (2*e, 0)
    if 2*t == e:
        return (2*t+2, e)
    d = min(4*t, 2*e)
    w = min(d, 2*t+2)
    return (w, min(e, d-w))


def dup(X, V, a, b):
    return (X*X+a*b*V*V)**2, 4*X*V*(X-a*V)*(X+b*V)


def vp(m, p):
    if m == 0:
        return 10**7
    v = 0
    while m % p == 0:
        m //= p
        v += 1
    return v



for p in (2, 3, 5, 7, 11):
    for e in range(1, 81):
        for t in range(e+1):
            w, r = step(t, e, p)
            L = loss(t, e, p)
            check(8*L == w+2*loss(r, e, p))
            check(L >= 0 and 0 <= r <= e)
            check(w % 2 == 0)
            diff = L-loss(t, e, 3)
            check(0 <= diff <= Q(1, 4))
            if r:
                kill(8*L == w+loss(r, e, p))
            if diff:
                kill(8*loss(t, e, 3) == w+2*loss(r, e, p))
            if p == 2 and e > 4:
                E = e-4
                u = min(E, max(t-2, 0))
                check(min(E, max(r-2, 0)) == 2*min(u, E-u))
check(loss(1, 2, 2) == Q(5, 8) and loss(1, 2, 3) == Q(3, 8))
kill(loss(1, 2, 2) == Q(1, 2))
check(loss(2, 4, 2)-loss(2, 4, 3) == Q(1, 4))

# Test actual integer recurrences before and after translation, including
# rational abscissae equal to a branch point or infinity.
count = 0
for p in (2, 3, 5, 7):
    for e in range(1, 15):
        for a, b, r0 in ((p**e, 1, 0), (1, p**e, 0), (p**e-1, 1, p**e-1)):
            for t in range(e+3):
                for V in (1, p+1, p**2+1):
                    for w0 in (1, p-1, p+1, p*p-1, -1):
                        X = r0*V+p**t*w0
                        f, g = dup(X, V, a, b)
                        w = min(vp(f, p), vp(g, p))
                        tt = contact(f//p**w, g//p**w, a, b, p, e)
                        check((w, tt) == step(min(t, e), e, p))
                        count += 1
            for X, V in ((r0, 1), (a, 1), (-b, 1), (1, 0), (1, p)):
                f, g = dup(X, V, a, b)
                w = min(vp(f, p), vp(g, p))
                tt = contact(f//p**w, g//p**w, a, b, p, e)
                check((w, tt) == step(contact(X, V, a, b, p, e), e, p))
                count += 1
print(f"{count} exact local duplication tests")
X, V, a, b = symbols("X V a b")
f, g = dup(X, V, a, b)
check(expand(f-a*g-((X-a*V)**2-a*(a+b)*V**2)**2) == 0)
check(expand(f+b*g-((X+b*V)**2-b*(a+b)*V**2)**2) == 0)
kill(expand(f-a*g-((X-a*V)**2+a*(a+b)*V**2)**2) == 0)
for a in range(1, 29):
    for b in range(1, a+1):
        if gcd(a, b) != 1:
            continue
        E = factorint(a*b*(a+b))
        for V in range(1, 8):
            for h in range(23):
                X = a*V+h
                if gcd(X, V) != 1:
                    continue
                f, g = dup(X, V, a, b)
                G = gcd(f, g)
                T = {p: contact(X, V, a, b, p, e) for p, e in E.items()}
                check(G == prod(p**step(T[p], e, p)[0] for p, e in E.items()))
                check(prod(p**T[p] for p in E) == gcd(X, a*b)*gcd(X-a*V, a+b))
                if h == 0:
                    check(all(loss(T[p], e, p) == Q(vp(a*(a+b), p), 4)
                              for p, e in E.items()))
                if G > 1:
                    kill(G == prod(p**(2*T[p]+int(p == 2)) for p in E))
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, k) % p == 0 for k in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
