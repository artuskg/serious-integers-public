"""Exact simultaneous row ranks and p-curvature in the length-two lift."""
from functools import lru_cache
from math import comb, isqrt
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


def add(f, i, v, p):
    v = (f.get(i, 0) + v) % p
    if v:
        f[i] = v
    elif i in f:
        del f[i]


def times(a, b, p):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            add(out, i+j, x*y, p)
    return out


def twist(p):
    # W=C_1, x=c-1, u=W-v+M(c) where M=-C_p(c-1,1).
    f = {}
    for i in range(p+1):
        t = (int(i == p) - int(i == 0) - comb(p, i)*(-1)**(p-i))
        check(t % p == 0)
        add(f, i, t//p, p)
    return f


def move(p, a, h, flat):
    f = {i: comb(a, i)*(-1)**(a-i) % p for i in range(a+1)}
    for _ in range(h):
        f = times(f, {} if flat else twist(p), p)
    return f


twist = lru_cache(None)(twist)
move = lru_cache(None)(move)


def allowed(p, d, l, invariant):
    if invariant:
        for j in range(d//(2*p)+1):
            for a in range(d-2*p*j+1):
                if l <= a+p*j <= d-l:
                    yield a, j, 0
    else:
        for i in range(l, d-l+1):
            for j in range(i//p+1):
                for k in range((d-i)//p+1):
                    yield i-p*j, j, k


def obstruction(p, l, invariant, flat, col):
    a, j, k = col
    out = {}
    for b in range(min(j+1, (l+p-1)//p)):
        for u in range(1 if invariant else j-b+1):
            factor = comb(j, b)*comb(j-b, u)*(-1)**u
            for t, coeff in move(p, a, j-b-u, flat).items():
                if t+p*b < l:
                    add(out, (t, b, k+u), coeff*factor, p)
    return out


def kernel(p, d, l, invariant=True, flat=False):
    basis = {}
    for col in allowed(p, d, l, invariant):
        f = obstruction(p, l, invariant, flat, col)
        while f:
            lead = max(f)
            if lead not in basis:
                s = pow(f[lead], -1, p)
                basis[lead] = {i: x*s % p for i, x in f.items()}
                break
            s = -f[lead]
            for i, x in basis[lead].items():
                add(f, i, x*s, p)
        else:
            return True
    return False


def optimum(p, d, inv):
    a, b = 0, d//2+1
    while b-a > 1:
        j = (a+b)//2
        if kernel(p, d, j, inv):
            a = j
        else:
            b = j
    return a


def dx(m, p, sign=-1):
    out = {}
    for (a, b, j), v in m.items():
        if a:
            add(out, (a-1, b, j), a*v, p)
        if j:
            add(out, (a+p-1, b+p, j-1), sign*j*v, p)
    return out


for p in (2, 3, 5, 7, 11):
    for a, b, j in product(range(2*p+1), range(3), range(1, p+2)):
        f = {(a, b, j): 1}
        for _ in range(p):
            f = dx(f, p)
        g = {}
        add(g, (a, b+p, j-1), j, p)
        check(f == g)
    kill(dx({(0, 0, 1): 1}, p, 0) == dx({(0, 0, 1): 1}, p))
    check(kernel(p, 2*p, p, flat=True))
    kill(kernel(p, 2*p, p))
    for d in range(1, 6*p+1):
        a = optimum(p, d, True)
        if d <= min(4*p+4, 35):
            check(optimum(p, d, False) == a)
        check(2*a <= d)
        check(6*max(0, 6*p*a-d)**2 <= (6*p*d)**2)
        if d % (2*p) == 0:
            kill(kernel(p, d, d//2))
            check(kernel(p, d, d//2, flat=True))
        if p == 5 and d == 30:
            print("p=5 D=30 optimal common order", a)
    for m in range(2, 61):
        h = (isqrt(1+8*m*m//3)-1)//2
        check(3*h*(h+1) <= 2*m*m < 3*(h+1)*(h+2))
        check(2*(m+1)*(p*m+1) > 3*p*h*(h+1))
        if m <= 5:
            check(kernel(p, 2*p*m, p*h))
    for a, b, e in product(range(8), range(7), range(1, 10)):
        check(e*a+p*(e-1)*b >= (e-1)*(a+p*b))
        if b:
            kill(e*a+p*(e-1)*b >= e*(a+p*b))
    for d in range(2*p, 48):
        w = 2*p
        n = w*(2*d+1)
        def count(t):
            return sum(t-w*i+1 for i in range(t//w+1))
        check(count(n)-count(n-w*d)-count(n-w*(d-1))+count(n-w*(2*d-1)) == w*d*(d-1))
witness = {(1, 1, 0): 1, (0, 1, 0): -1, (4, 0, 0): -1, (3, 0, 0): -1}
for altered in (False, True):
    residual = {}
    for col, t in witness.items():
        check(col in set(allowed(3, 7, 3, True)))
        if altered and col == (3, 0, 0):
            t = 1
        for pos, v in obstruction(3, 3, True, False, col).items():
            add(residual, pos, v*t, 3)
    if altered:
        kill(not residual)
    else:
        check(not residual)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
