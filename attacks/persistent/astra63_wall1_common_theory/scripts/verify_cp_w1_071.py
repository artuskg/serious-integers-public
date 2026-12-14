"""Mixed tower budgets, subshapes and horizontal shifts in an ordinary polynomial chart."""
from fractions import Fraction as Q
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


def ceilroot(a, k):
    lo, hi = 0, 1 << ((a.bit_length()+k-1)//k)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**k < a:
            lo = mid
        else:
            hi = mid
    return hi


def log2ceil(a):
    return (a-1).bit_length()


def stages(kind, e, m, r):
    if kind == 0:
        return 1+log2ceil(m)
    if kind == 1:
        return 1+log2ceil(2*e)
    return ceilroot(e, 2*r)


for r in range(1, 9):
    for x in list(range(1, 18))+[10**5, 2**93+3]:
        for e in (x**(2*r), x**(2*r)+1, (x+1)**(2*r)-1):
            w = ceilroot(e, 2*r)
            check((w-1)**(2*r) < e <= w**(2*r))
            check(ceilroot(e, r) <= w*w)
            if e > x**(2*r):
                kill(ceilroot(e, r) <= x*x)
    for s in range(2, 8):
        M = max(2*s*(s-1), comb(r+s, r+1))
        n = 1+(s-1)*M
        check(n >= s*(2*s-2) and n >= comb(r+s, r+1))
        for w in range(2, s+1):
            a = 2*w*(w-1)
            b = comb(r+w, r+1)
            structured = [max(1, w-h-c) for h in range(w) for c in range(2*w-2)]
            ordinary = [j for j in range(1, w+1) for _ in range(comb(w-j+r, r))]
            check(len(structured) == a and len(ordinary) == b)
            for shape in (structured, ordinary):
                check(min(shape) >= 1 and max(shape) == w and shape.count(w) == 1)
                check(all(shape.count(j) <= M for j in range(1, w)))
                local = len(shape)
                check(Q(local**3, 1)/Q(local**3, 4*n**3) == 4*n**3)
                if n != local:
                    kill(4*local**3 == 4*n**3)
                # In a top-weighted box, upper row costs J exactly once.
                for i in range(min(6, local)):
                    for j in range(i+1, min(7, local+1)):
                        for k in range(j+1, min(8, local+1)):
                            L = 500
                            J = 10**30
                            width = lambda a, b: (b-a)*L+J*(a == 0)
                            check(width(i, j)+width(j, k) == width(i, k))
                            if i == 0:
                                kill(width(i, j)+width(j, k) <= (k-i)*L)

rng = Random(710159)
for length in (0, 1, 3, 7, 20, 65):
    for _ in range(120):
        r = rng.randrange(1, 13)
        degrees = [rng.randrange(2, 5000) for _ in range(length)]
        tags = [rng.randrange(3) for _ in degrees]
        # Multipliers divide the successive root of unity quotients.
        roots = [2]
        exponents = []
        for e in degrees:
            v = rng.randint(1, 3)
            roots.append(roots[-1]*v)
            exponents.append(e*v)
        d = prod(degrees)
        check(roots[-1] <= 2*d**2)
        check(prod(m for m, t in zip(exponents, tags) if t == 0) <= d**3)
        weights = [stages(t, e, m, r) for t, e, m in zip(tags, degrees, exponents)]
        W = 1+sum(weights)
        eps = Q(1, 10**17)
        n = 20
        cap = eps/(1000*(n+1)**3)
        eta = [cap*w/W for w in weights]
        check(8*(n+1)**3*sum(eta) <= eps/100)
        check(W <= 1+6*log2ceil(d)+sum(w for w, t in zip(weights, tags) if t == 2))
        check(sum(Q(w*w, 1)/h for w, h in zip(weights, eta)) == W*(W-1)/cap)
        H = 1+log2ceil(d)
        J = rng.getrandbits(350)
        R = J+100*H
        c = 16*(n+1)*4**(n-1)
        margins = [4*c*w*w*H for w in weights]
        start = R+sum(margins)
        check(start <= R+4*c*W*W*H)
        check(start-sum(margins) >= J+100*H)
        if length:
            kill(start-sum(margins)-1 >= J+100*H)
        if length > 1 and max(weights) > min(weights):
            uniform = Q(length, 1)*sum(w*w for w in weights)
            check(uniform > (W-1)**2)
            kill(uniform <= (W-1)**2)
        ordinary = [e for e, t in zip(degrees, tags) if t == 2]
        if ordinary:
            check(sum(ceilroot(e, 2*r) for e in ordinary)
                  <= 2*len(ordinary)+ceilroot(prod(ordinary), 2*r)-1)

kill(2*(ceilroot(2, 4)-1) <= ceilroot(4, 4)-1)

# Local coefficient growth and reversed ordinary jets. For real sqrt(2),
# Q=6X-X^3, P=4 and Q/P has constant order-two jet at sqrt(2).
def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def mul(x, y):
    return x[0]*y[0]+2*x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def sc(a, x):
    return (a*x[0], a*x[1])


for a, b in ((0, 1), (5, 27), (1 << 4096, 10**80)):
    x = (0, 1)
    x2 = mul(x, x)
    P = 4
    Qx = add((P*a, 0), sc(b, add(sc(6, x), sc(-1, mul(x, x2)))))
    Dx = sc(b, add((6, 0), sc(-3, x2)))
    for c, d0 in product(range(-2, 3), repeat=2):
        # Constant and first variation of Q(X) U (2-P U) in directions c,d0.
        u = Q(1, P)
        v = u*(2-P*u)
        dv = 2*d0-2*P*u*d0
        check(sc(v, Qx) == (a, b))
        check(add(sc(c*v, Dx), sc(dv, Qx)) == (0, 0))
        if d0:
            kill(add(sc(c*u, Dx), sc(d0, Qx)) == (0, 0))
# One unrestricted ordinary step can exceed a fixed logarithmic budget.
for r in (1, 2, 3, 4):
    e = 2**(200*r)
    check(ceilroot(e, 2*r) == 2**100)
    kill(ceilroot(e, 2*r) <= (1+e.bit_length())**5)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill((p**2) % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
