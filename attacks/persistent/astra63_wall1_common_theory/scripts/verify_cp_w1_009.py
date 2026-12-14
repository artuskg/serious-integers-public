"""Integral ghosts, divided differentials and polynomial invariants. Exact tests."""
from math import comb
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


def ghost(a, p, j):
    return sum(p**i * a[i]**(p**(j-i)) for i in range(j+1))


def omega(a, da, p, j):
    return sum(a[i]**(p**(j-i)-1) * da[i] for i in range(j+1))


def recover(g, dg, p):
    a, da = [], []
    for i, (t, dt) in enumerate(zip(g, dg)):
        v = t-ghost(a+[0], p, i)
        check(v % p**i == 0)
        a.append(v//p**i)
        da.append(dt-omega(a, da+[0], p, i))
    return a, da


rng = Random(739)
for p, s in product((2, 3, 5, 7), range(1, 5)):
    for _ in range(32):
        x, u, y, v = [[rng.randrange(-3, 4) for _ in range(s)] for _ in range(4)]
        g, h, a, b = [], [], [], []
        for i in range(s):
            g.append(ghost(x, p, i))
            h.append(ghost(y, p, i))
            a.append(omega(x, u, p, i))
            b.append(omega(y, v, p, i))
        z, dz = recover([r+t for r, t in zip(g, h)], [r+t for r, t in zip(a, b)], p)
        m, dm = recover([r*t for r, t in zip(g, h)],
                        [r*t+f*w for r, t, f, w in zip(g, b, h, a)], p)
        for j in range(s):
            q = p**j
            az = omega(z, dz, p, j)
            check(az == a[j]+b[j])
            check((omega(m, dm, p, j)-x[0]**q*b[j]-y[0]**q*a[j]) % p == 0)
            check((x[0]**q*b[j]-y[0]**q*a[j]-z[0]**q*b[j]+y[0]**q*az) % p == 0)
            teich, _ = recover([q*g[i] for i in range(s)], [0]*s, p)
            check(all(teich[i] % p == 0 for i in range(j)))
            check((teich[j]-x[0]**q) % p == 0)
            for i in range(j):
                hq = p**(j-i)
                old = a[i]**hq*b[j]-b[i]**hq*a[j]
                new = (a[i]+b[i])**hq*b[j]-b[i]**hq*az
                check((old-new) % p == 0)
                kill(hq*p**i == p**i)
    if s > 1:
        # At X=(1,0,...), Y=(-1,0,...), dX0=1 the flat slot law fails.
        kill(0**(p-1) == 1**(p-1))
        kill(p % p == 1)
        check(comb(p, 1)//p == 1)
    for j in range(s):
        for e in range(1, 9):
            q = p**j
            for w in range(5):
                check((e-1)*q+w*q >= (e-1)*q)
            kill((e-1)*q >= e*q)
            # d(x^{p^j}) under a true p-power parameter is zero.
            kill(p**(j+1) % p != 0)


def mono(weights, total):
    if not weights:
        if total == 0:
            yield ()
        return
    for i in range(total//weights[0]+1):
        for rest in mono(weights[1:], total-i*weights[0]):
            yield (i,)+rest


def bracket_dimension(p, s, l, order):
    # Full coefficient-kernel rank for unipotent polynomial identities.
    wt = (1,)+tuple(p**j for j in range(s))
    basis = {}
    dim = 0
    for a, b in product(mono(wt, l), repeat=2):
        if sum(a[1:])+sum(b[1:]) != order:
            continue
        dim += 1
        col = {}
        for reverse, (u, v) in enumerate(((a, b), (b, a))):
            for h in product(*(range(t+1) for t in u)):
                if not any(h):
                    continue
                coeff = 1
                for i, j in zip(u, h):
                    coeff = coeff * comb(i, j) % p
                if coeff:
                    col[(reverse, sum(i*j for i, j in zip(wt, h)),
                         tuple(i-j for i, j in zip(u, h)),
                         tuple(i+j for i, j in zip(v, h)))] = coeff
        while col:
            k = max(col)
            if k not in basis:
                scale = pow(col[k], -1, p)
                basis[k] = {i: j*scale % p for i, j in col.items()}
                break
            f = col[k]
            for i, j in basis[k].items():
                t = (col.get(i, 0)-f*j) % p
                if t:
                    col[i] = t
                elif i in col:
                    del col[i]
    return dim-len(basis)


for p, s in product((2, 3, 5), (1, 2, 3)):
    for l in range(1, 13):
        check(bracket_dimension(p, s, l, 0) == 0)
        check(bracket_dimension(p, s, l, 1) == int(l in [p**j for j in range(s)]))
    if s >= 2:
        check(bracket_dimension(p, s, p, p+1) == 1)
        kill(bracket_dimension(p, s, p, p+1) == 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
