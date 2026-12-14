"""Exact rectangular translation tests, mixed turns, and boundary mutations."""
from math import comb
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


rng = Random(801)


def tree(s, v=()):
    yield v
    if sum(v) <= s-2:
        for k in range(1, s):
            yield from tree(s, v+(k,))


def generate(s):
    vs = list(tree(s))
    cols = [(h, v) for h in range(s) for v in vs]

    def wt(c):
        h, v = c
        return max(0, s-h-sum(v))

    order = sorted(cols, key=lambda c: (wt(c), -c[0], -sum(c[1]), c[1]))
    return vs, cols, wt, {c: i for i, c in enumerate(order)}


def act(s, f, t, axis):
    y = f.copy()
    for (h, v), val in f.items():
        if axis is None:
            for z in range(h):
                y[z, v] += comb(h, z)*t**(h-z)*val
        elif v[:-1] == axis and v:
            k = v[-1]
            for z in range(k):
                parent = axis+(z,) if z else axis
                y[h, parent] += comb(k, z)*t**(k-z)*val
    return y


def jet(f, x, h):
    return sum(c*comb(i, h)*x**(i-h) for i, c in enumerate(f) if i >= h)


for s in range(2, 7):
    vs, cols, wt, order = generate(s)
    check(max(cols, key=order.get) == (0, ()))
    check(set(map(wt, cols)) | {0} == set(range(s+1)))
    check(len(vs) == 1+(s-1)*2**(s-2))
    for h, v in cols:
        if h:
            check(order[h, v] < order[h-1, v])
            check(0 <= wt((h-1, v))-wt((h, v)) <= 1)
        if v:
            k = v[-1]
            parent = v[:-1]+(k-1,) if k > 1 else v[:-1]
            check(order[h, v] < order[h, parent])
            check(0 <= wt((h, parent))-wt((h, v)) <= 1)
        if sum(v) > s-2:
            check(wt((h, v)) <= 1)
    g = {c: rng.randrange(-6, 7) for c in cols}
    for axis in [None]+[v for v in vs if sum(v) <= s-2]:
        A = act(s, g, 3, axis)
        check(act(s, A, -3, axis) == g)
        check(act(s, A, 4, axis) == act(s, g, 7, axis))
        check(act(s, act(s, g, 2, None), 3, axis) == act(s, A, 2, None))
        if axis is not None:
            row = {c: rng.randrange(-8, 9) if c[1] == axis else 0 for c in cols}
            check(act(s, row, 2, axis) == row)
            leaf = axis+(s-1,)
            row[0, leaf] = 1
            kill(act(s, row, 2, axis) == row)
        z = rng.randrange(2, 7)
        t = rng.randrange(-5, 6)
        f = {i: [rng.randrange(-4, 5) for _ in range(4*s)] for i in range(len(cols))}
        vid = {v: i for i, v in enumerate(vs)}

        def evaluate(x):
            row = {c: 0 for c in cols}
            for h, v in cols:
                if axis is None:
                    row[h, v] = jet(f[vid[v]], x, h)
                elif v == axis or (v and v[:-1] == axis):
                    row[h, v] = jet(f[h], x, 0 if v == axis else v[-1])
            return row

        y = evaluate(t+z)
        yy = act(s, evaluate(t), z, axis)
        for c in cols:
            check((y[c]-yy[c]) % z**wt(c) == 0)
    for leaf in (v for v in vs if sum(v) > s-2):
        v = {c: (rng.randrange(-9, 10) if c[1] == leaf else 0) for c in cols}
        check(act(s, act(s, v, -5, None), 5, None) == v)
        check(all(wt(c) <= 1 for c, x in act(s, v, 5, None).items() if x))

    for k in range(1, s):
        for t in range(2, 6):
            check(2*s+1-k > 1)
            kill(1-k > 1)
            check((t+1)**(4*s) > comb(s, k)*t**k)
    # Truncating away h+k >= s discards the h=s-1 entry of the first child.
    p = [0]*(s-1)+[1]
    parent_expected = [jet(p, 3, h) for h in range(s)]
    parent_bad = parent_expected[:-1]+[0]
    kill(parent_expected == parent_bad)


# A mixed turn over Q[x]/(x^5-2). All powers are reduced exactly.
def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def mult(a, b):
    out = [0]*5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[(i+j) % 5] += x*y*2**((i+j)//5)
    return tuple(out)


def xpow(n, c=1):
    y = [0]*5
    y[n % 5] = c*2**(n//5)
    return tuple(y)


def tay(P, point, h, k):
    y = (0,)*5
    vs = [xpow(0)]
    for _ in range(max(j for i, j in P)):
        vs.append(mult(point, vs[-1]))
    for (i, j), c in P.items():
        if i >= h and j >= k:
            y = add(y, mult(xpow(i-h, c*comb(i, h)*comb(j, k)), vs[j-k]))
    return y


def paint(Q, colors):
    out = {}
    for idx, c in enumerate(colors):
        for (i, j), a in Q.items():
            for b in range(j+1):
                out[i, b] = out.get((i, b), 0)+a*comb(j, b)*(-idx)**(j-b)*c
    return out


for s in range(2, 5):
    cutoff = 2*s
    for stride in (1, 2, 4):
        for m in (cutoff, 2*cutoff-1):
            r = stride-1
            n = r+m*stride
            Q = {(r+e*stride, m-e): sum((-1)**(h-e)*comb(m, h)*comb(h, e)
                                         for h in range(e, cutoff)) for e in range(cutoff)}
            check(max(i for i, j in Q) < stride*cutoff)
            colors = [2, 4, 1, 2]
            base = paint(Q, colors)
            for j in range(4):
                more = colors.copy()
                more[j] += 1
                gt = paint(Q, more)
                t = add(xpow(stride), xpow(0, j))
                for h in range(s):
                    for z in range(s):
                        inc = xpow(n-h, comb(n, h)) if z == 0 else (0,)*5
                        check(tay(gt, t, h, z) == add(tay(base, t, h, z), inc))
            if stride == 1:
                bad = {(e, m-e): sum((-1)**(h-e)*comb(m, h)*comb(h, e)
                                      for h in range(e, s)) for e in range(s)}
                kill(all(tay(bad, xpow(1), h, z) == (0,)*5
                         for h in range(s) for z in range(1, s)))

# Exact boundary count in an analogue of the old parent/child box.
for j in (1, 3, 7):
    p, q = 100*j, 5
    moved = [(a+j*b, b) for a in range(-p, p+1) for b in range(-q, q+1)]
    escaped = sum(abs(a) > p for a, b in moved)
    check(len(set(moved)) == len(moved))
    check(escaped == j*q*(q+1))
    check(escaped*20 <= len(moved))
    kill(20*sum(abs(a+j*b) > p for a in range(-p, p+1)
                for b in range(-p, p+1)) <= (2*p+1)**2)

for p in (2, 3, 5, 7, 11):
    check(all(comb(p, h) % p == 0 for h in range(1, p)))
    kill(len({i % p for i in range(p+1)}) == p+1)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
