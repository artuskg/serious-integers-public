"""Check finite shape closure, birth order, equal-weight interactions and conditioning."""
from itertools import combinations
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


rng = Random(2035)


def slots(w):
    if w == 1:
        return []
    return sorted((max(1, w-h-c), -h, -c)
                  for h in range(w) for c in range(2*w-2) if h or c)


def make(s):
    data = [(t, 0, 0, 0, 0) for t in range(s+1)]
    for w in range(2, s+1):
        for b in range(s+1-w):
            for jump, nh, nc in slots(w):
                data.append((b+jump, w, b, nh, nc))
    data.sort()
    fresh = {}
    base = []
    for i, (t, w, b, nh, nc) in enumerate(data):
        if w:
            fresh.setdefault((w, b), []).append(i)
        else:
            base.append(i)
    edges = {}
    for i, (x, q, *_) in enumerate(data):
        for j in range(i+1, len(data)):
            y, r = data[j][:2]
            w = y-x
            if w > max(q, r):
                edges[i, j] = (w, [i]+fresh.get((w, x), [])+[j])
    return data, base, edges


def tconj(h, B, n):
    def prod(A, B):
        C = A.copy()
        for e, val in B.items():
            C[e] = C.get(e, 0)+val
        for (i, j), a in A.items():
            for (k, l), b in B.items():
                if j == k:
                    C[i, l] = C.get((i, l), 0)+a*b
        return {key: val for key, val in C.items() if val}

    inv = {}
    for j in range(1, n):
        for i in reversed(range(j)):
            v = -B.get((i, j), 0)
            for k in range(i+1, j):
                v -= B.get((i, k), 0)*inv.get((k, j), 0)
            if v:
                inv[i, j] = v
    check(not prod(inv, B))
    out = prod(prod(inv, h), B)
    check(prod(h, B) == prod(B, out))
    return out


for s in range(2, 8):
    data, base, edges = make(s)
    n = len(data)-1
    check(n == s+sum((s+1-w)*(w*(2*w-2)-1) for w in range(2, s+1)))
    check(n <= s**4)
    check(all(e in edges for e in combinations(base, 2)))
    for w in range(2, s+1):
        wt = lambda h, c: max(1, w-h-c)
        for c in range(w-1):
            for k in range(w):
                check(0 <= wt(0, c)-wt(0, c+k) <= k)
                check(c+k <= 2*w-3 and wt(0, c+k) <= w-k)
                for h in range(w):
                    check(wt(h, c+k) <= w-h)
                    check(wt(h, c+k) <= w-k)
        check(all(wt(h, c) == 1 for h in range(w) for c in range(w-1, 2*w-2)))
    filled = set()
    for (i, j), (w, block) in sorted(edges.items(), key=lambda item: -item[1][0]):
        check(data[j][0]-data[i][0] == w)
        check(all(i < u < j and data[u][1] == w for u in block[1:-1]))
        present = set(block)
        touched = []
        for x, y in filled:
            p = edges[x, y][0]
            if x not in present and y not in present:
                continue
            touched.append((x, y))
            for u in (block[:block.index(x)+1] if x in present else [x]):
                for v in (block[block.index(y):] if y in present else [y]):
                    if x == u and y == v:
                        continue
                    check((u, v) in filled)
                    new = edges[u, v][0]
                    check(new > w and new >= p and v-u > y-x)
                    if new == p:
                        check(p > w)
            if y == i:
                check((x, j) in filled)
        if s <= 4 and touched:
            h = {e: rng.randrange(1, 11) for e in touched}
            B = {e: rng.randrange(-1, 2) for e in combinations(block, 2)}
            out = tconj(h, B, n+1)
            check(set(out).issubset(filled))
            if any(h.get(e) != v for e, v in out.items()):
                kill(out == h)
        filled.add((i, j))
    for i, j in filled:
        for v in base:
            if j in base and j < v:
                check((i, v) in filled)
    if s >= 4:
        witness = next(((i, k) for (i, j) in edges for (u, v), (w, block) in edges.items()
                        if j == u and i in base and j in base and edges[i, j][0] >= w >= 2
                        for k in block[1:-1]), None)
        check(witness is not None)
        kill(witness in set(combinations(base, 2)))


# Same jump is insufficient when a lower gadget has a tie.
data, base, edges = make(4)
edge = (base[2], base[4])
w, group = edges[edge]
a, b = group[1:3]
check(data[a][0] == data[b][0] == 3)
check((base[0], a) in edges and (base[0], b) in edges)
kill(edges[base[0], a][0] < edges[base[0], b][0])
out = tconj({(base[0], a): 3}, {(a, b): 5}, len(data))
check(out[base[0], b] == 15)
kill((base[0], b) not in out)

# Truncating to the old chain loses a conjugated entry.
src, mid = base[0], base[2]
out = tconj({(src, mid): 5}, {(mid, a): 2}, len(data))
check(out[src, a] == 10)
kill(set(out).issubset(set(combinations(base, 2))))

# The left factor may be huge. Conditioning is essential at the geometric start.
for R in (3, 7, 15):
    U = set(range(-R, R+1))
    t = 200*R
    Y = {x+t for x in U}
    check(len((Y | {i+1 for i in Y})-Y) == 1)
    kill(Y == U)
    for a in range(-R, R+1):
        for b in range(-R, R+1):
            for j in (1, 2):
                check((t+a)+b+j == t+(a+b+j))

for p in (2, 3, 5, 7, 11):
    check(all(comb(p, j) % p == 0 for j in range(1, p)))
    kill(len(set(j % p for j in range(p+1))) == p+1)
check(comb(32, 5) == 2**5*7*29*31)
kill(comb(32, 5) % 3 == 0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
