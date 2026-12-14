"""Small exact examples for the all-place comparison and the sharp slice price."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod
import json
from atg_r10 import ck, det


def rank(a):
    b = [list(map(F, row)) for row in a]
    h = 0
    for j in range(len(b[0])):
        i = next((i for i in range(h, len(b)) if b[i][j]), None)
        if i is None:
            continue
        b[h], b[i] = b[i], b[h]
        r = [z/b[h][j] for z in b[h]]
        for i in range(h+1, len(b)):
            if b[i][j]:
                b[i] = [x-b[i][j]*y for x, y in zip(b[i], r, strict=True)]
        h += 1
    return h


def solve(A, b):
    d = det(A)
    ck(abs(d) == 1, 'unimodular')
    return [det([r[:j]+[z]+r[j+1:] for r, z in zip(A, b, strict=True)])//d
            for j in range(len(A))]


def cyclic(m, r):
    u = m-r
    eye = [[int(i == j) for j in range(u)] for i in range(u)]
    V = eye[:]
    while len(V) < m:
        A = []
        for j in range(u):
            left, right = V[len(V)-u+1+j:], V[:j]
            A.append([det(left+[w]+right) for w in eye])
        V.append(solve(A, [1]*u))
        for i in range(len(V)):
            ck(abs(det((V+V)[i:i+u])) == 1, 'cyclic minor')
    P = [[0]*m for _ in range(m)]
    for i in range(m):
        P[i][i] = 1
        Q = [list(row) for row in zip(*(V+V)[i+1:i+1+u])]
        for j, z in enumerate(solve(Q, [-x for x in V[i]])):
            P[i][(i+j+1) % m] = z
    return V, P


def validate(m, r, V, P):
    u = m-r
    d = [det((V+V)[i:i+u]) for i in range(m)]
    ck(all(abs(j) == 1 for j in d), 'integral window')
    ck(all(P[i][i] == 1 for i in range(m)) and det([x[:r] for x in P[:r]]) == 1,
       'leading minor')
    ck(all(sum(x*y for x, y in zip(row, col)) == 0 for row in P for col in zip(*V)),
       'kernel')
    ck(rank(P) == r, 'rank')
    for i, j in product(range(m), repeat=2):
        if i != j and P[i][j]:
            ck(1 <= (j-i) % m <= u, 'support radius')
    errors = []
    for l in (1, 3, 8):
        q, b = l*r, l*u
        A = [[z*2**(b+l*(i-j)) if z else 0 for j, z in enumerate(row)]
             for i, row in enumerate(P)]
        ck(all(type(z) is int for row in A for z in row) and rank(A) == r, 'lift')
        err = 0
        for i, j in product(range(m), repeat=2):
            if i > j:
                ck(A[i][j] % 2**(q+b) == 0, 'lower price')
            if i < j:
                err += A[i][j]**2
        errors.append(F(err, m*4**b))
        ck(F(q, q+b) == F(r, m), 'slope')
    ck(0 < errors[-1] <= errors[-2]/4**5 <= errors[0]/4**7, 'decay')
    digest = sha256(json.dumps([V, P], separators=(',', ':')).encode()).hexdigest()
    return [m, r, sum(d), max(abs(x) for row in P for x in row),
            sum(x != 0 for row in P for x in row), list(map(str, errors)), digest]


def wick():
    # Entries are pairs of integers. E|Z|^2=1, E|Z|^4=2, E Z^2=0.
    Z = [(0, 0, 4)]+[(x, y, 1) for x, y in product([-1, 1], repeat=2)]
    out = []
    for a, b, c in [(2, 3, 2), (2, 2, 3), (3, 4, 3), (4, 3, 4)]:
        T = [[[((i+2)*(j+1)+3*(j+2)*k+i*k*k) % 7-3
               for k in range(c)] for j in range(b)] for i in range(a)]
        norm = sum(t*t for r in T for v in r for t in v)
        left = sum(sum(T[i][j][k]*T[h][j][k] for j in range(b) for k in range(c))**2
                   for i, h in product(range(a), repeat=2))
        right = sum(sum(T[i][j][k]*T[i][h][k] for i in range(a) for k in range(c))**2
                    for j, h in product(range(b), repeat=2))
        mean = s4 = 0
        for z in product(Z, repeat=c):
            m = prod(w[2] for w in z)
            R, I = [[[sum(t*w[h] for t, w in zip(v, z)) for v in r] for r in T]
                    for h in range(2)]
            mean += m*sum(x*x for A in [R, I] for r in A for x in r)
            for i, h in product(range(a), repeat=2):
                x = sum(R[i][j]*R[h][j]+I[i][j]*I[h][j] for j in range(b))
                y = sum(I[i][j]*R[h][j]-R[i][j]*I[h][j] for j in range(b))
                s4 += m*(x*x+y*y)
        ck(mean == 8**c*norm and s4 == 8**c*(left+right), 'Wick')
        out.append([a, b, c, norm, left, right, mean, s4])
    return out


def cuts():
    # Four-leg crossed pair of identity matrices. For each cut the Gram is
    # scalar on its range. Check with RREF and a direct matrix identity.
    out = []
    for m in range(2, 7):
        rows = []
        for k in (1, 2):
            for I in combinations(range(4), k):
                J = [l for l in range(4) if l not in I]
                row = {}
                for x, y in product(range(m), repeat=2):
                    t = (x, y, x, y)
                    a = tuple(t[i] for i in I)
                    b = tuple(t[i] for i in J)
                    row.setdefault(a, set()).add(b)
                G = [[len(a & b) for b in row.values()] for a in row.values()]
                s = rank(G)
                price = m**sum((i in I) != (j in I) for i, j in [(0, 2), (1, 3)])
                ck(s == price and sum(G[j][j] for j in range(len(G))) == m*m, 'cut')
                ck(all(s*sum(a*b for a, b in zip(x, y)) == m*m*G[i][j]
                       for i, x in enumerate(G) for j, y in enumerate(G)), 'spectrum')
                rows.append(s)
        out.append([m, rows])
    return out


def quotient():
    # r=2, delta=1/2-1/n. The exceptional translates span Sym^n.
    # Apply difference functionals between words of the same weight.
    out = []
    for n in range(3, 10):
        v = [[s**j for j in range(n+1)] for s in range(n+1)]
        ck(det(v) == prod(prod(range(1, i+1)) for i in range(1, n+1)), 'binary orbit')
        groups = [[w for w in range(2**n) if w.bit_count() == k] for k in range(n+1)]
        maps = [(w, g[0]) for g in groups for w in g[1:]]
        ck(len(maps) == 2**n-n-1 and all(a.bit_count() == b.bit_count() for a, b in maps),
           'quotient rows')
        # W=diag(1,2^t). Project both sides by the difference functionals.
        # The weight-k block has Gram 2^(kt)*(I+11^t).
        for t in [1, 2, 5]:
            common, trace = 0, 0
            from math import gcd
            for x, y in maps:
                for a, b in maps:
                    e = 2**(t*x.bit_count())*(int(x == a)+int(y == b))
                    common = gcd(common, e)
                    trace += int(x == a)*e
            ck(common == 2**t, 'congruence power')
            ck(trace == 2*sum((comb(n, k)-1)*2**(t*k) for k in range(1, n)), 'trace')
            out.append([n, t, len(maps), common, trace])
    return out


def run():
    blocks = [validate(m, r, *cyclic(m, r)) for m in range(2, 13) for r in range(1, m)]
    return dict(blocks=blocks, wick=wick(), cuts=cuts(), quotient=quotient())


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True, separators=(',', ':')))
