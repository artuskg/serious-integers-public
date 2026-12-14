"""Haar integrals by the Vandermonde formula, signed moment matching and inertia."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial, prod
from common_r11 import Audit, F, commitment, dot, mm, tr, require


def partitions(t, floor=1):
    if not t:
        yield ()
    for j in range(floor, t+1):
        for tail in partitions(t-j, j):
            yield (j,) + tail


def z(p):
    return prod(j**m*factorial(m) for j, m in Counter(p).items())


@lru_cache(None)
def alternant(n, p):
    """Coefficients of det(z_i^j) times the power sums indexed by p."""
    if not p:
        return {e: (-1)**sum(x > y for j, x in enumerate(e) for y in e[j+1:])
                for e in permutations(range(n))}
    out = Counter()
    for exponents, count in alternant(n, p[:-1]).items():
        for i in range(n):
            v = list(exponents)
            v[i] += p[-1]
            out[tuple(v)] += count
    return {e: v for e, v in out.items() if v}


def haar(n, a, b):
    x, y = alternant(n, a), alternant(n, b)
    return F(sum(v*y.get(t, 0) for t, v in x.items()), factorial(n))


def pinned(n, a, b):
    # Set the first eigenvalue equal to one, then integrate all remaining variables.
    def trace_coefficient(p):
        out = Counter()
        for e, v in alternant(n, p).items():
            out[e[1:]] += v
        return out
    x, y = trace_coefficient(a), trace_coefficient(b)
    return F(sum(v*y.get(t, 0) for t, v in x.items()), factorial(n-1))


def wick(n, a, b):
    if sum(a) == sum(b):
        return n*z(a)*int(a == b)
    if sum(a) > sum(b):
        a, b = b, a
    return z(b)*int(tuple(sorted(a+(sum(b)-sum(a),))) == b)


def gaussian(c):
    result = []
    for n in range(1, 6):
        P = [p for r in range(n+1) for p in partitions(r)]
        norm, value = 0, 0
        for a, b in product(P, repeat=2):
            u, v = haar(n, a, b), pinned(n, a, b)
            c.check('Haar bidegree', u == int(a == b)*z(a))
            c.check('pinned Haar', v == wick(n, a, b))
            if sum(a) != sum(b) and v:
                c.reject('unbalanced term omitted', v == n*u)
            # X_j=-tr(U^j), with unit trace scale.
            f = F((-1)**(len(a)+len(b)), z(a)*z(b))
            norm += f*u
            value += f*v
        c.check('determinant witness', norm == n+1 and value == 0)
        c.reject('untruncated Gaussian extension', haar(n, (1,)*(n+1), (1,)*(n+1)) == factorial(n+1))
        result.append([n, len(P), norm, value])
    for t in range(25):
        c.check('cycle type mass', sum(F(1, z(p)) for p in partitions(t)) == 1)
    # Adjacency in occupation coordinates, including all corners of the simplex.
    for n in range(1, 16):
        for t in range(n+1):
            for alpha in partitions(t):
                up = sum(z(alpha)*F(1, z(alpha))*F(1, z(alpha+(j,)))*z(alpha+(j,))
                         for j in range(1, n+1-t))
                down = sum(F(z(alpha), z(tuple(list(alpha)[:alpha.index(j)] +
                                                   list(alpha)[alpha.index(j)+1:])))
                           for j in set(alpha))
                c.check('saturated coefficient row', up == n-t and down == t)
    return result


def conv(A, B):
    out = [0]*(len(A)+len(B)-1)
    for i, a in enumerate(A):
        if not a:
            continue
        for j, b in enumerate(B):
            if b:
                out[i+j] += a*b
    return out


def moments(A, n):
    require(A[0] == 1, 'circle normalization')
    v = [len(A)-1]
    for j in range(1, n+1):
        v.append(-sum(A[h]*v[j-h] for h in range(1, min(j, len(A)))) -
                 (j*A[j] if j < len(A) else 0))
    return v


def all_unit(B):
    # For a reciprocal polynomial B(z) of even degree 2q, bound real-root count
    # of z^-q B(z) as a polynomial in x=z+z^-1 by rational sign changes.
    require(B == B[::-1] and len(B) % 2 == 1, 'reflection')
    q, M = len(B)//2, 2048
    scale = F(B[q]).denominator
    coeff = [int(a*scale) for a in B[q:]]
    require(all(x == y*scale for x, y in zip(coeff, B[q:])), 'integral scaling')
    count, last = 0, 0
    for x in range(-2*M, 2*M+1):
        prev, cur = 2, x
        total = coeff[0]*M + coeff[1]*cur
        for a in coeff[2:]:
            prev, cur = cur, x*cur-M*M*prev
            total = total*M+a*cur
        if total:
            count += int(total*last < 0)
            last = total
    return count == q


def inertia(M):
    """Symmetric integral row and column elimination over Q. Return negative, zero, positive."""
    M = [list(map(F, row)) for row in M]
    require(M == tr(M), 'symmetric')
    out = [0, 0, 0]
    while M:
        i = next((i for i, row in enumerate(M) if row[i]), None)
        if i is None:
            pair = next(((i, j) for i, row in enumerate(M) for j, x in enumerate(row) if x), None)
            if pair is None:
                out[1] += len(M)
                break
            i, j = pair
            M[i] = [a+b for a, b in zip(M[i], M[j])]
            for row in M:
                row[i] += row[j]
        M[0], M[i] = M[i], M[0]
        for row in M:
            row[0], row[i] = row[i], row[0]
        u = M[0]
        out[2*int(u[0] > 0)] += 1
        M = [[x-row[0]*a/u[0] for x, a in zip(row[1:], u[1:])] for row in M[1:]]
    return out


def signed(c, n, q):
    r = 2*q-n
    A, D = [1]*(n+1), [1]+[0]*(r-1)+[1]
    E = conv(A, D)
    B = E[:]
    step = F(1, 10000)
    B[q] += step
    c.check('circle roots', all_unit(B))
    off = E[:]
    off[q] += 2*sum(map(abs, E))
    c.reject('large perturbation still on circle', all_unit(off))
    size = n+2*r
    base = moments(A, size)
    d = [u-v for u, v in zip(moments(B, size), moments(D, size))]
    c.check('minimal phase budget', base[:q] == d[:q] and d[q]-base[q] == -step*q)
    c.reject('one more harmonic hidden', base[q] == d[q])
    # For smaller denominators there is no free reciprocal coefficient.
    for k in range(2*q-n):
        c.check('covered slots', all(min(h, n+k-h) < q for h in range(n+k+1)))
    T = [[d[abs(i-j)] for j in range(size)] for i in range(size)]
    counts = []
    for j in range(q-n+1):
        H = [row[:q+j] for row in T[:q+j]]
        count = inertia(H)
        c.check('first visible inertia', count[0] == j)
        if j:
            P = A[::-1]
            V = [[0]*i+P+[0]*(q+j-n-1-i)
                 for i in list(range(j))+list(range(q-n, q-n+j))]
            G = mm(mm(V, H), tr(V))
            c.check('signed shift inertia', inertia(G) == [j, 0, j])
            for a, b in product(range(j), repeat=2):
                s = b-a
                expected = -step*(q-s)*A[s] if 0 <= s <= n else 0
                c.check('triangular coefficients', G[a][b+j] == expected and
                        G[a][b] == G[a+j][b+j] == 0)
            c.reject('zero first perturbation', G[0][j] == 0)
        counts.append(count)
    full = inertia(T)
    c.check('full inertia', full == [r, 0, n+r])
    return dict(n=n, q=q, poles=r, first=counts, full=full, moments_digest=commitment(d))


def run():
    c = Audit()
    laws = gaussian(c)
    examples = [signed(c, n, n+d) for n in (2, 4, 6, 8) for d in (1, 2, 4)]
    # 1,-1 versus i,-i. A signed phase-blind alternative with one pole.
    c.check('first sum agrees', moments([1, 0, -1], 1) == moments([1, 0, 1], 1))
    c.reject('phase-free equality', [1, 0, -1][-1] == [1, 0, 1][-1])
    return c.receipt(dict(haar=laws, signed=examples))
