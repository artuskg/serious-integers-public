"""Exact two-budget counts, Witt actions and common section compression."""
from math import comb
from fractions import Fraction as Q
import numpy as np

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


def counts(weights, top):
    result = [1] + [0] * top
    for weight in weights:
        for i in range(weight, top+1):
            result[i] += result[i-weight]
    return result


def profiles():
    n = 0
    for s in range(2, 6):
        for width in (1, 2, 4, 8):
            layers = [1] + [width] * (s-1) + [1]
            jumps = [j-i for i in range(s) for j in range(i+1, s+1)
                     for _ in range(layers[i]*layers[j]) if j-i < s]
            W = sum(jumps) + s
            for p in (2, 3, 5):
                q = max(4*s, 20)
                P = p**(s-1)
                if P*q*W > 1500000:
                    continue
                a = Q(1, 4)
                c = counts([p**i for i in range(s)], int((1+a)*q*P))
                ac = counts([p**i for w in jumps for i in range(w)], int(a*q*P))
                scc = list(c)
                for j in range(1, len(c)):
                    scc[j] += scc[j-1]
                A = int(a*q*P)
                b = sum(ac[i]*scc[A-i] for i in range(A//2+1))
                ordinary = sum(ac[i]*scc[A-i] for i in range(A+1))
                carrier = sum(ac[:A//2+1])*sum(c)
                check(carrier <= (3/a)**s*b and ordinary >= b)
                check(scc[A//2]*(3/a)**s >= sum(c))
                if s == 2 and width == 8 and p == 5:
                    kill(sum(ac)*sum(c) <= (3/a)**s*ordinary)
                n += 1
    return n


def simplex():
    for s in range(2, 12):
        for m in (2, 3, 7, 11, 32):
            W = m*(s+1)
            for a in (Q(1, 4), Q(1, 32), Q(1, 127)):
                u = a/(8*W)
                q = int(W/u)+1
                check(Q(W, q) <= u and q >= 4*s)
                check((1+2*(u+Q(W, q))/a)**W <= 1+8*W*u/a)
                check((1+a+Q(s, q))/(a/2) <= 3/a)


def reduce_matrix(mat, p):
    mat = mat.copy() % p
    row, pivots = 0, []
    for j in range(mat.shape[1]):
        nz = np.nonzero(mat[row:, j])[0]
        if not len(nz):
            continue
        k = row+int(nz[0])
        mat[[row, k]] = mat[[k, row]]
        mat[row] = mat[row]*pow(int(mat[row, j]), -1, p) % p
        col = mat[:, j].copy()
        col[row] = 0
        mat = (mat-col[:, None]*mat[row]) % p
        row += 1
        pivots.append(j)
        if row == len(mat):
            break
    return mat, pivots


def left_inverse(mat, p):
    r, piv = reduce_matrix(np.concatenate((mat, np.eye(len(mat), dtype=int)), axis=1), p)
    if piv[:mat.shape[1]] != list(range(mat.shape[1])):
        return None
    return r[:mat.shape[1], mat.shape[1]:]


def poly_mul(f, g, p, cutoff):
    out = {}
    for (a, b), x in f.items():
        for (c, d), y in g.items():
            k = (a+c, b+d)
            if k[0]+p*k[1] <= cutoff:
                out[k] = (out.get(k, 0)+x*y) % p
    return {k: v for k, v in out.items() if v}


def central(p, q, y):
    top = 5*q*p//4
    idx = [(i-p*j, j) for i in range(top+1) for j in range(i//p+1)]
    pos = {x: i for i, x in enumerate(idx)}
    a, b = y
    X = {(0, 0): a, (1, 0): 1}
    Y = {(0, 0): b, (0, 1): 1}
    for j in range(1, p):
        Y[j, 0] = (-comb(p, j)//p)*pow(a, p-j, p) % p
    images = {(0, 0): {(0, 0): 1}}
    mat = np.zeros((len(idx), len(idx)), dtype=np.int64)
    for i, j in idx:
        if i:
            images[i, j] = poly_mul(images[i-1, j], X, p, top)
        elif j:
            images[i, j] = poly_mul(images[i, j-1], Y, p, top)
        for k, v in images[i, j].items():
            mat[pos[i, j], pos[k]] = v
    return idx, mat


def translation_test():
    for p, q in ((3, 4), (5, 2), (7, 2)):
        idx, one = central(p, q, (1, 0))
        _, high = central(p, q, (0, 1))
        power = np.eye(len(one), dtype=int)
        for r in range(1, 2*p+1):
            power = power.dot(one) % p
            _, exact = central(p, q, (r % p, ((r-pow(r % p, p, p*p))//p) % p))
            check(np.array_equal(exact, power))
            if r == p:
                check(np.array_equal(power, high))
                kill(np.array_equal(power, np.eye(len(idx), dtype=int)))


def common_projection():
    # The carrier columns model the images for a fixed mask. Multiple central
    # translations of its projected columns must all use the same inverse.
    p, q = 7, 2
    idx, move = central(p, q, (1, 0))
    c = len(idx)
    b = sum(i+p*j <= q*p//4 for i, j in idx)
    rng = np.random.default_rng(546381)
    masks, dim = 4, 2*c+b
    for trial in range(14):
        carriers = []
        for i in range(masks):
            A = rng.integers(p, size=(dim, c))
            A[:b] = np.eye(b, c, dtype=int)
            carriers.append(A)
        for width in (c, c+2):
            maps = []
            for attempt in range(100):
                R = rng.integers(p, size=(width, dim))
                R[:b] = np.eye(b, dim, dtype=int)
                inverses = [left_inverse(R.dot(A) % p, p) for A in carriers]
                if all(L is not None for L in inverses):
                    break
            else:
                raise AssertionError("no common projection")
            for A, L in zip(carriers, inverses):
                AR = R.dot(A) % p
                lift = A.dot(L) % p
                lift = (lift+A[:, :b].dot(np.eye(b, width, dtype=int)-lift[:b])) % p
                check(np.array_equal(lift[:b], np.eye(b, width, dtype=int)))
                check(np.array_equal(lift.dot(AR) % p, A))
                sections = np.eye(c, b, dtype=int)
                for r in range(p+1):
                    J = A.dot(sections) % p
                    inv = left_inverse(J[:b], p)
                    check(inv is not None)
                    J = J.dot(inv) % p
                    check(np.array_equal(lift.dot(R.dot(J) % p) % p, J))
                    x = rng.integers(p, size=width)
                    check(np.array_equal(lift.dot(x)[:b] % p, x[:b]))
                    sections = move.dot(sections) % p
                maps.append(lift)
            kill(np.array_equal(maps[0].dot(R.dot(carriers[1]) % p) % p, carriers[1]))
            kill(left_inverse(R[:c-1].dot(carriers[0]) % p, p) is not None)
    # Six lines cover F_5^2. One coordinate cannot be injective on every line.
    lines = [(1, j) for j in range(5)] + [(0, 1)]
    for i in range(5):
        for j in range(5):
            kill(all((i*a+j*b) % 5 for a, b in lines))


print("profiles", profiles())
simplex()
translation_test()
common_projection()

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
