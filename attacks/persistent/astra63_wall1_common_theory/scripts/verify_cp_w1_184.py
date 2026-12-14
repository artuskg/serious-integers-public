"""Decoded discrepancy ranks, interpolation coefficients and marked gains."""
from fractions import Fraction as F
from math import isqrt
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


def root(x):
    scale = 10**45
    lo = isqrt(x.numerator*scale**2//x.denominator)
    return F(lo, scale), F(lo+1, scale)


def rank(A, p):
    mat = A.copy() % p
    i = 0
    for j in range(mat.shape[1]):
        if i == len(mat):
            break
        c = np.nonzero(mat[i:, j])[0]
        if len(c):
            h = i+int(c[0])
            mat[[h, i]] = mat[[i, h]]
            mat[i] = mat[i]*pow(int(mat[i, j]), -1, p) % p
            tail = mat[i+1:]
            tail[:] = (tail-tail[:, j:j+1]*mat[i]) % p
            i += 1
    return i


def factors():
    for p in (3, 5, 7, 19):
        rng = np.random.default_rng(200+p)
        for D in range(2, 9):
            for labels in (1, 3):
                a, c, r, v, b = 3, 4, 3, 4, 2
                alpha = np.arange(D) % a
                omega = (np.arange(D)**2+1) % c
                inp = rng.integers(p, size=(a, v, b))
                dec = rng.integers(p, size=(c, b, v, r))
                mat = rng.integers(p, size=(labels, D, D))
                probe = rng.integers(p, size=(labels, r))
                ideal = int(labels == 1)
                A = np.zeros((labels, D, b, D, b), dtype=int)
                for i in range(labels):
                    for x in range(D):
                        for y in range(D):
                            for u in range(b):
                                for j in range(b):
                                    act = sum(inp[alpha[x], h, j]*dec[omega[y], u, h, l]*probe[i, l]
                                              for h in range(v) for l in range(r))
                                    A[i, y, u, x, j] = mat[i, y, x]*(act-ideal*int(u == j)) % p
                # The common upper site sends only two mask indices and a row.
                raw = np.zeros((labels, D, D, a, c, r), dtype=int)
                for x in range(D):
                    for y in range(D):
                        raw[:, y, x, alpha[x], omega[y], :] = mat[:, y, x, None]*probe
                B = np.einsum("iyxacr,ahj,cuhr->iyuxj", raw, inp, dec)
                B -= mat[:, :, None, :, None]*np.eye(b, dtype=int)[None, None, :, None, :]*ideal
                check(np.array_equal(A, B % p))
                # Duplicating mask labels at the horizontal endpoints is injective.
                H = np.zeros((labels, D, c, b, D, a, b), dtype=int)
                for x in range(D):
                    for y in range(D):
                        H[:, y, omega[y], :, x, alpha[x], :] = A[:, y, :, x, :]
                check(rank(A.reshape(labels*D*b, -1), p) == rank(H.reshape(labels*D*c*b, -1), p))
                kill(np.array_equal(A, (B+1) % p))


def triangles():
    n = 0
    for j in (1, 2, 3, 13, 20, 36):
        gamma = F(1, 2**j)
        t2 = gamma/10**6
        for M in (1, 2, 3, 40, 1000, 2**20):
            G, l = F(2*M), F(1, 100)
            s = 1+2*l+G
            w = l/s
            x = (1+l)/(1-w)-1
            check((1-w)*x-w == l)
            check((1-w)*x+w*(2*l+G) == 2*l)
            A0, A1 = root((1+l)**2+t2)
            B0, B1 = root(G**2+t2)
            C0, C1 = root((1+2*l)**2+t2)
            e0, e1 = (A0+B0+l-s)/2, (A1+B1+l-s)/2
            W0 = (A0/(1-w)+B0/(1-w)+s)/2
            W1 = (A1/(1-w)+B1/(1-w)+s)/2
            check(W0-s == e0/(1-w) and W1-s == e1/(1-w))
            check(t2/6 <= e0 <= e1 <= t2/2)
            check(A1-1-l+M*(B1-G) <= 5*e0)
            check(A1+l-C0 <= e0/10)
            check(W1-s <= 2*e0)
            check(101*(W1-s) < l*gamma)
            kill((1-w)*x == l)
            kill(W0-s <= e1)
            for D, b, B, r in ((11, 13, 17, 19), (10**8, 10**40, 520, 1), (1, 1, 1, 1)):
                horizontal = s*(D-gamma*B)
                vertical = (A0*B+B0*(M*B+r))/(1-w)+s*b
                check(w*horizontal+(1-w)*vertical == l*(D-gamma*B)+A0*B+B0*(M*B+r)+(s-l)*b)
                kill(w*horizontal+(1-w)*vertical == l*(D-gamma*B)+A0*B+B0*(M*B+r))
            n += 1
    print("triangles", n)


factors()
triangles()

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
