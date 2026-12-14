"""Clipping, correction and common-height inequalities on integral jet subgroups."""
from itertools import product
from math import comb, prod
from fractions import Fraction as Q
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


def monomials(v, s):
    def enum(n, cap, prefix):
        if n == 0:
            yield tuple(prefix)
            return
        for i in range(min(cap, 1 if n < s else cap)+1):
            yield from enum(n-1, cap-i, prefix+[i])
    return tuple(enum(v+s-1, s-1, []))


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


def shift(P, t):
    if not any(t):
        return P.copy()
    out = {}
    for alpha, a in P.items():
        ranges = [range(e+1) if t[i] else [e] for i, e in enumerate(alpha)]
        for beta in product(*ranges):
            f = prod(comb(i, j)*c**(i-j) for i, j, c in zip(alpha, beta, t))
            out[beta] = out.get(beta, 0)+a*f
    return {k: a for k, a in out.items() if a}


def mul(g, h):
    A, t = g
    B, u = h
    C = shift(A, u)
    for k, b in B.items():
        C[k] = C.get(k, 0)+b
        if not C[k]:
            C.pop(k)
    return C, plus(t, u)


def inv(g):
    P, x = g
    return shift({a: -b for a, b in P.items()}, neg(x)), neg(x)


def elementary(z, side, i, a):
    if side == "T":
        return {}, tuple(a*int(k == i) for k in range(len(z)))
    return ({i: a} if a else {}), z


def inverse_word(word):
    return [(t, i, -x) for t, i, x in reversed(word)]


def assemble(v, s, g, B, L, keys):
    P, t = g
    out = [("T", i, x) for i, x in enumerate(t)]
    for alpha in keys:
        w = s-sum(alpha)
        c = P.get(alpha, 0)//L**w
        unused = [i for i in range(v, v+s-1) if not alpha[i]][:w-1]
        check(len(unused) == w-1)
        top = tuple(a+int(i in unused) for i, a in enumerate(alpha))
        for j in range(w):
            b = abs(c) % B if j+1 < w else abs(c)
            b *= -1 if c < 0 else 1
            c = (c-b)//B
            word = [("P", top, L*b)]
            for h, i in enumerate(unused):
                a = L*B if h < j else L
                word = [("T", i, -a)]+word+[("T", i, a)]+inverse_word(word)
            out.extend(word)
        check(c == 0)
    return out


def evaluate(z, word):
    result = {}, z
    for item in word:
        result = mul(result, elementary(z, *item))
    return result



def clip(g, mod):
    P, t = g
    return {k: x % mod for k, x in P.items() if x % mod}, tuple(v % mod for v in t)


def repair(x, y, p, v, s, z, keys):
    g = mul(inv(x), y)
    B = max(2, max(map(abs, g[1])), max(map(abs, g[0].values()), default=1))
    w = assemble(v, s, g, B, p, keys)
    check(all(t % p == 0 for _, _, t in w))
    check(mul(x, evaluate(z, w)) == y)


def experiment():
    rng = Random(186)
    moves = repairs = 0
    for v, s in ((1, 2), (2, 2), (1, 3), (2, 3), (1, 4)):
        keys = monomials(v, s)
        z = (0,)*(v+s-1)
        for B in (17, 201, 10937):
            P = {k: rng.randint(-B**(s-sum(k)), B**(s-sum(k))) for k in keys}
            t = tuple(rng.randint(-B, B) for _ in z)
            word = assemble(v, s, (P, t), B, 1, keys)
            H = {}, z
            for index, (kind, key, val) in enumerate(word):
                j = rng.randint(1, 7)
                def E(a):
                    return elementary(z, kind, key, a)
                H1 = mul(H, E(val))
                D = mul(mul(H, E(j)), inv(H))
                check(mul(D, H1) == mul(H, E(j+val)))
                check(mul(D, H) == mul(H1, E(j-val)))
                for prime in (5, 11):
                    mod = prime**s
                    x = mul(clip(H, mod), E(j))
                    y = mul(clip(H, mod), E(j+val % mod))
                    xx = mul(clip(H1, mod), E(j+(-val) % mod))
                    yy = mul(clip(H1, mod), E(j))
                    check(clip(x, mod) == clip(xx, mod) == clip(mul(D, H), mod))
                    check(clip(y, mod) == clip(yy, mod) == clip(mul(D, H1), mod))
                    if index % 17 == 0:
                        repair(x, xx, prime, v, s, z, keys)
                        repair(yy, y, prime, v, s, z, keys)
                        repairs += 2
                    kill(clip(mul(x, E(1)), mod) == clip(xx, mod))
                H = H1
                moves += 1
            check(H == ({k: x for k, x in P.items() if x}, t))
    print("moves", moves, "repairs", repairs)


def samples(m, v, t, c, M):
    return [[sum(a*comb(u+h, h)*comb(k, u+h)*pow(i+t, k-u-h, M)
                 for u, a in enumerate(c) if k >= u+h) % M
             for k in range(m*v)] for i in range(m) for h in range(v)]


def scalar_tests():
    for p in (5, 7, 13):
        for v in range(2, 6):
            for B in range(2, v+1):
                m = 4
                for d in (1, -1, 19, -29):
                    t = p*d
                    A = p**B
                    co = [pow(-t, i, A) for i in range(B)]
                    check(samples(m, v, t, co, A) == samples(m, v, 0, [1], A))
                    kill(samples(m, v, t, co[:-1], A) == samples(m, v, 0, [1], A))


def bounds():
    for s in (2, 3, 7, 17, 53, 120):
        for v in (1, 3, 16, 101, 3137):
            W = v+s-1+sum((s-i-j)*comb(v+i-1, i)*comb(s-1, j)
                          for i in range(s) for j in range(s-i))
            for kappa in (1, 5, 19, 10**6):
                lam = Q(1, 128*s*W)
                theta = 1+Q(1, 8*s)
                hi = 1+(128*s*W*(kappa+1)).bit_length()*8*s
                check(2**(hi//(8*s))*lam >= kappa+1)
                # The first crossing is at most one factor theta above the target.
                M_bound = theta*(kappa+1)/lam
                check(M_bound <= 256*s*W*(kappa+1))
                check(M_bound/(2*W*32*s) <= 4*(kappa+1))
                R = max(10**6, 2**(s+4)*W, 4*s*(v+s)**(2*s-2), 1+int(M_bound))
                b = 10**5*s*W*R.bit_length()
                check(b//(2*W) >= 4096*s*R.bit_length())
                check(13*R.bit_length()+4*(kappa+1)*b < 64*(kappa+1)*b)
                check((s-1)*Q(1, 8*s) <= Q(1, 8))
                kill(M_bound*lam < kappa+1)


experiment()
scalar_tests()
bounds()

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
