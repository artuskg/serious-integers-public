"""The integral jet group with squarefree supplementary variables."""
from itertools import product, combinations
from math import comb, factorial, prod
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


def tests():
    rand = Random(185)
    total = 0
    for v, s in ((1, 2), (2, 2), (1, 3), (3, 3), (2, 4), (2, 5)):
        keys = monomials(v, s)
        n = v+s-1
        z = (0,)*n
        W = n+sum(s-sum(k) for k in keys)
        N = n+sum((s-sum(k))*(3*2**(s-sum(k)-1)-2) for k in keys)
        check(N <= 2**(s+1)*W)
        pattern = None
        for L, B in ((1, 2), (2, 4), (7, 5)):
            for sign in (1, -1, 0):
                def digit(w):
                    return (sign*B**w if sign else rand.randint(-B**w, B**w))*L**w
                P = {k: digit(s-sum(k)) for k in keys}
                t = tuple(digit(1) for _ in z)
                g = {k: a for k, a in P.items() if a}, t
                word = assemble(v, s, g, B, L, keys)
                check(len(word) == N)
                if pattern is None:
                    pattern = [(i, j) for i, j, _ in word]
                check(pattern == [(i, j) for i, j, _ in word])
                check(all(a % L == 0 and abs(a) <= L*B for _, _, a in word))
                check(evaluate(z, word) == g)
                check(evaluate(z, inverse_word(word)) == inv(g))
                if sign:
                    kill(evaluate(z, word[:-1]) == g)
                for i in (0, 1, N//3, 2*N//3, N-1):
                    H = evaluate(z, word[:i])
                    kind, key, _ = word[i]
                    E = elementary(z, kind, key, 1)
                    Q = mul(mul(H, E), inv(H))
                    check(mul(Q, H) == mul(H, E))
                    for A, x in (H, inv(H)):
                        check(max(map(abs, x)) <= N*L*B)
                        check(all(abs(a) <= (2**s*N*L*B)**(s-sum(k))
                                  and a % L**(s-sum(k)) == 0 for k, a in A.items()))
                    check(all(abs(a) <= (2**(3*s)*N*L*B)**(s-sum(k)-1)*2**(3*s)*W
                              for k, a in Q[0].items()))
                total += len(word)
    print("moves", total)


def profile_tests():
    for s in range(2, 45):
        for v in (1, 4, 7, 32, 257):
            h = v+s-1
            W = h+sum((s-i-j)*comb(v+i-1, i)*comb(s-1, j)
                      for i in range(s) for j in range(s-i))
            check(W >= h+comb(v+s-2, s-1))
            check(W <= 2*s*(v+s)**(s-1))
            check(W <= 2*s*(s+1)**(s-1)*v**(s-1))
            if s > 2 and v == 257:
                kill(W < comb(v+s-2, s-1))
            if s > 2:
                # Pure powers of one base variable give a parity obstruction
                # in degree s-2 when the high degree is even.
                a = (s-1,)
                q = shift({a: 1}, (7,))
                check(q[(s-2,)] == 7*(s-1))
                kill(q[(s-2,)] == 7)
    for v in range(1, 5):
        for s in range(2, 6):
            keys = monomials(v, s)
            check(all(sum(k) <= s-1 and max(k[v:]) <= 1 for k in keys))
            W = v+s-1+sum(s-sum(k) for k in keys)
            check(W == v+s-1+sum((s-i-j)*comb(v+i-1, i)*comb(s-1, j)
                                  for i in range(s) for j in range(s-i)))


tests()
profile_tests()

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
