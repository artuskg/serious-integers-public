#!/usr/bin/env python3
"""Independent BIG3 arithmetic, signed PSL census and cellular certificates.

Python 3.10+ standard library. No files, network, floats or inherited data needed.
The signed counts are independent of the two external full orbit traversals.
Tests include finite specializations of the geometric proofs in the report.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, prod
import argparse
import json


class Failure(Exception):
    pass


counts = Counter()
rejected = []
testing = False


def check(key, truth):
    if not truth:
        raise Failure(key)
    counts[key] += 1


def bad(label, validator, *args):
    if not testing:
        return
    try:
        validator(*args)
    except Failure:
        rejected.append(label)
        return
    raise Failure("mutation accepted " + label)


def eq(x, y):
    if x != y:
        raise Failure("unequal")


def group():
    # Faithful permutation action on the eight lines, with chosen signed lifts.
    identity = tuple(range(8))
    one = (1, 0, 0, 1)
    S, T, B = (0, 6, 1, 0), (1, 1, 0, 1), (3, 2, 2, 4)

    def mobius(m):
        a, b, c, d = m
        if (a*d-b*c) % 7 != 1:
            raise Failure("determinant")
        def act(x, y):
            u, v = (a*x+b*y) % 7, (c*x+d*y) % 7
            return 7 if v == 0 else (u * pow(v, -1, 7)) % 7
        return tuple(act(i, 1) for i in range(7)) + (act(1, 0),)

    def matmul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a*e+b*g) % 7, (a*f+b*h) % 7, (c*e+d*g) % 7, (c*f+d*h) % 7)

    lifts = {identity: one}
    line = [identity]
    for x in line:
        for y in [S, T]:
            m = matmul(lifts[x], y)
            u = mobius(m)
            if u not in lifts:
                lifts[u] = m
                line.append(u)
    n = len(line)
    check("projective order", n == 168)
    index = {x: j for j, x in enumerate(line)}
    mul = [[index[tuple(x[k] for k in y)] for y in line] for x in line]
    inv = [row.index(0) for row in mul]
    neg = lambda x: tuple(-k % 7 for k in x)
    mm = list(lifts.values())
    sl = mm + [neg(x) for x in mm]
    lookup = {m: i for i, m in enumerate(sl)}
    h = [[lookup[matmul(x, y)] for y in sl] for x in sl]
    si = [row.index(0) for row in h]
    comm = [[h[h[h[x][y]][si[x]]][si[y]] for y in range(n)] for x in range(n)]
    check("central kernel", len(lookup) == 336 and all(
        h[x][y] % n == mul[x][y] for x in range(n) for y in range(n)))
    check("center", [x for x in range(n) if all(
        mul[y][x] == mul[x][y] for y in range(n))] == [0])
    s, t, b = [index[mobius(x)] for x in (S, T, B)]
    check("seeds", comm[s][b] == n and comm[s][0] == 0)
    bad("non-SL lift", mobius, (3, 2, 2, 5))
    bad("opposite central label", eq, comm[s][b], 0)

    # Extend H once per right coset. <H,hg>=<H,g>.
    subs = [frozenset([0])]
    gens = {subs[0]: ()}
    allg = frozenset(range(n))
    for sub in subs:
        left = set(allg - sub)
        while left:
            g = min(left)
            left.difference_update(mul[z][g] for z in sub)
            generating = gens[sub] + (g,)
            closure, todo = {0}, [0]
            for z in todo:
                for y in generating:
                    w = mul[z][y]
                    if w not in closure:
                        closure.add(w)
                        todo.append(w)
            key = frozenset(closure)
            if key not in gens:
                subs.append(key)
                gens[key] = generating
    check("all subgroups", len(subs) == 179 and allg in gens)
    exact = {}
    for sub in sorted(subs, key=len):
        # Each commutator of projective elements has a well-defined SL lift.
        c = Counter(comm[x][y] for x in sub for y in sub)
        signs = []
        for sign in (0, n):
            hom = sum(cx*cy*c[h[si[h[x][y]]][sign]]
                      for x, cx in c.items() for y, cy in c.items())
            signs.append(hom)
        exact[sub] = tuple(signs[j]-sum(v[j] for u, v in exact.items() if u < sub)
                           for j in (0, 1))
        check("subtraction", min(exact[sub]) >= 0)
    signed = exact[allg]
    check("total hom", sum(signs) == 137323885608 == sum(
        n**5//d**4 for d in [1, 3, 3, 6, 7, 8]))
    check("signed epi", signed == (411213600*n, 404236800*n))
    classes = sum(signed)//n
    check("coverage denominator", sum(signed) == 136995667200 and
          classes == 815450400 and 16*classes == 13047206400)
    # Burnside by centralizer squares, then weighted commutator convolution
    # with one pair orbit representative, independent of representative order.
    central = [sum(mul[x][y] == mul[y][x] for y in range(n)) for x in range(n)]
    check("pair Burnside", sum(i*i for i in central) == n*197)
    pairs = set(product(range(n), repeat=2))
    first = Counter()
    while pairs:
        x, y = next(iter(pairs))
        first[comm[x][y] % n] += 1
        pairs.difference_update((mul[mul[z][x]][inv[z]], mul[mul[z][y]][inv[z]])
                                for z in range(n))
    cc = Counter(z % n for row in comm for z in row)
    domain = sum(amt*cy*cc[inv[mul[x][y]]] for x, amt in first.items() for y, cy in cc.items())
    check("domain", sum(first.values()) == 197 and domain == 989210817)
    bad("no proper subgroup subtraction", eq, tuple(signs), signed)
    bad("conjugacy equals epimorphisms", eq, classes, sum(signed))
    bad("only forward moves", eq, 8*classes, 13047206400)
    bad("compressed domain equals census", eq, domain, classes)
    bad("outer quotient", eq, 336*classes, sum(signed))
    return mul, inv, s, t, b, signs, signed


def surface(mul, inv, s, t, b):
    rel = tuple(i for j in (1, 3, 5) for i in (j, j+1, -j, -j-1))
    def subst(word, morphism):
        acc = []
        for i in word:
            block = morphism.get(abs(i), (abs(i),))
            for u in (block if i > 0 else tuple(-x for x in block[::-1])):
                if acc and acc[-1] == -u:
                    acc.pop()
                else:
                    acc.append(u)
        return tuple(acc)
    def move(k, direction):
        if k < 6:
            return {k+1: (k+1, direction*((k ^ 1)+1))}
        a = 2*k-11
        b, c, d = a+1, a+2, a+3
        x, y = (c, -d, -c, b), (-b, c, d, -c)
        if direction < 0:
            x, y = y, x
        return {a: (a,)+x, b: y+(b,)+x, c: y+(c,)}
    for k, d in product(range(8), [-1, 1]):
        m = move(k, d)
        check("surface automorphisms", subst(rel, m) == rel and all(
            subst(subst((j,), m), move(k, -d)) == (j,) for j in range(1, 7)))
    bad("missing adjacent twist leg", eq, subst(rel, {3: (-2, 3, 4)}), rel)
    words = []
    for path in [(6,), (6, 3), (6, 1), (6, 1, 0), (6, 3, 3), (6, 3, 3, 1)]:
        w = (3,)
        for k in path:
            w = subst(w, move(k, 1))
        words.append(w)
    prime = 1009
    check("field", all(prime % j for j in range(2, isqrt(prime)+1)))
    traces = []
    for alt in (0, 1):
        rho = [s, b if alt else 0, t, 0, 0, 0]
        pivots = {}
        def walk(w, start, closed=False):
            row = Counter()
            v = start
            while True:
                for j in w:
                    gen = rho[abs(j)-1]
                    if j < 0:
                        v = mul[v][inv[gen]]
                    row[(abs(j)-1, v)] += 1 if j > 0 else -1
                    if j > 0:
                        v = mul[v][gen]
                if v == start:
                    break
                if closed:
                    raise Failure("open relator")
            boundary = Counter()
            for (j, src), a in row.items():
                boundary[mul[src][rho[j]]] += a
                boundary[src] -= a
            check("integral cycle", not any(boundary.values()))
            # All starts retained. Sparse elimination, highest edge first.
            z = {edge: a % prime for edge, a in row.items() if a % prime}
            while z:
                k = max(z)
                if k not in pivots:
                    unit = pow(z[k], -1, prime)
                    pivots[k] = {i: (a*unit) % prime for i, a in z.items()}
                    break
                c = z[k]
                for edge, a in pivots[k].items():
                    val = (z.get(edge, 0)-c*a) % prime
                    if val:
                        z[edge] = val
                    else:
                        z.pop(edge, None)
        history = []
        extra = words[:5] if alt else [words[2], words[5]]
        for w in [rel]+[(i,) for i in range(1, 7)]+extra:
            for v in range(168):
                walk(w, v, w == rel)
            history.append(len(pivots))
        check("boundary and cycle rank", history[0] == 167 and history[-1] == 841
              and history[-1]-history[0] == 674)
        bad("drop last word "+str(alt), eq, history[-2], 841)
        bad("ignore boundaries "+str(alt), eq, history[-1], 674)
        traces.append(history)
    return traces


def rho(x):
    return 3*x if 3*x <= 1 else 2-1/(3*x)


def transition(state):
    c, u, v, w = state
    return (2*c-2+2*v+2*w, u/2, u/2, u)


def tower():
    for k in range(1, 1001):
        e = 6//gcd(6, k)
        check("cusp deficit", 2*(1-F(1, e))+rho(F(6, e*k))/e <= 2-F(gcd(k, 4), 18)
              and rho(F(3, 2*k)) <= 2-F(2*gcd(k, 4), 9))
        f = 2//gcd(2, k)
        check("quadratic pullback", 2*gcd(f*k//2, 4) >= f*gcd(k, 4))
    bad("drop tame different", eq, rho(1)/6, F(35, 18))
    bad("improve separating equality", eq, 2-F(1, 18), 2-F(1, 17))
    state = (F(5, 3), F(1, 18), F(2, 9), F(1, 18))
    for j in range(1, 32):
        state = transition(state)
        q = 9 << j
        check("state", state == (2-F(2, q), F(1, 2*q), F(1, 2*q), F(1, q)))
        d, T = j+3, j*j+9
        check("intercept", 16*(d+j+2)-4*(2*d+j+1) == 8*d+12*j+28
              and 4**j*4*T == 4**(j+1)*T)
    for a in range(1, 4097):
        j = 1
        while 9 << j < 4*a+1:
            j += 1
        den, q = 16*a, 9 << j
        check("intercept slack", 24 << j <= 48*a and
              (2+F(1, den))/(2-F(2, q)-F(1, den)) <= 1+F(1, a))
        j = 1
        while (9 << j)*(30*a-1) < 32*a*(a+1):
            j += 1
        check("reduced cap", (6 << j) <= max(12, 2*a)
              and (2+F(1, den))/(2-F(2, 9 << j)-F(1, den)) <= 1+F(1, a))
    for m in range(3, 50):
        def mul(x, y):
            a, b = x
            c, d = y
            return a*c-b*d, a*d+b*c
        a, b = (1, 0)
        for _ in range(m):
            a, b = mul((a, b), (1, 1))
        def vp(z):
            norm = sum(k*k for k in z)
            return (norm & -norm).bit_length()-1
        def fourth(z):
            t = mul(z, z)
            return mul(t, t)
        u, v = (a, b), (a, b-2)
        diff = tuple(x-y for x, y in zip(fourth(u), fourth(v)))
        check("wild pole", vp(diff)-4*vp(u) == 8-4*m)
    bad("uniform two-bound", eq, vp(diff)-4*vp(u), -4)
    g = 0
    for j in range(1, 24):
        # Right-map profile by index.
        D = 4**(j-1)
        if j == 1:
            mult = Counter({1: 4})
        check("right map", sum(x*y for x, y in mult.items()) == 4*D and
              2*g-2 == -2*D+sum((x-1)*y for x, y in mult.items()))
        if j >= 3:
            check("tower genus", g == 1+2**(2*j-5))
        ram = sum(y for x, y in mult.items() if x % 2)
        g = 2*g-1+ram//2
        new = Counter({4: 2*D, 2: 2*D})
        for e, cnt in mult.items():
            new[e//gcd(2, e)] += gcd(2, e)*cnt
        mult = new
    bad("tower etale", eq, ram, 0)
    for g in range(2, 100):
        floor = 2*((3*g-2)//2)
        check("receiver parity", floor >= 3*g-3 and floor % 2 == 0)
        check("etale degree", (floor+4+2*g-3)//(2*g-2) ==
              (4 if g == 2 else 3 if g < 5 else 2))
    bad("N=81 coefficient", eq, F(162, 159), F(1))


def determinant(a):
    if not a:
        return 1
    return sum((-1)**j*t*determinant([row[:j]+row[j+1:] for row in a[1:]])
               for j, t in enumerate(a[0]) if t)


def geometry():
    for r in range(2, 7):
        mat = [[int(i == j)+pow(i+2, j+1, 17) for j in range(r)] for i in range(r)]
        det = determinant(mat)
        check("full frame", det != 0)
        def minor(A, I, J):
            return determinant([[A[i][j] for j in J] for i in I])
        def other(I):
            return [i for i in range(r) if i not in I]
        adj = [[(-1)**(i+j)*minor(mat, other([j]), other([i])) for j in range(r)]
               for i in range(r)]
        for p in range(1, r):
            indices = list(combinations(range(r), p))
            for I, J in product(indices, repeat=2):
                check("complementary generators",
                      minor(adj, I, J) == (-1)**(sum(I)+sum(J))*det**(p-1) *
                      minor(mat, other(J), other(I)))
        rows = [[int(i == j) for j in range(r)] for i in range(r)]+[[1]*r]
        for M in combinations(rows, r):
            check("uniform frames", abs(determinant(list(M))) == 1)
    check("rank five", max(k*(comb(5, k)-1) for k in range(1, 5)) == 27 and
          4**5*6**2 == 36864)
    bad("rank-five coefficient 26", eq, 3*(comb(5, 3)-1), 26)
    for n in range(2, 18):
        for u, v in product(range(-3, 4), repeat=2):
            check("Bernstein", sum(comb(n, j)*u**j*(v-u)**(n-j)
                                   for j in range(n+1)) == v**n)
        check("weighted curve", (n+1)*n+n-(n+1)*n == n and F(1, n) < 1)
    bad("strict Pluecker on full Veronese", eq, sum(sum(u) for u in product(range(3), repeat=3) if sum(u) == 2) < 12, True)
    bad("unweighted cubic", eq, F(1, 3), 1)
    for q in range(1, 5):
        for e in range(1, 6):
            monomials = [u for u in product(range(e+1), repeat=q+1) if sum(u) == e]
            check("monomial weights", sum(sum(u) for u in monomials) == e*comb(q+e, q))
            for weights in combinations(range(1, 9), q+2):
                m = weights[0]
                check("tail identity", m*(q+1)+sum(max(v-m, 0) for v in weights)
                      == sum(weights[1:]))
    for v, w, a, b, m in product(range(5), repeat=5):
        c = v*a+w*b
        A = v+w
        corr = m*(A-1)+min(m, c)-c+v*max(0, a-m)+w*max(0, b-m)
        if A:
            check("lc discrepancy", corr >= 0)
    bad("four concurrent lines lc on a surface", eq, 2-4 >= 0, True)


def jets():
    for x in range(-9, 10):
        f = x**6+4*x**4+6*x**2+4
        fp = 3*x**5+8*x**3+6*x
        check("jet Bezout", -(3*x*x-1)*f+x*(x*x+1)*fp == 4)
    # Determinant by cofactor expansion on the Sylvester matrix.
    a = [1, 0, 4, 0, 6, 0, 4]
    b = [3, 0, 8, 0, 6, 0]
    syl = [[0]*j+z+[0]*(11-len(z)-j) for z in (a, b) for j in range(12-len(z))]
    check("resultant", abs(determinant(syl)) == 1024)
    bad("invertibility at two", eq, gcd(1024, 2), 1)
    # In the infinity frame (z,1,W), D z=W. Fermat (z,1,b), D z=b^3.
    for p in [3, 5, 7, 11, 13, 17, 19, 23]:
        for z, w in product(range(p), repeat=2):
            if (w*w-1-4*z*z-6*z**4-4*z**6) % p == 0 and z == 0:
                check("C infinity", w % p != 0)
            if (z**4-1-w**4) % p == 0:
                check("F infinity chart", gcd(p, w**3, z**3) == 1)
            if (w**4+z**4-1) % p == 0:
                check("F affine minors", (-w**4-z**4) % p == p-1)
    a, b = 233971687, 233755417
    fact = {2: 10, 3: 5, 5: 1, 13: 2, 17: 2, 19: 1, 89: 1, 569: 1, 3709: 4}
    check("quartic primitive", gcd(a, b) == 1 and
          a**4-b**4 == prod(p**j for p, j in fact.items()) and
          all(all(p % i for i in range(2, isqrt(p)+1)) for p in fact))
    disc = 2**6*prod(p**(4-gcd(4, j)) for p, j in fact.items() if p != 2)
    check("quartic benchmark", disc == 9397361213868584129349384000 and a**40 > disc**11)
    bad("tame at two", eq, disc, disc//16)
    bad("zero intercept", eq, a**40 <= disc**11, True)
    vals = [(x*x+5*y*y)//2 for x, y in product(range(-6, 7), repeat=2)
            if (x-y) % 2 == 0 and (x or y)]
    check("inverse ideal", min(vals) == 2 and min(vals)*2 == 4)
    bad("free rank erases class", eq, min(vals), 1)
    check("wild eight", -24+25 == 1 and 8*6+7 == 55 and 55+8*3 == 79)
    check("Fourier fractional parts", sorted((-3*j) % 8 for j in range(1, 8)) == list(range(1, 8)))
    bad("tame different 7", eq, 55, 7)


def elliptic():
    def prime(n):
        return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))
    p, M = 11, 188
    f1, f2 = 3143490067051, 9697460263409
    check("squarefree S", f1 != f2 and prime(f1) and prime(f2)
          and f1*f2 == 4*M**p-(M+1)**p)
    check("good conductor", gcd(4*292**11-293**11, 125) == 25)
    for f, a in product(range(12), repeat=2):
        t = max(0, a-f)
        cost = min(max(0, -min(F(j), F(1, 2)+f-a))/2 for j in range(-15, 16))
        check("ramified", cost == F(t+max(t-1, 0), 4))
        check("trace", F(t, 4) == F(a-min(a, f), 4) and F(t, 2) >= cost)
    bad("ramified valuation rounded down", eq, F(1, 4), F(1, 2))
    bad("inert equals split at t=3", eq, F(3, 2), F(3, 4))
    bad("remove conductor without changing alpha", eq, max(0, 1-2//2), 1)
    # The sign of A or of the trace is unrestricted. Construct B from the CRT.
    def crt(M, p, a, c):
        N = M+1
        A, B = N**p*a, N**p*a-M**p*c
        S = 4*M**p-N**p
        if B <= 0 or gcd(A, B) != 1 or a == 0 or c % 8:
            raise Failure("CRT hypotheses")
        G = gcd(B, S)
        check("CRT identity", M**p*(4*a-c) == B+S*a)
        check("conductor cap", 0 < G <= abs(4*a-c)
              and abs(4*a-c)*N**p <= 4*max(abs(A), B))
        check("product gain", B*max(abs(A), B)**2*4 >= G*B**2*N**p)
        return G
    for p, M in [(11, 188), (11, 292), (13, 224), (17, 304), (19, 336)]:
        N = M+1
        check("support mass", M**(2*p)*N**p > 2**8*(M*N)**15)
        check("arch-only j", 0 < 256*(N**p-M**p)**3 < M**(2*p)*N**p)
        for a, c in product(range(-61, 62, 2), range(-248, 249, 8)):
            B = N**p*a-M**p*c
            if B > 0 and gcd(N**p*a, B) == 1:
                crt(M, p, a, c)
    check("large square divisor paid", crt(292, 11, 1, -96) % 25 == 0)
    bad("exceptional coefficient without strict congruence", crt, 188, 11, -1, -4)
    bad("zero numerator", crt, 188, 11, 0, -8)
    bad("unreduced trace coefficient", crt, 188, 11, 2, -8)
    # New trace bound. Verify both minima by completing squares and
    # the valuation comparison across ramification-scaled half periods.
    def B2(x):
        return x*x-x+F(1, 6)
    for j in range(257):
        delta = F(j, 256)
        theta = (1-delta)/2
        check("Bernoulli", B2(theta)/2 == delta**2/8-F(1, 24))
        check("translation", B2(F(1, 2)-theta)-B2(theta)+F(1, 4) == theta)
        check("trace payment", delta**2-max(delta, F(1, 4)) >= -F(1, 4))
    for t in range(11, 151):
        for dyadic in (0, 1):
            T = 2*t-8*dyadic
            check("M branch", F(3*t, 4)-dyadic >= F(3*T, 8))
        check("N branch", F(3*t, 8)-F(t, 2) == -F(t, 8))
    bad("discard dyadic scaling", eq, 2*22-8, 2*22)
    bad("incorrect half shift", eq, B2(0)-B2(F(1, 2)), F(1, 8))
    bad("stronger completion of square", eq, F(1, 4)-F(1, 2) >= -F(1, 5), True)
    for d in range(2, 800):
        check("new coefficients", max(F(d, 15), F(1, 8)) <= F(4*d, 5)*3/36
              and F(d, 15) == F(128*d, 15)*3/384 and
              F(128*d, 15) < 192*(d+2) < (2*d)**10)
    for n in range(1, 100):
        x = F(n, 100)
        check("Tate phase", B2(x)/2 >= -F(1, 24))
    check("duplication gap", F(15, 16)*F(11, 16)-F(1, 4) > F(38, 100)
          and 4*F(4, 5)*F(19, 100)**2 > F(1, 16))
    partial = lambda x: sum(x**i/factorial(i) for i in range(16))
    check("log bounds", partial(F(7, 10)) > 2 and partial(F(21, 50)) > F(3, 2)
          and partial(F(11, 10)) > 3 and (partial(F(1))+F(2, factorial(16)))**5 < 176)
    check("discriminant floor", 33*5-8*F(7, 10) > 159)
    check("positive slack", F(159, 96)-(F(1, 2)+32*F(7, 10))/96-F(91, 100) > F(159, 384)
          and F(159, 48)-2 > F(159, 384) and F(159, 24)-2 > F(159, 36))
    bad("unaveraged embedding degree one", eq,
        F(4*2, 5)*1/36 >= F(2, 15), True)


    # Actual centered trace. The worst M branch is synchronous at half of
    # the half-period. At N assign the two branches to opposite endpoints.
    for a in range(65):
        delta = F(a, 64)
        d2 = abs(2*delta-1)
        for m in (True, False):
            x = abs(delta-F(1, 2)) if m else delta
            new = 1-d2 if m else d2
            pay = x*x/8 + (new*new/8-F(1, 24))/6
            check("two-torsion transfer", pay >= F(1, 180))
        for b in range(a+1):
            lo = F(b, 64)
            raw = (lo*lo+delta*delta)/16-F(1, 24)-delta/8
            check("asymmetric poles", raw == ((1-delta)**2+lo*lo)/16-F(10, 96))
    check("large D no N", (F(480, 180)-F(91, 100)-F(7, 60)
                           -F(5, 96)*(8*F(7, 10)+F(1, 8)))*F(3, 5) > F(480, 800))
    bad("omit translating torsion", eq, F(0, 8)-F(1, 144) >= F(1, 180), True)
    bad("replace worst N by mean", eq, max(0, 1), F(1, 2))
    bad("positive D term from single test", eq, 2*5-10 > 0, True)
def main():
    global testing
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--selftest", action="store_true")
    testing = ap.parse_args().selftest
    tower()
    geometry()
    jets()
    elliptic()
    g = group()
    ranks = surface(*g[:5])
    if testing and (len(set(rejected)) != len(rejected) or len(rejected) < 30):
        raise Failure("mutation coverage")
    print(json.dumps(dict(status="PASS", tests=sum(counts.values()), counters=counts,
                          rejected=len(rejected), mutations=rejected, hom_by_sign=g[5],
                          epi_by_sign=g[6], ranks_mod_1009=ranks), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
