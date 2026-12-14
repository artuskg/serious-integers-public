"""Dynamic digit jets: collision derivative, divided differences, trace activation and all mixed orders."""
from math import comb
from sympy import symbols, Poly, expand, diff, Matrix, cancel, rem, radsimp, sqrt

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


X, T, Z = symbols("X T Z")


def iterate(coeff, m):
    P = [X]
    for a, b in coeff[:m]:
        P.append(expand(P[-1]**2+a*P[-1]+b))
    return P


def monomials(P, n):
    out = [1]
    for x in P[:n]:
        out += [expand(t*x) for t in out]
    return out


# The binary digits are a monic integral triangular basis even with linear terms.
for C in ([(0, -2), (0, -2), (0, -2), (0, -2)],
          [(1, 2), (-1, 3), (-2, 0), (0, -5)]):
    P = iterate(C, 4)
    E = monomials(P, 4)
    A = Matrix([[Poly(E[i], X).nth(j) for j in range(16)] for i in range(16)])
    check(A.det() == 1)
    check(all(y.is_Integer for y in A.inv()))
    for i in range(1, 16):
        Q = [j for j in range(4) if (i >> j) & 1]
        for r in (-2, 0, 3):
            dd = 0
            for j in Q:
                term = 1
                for k in Q:
                    if k > j:
                        term *= P[k]
                    if k < j:
                        term *= P[k].subs(X, r)
                for k in range(j):
                    term *= P[k]+P[k].subs(X, r)+C[k][0]
                dd += term
            check(expand((X-r)*dd - E[i]+E[i].subs(X, r)) == 0)
            check(dd.subs(X, r) == diff(E[i], X).subs(X, r) if hasattr(dd, "subs")
                  else dd == diff(E[i], X).subs(X, r))
            if i > 1:
                kill(expand((X-r)*dd-E[i]+E[i].subs(X, r)+1) == 0)
    for i in range(4):
        d = 1
        for j in range(i):
            d *= 2*P[j]+C[j][0]
        check(expand(diff(P[i], X)-d) == 0)
    # The repeated root can always be separated before interpolation.
    for mult in (1, 2, 3):
        f = (X**3-X-1)**mult*(X+4)
        G = diff(f, X, mult-1)
        check(rem(G, X**3-X-1, X) == 0)
        check(rem(diff(G, X), X**3-X-1, X) != 0)
        if mult > 1:
            kill(rem(diff(f, X), X**3-X-1, X) != 0)

# Mixed rectangle: reduce power j against a new independent scalar shift.
for s in range(2, 8):
    q = 2*s
    for j in range(q, 2*q):
        p = expand(sum(comb(j, a)*T**(j-a)*(X-T)**a for a in range(q)))
        check(Poly(p, X).degree() < q)
        R = Poly(expand((X**j-p).subs(X, T+Z)), Z, T)
        check(all(i >= q for (i, k), c in R.terms() if c))
        # Checking only s terms would leave a mixed monomial.
        W = symbols("W")
        missing = sum(comb(j, h)*(1+W)**(j-h)*(Z-W)**h for h in range(s, j+1))
        mixed = Poly(expand(missing), Z, W).coeff_monomial(Z**(s-1)*W)
        check(mixed == -s*comb(j, s))
        kill(mixed == 0)

# Exact trace terminal step for a splitting quadratic. Represent sqrt(2) by a radical.
for s in (2, 3, 4):
    q = 2*s
    a = sqrt(2)
    g = (X**2-2)*(X**2-3*X+1)
    def quot(root):
        return cancel(g/(X-root), extension=a)
    u0, u1 = quot(a), quot(-a)
    for y0, y1 in ((1, 0), (0, 1), (3, -2)):
        y = y0+y1*a
        # The other embedding contributes only in order >=q.
        check(expand(u0.subs(X, a)-diff(g, X).subs(X, a)) == 0)
        check(expand(u1.subs(X, a)) == 0)
        R1 = expand(u0**q+u1**q)
        Ry = expand((y0+y1*a)*u0**q+(y0-y1*a)*u1**q)
        check(all(c.is_Integer for c in Poly(Ry, X).all_coeffs()))
        check(all(c.is_Integer for c in Poly(R1, X).all_coeffs()))
        check(expand(Ry-y*R1+2*y1*a*u1**q) == 0)
        shift = expand(radsimp(1/R1.subs(X, a)))
        check(cancel(1-shift*R1.subs(X, a), extension=a) == 0)
        kill(cancel(1-shift*2*R1.subs(X, a), extension=a) == 0)
        # A sparse joint jet at the algebraic center, using integer addition in Z[sqrt 2].
        def mul(A, B):
            out = {}
            for (i, j), x in A.items():
                for (k, l), z in B.items():
                    if i+k < s and j+l < s:
                        u = (i+k, j+l)
                        out[u] = expand(out.get(u, 0)+x*z)
            return {u: v for u, v in out.items() if v != 0}
        def add(A, B, sign=1):
            out = A.copy()
            for u, v in B.items():
                out[u] = expand(out.get(u, 0)+sign*v)
            return {u: v for u, v in out.items() if v != 0}
        def jet(V):
            return {(i, 0): expand(c) for (i,), c in Poly(expand(V.subs(X, a+Z)), Z).terms() if i < s}
        one = {(0, 0): 1}
        t = {(0, 0): shift, (0, 1): 1}
        err = add(one, mul(t, jet(R1)), -1)
        h = one
        for _ in range(q-1):
            h = add(one, mul(h, err))
        check(mul(mul(t, jet(Ry)), h) == {(0, 0): y})
        if y1:
            kill(mul(t, jet(Ry)) == {(0, 0): y})

for m in range(2, 2000):
    t = (2*m-1).bit_length()
    M = 2**t
    check(2*m <= M < 4*m)
    check((M-1)//m <= 3)
    if M > 2*m:
        kill((M-1)//m == 1)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(diff(X**p, X).subs(X, 1) % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
