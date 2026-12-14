"""Formal local tests for strict order, weights, logarithmic determinants and a nonsplit node."""
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from sympy import Matrix, Poly, expand, symbols, diff, cancel, Rational, factor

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


# Intrinsic derivative center over the base, after mixing with a spectator.
for c in range(2, 6):
    x = symbols("x0:"+str(c+1))
    n = c + 1
    z = [x[i]+2*x[(i+1) % c]+x[-1] for i in range(c)]
    tang = Matrix(z).jacobian(x)
    check(tang.rank() == c)
    poly = Poly(prod(z), *x)
    # A unit factor and coordinate changes of order >=2 only change degrees >c.
    rows = []
    for seq in combinations_with_replacement(range(n), c-1):
        part = poly
        for i in seq:
            part = part.diff(x[i])
        check(part.total_degree() <= 1)
        rows.append([part.coeff_monomial(xx) for xx in x])
    M = Matrix(rows)
    check(M.rank() == c == M.col_join(tang).rank())
    kill(M.rank() == c+1)
    # Dropping mixed derivatives would miss a transverse crossing.
    if c > 2:
        kill(any(diff(prod(x[:c]), xx, c-1) != 0 for xx in x[:c]))
    # The highest-order terms of a nonlinear change cannot alter the linear test.
    if c <= 4:
        h = Poly((1+x[-1])*prod(z[i]+x[i]**2 for i in range(c)), *x)
        check(all(sum(k) > c for k, val in (h-poly).terms() if val))
        kill(all(sum(k) > c for k, val in h.terms() if val))

# Determinantal blowup for all distinguished indices, including a prior boundary.
for c in range(2, 9):
    z = symbols("z0:"+str(c+1))
    for j in range(c):
        X = [z[i] if i in (j, c) else z[j]*z[i] for i in range(c+1)]
        J = Matrix(X).jacobian(z).det()
        check(J == z[j]**(c-1))
        check(cancel(prod(X[:c])/J) == prod(z[:c]))
        kill(cancel(prod(X[:c])/J) == prod(z[:c])/z[j])
        for old in (1, 3, 9):
            check(cancel(prod(X[:c])*X[-1]**old / (J*z[-1]**(old-1))) == prod(z))
            kill(cancel(prod(X[:c])*X[-1]**old / (J*z[-1]**(old-1))) == prod(z)*z[j])
        for vals in product((0, 1, -2), repeat=c-1):
            order = sum(v == 0 for v in vals)
            check(order < c)
            if order == c-1:
                kill(order+1 < c)
        for b in (1, 2, 5):
            diag = prod(diff(t**b, t)/t**b for t in z)
            check(cancel(diag*prod(z)) == b**(c+1))
            if b > 1:
                kill(cancel(diag*prod(z)) == b)

# Iterate strict orders, allowing any proper subcollection through each point.
def visit(c, old, dim):
    check(c + len(old) <= dim)
    check(all(a > b for a, b in zip(old, old[1:])))
    check(sum(old)-sum(x-1 for x in old) == len(old))
    if c < 2:
        return
    for nxt in range(c):
        visit(nxt, old+(c,), dim)


for c in range(2, 13):
    visit(c, (), c)

# Two conjugate lines, smooth after one blowup. Keep every mixed term explicitly.
x, y, u, t = symbols("x y u t")
for d in (2, 3, 5, 7, 11):
    h = x**2-d*y**2
    check(Matrix([h]).jacobian([x, y]).subs({x: 0, y: 0}).is_zero_matrix)
    for a, b in product(range(4), repeat=2):
        # f = h^a(1+x), g = h^b(1+y), logarithmic coefficient times h.
        L = Matrix([[a*diff(h, v)/h+diff(1+x, v)/(1+x) for v in (x, y)],
                    [b*diff(h, v)/h+diff(1+y, v)/(1+y) for v in (x, y)]])
        kill(cancel(L.det()*h).subs({x: 0, y: 0}) != 0)
    strict = cancel(h.subs({x: u*t, y: u})/u**2)
    check(strict == t**2-d)
    check(Poly(diff(strict, t), t).gcd(Poly(strict, t)).degree() == 0)
    # Pull back dx ^ dy and multiply the logarithmic ratio by h.
    pull = Matrix([u*t, u]).jacobian([u, t]).det()
    coeff = Matrix([u, strict]).jacobian([u, t]).det()
    check(cancel(coeff/(u*strict*pull)*u**2*strict) == -2*t)
    kill(Poly(-2*t, t).gcd(Poly(strict, t)).degree() > 0)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill((p**2) % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 2*3*5)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
