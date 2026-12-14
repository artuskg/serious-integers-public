"""Primitive factors, trace projectors, specialization and bad prime support for archive coordinates."""
from itertools import product
from math import comb, factorial
from subprocess import run
from sympy import Matrix, Poly, symbols, resultant, expand, factorint, diff, cancel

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


X, W, Y = symbols("X W Y")


def norm(f):
    return sum(abs(int(x)) for x in f.coeffs())


# Products with cancellation. The primitive factor can have larger length than the product.
for d in range(2, 12):
    h = Poly(sum(Y**i*X**(d-1-i) for i in range(d)), X, Y)
    p = h*Poly(Y-X, X, Y)
    check(norm(h) == d and norm(p) == 2)
    check(norm(h) <= 2**sum(h.degree_list())*norm(p))
    if d > 2:
        kill(norm(h) <= norm(p))
for a, b, d in product((1, 2, -3), (2, -5, 1), (2, 3, 5)):
    H = (X+a)*Y**d + (W+b)*Y + X*W-1
    p = Poly(H, X, W, Y)
    g = max(int(p.total_degree()), norm(p).bit_length())
    R = resultant(H, diff(H, Y), Y)
    D = Poly(expand((X+a)*(X*W-1)*R), X, W)
    check(not D.is_zero)
    check(D.total_degree() <= (2*g+2)*g)
    check(norm(D) <= 2**(4*(g+1)**3))
    check(Poly(resultant(H**2, diff(H**2, Y), Y), X, W).is_zero)
    kill(Poly(resultant(H**2, diff(H**2, Y), Y), X, W) == Poly(R, X, W))

# Rank-four tensor algebra with y^2=z^2=X, and its rank-two diagonal component.
I = Matrix.eye(4)
y = Matrix([[0, X, 0, 0], [1, 0, 0, 0], [0, 0, 0, X], [0, 0, 1, 0]])
z = Matrix([[0, 0, X, 0], [0, 0, 0, X], [1, 0, 0, 0], [0, 1, 0, 0]])
check(y*y == z*z == X*I)
check(y*z == z*y)
basis = (I, y, z, y*z)
tr = Matrix([[(a*b).trace() for a in basis] for b in basis])
check(tr.det() == 4**4*X**4)
e = (I+y*z/X)/2
check(e*e == e)
check((y-z)*e == Matrix.zeros(4))
check(e.rank() == 2)
kill(e.rank() == len(basis))
kill((2*e)**2 == 2*e)
for p in (2, 3, 5, 7, 11):
    for x in range(p):
        good = 2*x % p != 0
        check((int(tr.det().subs(X, x)) % p != 0) == good)
        if good:
            M = ((2*X*e).subs(X, x)*pow(2*x, -1, p)).applyfunc(lambda v: int(v) % p)
            check(all(int(a) % p == 0 for a in M*M-M))
            check(all(int(a) % p == 0 for a in (y-z).subs(X, x)*M))
        elif x:
            kill(int(tr.det().subs(X, x)) % p != 0)
# Number field specializations compare field versus polynomial discriminants.
result = run(["gp", "-f", "-q"], input="""
for(m=2,9,forprime(l=2,43,P=x^m-l; print(m," ",l," ",nfdisc(P)," ",poldisc(P))));
""", text=True, capture_output=True, check=True)
check(not result.stderr.strip())
rows = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
check(len(rows) == 8*14)
for m, l, disc, pd in rows:
    check(abs(pd) == m**m*l**(m-1))
    check(pd % disc == 0)
    check(set(factorint(abs(disc))) <= set(factorint(m*l)))
    check(disc % l == 0)
    if pd != disc:
        kill(pd == disc)
    if m == 2 and l == 3:
        kill(set(factorint(abs(disc))) <= {3})

# Coefficient budget: use integer bit lengths to avoid floating point.
for g in range(1, 201):
    t = g+1
    check(2*t*t + 2*g*(t*t+g) + (factorial(2*g)-1).bit_length() <= 4*t**3)
    check(t*t+4*t+1 <= 4*t*t)
    check(4*t*t*(2*g+2)*g <= 8*t**4)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    res = resultant(Y**p-X, p*Y**(p-1), Y)
    check(all(a % p == 0 for a in Poly(res, X).all_coeffs()))
    kill(any(a % p for a in Poly(res, X).all_coeffs()))
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
