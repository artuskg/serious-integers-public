"""An infinite totally real symmetric family. Independent local witnesses and exact orbit checks."""
from itertools import combinations, product
from fractions import Fraction as Q
from math import comb, gcd, factorial
from subprocess import run
from sympy import Poly, symbols, diff, expand, factor_list, discriminant
from sympy.combinatorics import Permutation, PermutationGroup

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


C, A, B = 2610**2, 350, 2030
check(A*5220+B < C//2)
check(C//2 > 1 and 3*C//2 < 5220**2)
check(C % (9*29*25) == 0)
check((A % 9, A % 29, A % 5) == (8, 2, 0))
check((B % 9, B % 29, B % 25) == (5, 0, 5))
kill((725 % 25) != 0)
check(pow(2, 28, 29) == 1 and pow(2, 14, 29) != 1 and pow(2, 4, 29) != 1)
for h in range(1, 100):
    n = 3*7**(h-1)
    check(n % 6 == 3 and pow(2, n, 9) == 8)
    check(pow(2, n, 29) != 1)
    check(pow(2, n, 7**h) == 1)
    check(pow(2, n, 7**(h+1)) != 1)
    check(pow(2, n//3, 7**h) != 1)
    if h > 1:
        kill(pow(2, n//7, 7**h) == 1)
    check(pow(29, 7**h, 7**(h+1)) == 1)
    kill(pow(29, 7**(h-1), 7**(h+1)) == 1)
    check((1-A-B) % 3 == 0 and (1-A-B) % 9 != 0)
    kill((1-A-(B+6)) % 9 != 0)
for h in range(1, 6):
    n = 3*7**(h-1)
    for j in range(1, n):
        kill(pow(2, j, 7**h) == 1)
    if h > 1:
        # Reducing the orbit divisibility by one factor of seven would allow a block.
        check(pow(2, n//7, 7**(h-1)) == 1)

# All irreducible factors modulo 29 for the first explicit polynomial.
X = symbols("X")
P = X
for j in range(3):
    P = expand(P**2-C)
F = Poly(P-A*X-B, X)
check(F.degree() == 8 and F.is_irreducible)
check(all(int(x) % 5 == 0 for x in F.all_coeffs()[1:]))
check(int(F.nth(0)) % 25 != 0)
check(F.gcd(F.diff()).degree() == 0)
check(Poly(F, X, modulus=3).gcd(Poly(F.diff(), X, modulus=3)).degree() == 1)
check(int(F.eval(1)) % 9 == 6)
check(sorted((g.degree(), mult) for g, mult in Poly(F, X, modulus=29).factor_list()[1])
      == [(1, 1), (7, 1)])
disc = int(F.discriminant())
check(disc % 3 == 0 and disc % 9 != 0)
check(disc % 5**7 == 0 and disc % 5**8 != 0)
check(0 < disc < (2*10440**3)**8)
kill(disc == 0)
# Independent PARI arithmetic on this actual octic with large coefficients.
expr = str(F.as_expr()).replace("**", "^").replace("X", "x")
res = run(["gp", "-f", "-q", "-s", "128000000"],
          input=f"P={expr};print(poldegree(P),\" \",polisirreducible(P),\" \",polsturm(P),\" \",nfdisc(P),\" \",polgalois(P)[1]);\n",
          capture_output=True, text=True, check=True)
check(not res.stderr.strip())
n, ir, reals, fd, order = map(int, res.stdout.split())
check((n, ir, reals, order) == (8, 1, 8, factorial(8)))
check(disc % fd == 0 and fd % 5**7 == 0)
kill(order <= factorial(7))
# The prime degree 29 orbit and transposition can be positioned arbitrarily in a primitive group.
G = PermutationGroup(Permutation(list(range(1, 8))+[0]), Permutation(0, 1, size=8))
check(G.order() == factorial(8))
H = PermutationGroup(Permutation(list(range(1, 8))+[0]), Permutation(0, 2, size=8))
kill(H.order() == factorial(8))
# The real-height inequality is algebraic after restricting to 0 <= y <= 1.
for i in range(1001):
    y = Q(i, 1000)
    check(27*y*y*(1-y*y)**2 <= 4)
    check(4-27*y*y*(1-y*y)**2 == (1-3*y*y)**2*(4-3*y*y))
    if y and y < 1:
        x = 1/y
        check(abs(x*(x*x-1))/x**4 == y*(1-y*y))
        if y < Q(1, 2):
            kill(27*(abs(x*(x*x-1))/x**3)**2 <= 4)
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
