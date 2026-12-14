"""Exact trace splitting, integral line arithmetic and double Taylor checks."""
from fractions import Fraction as Q
from math import comb, factorial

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


def negbin(i, m, h):
    v = Q(1)
    for r in range(h):
        v *= Q(-i - r*m, m*(r+1))
    return v


def terminal(m, q, i, B):
    out = [Q(0)] * (q*m)
    for h in range(q):
        for j in range(h+1):
            out[i+j*m] += Q(B, m)*negbin(i, m, h)*comb(h, j)*(-1)**(h-j)
    return out


def taylor(f, h):
    return sum(c * comb(j, h) for j, c in enumerate(f) if j >= h)


for s in range(2, 6):
    q = 2*s
    for m in (2, 3, 4, 5, 7, 8, 13, 17, 24):
        B = m**q * factorial(q-1)
        for i in range(m):
            f = terminal(m, q, i, B)
            for j, c in enumerate(f):
                check(c.denominator == 1 and (not c or (j-i) % m == 0))
            for h in range(q):
                check(taylor(f, h) == (B//m if h == 0 else 0))
        R = [0]+[(-1)**(a+1)*comb(q, a)*B**(a-1) for a in range(1, q+1)]
        for h in range(q):
            c = sum(R[a] * comb(a, h) * Q(1, B)**(a-h) for a in range(h, q+1))
            check(c == (Q(1, B) if h == 0 else 0))
        kill(all(c.denominator == 1 for c in terminal(m, q, 1, m)))
    for k in (1, 2, 4, 8, 16, 64):
        for r in {0, k//2, k-1}:
            for a in range(q, 2*q):
                i = r+a*k
                # Coefficients of X^n (v_k T)^b, with z_i suppressed.
                P = {}
                for h in range(q):
                    for u in range(h+1):
                        key = r+u*k, a-u
                        P[key] = P.get(key, 0) + comb(a, h)*comb(h, u)*(-1)**(h-u)
                for (n, b), c in P.items():
                    check(n < q*k and b < 2*q and n == i-k*b)
                    check(abs(c) <= 3**(2*q))
                # X=1+E and v_k T=1+Z are independent parameters.
                for h in range(q):
                    for j in range(q-h):
                        c = sum(w*comb(n, h)*comb(b, j) for (n, b), w in P.items())
                        check(c == (comb(i, h) if j == 0 else 0))
                kill(all(n == i + k*b for n, b in P))
                kill(sum(c*comb(b, q) for (n, b), c in P.items()) == 0)

# Cyclotomic trace in Z[zeta_l], coordinates 0,...,l-2.
# Relative conjugate ratios run over the l-th roots with one term missing.
for l in (3, 5, 7, 11, 17, 23):
    def reduce_z(a):
        return [x-a[-1] for x in a[:-1]]
    for j in range(l-1):
        terms = [l-1 if (i-j) % l == 0 else -1 for i in range(l)]
        expected = [l * int(j == k) for k in range(l-1)]
        check(reduce_z(terms) == expected)
        kill(reduce_z(terms[:-1]+[0]) == expected)
        kill(reduce_z(terms) == [(l-1)*int(j == k) for k in range(l-1)])

# Irreducible m-th root of 2, trace by the regular matrix.
for m in (2, 3, 4, 6, 8, 13):
    for i in range(m):
        for j in range(m):
            tr = sum(Q(2)**((c+j-i)//m) for c in range(m) if (c+j-i) % m == c)
            check(tr == m*int(j == i))

# Nonprincipal line. Write e=(a+b*sqrt(-5))/2.
for a in range(-25, 26):
    for b in range(-25, 26):
        check(((a*a-5*b*b) % 2 == 0) == ((a+b) % 2 == 0))
        if (a+b) % 2 == 0:
            check(Q(2)*Q(a*a-5*b*b, 2) == a*a-5*b*b)
            check(2*Q(a, 2) == a and 2*Q(b, 2) == b)
kill(any(a*a+5*b*b == 2 for a in range(-2, 3) for b in range(-2, 3)))
kill(Q(6, 4).denominator == 1)
for p in (2, 3, 5, 7, 11, 17):
    for k in (1, 2, 3):
        n = p**k
        check(all(comb(n, i) % p == 0 for i in range(1, min(n, 32))))
        kill(n % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 2*3*5)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
