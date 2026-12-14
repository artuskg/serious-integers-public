"""Exact tests for the centred integral packet. Python 3.12, no dependencies."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod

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


def subsets(m):
    return [s for k in range(m + 1) for s in combinations(range(m), k)]


def poly(s, t=0, centred=True):
    f = {(): 1}
    for i, j in enumerate(s):
        a = t - i + (len(s) // 2 if centred else 0)
        f = {**{u: v * a for u, v in f.items() if a},
             **{u + (j,): v for u, v in f.items()}}
    return f


def linear(rows):
    ans = Counter()
    for weight, row in rows:
        for s, c in row.items():
            ans[s] += weight * c
    return {u: v for u, v in ans.items() if v}


def shift(s, sign, swap=False, two=2):
    r = len(s)
    col = {s: 1}
    if r:
        col.update({t: sign for t in combinations(s, r - 1)})
    if r >= 2 and ((sign > 0) == (r % 2 == 0)) != swap:
        col.update({t: two for t in combinations(s, r - 2)})
    return col


def norm(row):
    return sum(map(abs, row.values()))


def diff(s, p):
    return linear(((-1)**(p - j) * comb(p, j), poly(s, j))
                  for j in range(p + 1))


for m in range(1, 9):
    box = subsets(m)
    check(sum((2 * len(s) - m)**2 for s in box) == m * 2**m)
    check(sum(len(s) for s in box) == m * 2**(m - 1))
    cols = []
    for s in box:
        f = poly(s)
        check(f[s] == 1 and all(set(t) <= set(s) for t in f))
        for sign in (-1, 1):
            a = shift(s, sign)
            check(linear((c, poly(t)) for t, c in a.items()) == poly(s, sign))
            check(linear((c, shift(t, -sign)) for t, c in a.items()) == {s: 1})
            check(norm(a) <= 1 + len(s)**2)
            cols.append(norm(a))
            if len(s) > 1:
                kill(linear((c, poly(t)) for t, c in
                            shift(s, sign, swap=True).items()) == poly(s, sign))
        for p in (2, 3, 5, 7):
            d = diff(s, p)
            e = linear([(1, poly(s, p)), (-1, f), (-1, d)])
            check(all(c % p == 0 for c in e.values()))
            check(all(c % p == 0 for c in d.values()))
            if s:
                check(e[s[:-1]] == p)
                kill(all(c % (p*p) == 0 for c in e.values()))
            if len(s) >= p:
                check(d[s[:-p]] == factorial(p))
                kill(d[s[:-p]] == 1)
    check(max(cols) == 1 + m*m)
    check(norm(poly(box[-1])) == factorial(1 + m//2) * factorial((m+1)//2))
    for sign in (-1, 1):
        check(max(norm(shift(s, sign)) for s in box) >= 1 + m)
    if m > 1:
        s = box[-1]
        sign = 1 if m % 2 == 0 else -1
        kill(linear((c, poly(t)) for t, c in shift(s, sign, two=1).items())
             == poly(s, sign))
        kill(poly(s) == {s: 1})

for n in range(2001):
    m = ((n + 1)**2 + 3) // 4
    k = (1 + m*m)**2
    check(4*m >= (n + 1)**2)
    check(m <= 2**n)
    check(k <= 2**(4*n + 2))
    check(3*k**3 + 1 < 2**(12*n + 90))
    if n >= 73:
        check(4*n + 2 < m // 2 or 2*(4*n + 2) < m)
        kill(m < 4*n + 30)

for p, j in product((2, 3, 5, 7), (1, 2, 3)):
    q = p**j
    check(all(comb(q, i) % p == 0 for i in range(1, q)))
    kill(factorial(p) % p != 0)

check(comb(32, 5) == 2**5 * 7 * 29 * 31)
kill({2, 3, 5} == {2, 7, 29, 31})
m = 37**2
check(Fraction(1, 4*m) <= Fraction(1, 74**2))
check((1 + m*m)**2 < 2**42)
kill(42 >= 72**2 // 16)
print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
