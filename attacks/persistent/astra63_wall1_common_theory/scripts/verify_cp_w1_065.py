"""Wild logarithmic Euler module. Eisenstein towers, normalized defect derivatives and mixed images."""
from itertools import product
from math import comb
from subprocess import run
from sympy import symbols, diff, resultant, expand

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


def vp(n, p):
    if n == 0:
        raise ValueError("zero")
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def c(x, p):
    return (x**p+1-(x+1)**p)//p


def dc(x, p):
    return x**(p-1)-(x+1)**(p-1)


# On a fixed residue disc the divided additive defect with X^q-X preserves distance.
for p in (2, 3, 5, 7, 11):
    for x in range(-12, 13):
        g = x**p-x
        y = c(g, p)
        v = dc(g, p)*(p*x**(p-1)-1)
        check(y % p == 0 and v % p == 1)
        if x and x % p == 0:
            check(vp(y, p) == vp(x, p))
            check((x*v-y) % (p**(vp(x, p)+1)) == 0)
            kill(vp(p*y, p) == vp(x, p))
        for i in range(1, 6):
            z = x+p**i
            check(vp(c(z**p-z, p)-y, p) == i)
            kill(vp(p*(c(z**p-z, p)-y), p) == i)
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    # A direct X^p-X test can fail in a larger residue field.
    if p == 3:
        # F9=F3[i], i^2=-1. i^3-i=i.
        check(((-1)-1) % 3 == 1)
        kill(((-1)-1) % 3 == 0)

# Uniformizers: Q_p(pi) with pi^a=p, and rho^b=pi.
# The generator coefficient in dlog(pi)=b dlog(rho) has valuation a*b*v_p(b).
for p, a, b in product((2, 3, 5, 7), range(1, 13), range(1, 13)):
    la = a*(1+vp(a, p))
    lb = a*b*(1+vp(a*b, p))
    wild = a*b*vp(b, p)
    rel_diff = b-1+wild
    check(lb == b*la+wild)
    check(lb-1 == b*(la-1)+rel_diff)
    if wild:
        kill(lb == b*la)
        kill(rel_diff == b-1)
    for v in (0, 1, la//2, la-1, la, la+1):
        check(max(0, lb-wild-b*v) == b*max(0, la-v))
        if wild and v == 0:
            kill(max(0, lb-b*v) == b*max(0, la-v))

# Non-binomial Eisenstein equations give smaller wild corrections.
# f=T^a+p*g, g(0) a unit, and beta=a-T*g'/g.
T = symbols("T")
items = []
for p, a, k in product((2, 3, 5, 7), range(2, 9), range(1, 4)):
    if k >= a:
        continue
    g = 1+T**k
    f = T**a+p*g
    diff_ord = min(a*vp(a, p)+a-1, a*(1+vp(k, p))+k-1)
    # beta*g = a+(a-k)T^k
    w = min(a*vp(a, p), a*vp(a-k, p)+k)
    check(diff_ord-a+1 == w)
    check(expand(T*diff(f, T)-a*f+p*(a*g-T*diff(g, T))) == 0)
    check(vp(int(resultant(f, diff(f, T), T)), p) == diff_ord)
    if p == a and k == 1:
        check(w == 1)
        kill(w == a*vp(a, p))
    items.append((p, a, k, diff_ord))
cmd = "\n".join(f"print(valuation(nfdisc(x^{a}+{p}*(1+x^{k})),{p}));"
                for p, a, k, _ in items)
result = run(["gp", "-f", "-q"], input=cmd+"\n", text=True, capture_output=True, check=True)
check(not result.stderr.strip())
values = list(map(int, result.stdout.split()))
check(len(values) == len(items))
for val, (_, _, _, expected) in zip(values, items):
    check(val == expected)
    if val > 1:
        kill(val == expected-1)

# One cyclic target, even at crossings. Compute actual subgroup cardinalities in the unramified case.
for p in (2, 3, 5, 7):
    for vals in product(range(1, p+2), repeat=3):
        line = {sum(a*b for a, b in zip(vals, u)) % p for u in product(range(p), repeat=3)}
        check(len(line) == (p if any(v % p for v in vals) else 1))
        if all(a % p for a in vals):
            kill(len(line) == p**3)
        restricted = {(vals[0]*x+vals[1]*(p-x)) % p for x in range(p)}
        check(len(restricted) == (1 if (vals[0]-vals[1]) % p == 0 else p))
        if len(restricted) == 1 and vals[0] % p:
            kill(len(restricted) == len(line))
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
