"""Cyclic Hermite transport with logarithmic local parameters."""
from fractions import Fraction as F
from math import comb, gcd
from sympy import Matrix, Rational, I, eye, expand, im, re, sqrt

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


def combine(a, b, limit):
    c = [F(0)] * min(limit, len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j in range(min(len(b), len(c)-i)):
            c[i+j] += x*b[j]
    return c


def cardinal(m, n):
    h = [F(comb(m,k+1),m) for k in range(n)]
    power = [F(1)]
    for _ in range(n):
        power = combine(power, h, n)
    inv = [F(1)]
    for i in range(1, n):
        inv.append(-sum(inv[j]*power[i-j] for j in range(i)))
    check(combine(power, inv, n) == [1]+[0]*(n-1))
    for j, x in enumerate(inv):
        check(m**j % x.denominator == 0)
        check(abs(x) <= 2**(n+2*j)*m**j)
    p = [F(1)]
    for _ in range(n):
        p = combine(p, [F(1,m)]*m, m*n)
    out = []
    for a in range(n):
        tail = [F(0)]*n
        for k, b in enumerate(inv[:n-a]):
            for l in range(k+a+1):
                tail[l] += b*comb(k+a,l)*(-1)**(k+a-l)
        row = combine(p, tail, m*n)
        check(sum(map(abs,row)) <= n*(16*m)**n)
        check(all(m**(2*n) % x.denominator == 0 for x in row))
        out.append(row)
    return out


def jet(nodes, n):
    return Matrix([[comb(i,k)*t**i for i in range(n*len(nodes))]
                   for t in nodes for k in range(n)])


for m in range(2, 23):
    for n in range(1, 10):
        rows = cardinal(m, n)
        check(all(comb(m*n-1,k) <= (3*m)**n for k in range(n)))
        check(m*n*n*(16*m)**n*(3*m)**n*m**(2*n) <= (1000*m)**(6*n))
        for a, row in enumerate(rows):
            for k in range(n):
                residues = [sum(row[j]*comb(j,k) for j in range(r,len(row),m))
                            for r in range(m)]
                check(residues == [F(int(a == k),m)]*m)
        if m == 2 and n == 3:
            kill(all(m**n % v.denominator == 0 for r in rows for v in r))
for roots in ([1,-1], [1,I,-1,-I]):
    m = len(roots)
    for n in range(1, 5):
        h = cardinal(m, n)
        c = Matrix([[Rational(h[a][i])*(z**(-i) if z not in (1,-1)
                     else z**i) for z in roots for a in range(n)]
                    for i in range(m*n)])
        j = jet(roots, n)
        check((j*c).applyfunc(expand) == eye(m*n))
        for ratio in (Rational(2,3),Rational(5,7),Rational(-7,3)):
            fw = (jet([ratio*z for z in roots],n)*c).applyfunc(expand)
            bw = (jet([z/ratio for z in roots],n)*c).applyfunc(expand)
            check((bw*fw).applyfunc(expand) == eye(m*n))
            scaled = (fw*m**(2*n)*int(ratio.q)**(m*n)).applyfunc(expand)
            check(all(re(v).is_integer and im(v).is_integer for v in scaled))
            kill((fw*fw).applyfunc(expand) == eye(m*n))
            if n == 1:
                kill(all(re(v).is_integer and im(v).is_integer for v in fw))
        distinct = [Rational(t+1,2*t+5) for t in range(m)]
        tmat = (jet(distinct,n)*c).applyfunc(expand)
        check((tmat*j-jet(distinct,n)).applyfunc(expand) == Matrix.zeros(m*n))
        kill(jet([1]*m,n).det() != 0)
        for t in range(m):
            v = distinct[t]
            value = (tmat[t*n,:]*j[:,m*n-1])[0]
            check(expand(value) == v**(m*n-1))
            check(gcd(int(v.p)**(m*n-1),int(v.q)**(m*n-1)) == 1)

# The asymmetric embeddings of a real quadratic unit can be balanced.
for e in range(1,41):
    m = 2*e
    check(((1+sqrt(2))**e*(sqrt(2)-1)**e).expand() == 1)
    kill(((1+sqrt(2))**m - (1+sqrt(2))**e).expand().is_nonpositive is True)
for p in (2,3,5,7,11):
    for j in (1,2,3):
        n = p**j
        check(all(comb(n,k)%p == 0 for k in range(1,n)))
check(comb(32,5) == 2**5*7*29*31)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
