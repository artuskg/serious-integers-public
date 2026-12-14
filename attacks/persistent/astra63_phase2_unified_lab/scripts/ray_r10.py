"""Euler convolution, phase conventions, interpolation and density controls."""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product, permutations
from math import comb, ceil, prod, gcd
from pathlib import Path
import json

from flint import arb as A, acb as C, ctx
from atg_r10 import ck, det
from centre_r10 import FILES, traces

LAB = Path(__file__).resolve().parents[1]


def close(x, msg):
    ck(x.contains(0) and abs(x) < A('1e-64'), msg)


def floor(v):
    return int(v.floor().unique_fmpz())


def euler_test(cache):
    f = cache / 'primes.csv'
    ck(sha256(f.read_bytes()).hexdigest() == FILES['primes.csv'], 'initial chart')
    ctx.prec = 320
    top = 350
    chart = {}
    with f.open('rb') as fp:
        for t in fp:
            p, c = map(int, t.split(b','))
            if p > top:
                break
            chart[p] = c
    ck(chart[17] == chart[23] == 0 and len(chart) == 70, 'helpers')
    factors = {}
    for p, c in chart.items():
        x, y = traces(c)
        z, v = x**3-3*x, x**5-5*x**3+5*x
        factors[p] = [[x, z, v], [x, z], [y]]
    def series(channels, inv=False, change=False):
        a = [A(int(i == 1)) for i in range(top+1)]
        for p in chart:
            for ci in channels:
                for l, u in enumerate(factors[p][ci]):
                    x = u+A(int(change and p == 17 and ci == 2 and l == 0))
                    if inv:
                        for j in range(top//p, 0, -1):
                            if j*p*p <= top:
                                a[j*p*p] += a[j]
                            a[j*p] -= x*a[j]
                    else:
                        for j in range(1, top//p+1):
                            a[j*p] += x*a[j*p//p]
                            if j % p == 0:
                                a[j*p] -= a[j//p]
        return a
    def conv(a, b):
        c = [A(0) for _ in a]
        for i in range(1, top+1):
            for j in range(1, top//i+1):
                c[i*j] += a[i]*b[j]
        return c
    v = series([0, 1, 2])
    mv = series([0, 1, 2], inv=True)
    b, mb = series([2]), series([2], inv=True)
    expanded = conv(conv(series([0]), series([1])), b)
    unit = conv(v, mv)
    modified = series([0, 1, 2], change=True)
    repeats, single = [], 0
    for n in range(1, top+1):
        close(expanded[n]-v[n], 'unfolded convolution')
        close(unit[n]-int(n == 1), 'inverse coefficient')
        d = modified[n]-v[n]-(v[n//17] if n % 17 == 0 else 0)
        if n % 289:
            close(d, 'single response')
            single += int(n % 17 == 0)
        else:
            ck(abs(d) > A(1)/2, 'two factor response')
            repeats.append(n)
    q, r = 83, 41
    roots = [(2*C(0, 1)*A.pi()*j/82).exp() for j in range(82)]
    phases = [(2*C(0, -1)*A.pi()*j/q).exp() for j in range(q)]
    lg = {pow(2, j, q): j for j in range(82)}
    ck(len(lg) == 82, 'generator')
    def chi(j, n):
        return roots[j*lg[n % q] % 82] if n % q else C(0)
    def z(j):
        return roots[2*j % 82]
    rho = C(A(4)/5, A(1)/7)
    # Full additive Fourier test. Sign-reversed raw twists should fail.
    wrong = 0
    for k in range(1, q-1):
        gauss = sum(phases[u]*chi(-k, u) for u in range(1, q))
        close(abs(gauss)**2-q, 'Gauss size')
        for n in (2, 3, 17, 23, 83, 101):
            s = sum(phases[(u*n) % q]*chi(-k, u) for u in range(1, q))
            close(s-chi(k, n)*gauss, 'Gauss orientation')
            wrong += int(abs(s-chi(-k, n)*gauss) > A('1e-5'))
    ck(wrong > 300, 'phase sensitivity')
    power = [C(0)]+[(-rho*A(n).log()).exp() for n in range(1, top+1)]
    def part(t, end, k, kernel=False):
        return sum(t[n]*power[n]*chi(k, n)*
                   ((A(158)/(158+n))**3 if kernel else 1)
                   for n in range(1, end+1) if not kernel or not 41 < n < 82)
    E, R, S, mask = [], [], [], []
    for j in range(r):
        k = 41+2*j
        E.append(part(mv, 13, k)*(part(expanded, top, k, True)-part(v, 13, k)))
        R.append(part(mb, 7, k)*part(b, 11, k))
        S.append(part(mb, 7, k)*part(b, 29, k))
        mask.append(z(3*j*j+1)*int(j % 5 != 0))
    def fourier(a):
        return [sum(v*z(j*t) for j, v in enumerate(a)) for t in range(r)]
    l = fourier([u*e*v for u, e, v in zip(mask, E, R)])
    g = fourier([u*v for u, v in zip(mask, S)])
    outcomes = []
    for p in (17, 23):
        h = lg[p] % r
        a = chi(41, p)
        d = ((2*rho-1)*A(p).log()).exp()*chi(-41, p)
        def apply(w):
            return [-a*w[(t+h) % r]-d*w[(t-h) % r] for t in range(r)]
        left = -sum(m*n.conjugate() for m, n in zip(apply(l), apply(g)))/r
        right, naive = C(0), C(0)
        for j in range(r):
            t = -abs(mask[j])**2*E[j]*R[j]*S[j].conjugate()
            c = 1+abs(d)**2
            val = a*d.conjugate()*z(2*j*h)
            close(c+val+val.conjugate()-abs(a*z(j*h)+d*z(-j*h))**2, 'helper weights')
            right += t*(c+val+val.conjugate())
            naive += t*c
        close(left-right, 'signed convolution correlation')
        ck(abs((left-naive).real) > A('1e-5'), 'cross terms detectable')
        outcomes.append([p, h, floor(left.real*10**9), floor((left-naive).real*10**9)])
    return dict(label='finite kernel only', top=top, primes=len(chart),
                first=single, multiple=repeats, phase=[81*6, wrong], signed=outcomes)


def exponents():
    out = []
    for d in [F(1, 6), F(1, 5), F(41, 200), F(11, 40), F(559, 2000), F(33, 100)]:
        E = 6*d/(1+d)
        ck(4*d < E < 1+2*d, 'exponent comparison')
        m = min(2, 10*d)
        ck(m-1 >= F(2, 3) and 1+3*d-m < 0, 'reserve')
        for k in range(2, 260):
            t = 2/(k+2*d)
            ck(F(2, k+1) <= t <= F(2, k) and
               2-(1-2*d)*k*t == 2*d*(k+1)*t <= E, 'adjacent powers')
        out.append([str(u) for u in (d, E, max(F(1, 2)+3*d, 6*d), m, 1+3*d-m)])
    gram = []
    for l, e in product([1, 2, 7], [F(1, 100), F(1, 2), F(99, 100)]):
        b = ceil(8*l/e)
        k = 2*l+b+2
        cost = (1+e/2)*l-e*b/5
        ck(b >= 8*l and k-2*l-b == 2 and cost < 0 and
           8*l*F(1, 16*l) == F(1, 2), 'rectangle margins')
        gram.append([l, str(e), b, k, str(cost)])
    # The density saving has to beat both the q and qq' character sums.
    c = F(1, 32)
    for u in [F(j, 1024) for j in range(32, 513)]:
        ck(max(4*u+c/2, (5-c)*u) <= 5*u-c*c, 'prime explicit formula margin')
    ck(10*c < 1 and F(1, 1024) < F(1, 500) < F(2, 5*120), 'short intervals')
    return dict(count=out, gram=gram, small=str(c*c))


def divided():
    h, d = 2, 12
    rows = []
    for gap in [F(1, 10**3), F(-7, 10**21), F(1, 2**120)]:
        v = [F(0)]*(h+1)+[gap]*(h+1)
        a = []
        for l in range(d+1):
            coef = [w**l for w in v]
            col = [coef[0]]
            for j in range(1, len(v)):
                coef = [(coef[i+1]-coef[i])/(v[i+j]-v[i]) if v[i] != v[i+j]
                        else comb(l, j)*v[i]**(l-j) if l >= j else F(0)
                        for i in range(len(coef)-1)]
                col.append(coef[0])
            col += [F(l == j) for j in range(len(v), d+1)]
            for j, c in enumerate(col):
                ck((j < l and abs(c) <= comb(l, j)*abs(gap)**(l-j)) or
                   (j >= l and c == (j == l)), 'confluent columns')
            a.append(col)
        def polynomial(n):
            return F((-1)**n*(n+1), 2*n+1)
        w = [sum(polynomial(i)*a[i][j] for i in range(d+1)) for j in range(d+1)]
        for j in range(d, -1, -1):
            w[j] -= sum(w[i]*a[i][j] for i in range(j+1, d+1))
        ck(w == [polynomial(n) for n in range(d+1)], 'jet inverse')
        rows.append([str(gap), d-2*h, str(a[5][4])])
    def determinant(a):
        return sum(prod(a[i][j] for i, j in enumerate(p))*(-1)**sum(
            q > s for j, s in enumerate(p) for q in p[:j]) for p in permutations(range(len(a))))
    points = [[F(200+3*j+w, 200) for w in (1, 2)] for j in range(4)]
    m = [[sum(t**i for t in a)/2 for i in range(1, 5)] for a in points]
    d0 = determinant(m)
    d1 = sum(prod(v)*prod(v[j]-v[i] for j in range(4) for i in range(j))
             for v in product(*points))/16
    ck(d0 == d1 and d0 > 0, 'ordered split minor')
    a, b, x, e, r = F(7, 3), F(-11, 5), F(37), F(1, 10**10), F(1, 10**5)
    residues = []
    for s in [-1, 1]:
        t = s*r
        m = (1+b*x*t)*(t*t-(r+e)**2)/(2*t)
        u = s*(r+e)
        n = (1+a*x*u)*(u*u-r**2)/(2*u)
        ck(m == -s*e*(1+e/(2*r))*(1+b*x*t) and
           n == s*e*(1-e/(2*(r+e)))*(1+a*x*u), 'opposite residues')
        residues.append([str(m), str(n)])
    # Columns v3 +/- v4 give the quadratic factors sqrt(5) and 1.
    trace_basis = [[2, 1, 1, 1], [2, 1, 1, -1], [4, -1, 2, 0], [6, 0, -2, 0]]
    channel = [[0, 0, 1, 1], [1, 1, 0, 1], [1, 0, 1, 1], [0, 1, 1, 1]]
    controls = [[sum(channel[i][l]*trace_basis[l][j] for l in range(4))
                 for j in range(4)] for i in range(4)]
    ck(controls[:2] == [[10, -1, 0, 0], [10, 2, 0, 0]] and
       det(controls) == -60 and det(trace_basis) != 0, 'class controls')
    return dict(rows=rows, minor=str(d0), residues=residues, classes=controls)


def rational():
    q, y = 65537, 25
    ck(16*y*y < q and (10*y)**2 <= q < (10*(y+1))**2, 'ray cutoff')
    def squarefree(v):
        return all(v % (p*p) for p in range(2, v+1))
    rays = [(s*u, d) for u in range(1, y+1) for d in range(1, y//u+1)
            if gcd(u, d) == 1 and squarefree(d) for s in (-1, 1)]
    nodes = [u*pow(d, -1, q) % q for u, d in rays]
    ck(len(set(nodes)) == len(rays), 'collision')
    hist = defaultdict(dict)
    count = 0
    for (u, d), a in zip(rays, nodes):
        key = (u > 0, abs(u).bit_length(), d.bit_length())
        for (v, e), b in zip(rays, nodes):
            if key != (v > 0, abs(v).bit_length(), e.bit_length()):
                continue
            t = a*b % q
            w = F(u*v, d*e)
            ck(hist[key].setdefault(t, w) == w, 'integer lifting')
            count += 1
    # The triangular system with artificial p^rho and traces, on both signs.
    def f(v):
        return int(v)**3-7*int(v)+5
    checks = 0
    for (u, d), a in zip(rays, nodes):
        positions = [p for p in range(2, d+1) if d % p == 0 and
                     all(p % k for k in range(2, p))]
        def R(primes, t):
            if not primes:
                return F(f(t % q))
            p, *rest = primes
            s, z = F(p+2), F((p % 3)-1)
            return (s*z*R(rest, t)-R(rest, p*t)-s*s/p*R(rest, pow(p, -1, q)*t))/(p-1)
        w = F(0)
        for choice in product(range(3), repeat=len(positions)):
            index = u
            scalar = F(1)
            op = []
            for p, i in zip(positions, choice):
                s, z = F(p+2), F((p % 3)-1)
                scalar *= p/(s*s)*[s*z, -1, -(p-1)][i]
                if i == 1:
                    index *= p
                if i == 2:
                    op.append(p)
            ck(abs(index)*prod(op) <= y, 'triangular budget')
            w += scalar*R(op, index)
            checks += 1
        ck(w == f(a), 'triangular inverse')
    # First consecutive frequencies in the full Fourier matrix have a
    # nonzero Vandermonde minor over a splitting field of characteristic p.
    p = 998244353
    w = pow(3, (p-1)//(q-1), p)
    ck(pow(w, (q-1)//2, p) == p-1 and pow(3, (q-1)//2, q) == q-1, 'roots')
    powers = {pow(3, j, q): pow(w, j, p) for j in range(q-1)}
    data = [powers[t] for t in nodes]
    v = prod(data) % p
    for i, a in enumerate(data):
        for b in data[:i]:
            v = v*(a-b) % p
    ck(v != 0, 'minor')
    return dict(q=q, y=y, rays=len(rays), entries=count, terms=checks, minor=[p, v])


def run(cache):
    return dict(euler=euler_test(cache), exponents=exponents(), divided=divided(), rays=rational())


if __name__ == '__main__':
    record = run(LAB/'partial')
    (LAB/'ray_r10.json').write_text(json.dumps(record, sort_keys=True, separators=(',', ':'))+'\n')
    print(record)
