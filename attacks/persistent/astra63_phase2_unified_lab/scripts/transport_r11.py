"""Exact tests of the two causal Laplace factors and the assignment and energy bounds."""
from collections import Counter
from itertools import product
from math import factorial
from common_r11 import Audit, F, commitment, require
from circle_r11 import conv


def quotient(a, b, n):
    out = []
    require(b[0] == 1, 'denominator at infinity')
    for j in range(n+1):
        out.append((a[j] if j < len(a) else 0) -
                   sum(b[i]*out[j-i] for i in range(1, min(j+1, len(b)))))
    return out


def poly(xs, side):
    a = [1]
    for x in xs:
        a = conv(a, [1, -side*x])
    return a


def exponential(log, N):
    # Ordinary coefficient multiplication after formal Laplace transform.
    a, v = [F(1)], [F(1)]+[F(0)]*N
    for k in range(1, N+1):
        a = conv(a, log)[:N+1]
        v = [x+F(y, factorial(k)) for x, y in zip(v, a)]
    return v


def corrections(c):
    pts = [F(k, 7) for k in (-3, -1, 0, 2, 3)]
    out = []
    N = 10
    for n in (1, 2, 3):
        # Moving lists include repeated sites, reordered coincidences and empty net moves.
        for k, i in product(range(5), repeat=2):
            a = [pts[(k+j//2) % 5] for j in range(n)]
            b = [pts[(i+j) % 5] for j in range(n)]
            side_evals = []
            for side in (-1, 1):
                direct = quotient(poly(a, side), poly(b, side), N)
                log = [0]+[-(sum((side*x)**j for x in a)-sum((side*x)**j for x in b))/j
                           for j in range(1, N+1)]
                c.check('Laplace exponential', exponential(log, N) == direct)
                if n == 1:
                    c.check('single pole kernel', direct[1:] ==
                            [side*(b[0]-a[0])*(side*b[0])**j for j in range(N)])
                if Counter(a) != Counter(b):
                    c.reject('reverse correction', direct == quotient(poly(b, side), poly(a, side), N))
                side_evals.append(direct)
            plus = side_evals[1]
            minus = side_evals[0]
            c.check('two boundary signs', all(x == (-1)**j*y for j, (x, y) in enumerate(zip(plus, minus))))
            if minus != plus:
                c.reject('identify the two signs', minus == plus)
            out.append(plus)
    return commitment(out)


def prefix(c):
    # Quadrature at integer log nodes, with e^lambda treated as a free rational value.
    catalogue = []
    for length, r in product(range(2, 14), (F(2), F(3), F(1, 2))):
        a = [F((-1)**j, 2*j+1) for j in range(length+5)]
        b = [F(j+1, length+2) for j in range(2*length+3)]
        full = sum(x*r**(length-i) for i, x in enumerate(a))
        S = sum(x*r**(length-i) for i, x in enumerate(a[:length+1]))
        C = 1+sum(y*r**(-j) for j, y in enumerate(b))
        P0 = sum(y*sum(a[i]*r**(length-i-j) for i in range(length-j+1)) for j, y in enumerate(b))
        suffix = sum(y*sum(a[i]*r**(length-i-j) for i in range(length+1) if i+j > length)
                     for j, y in enumerate(b))
        c.check('causal complement', full*C-S-P0 == (full-S)*C+suffix)
        c.reject('opposite sign of suffix', full*C-S-P0 == (full-S)*C-suffix)
        for i, j in product(range(length+1), range(len(b))):
            c.check('edge direction', (r**(length-i-j) <= 1)
                    == (i+j >= length if r > 1 else i+j <= length))
        catalogue.append([P0, suffix])
    return commitment(catalogue)


def prices(c):
    # Heights in units of T=log(l)/(2*pi), prices as exponents of l^{-1}.
    lam = F(4, 9)
    for x, y in product(range(0, 61), range(-10, 11)):
        t, u = F(x, 10), F(y, 10)
        price = min(1, t)+lam*max(t-1, 0)
        c.check('wide strip branch', price-lam*abs(t-u) <= 1-lam*(1-abs(u)))
        c.check('Gaussian-secanted weight', price-t/2 <= F(1, 2))
        if t > 1:
            c.reject('pure exponential beyond cap', t-lam*t <= 1-lam)
    # Exponents in the three complementary regions of (91), excluding A_H/L.
    for w, v in product(range(-20, 41), range(41)):
        u = v-w
        loss = max(0, v-20)-max(0, u)+max(0, -w)
        if w < 0:
            c.check('remote left decay', loss == -min(20, v))
        elif w <= 20 < v:
            c.check('crossing the right endpoint', loss == w-20)
        elif w > 20:
            c.check('superexponential absorption', loss <= w-20)
        else:
            c.check('bounded middle weight', loss <= 0)
    for x, y in product(range(0, 81), repeat=2):
        c.check('submultiplicative price', max(x+y-20, 0) >= max(x-20, 0)+max(y-20, 0))
    for a in (F(-1, 3), F(0), F(1, 8), F(3, 8)):
        for b, t in product((F(-1, 7), F(0), F(1, 9)), (F(0), F(1, 3), F(1))):
            x = abs(a+t*b)
            if x > F(1, 2):
                continue
            for v in range(60):
                c.check('real shift payment', x*v-max(v-20, 0)*F(1, 2) <= 20*(abs(a)+abs(b)))
    c.reject('remove off-line loss', F(1, 4)*20 <= 0)


def packets(c):
    curves = []
    for t in range(2, 20):
        l = t*t
        # (1-z)^2(1+z^2+...+z^(2l-2))(1+z)=(1-z)(1-z^(2l)).
        coeff = conv([1, -2, 1], [1, 0]*(l-1)+[1])
        rhs = conv([1, -1], [1]+[0]*(2*l-1)+[-1])
        c.check('signed packet telescope', conv(coeff, [1, 1]) == rhs)
        c.check('signed packet mass', sum(coeff) == 0 and sum(map(abs, coeff)) == 4*l)
        first = sum(F(i, l)*a for i, a in enumerate(coeff))
        second = sum(F(i, l)**2*a for i, a in enumerate(coeff))
        c.check('finite differences', first == 0 and second == F(2, l))
        c.reject('positive packet', min(coeff) >= 0)
        delta = F(1, t**3)
        Q2 = l*l*sum(delta**2 for _ in range(l))
        merged = l*Q2
        c.check('separated quadratic assignment', Q2 == 1 and l*l*delta == t)
        c.check('coincident cost', merged == l)
        c.reject('occupancy forgotten', Q2 == merged)
        # Geometric polynomial modulo z^l-1 has Fourier square l^2, mean square l.
        return_counts = Counter((j-k) % l for j in range(l) for k in range(l))
        c.check('resonant packet', set(return_counts.values()) == {l} and
                sum(return_counts.values()) == l*l)
        c.reject('no resonance', sum(return_counts.values()) == return_counts[0])
        root_mean_table = F(t, l)
        c.check('row and global powers', t*t == l and root_mean_table < 1)
        c.reject('replace row root by global root', root_mean_table == 1)
        curves.append([l, Q2, merged, first, second, root_mean_table])
    return curves


def run():
    a = Audit()
    prices(a)
    return a.receipt(dict(factors=corrections(a), prefix=prefix(a), curves=packets(a)))
