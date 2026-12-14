#!/usr/bin/env python3
"""Joint Artin symbols for the marked octic. The local unramifiedness is a separate input."""
from math import prod
from sys import argv

from sympy import Poly, QQ, isprime, primerange, symbols
from sympy.ntheory.modular import crt

z = symbols("z")
x = 1-6*z*z*(1+z)
ds = (1+z, 2-x, (3-x)/2, (4-x)/3)
g = Poly((x-z)*prod(ds), z, domain=QQ)
orders = (18481, 353, 21649, 2113)
small = (2, 3, 5, 7, 11, 13, 17, 23, 31, 73, 109)


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def octic():
    # Solve successively for the coefficients of sqrt(g) by convolution.
    s = [QQ(1)]
    for i in range(1, 8):
        s.append((g.nth(i)-sum(s[j]*s[i-j] for j in range(1, i)))/2)
    t = sum(v*z**i for i, v in enumerate(s))
    local = {p*p: (0, p) for p in orders}
    for p in small:
        local[p**(33 if p == 2 else 9)] = (-2**28, 0) if p == 2 else (0, -p**8)
    c, b = [int(crt(list(local), column)[0]) for column in zip(*local.values())]
    h = 1+prod(local)*2**96
    A = Poly(2*h*z**8+c*z*(t-s[7]*z**7)+b*t, z, domain=QQ)
    B = Poly(c*z+b, z, domain=QQ)
    F = (A*A-B*B*g).exquo(Poly(4*z**8, z, domain=QQ))
    return F.clear_denoms(convert=True)[1].primitive()[1], A, B


def octic_character(q):
    need(isprime(q) and (q-1) % 16 == 0, ("invalid cyclic field", q))
    for a in range(2, q):
        root = pow(a, (q-1)//8, q)
        if pow(root, 4, q) != 1:
            return {pow(root, j, q): j for j in range(8)}
    raise ValueError("no octic character")


def evaluate(poly, u, p):
    num, den = poly.eval(u).as_numer_denom()
    return int(num)*pow(int(den), -1, p) % p


def rank_mod_two(rows):
    pivots = {}
    for row in rows:
        v = sum((a % 2) << i for i, a in enumerate(row))
        while v:
            key = v.bit_length()-1
            if key not in pivots:
                pivots[key] = v
                break
            v ^= pivots[key]
    return len(pivots)


def main():
    need(argv[1:] == ["--self-test"], "use --self-test")
    f, A, B = octic()
    tables = [octic_character(q) for q in orders]
    rows, places, extra = [], [], []
    for p in primerange(13, 1000):
        if p in small or p in orders:
            continue
        F = Poly(f.as_expr(), z, modulus=p)
        if F.degree() != 8 or F.gcd(F.diff()).degree():
            continue
        cyc = [table[pow(p, (q-1)//8, q)] for q, table in zip(orders, tables, strict=True)]
        for u in range(1, p):
            if F.eval(u) or not evaluate(B, u, p):
                continue
            w = -evaluate(A, u, p)*pow(evaluate(B, u, p), -1, p) % p
            if not w:
                continue
            need(w*w % p == evaluate(g, u, p), "wrong marking sheet")
            values = [int(d.subs(z, u)) % p for d in (*ds, x-z)]
            need(all(values), "nonunit sign")
            bits = [int(pow(a, (p-1)//2, p) == p-1) for a in values]
            need(sum(bits) % 2 == 0, "violated marking identity")
            row = cyc+bits[:-1]
            if rank_mod_two(rows+[row]) > len(rows):
                rows.append(row)
                places.append((p, u))
                extra.append(bits[-1])
                break
        if len(rows) == 8:
            break
    need(rank_mod_two(rows) == 8, "joint characters do not generate the full quotient")
    extended = [row+[v] for row, v in zip(rows, extra, strict=True)]
    # The ninth character must equal the sum of the four marked characters.
    # Audit this by solving the entire binary relation space, not by counting columns.
    relations = [mask for mask in range(1, 1 << 9)
                 if all(sum(a for i, a in enumerate(row) if mask & (1 << i)) % 2 == 0
                        for row in extended)]
    need(relations == [sum(1 << i for i in range(4, 9))], ("wrong dependence", relations))
    print("Degree-one places (p,z)", places)
    for place, row in zip(places, rows, strict=True):
        print(place, "cyclic exponents", row[:4], "normalized signs", row[4:])
    print("Joint image surjects modulo doubling. The moving factor adds no character.")


if __name__ == "__main__":
    main()
