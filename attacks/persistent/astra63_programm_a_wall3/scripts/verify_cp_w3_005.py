#!/usr/bin/env python3
"""Check the semistable example and compute finite inertia obstructions."""
import argparse
from itertools import product
from sympy import factorint, isprime

P = 5


def residual_example(q):
    a = q**P
    bad = factorint(a * (1+432*a))
    if bad.get(P, 0) or bad.get(q) != P or any(e % (P*P) == 0 for e in bad.values()):
        return "ramification"
    if set(bad) != {11, 233, 298601} or bad[233] != 1:
        return "transvection"
    l = 7
    if l in bad or not isprime(l):
        return "reduction"
    trace = l - sum((y*y+x*y-x**3-a) % l == 0 for x, y in product(range(l), repeat=2))
    if pow(trace**2-4*l, (P-1)//2, P) != P-1:
        return "Frobenius"
    return "ok"


def mul(x, y, modulus):
    a, b, c, d = x
    i, j, k, l = y
    return ((a*i+b*k) % modulus, (a*j+b*l) % modulus,
            (c*i+d*k) % modulus, (c*j+d*l) % modulus)


def inverse(x, modulus):
    return (x[3], -x[1] % modulus, -x[2] % modulus, x[0])


def closure(generators, modulus):
    answer = [(1, 0, 0, 1)]
    seen = set(answer)
    for x in answer:
        for y in generators:
            z = mul(x, y, modulus)
            if z not in seen:
                answer.append(z)
                seen.add(z)
    return seen


def frattini(n):
    t = P**n
    mod = P*t
    generators = [(1,0,1,1), (1,t,0,1), (1+t,0,0,1-t)]
    body = closure(generators, mod)
    # Compute the kernel of the largest elementary abelian quotient
    # by normal generation from powers and generator commutators.
    rel = set()
    for g in generators:
        x = g
        for _ in range(P-1):
            x = mul(x, g, mod)
        rel.add(x)
        for h in generators:
            if g != h:
                rel.add(mul(mul(g,h,mod), inverse(mul(h,g,mod),mod), mod))
    work = list(rel)
    for z in work:
        for g in generators:
            x = mul(mul(g,z,mod), inverse(g,mod), mod)
            if x not in rel:
                work.append(x)
                rel.add(x)
    return body, closure(rel, mod)


def forbidden(n, period=P):
    # Primitive vector modulo p^(n+1), up to rescaling which can be
    # absorbed in an arbitrary tame parameter and a unit in the character.
    t = P**n
    mod = P*t
    directions = [(1,i) for i in range(t)] + [(P*i,1) for i in range(t//P)]
    out = set()
    for x, y in directions:
        for a in range(1, t):
            if x*a % t == 0:
                continue
            r = period*a
            g = ((1-r*x*y) % mod, r*x*x % mod, -r*y*y % mod, (1+r*x*y) % mod)
            if (g[0]-1) % t == g[1] % t == 0:
                out.add(g)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if residual_example(11) != "ok":
        raise ValueError("elliptic example")
    for n in (1,2):
        t = P**n
        body, phi = frattini(n)
        bad = forbidden(n)
        line = {g for g in body if g[1] == 0}
        row = {g for g in line if g[0] == 1}
        if len(body) != P**(n+3) or not bad or bad - body or bad & row:
            raise ValueError("stabilizer")
        if len(line)*P != len(body) or len(row)*P**2 != len(body):
            raise ValueError("index")
        if bool(bad & line) != (n > 1) or bool(bad & phi) != (n > 1):
            raise ValueError("line versus row")
    if args.self_test:
        if residual_example(7) != "ramification" or forbidden(2, period=1):
            raise ValueError("bad place or unit period confusion")
    print("Semistable witness and line-versus-row Frattini obstructions passed.")


if __name__ == "__main__":
    main()
