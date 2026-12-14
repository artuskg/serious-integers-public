#!/usr/bin/env python3
"""A complete small window and independent checks of the local prescription."""
from math import gcd, isqrt, prod
import argparse
from sympy import isprime, sqrt_mod

B = 1727


def require(ok, why):
    if not ok:
        raise ValueError(why)


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-B*b*d, a*d+b*c


def power(z, n):
    out = (1, 0)
    while n:
        if n & 1:
            out = mul(out, z)
        n >>= 1
        z = mul(z, z)
    return out


def trace(p, t):
    def chi(x):
        a = pow(x, (p-1)//2, p)
        return -1 if a == p-1 else a
    return -sum(chi(x**3+3*B*x+2*B*B*t) for x in range(p))


def reductions(p, X, U):
    V = (X+1)*pow(B, -1, p) % p
    roots = [t for t in range(p) if (t*t-1728*U*t+1728*V-1) % p == 0]
    require(len(roots) == 2, "prime above p did not split")
    return [(1728*pow(1+B*t*t, -1, p) % p, trace(p, t)) for t in roots]


def window():
    pairs = [(34265408, 5181), (47666928, 12089), (67251108, 12089),
             (94959096, 12089), (134345058, 12089), (190631442, 12089)]
    qs = [x*x+B*y*y for x, y in pairs]
    z = (1, 0)
    for i, (a, q) in enumerate(zip(pairs, qs), start=1):
        require(q.bit_length() == 50+i and q < 2**64 and isprime(q), "bad prime window")
        z = mul(z, a)
    c, u = power(z, 14)
    X, U = -c, abs(u)
    require((X+1) % B == 0 and gcd(2+1728*X, prod(qs)) == 1, "pole collision")
    D = (1728*U)**2-4*(1728*((X+1)//B)-1)
    require(D > 0 and all(isqrt(t)**2 != t for t in (D, B*D)), "bad quadratic guard")
    result = reductions(7, X, U)
    require(result[0] == (6, 0) and result[1][0] == 5 and result[1][1] != 0,
            "ordinary and supersingular reductions were not distinguished")
    return result


def prescriptions():
    p = 371
    while True:
        if isprime(p) and pow(B, (p-1)//2, p) == 1:
            break
        p += 360
    x = -pow(1728, -1, p) % p
    u = int(sqrt_mod(-98*pow(125*B*1728**2, -1, p), p))
    # Recover a prime-element residue by solving the square equation explicitly.
    root = None
    for a in range(1, p):
        b = u*pow(2*a, -1, p) % p
        if (a*a-B*b*b+x) % p == 0:
            root = (a, b)
            break
    require(root is not None, "no residue prescription")
    r, s = power(root, 2)
    result = reductions(p, -r, s)
    require(result[0] == (1728 % p, 0) and result[1][0] == 8000 % p
            and result[1][1] % 4 == 2, "trace at the prescribed residues")
    wrong = ((root[0]+1) % p, root[1])
    require((mul(wrong, wrong)[0]+x) % p != 0, "unseen residue change")
    return p, result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    print("Actual p=7 window (j, trace):", window())
    print("Larger local residue (p, pairs):", prescriptions())


if __name__ == "__main__":
    main()
