#!/usr/bin/env python3
"""Independent finite-field trace and power-fibre checks for the simultaneous sieve."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

B, P, L = 1727, 43, 241


def require(ok, why):
    if not ok:
        raise ValueError(why)


def root(c):
    return next(x for x in range(L) if (x*x-c) % L == 0)


def chi(a):
    return 0 if a % L == 0 else (1 if pow(a, (L-1)//2, L) == 1 else -1)


@lru_cache(None)
def kind(beta):
    a = -sum(chi(t**3+3*B*t+2*B*B*beta) for t in range(L))
    symbol = pow(a*a-4*L, (P-1)//2, P)
    if not symbol:
        return 0
    # Powers of a companion matrix, without computing its eigenvalues.
    c, d, e, f = 1, 0, 0, 1
    for n in range(1, P+2):
        c, d, e, f = d, (a*d-L*c) % P, f, (a*f-L*e) % P
        if c == f and d == e == 0:
            if n <= 5:
                return 0
            sign = 1 if symbol == 1 else -1
            require((P-sign) % n == 0, "projective order or splitting type")
            return sign
    raise ValueError("no projective order")


def label(x):
    return ((x*x-pow(x, -2, L))*pow(2*root(B), -1, L)) % L


def main():
    xs = [x for x in range(1, L) if (x**4+1) % L]
    types = {x: kind(label(x)) for x in xs}
    require(min(sum(k == a for k in types.values()) for a in (1, -1)) >= L//8,
            "missing trace pattern")
    a, b = root(1728), root(B)
    vden, wden = pow(2*a, -1, L), pow(2*a*b, -1, L)
    ineg, inv = root(-B), pow(P, -1, L-1)
    buckets = {pair: set() for pair in product((-1, 1), repeat=2)}
    for x, y in product(xs, repeat=2):
        pattern = (types[x], types[y])
        if pattern not in buckets:
            continue
        s, t = x*pow(y, -1, L) % L, x*y % L
        v = (s+pow(s, -1, L))*vden % L
        w = (t-pow(t, -1, L))*wden % L
        h = (1728*v*v-1)*(1728*B*w*w+1)*pow(B, -1, L) % L
        if not v*w*h:
            continue
        u = root(h)
        betas = [(1728*v*w+j*u) % L for j in (-1, 1)]
        require(sorted(map(kind, betas)) == sorted(pattern)
                and all((1+B*c*c) % L for c in betas), "wrong local pair")
        # Invert the power map in the two factors and count distinct preimages.
        pair = tuple(pow(v+k*ineg*w, inv, L) for k in (-1, 1))
        buckets[pattern].add(pair)
    require(min(map(len, buckets.values()))*1024 > L**2, "thin preimage")
    require(len({pow(x, 5, L) for x in range(L)}) < L, "nonpermuting exponent")
    print("Direct traces at 241 realize the prescribed mixed and homogeneous "
          "patterns for exponent 43. The fifth-power control does not permute.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
