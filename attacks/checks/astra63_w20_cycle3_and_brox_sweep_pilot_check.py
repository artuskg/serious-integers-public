"""Independent exact finite controls only. Run with python3 -B. No inputs or writes."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, isqrt

counts = {}
rejected = []


def test(group, claim):
    if not claim:
        raise AssertionError(group)
    counts[group] = counts.get(group, 0) + 1


def reject(name, false_claim):
    if false_claim:
        raise AssertionError("surviving mutation " + name)
    rejected.append(name)


def log_weight(p):
    k = p.bit_length() - 1
    m = k + 2

    def series(y):
        return sum(2*y**(2*j+1)/(2*j+1) for j in range(m))

    val = k*series(Q(1, 3)) + series(Q(p - 2**k, p + 2**k))
    return Q(int(val*2**m), 2**m)


def oriented():
    # Q(zeta_5), faithful quartic, chi(2)=i. Pairs of rationals represent Q(i).
    chi = {1: (1, 0), 2: (0, 1), 4: (-1, 0), 3: (0, -1)}
    primes = [p for p in range(2, 73) if all(p % j for j in range(2, isqrt(p)+1))]
    coeff = {}
    for p in primes:
        k = 1
        while p**k <= 72:
            inertia = list(chi) if p == 5 else [1]
            frob = 1 if p == 5 else pow(p, k, 5)
            coset = [h*frob % 5 for h in inertia]
            c = tuple(Q(sum(chi[h][j] for h in coset), len(inertia)) for j in (0, 1))
            test("trace", c == chi.get(p**k % 5, (0, 0)))
            coeff[p**k] = tuple(log_weight(p)*x for x in c)
            k += 1
    reject("inverse Frobenius", chi[3] == chi[2])
    reject("ignore inertia", coeff[5] == (log_weight(5), 0))

    def entry(r):
        if r < 1:
            a, b = entry(1/r)
            return a, -b
        z = [Q(0), Q(0)]
        for n, c in coeff.items():
            if r*r/2 <= n <= 2*r*r:
                w = n/r**3-r**3/(8*n*n) if n <= r*r else r**3/(n*n)-n/(8*r**3)
                for j in (0, 1):
                    z[j] -= w*c[j]
        return tuple(z)

    norm = lambda z: z[0]**2 + z[1]**2
    for n in (1, 2):
        extra = max(range(1, 2**n+1), key=lambda i: norm(entry(Q(i))))
        sites = [2**(j-isqrt(j))*3**isqrt(j) for j in range(n+1)] + [extra]
        for x in sites:
            row = [entry(Q(x, y)) for y in sites]
            for y, (a, b) in zip(sites, row):
                test("Hermitian", entry(Q(y, x)) == (a, -b))
            test("strict_dominance", sum(abs(a)+abs(b) for a, b in row) < 128+3*3)
        print("quartic sites", sites)
    reject("transpose suffices", entry(Q(2)) == entry(Q(1, 2)))
    # A signed order vector in the spin basis, ordinary part zero.
    for v, expected in [((-1, 1, 0, 1), 2), ((1, 1, 0, 1), 6), ((0, 0, -1, 1), -2)]:
        a, b, c, d = v
        test("D73", 2*(a+b+d)+4*c == expected)
    reject("doublet equals join sign", -1 == 2*(-1+1+1))


def cutoff():
    for m, s in product(range(1, 9), range(2, 7)):
        t = (m*s+2)//2
        test("old_gap", 2*t < 2*m*s+2 <= 4*t)
        for p in (2, 3, 5):
            P = p**(s-1)
            for j in range(1, 2*m*s+3):
                test("cutoff", (2*j*P >= (2*m*s+2)*P) == (j >= m*s+1))
                if 4*j >= 2*m*s+2:
                    test("double_A", 2*(2*j)*P >= (2*m*s+2)*P)
    for k in range(1, 61):
        # Substitute u=-z into (z+u)^(k+1) with last term removed.
        lead = sum((-1)**j*comb(k+1, j) for j in range(k+1))
        test("first_omission", lead == (-1)**k)
    reject("printed sufficient", 4*2 >= 6 and 2*2 >= 6)
    reject("weight doubles", (1-5+10-10+5) % 3 == 0)


def fourier():
    # Multiplication by Phi_1*Phi_2*Phi_3 modulo q^6-1. Support only at conductor 6.
    a = [-1, -1, 0, 1, 1, 0]
    for i in range(6):
        # Trace of zeta_6^j, j=0,...,5
        c = [2, 1, -1, -2, -1, 1]
        test("inverse_Fourier", Q(sum(x*c[(j-i) % 6] for j, x in enumerate(a)), 6) == a[i])
    reject("no minimality", Q(4, 5).denominator == 1)
    reject("no small section", Q(2, 16) >= Q(1, 4))


def rectangle():
    # F_4 = F_2[w]/(w^2+w+1), bit-coded in the basis 1,w.
    def mul(a, b):
        poly = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
        return poly ^ (7 if poly & 4 else 0)

    def times(g, h):
        x, y, z = g
        a, b, c = h
        return x ^ a, y ^ b, z ^ c ^ mul(x, b)

    def inside(g):
        x, y, z = g
        return (y < 2 and z < 2) or (x < 2 and (z ^ mul(x, y)) < 2)

    field = range(4)
    group = list(product(field, repeat=3))
    witnesses = 0
    for g, a, b, u, v in product(group, range(1, 4), range(1, 4), field, field):
        r, t = (a, 0, mul(a, v)), (0, b, mul(b, u))
        gr, gt = times(g, r), times(g, t)
        seen = [inside(h) for h in (g, gr, gt, times(gr, t), times(gt, r))]
        expected = inside(g) and a == b == 1 and (g[0] ^ u) < 2 and (g[1] ^ v) < 2
        test("rectangle", all(seen) == expected)
        witnesses += int(all(seen[:4]) and (a >= 2 or b >= 2))
    reject("one order", witnesses == 0)
    print("one-order false positives", witnesses)
    for l, r in product(group, repeat=2):
        test("central_fibre", sum(inside(times(times(l, (0, 0, t)), r)) for t in field) <= 2)
    d, tau = Q(1, 8), Q(3, 32)
    test("budget", 5*d + 4*tau == 1 and 1-2*d-tau > Q(1, 2) and Q(3, 512)/tau == Q(1, 16))
    reject("forget reverse accumulation", 2*Q(1, 16)+Q(1, 16) <= d)


def cubic():
    def excess(n):
        q, p = 1, 2
        while p*p <= n:
            if n % p == 0:
                n //= p
                while n % p == 0:
                    q *= p
                    n //= p
            p += 1
        return q

    for n in range(4, 25, 4):
        d = 3**n
        a, b, c = (d-1)//2, (d+1)//2, (d*d+3)//4
        test("cubic_hyp", a % 8 == 0 and gcd(a*b, c) == gcd(6, c//3) == 1)
        left = 8*excess(a)*excess(b)*excess(c)
        right = excess(d*d-1)*excess(3**(2*n-1)+1)
        test("cubic_identity", left == right)
    reject("factor four", left//2 == right)


if __name__ == "__main__":
    for control in (oriented, cutoff, fourier, rectangle, cubic):
        control()
    print("passed", sum(counts.values()), counts)
    print("mutations rejected", len(rejected), rejected)
