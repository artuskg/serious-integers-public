"""Finite complementary congruences, weighted Gaussian moments and coefficient phases."""
from collections import Counter
from itertools import product
from math import factorial, gcd, lcm, prod
from common_r11 import Audit, F, commitment, divisors, primes, require


def mobius(n):
    ans = 1
    for p in primes(n):
        if n % p == 0:
            if n % (p*p) == 0:
                return 0
            ans = -ans
    return ans


def primitive_and_switched(c):
    M = 120
    div = {m: divisors(m) for m in range(1, M+1)}
    mu = {m: mobius(m) for m in div}
    phi = {m: sum(gcd(j, m) == 1 for j in range(m)) for m in div}
    primitive = {m: sum(mu[m//d]*phi[d] for d in div[m]) for m in div}
    for m in div:
        c.check('primitive row mass', sum(primitive[d] for d in div[m]) == phi[m])
    # Recover the primitive kernel by subtracting all lower conductors directly.
    totals = Counter()
    fingerprint = []
    for A, B, sign in product(range(1, 23), range(1, 21), (1, -1)):
        g = gcd(A, B)
        a, b = A//g, B//g
        diff = abs(a-sign*b)
        original = {}
        for m in range(1, 35):
            if gcd(A*B, m) > 1:
                original[m] = 0
            else:
                original[m] = phi[m]*int((A-sign*B) % m == 0) - sum(
                    original[d] for d in div[m] if d != m)
            kernel = sum(mu[m//d]*phi[d] for d in div[m] if (A-sign*B) % d == 0)
            c.check('primitive kernel', kernel*int(gcd(m, A*B) == 1) == original[m])
            if m > 1 and gcd(A*B, m) > 1 and kernel:
                c.reject('omit units', original[m] == kernel)
            if diff == 0:
                continue
            value = 0
            for r in div[m]:
                if not mu[r] or gcd(r, A*B) != 1:
                    continue
                d = m//r
                # m is fixed in this loop. Force d by the weight at this modulus.
                for q in div[diff]:
                    if diff != d*q:
                        continue
                    for h in div[d]:
                        for e in div[g]:
                            modulus = q*lcm(h, e)
                            if diff % modulus == 0:
                                c.check('automatic residual units', gcd(modulus, a*b) == 1)
                                value += (d//h)*mu[e]*mu[h]*mu[r]
            c.check('switched kernel', value == original[m])
            totals['nonzero'] += int(bool(value))
            totals['negative'] += int(value < 0)
            fingerprint.append(value)
    c.check('joint congruence', (5-1) % (2*lcm(2, 1)) == 0)
    c.reject('two separate divisibilities', (3-1) % (2*lcm(2, 1)) == 0)
    c.check('fixed common factor', 18 % 4 == 6 % 4 and gcd(4, 18*6) != 1)
    return dict(totals=totals, through=34, digest=commitment(fingerprint))


def gaussian(P, X):
    def moment(alpha):
        return prod(factorial(e)*b**e for e, b in zip(alpha, X))
    norm = sum(b*b*moment(alpha) for alpha, b in P.items())
    cost = 0
    for alpha, b in P.items():
        for j in range(len(X)):
            v = list(alpha)
            v[j] += 1
            cost += 2*b*P.get(tuple(v), 0)*moment(v)
    return [norm, cost, 2*norm-cost]


def progressions(c):
    # Charge at the upper vertex in (10), recording the coefficient of each log p.
    M = 180
    charges = {}
    for n in range(1, M+1):
        factors = Counter()
        for p in primes(n):
            q = p
            while n % q == 0:
                factors[p] += 1
                q *= p
        c.check('all upward powers charged', prod(p**v for p, v in factors.items()) == n)
        if any(x >= 2 for x in factors.values()):
            c.reject('omit upward powers', prod(factors) == n)
        charges[str(n)] = sorted(factors.items())
    for g, a, b in product(range(8), repeat=3):
        i, j = max(g-a, 0), max(g-b, 0)
        c.check('fixed common-factor savings', i+j >= 2*g-a-b)
    for e in range(1, 17):
        pairs = Counter(k*lcm(h, e) for k, h in product(range(1, 28), repeat=2))
        for q, count in pairs.items():
            c.check('complementary modulus multiplicity',
                    count <= len(divisors(q))*len(divisors(e)))
    return commitment(charges)


def phases(c):
    # A finite local square with the height phase and Haar variable kept separate.
    # Coordinates in the Laurent ring Z[i][x,x^-1,y,y^-1].
    coeffs = [1, 2, 3, 4, 5]
    records = []
    for theta in range(4):
        phases = [(1, 0), (0, 1), (-1, 0), (0, -1)]
        for a, b in product(range(6), repeat=2):
            u = [0, 0]
            for i, j in product(range(5), repeat=2):
                if i+a == j+b:
                    s = phases[theta*(i-j) % 4]
                    for k in range(2):
                        u[k] += coeffs[i]*coeffs[j]*s[k]
            aa, bb = max(a-b, 0), max(b-a, 0)
            v = sum(coeffs[bb+i]*coeffs[aa+i] for i in range(5-max(aa, bb)))
            expected = [v*x for x in phases[theta*(b-a) % 4]]
            c.check('common-height residue', u == expected)
            if u[1]:
                c.reject('conjugate height reversed', u == [expected[0], -expected[1]])
            records.append(u)
    # Haar on eight roots. Orthogonality for polynomials through degree two.
    x = F(1, 4)
    perturb = {0: 1, 1: x, -1: x}
    obs = {1: x/2, -1: x/2}
    c.check('tilted coordinate', sum(y*perturb[-k] for k, y in obs.items()) == x*x)
    c.check('variance before tilt', sum(y*obs[-k] for k, y in obs.items()) == x*x/2)
    c.reject('unweighted mean used after tilt', 0 == x*x)
    c.check('deleted prime', int(2 % 2 != 0) == 0)
    # Two exact inequalities for the contraction (46), valid on their indicated domains.
    for z in [F(j, 10) for j in range(-1000, 2)]:
        v = 1 + min(0, z)**2/F(20)
        upper = (F(3, 4) if z >= -4 else F(1))+(1+z*z/10000)/20
        c.check('killed second moment', upper <= F(9, 10)*v)
    c.reject('remove killing', 1+F(1, 20) <= F(9, 10))
    return commitment(records)


def run():
    c = Audit()
    P = {(0, 0): 1, (1, 0): F(1, 2), (0, 1): F(1, 2), (2, 0): F(1, 4)}
    V = gaussian(P, [1, 3])
    G = gaussian(P, [F(1, 2), F(3, 2)])
    c.check('virtual quadratic tilt', V == [F(17, 8), F(9, 2), F(-1, 4)])
    c.check('genuine quadratic tilt', G[2] > 0)
    c.reject('genuine virtual swap', V == G)
    c.reject('sign reversal', 2*V[0]+V[1] == V[2])
    c.reject('missing second half', 2*V[0]-V[1]/2 == V[2])
    x, y = F(998, 1000), F(2994, 1000)
    c.check('smooth trimming', gaussian(P, [x, y])[2] == 2-(x+y)/2-x*x/4 < 0)
    return c.receipt(dict(primitive=primitive_and_switched(c), genuine=G, virtual=V,
                          charges=progressions(c), phase_digest=phases(c)))
