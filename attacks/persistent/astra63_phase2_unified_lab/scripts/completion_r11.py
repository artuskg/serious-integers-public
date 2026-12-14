"""Euler completion, angular grids, signed convolution and terminal-product tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, floor, gcd, prod
from common_r11 import Audit, commitment, det, primes, require
from circle_r11 import conv, moments
from transport_r11 import exponential


def factors(n):
    out = []
    for p in primes(n):
        if n % p == 0:
            r = 0
            while n % p == 0:
                r += 1
                n //= p
            out.append((p, r))
        if n == 1:
            break
    return out


def local(a, d, r):
    u, v = 1, a
    for j in range(r):
        u, v = v, a*v-d*u
    return u


def euler(c):
    details = []
    for a, d in ((2, 1), (1, 1), (0, 1), (-1, 1), (-2, 1), (0, -1)):
        M = 9
        traces = moments([1, -a, d], M)
        for cut in (0, 1, 2, 3, 4, 8, 9):
            for half in (0, F(1, 2)):
                phi = [0]+[1 if j <= cut else half if j == cut+1 else 0 for j in range(1, M+1)]
                log = [0]+[F(traces[k], k)*phi[k] for k in range(1, M+1)]
                coeff = exponential(log, M)
                c.check('two separate prime cutoffs', coeff[2] == (a*a*phi[1]**2+traces[2]*phi[2])/F(2))
                for k in range(1, M+1):
                    c.check('exponential recurrence',
                            k*coeff[k] == sum(traces[i]*phi[i]*coeff[k-i] for i in range(1, k+1)))
                    c.check('local divisor bound', abs(coeff[k]) <= k+1)
                    c.check('both roots change sign', local(-a, d, k) == (-1)**k*local(a, d, k))
                    if k <= cut:
                        c.check('retained coefficient', coeff[k] == local(a, d, k))
                if cut == 1 and not half and traces[2]:
                    c.reject('missing powers ignored', coeff[2] == local(a, d, 2))
                if a == 0 and cut >= 2:
                    c.reject('trace zero erases entire factor', coeff[2] == 0)
                details.append(coeff)
    return commitment(details)


def dirichlet(A, B):
    require(len(A) == len(B), 'convolution lengths')
    N = len(A)-1
    out = [F(0)]*(N+1)
    for i in range(1, N+1):
        if A[i]:
            for j in range(1, N//i+1):
                out[i*j] += A[i]*B[j]
    return out


def exp_star(A):
    require(A[:2] == [0, 0], 'exponent normalization')
    one = [0, 1]+[0]*(len(A)-2)
    ans, p = one, one
    for k in range(1, len(A).bit_length()+1):
        p = dirichlet(p, A)
        ans = [x+F(y, factorial(k)) for x, y in zip(ans, p)]
    return ans


def ordered(c):
    # A majorizes B on initial segments but not coefficientwise.
    M, P = 400, 3
    A = [0]*(M+1)
    B, e2 = A[:], A[:]
    root = {p: (1 if p <= P else 0) for p in primes(M)}
    names = [p for p in primes(M) if p > P]
    for i, p in enumerate(names):
        A[p], B[p] = (4, 0) if i % 2 == 0 else (0, 4)
        j = 2
        while p**j <= M:
            e2[p**j] = F((j+1)**2)+F(4**j, factorial(j))
            j += 1
    AA, BB = exp_star(A), exp_star(B)
    def sq(A):
        return [0]+[prod(local(root[p] if p <= P else int(A[p] > 0)*2, 1, j)**2
                         for p, j in factors(n)) for n in range(1, M+1)]
    a, b = sq(A), sq(B)
    major = dirichlet(a, exp_star(e2))
    for n in range(1, M+1):
        c.check('convolution order', sum(A[:n+1]) >= sum(B[:n+1]) and
                sum(AA[:n+1]) >= sum(BB[:n+1]))
        c.check('norm ceiling', sum(b[:n+1]) <= sum(major[:n+1]))
    c.reject('differentiate initial sums', all(y <= x for x, y in zip(A, B)))
    c.reject('pointwise norm ceiling', all(y <= x for x, y in zip(major, b)))
    return commitment([AA, BB, major])


def grid(c):
    signatures = []
    for n in range(2, 61):
        # Geometric polynomial modulo z^n-1: exact counts over distinct phases.
        for j in range(n+1):
            vals = Counter(k*j % n for k in range(n))
            step = gcd(j, n)
            c.check('rotation classes', set(vals) == set(range(0, n, step)) and set(vals.values()) == {step})
            if j not in (0, n):
                c.check('grid kills lower modes', len(vals) >= 2)
            else:
                c.check('constant and first alias', len(vals) == 1)
        c.reject('endpoint also killed', len(vals) > 1)
        for gamma in (F(0), F(2, 5), F(5, 8), F(1, 2)):
            theta = F(n-5, n+2)
            b = floor(theta-gamma)-theta+gamma+F(1, 2)
            c.check('rotated root phase', (theta+b-gamma-F(1, 2)) % 1 == 0)
            c.reject('root sign omitted', (theta+b-gamma) % 1 == 0)
        signatures.append([n, n**2, n-1])
    return signatures


def signs(c):
    maps = [[[1, 1], [1, -1]], [[1, 0], [0, 1]], [[1, -1], [0, 1]]]
    c.check('noncollapsing changes', [abs(det(g)) for g in maps] == [2, 1, 1])
    c.reject('null diagonal substitution', det([[1, 0], [1, 0]]) != 0)
    count = 0
    for x, y, z, t, w in product((-1, 1), repeat=5):
        # x=g(2s), y=g(s+r), z=g(s-r), t=g(s), w=g(r)
        if x == y*z and y == t*w and t == z*w:
            count += 1
            c.check('recover real sign', x == 1)
    c.check('nontrivial sign configurations', count == 4)
    # g(t)=exp(2*pi*i*t) in exact rational turns, all three identities hold.
    for s in (F(1, 5), F(1, 3)):
        r = s/3
        c.check('complex additive phases', 2*s == (s+r)+(s-r) and s == (s-r)+r)
        c.reject('infer real conclusion on complex phases', 2*s % 1 == 0)
    for b in (1, 2, 3, 5):
        for d in (-2, -1, 0, 1, 2):
            c.check('signed Euler logarithm', 2*b*d-b*b-d*d == -(b-d)**2)
            if b != d:
                c.reject('replace signed difference by norm saturation', 2*b*d-b*b-d*d == 0)
    # Exact test of the interval-convolution identity used in (127).
    for x, y, r in product(range(9), repeat=3):
        X, Y, R, e = F(x, 5), F(y, 7), F(r, 3), F(2, 5)
        lhs = max(0, min(X, R-Y+e)-max(X-1, R-Y))
        rhs = max(0, min(e, X+Y-R)-max(0, X+Y-R-1))
        c.check('ordinary interval convolution', lhs == rhs)
    return count


def terminal(c):
    pset = list(primes(350))
    logs = {pow(2, j, 13): j for j in range(12)}
    c.check('nonreal character', len(logs) == 12 and logs[7] == 11 and logs[5] == 9)
    def term(a, b, right):
        return (-logs[a % 13]+right*logs[b % 13]) % 12
    c.check('both labels conjugated', term(7, 5, -1) == term(5, 7, -1))
    c.reject('opposite-factor phase', term(7, 5, 1) == term(5, 7, 1))
    labels = {}
    for p in pset:
        if p < 100 or p % 13 == 0:
            continue
        for n in range(1, 73):
            if n % 13 != 0:
                c.check('unique large prime', p*n not in labels and p*p > p*n)
                labels[p*n] = [p, n]
                c.check('terminal character', term(p, n, -1) == -logs[p*n % 13] % 12)
    c.reject('allow a second large factor', len({p for p in pset if p >= 100 and 101*103 % p == 0}) <= 1)
    # First-block extraction with multiplicities removed from the cofactor count.
    repeats = 0
    for n in range(2, 4001):
        factors_here = factors(n)
        selected = next((P for P in (4, 8, 16, 32) if any(P <= p < 2*P for p, _ in factors_here)), None)
        if selected:
            block = [(p, j) for p, j in factors_here if selected <= p < 2*selected]
            weight = sum(F(1, 1+sum(selected <= q < 2*selected for q, h in factors(n//p)))
                         for p, j in block)
            if all(j == 1 for p, j in block):
                c.check('first occupied denominator', weight == 1)
                if len(block) > 1:
                    c.reject('omit first occupied denominator', len(block) == 1)
            else:
                repeats += 1
                c.reject('treat repeats as squarefree', weight == 1)
            if n >= 4*selected**2:
                c.check('long cofactor split', all(n//p >= selected for p, j in block))
            else:
                c.check('short avoids previous blocks', all(p < 4 or p >= selected for p, _ in factors_here))
    c.check('short unsieved example', 101//101 == 1 and 101 in pset)
    # Directly exponentiate a formal series with two independent low terms and a high term.
    for B in (10, 19, 30):
        K, H = 7*B, 4*B-2
        low = [0]*(K+1)
        low[1], low[4] = F(-2, 3), F(5, 4)
        combined = low[:]
        combined[H] = 3
        A, D = exponential(low, K), exponential(combined, K)
        c.check('no double high index', 2*H > K)
        for j in range(K+1):
            c.check('one high coefficient', D[j] == A[j]+(3*A[j-H] if j >= H else 0))
        c.reject('missing high permutation', D[H+1] == A[H+1]+F(3, 2)*A[1])
    for L in (100, 1000, 2000):
        d = L//100
        c.check('first-prime cutoff margin', F(d, 4) > F(d, L)*(L+1)/5)
        c.check('wave reaches the unit length', 2*L-(4*L)//2 == 0)
        c.reject('reverse high wave shift', 2*L+(4*L)//2 == 0)
    return dict(labels=commitment(sorted(labels.items())), count=len(labels), repeated=repeats)


def run():
    a = Audit()
    return a.receipt(dict(cutoffs=euler(a), norm=ordered(a), grid=grid(a),
                          real=signs(a), terminal=terminal(a)))
