#!/usr/bin/env python3
"""Exact B5 instance for CP-TF-001. Python 3.10+ and PARI/GP (proven primes).

Run with -B -O and --self-test. Add --integers for the full exponential
arguments. All comparisons use integers or fractions, without real logs.
The checker never evaluates an unknown ABC constant or certifies a theorem.
"""
import argparse
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod
from subprocess import run


B, C, P = 1727, 1728, 7
YS = (829350, 1164960, 1623168, 2284920, 3256740, 4590012)


def require(condition, what):
    if not condition:
        raise ArithmeticError(what)


def nonsquare(n):
    return n > 0 and isqrt(n) ** 2 != n


def multiply(u, v, trace, norm):
    """Basis 1,e for e^2 = trace*e - norm."""
    x, y = u
    a, b = v
    return x*a - norm*y*b, x*b + y*a + trace*y*b


def element_norm(u, trace, norm):
    x, y = u
    return x*x + trace*x*y + norm*y*y


def trace_of(u, trace):
    return 2*u[0] + trace*u[1]


def candidates(n):
    """Trial division is enough here *only* if the residual passes GP isprime."""
    n = abs(n)
    require(n > 0, "zero norm")
    out = Counter()
    for j in range(2, 84001):
        if j*j > n:
            break
        while n % j == 0:
            out[j] += 1
            n //= j
    if n > 1:
        out[n] += 1
    return out


def certify(primes):
    # Fail closed on a composite residual, an unavailable GP, or a GP diagnostic.
    data = sorted(set(primes))
    code = f"default(nbthreads,3);my(v={data});print(parvector(#v,i,isprime(v[i])))\n"
    process = run(["gp", "-fq", "-s", "256M"], input=code, text=True,
                  check=True, capture_output=True)
    require(not process.stderr, process.stderr)
    require(process.stdout.strip() == str([1] * len(data)), "PARI did not prove all factors prime")


def value(factors):
    return prod(l**e for l, e in factors.items())


def fundamental(factors):
    """Discriminant of Q(sqrt(D)) and index of the quadratic order of discriminant D."""
    d = prod(l for l, e in factors.items() if e % 2)
    require(d > 1, "split quadratic algebra")
    disc = d if d % 4 == 1 else 4*d
    index = isqrt(value(factors) // disc)
    require(disc*index**2 == value(factors), "nonintegral quadratic order")
    return disc, index


def support_degree(u, l, trace, norm):
    """Sum of f over distinct primes above l dividing u in the maximal order.

    The quotient by l has dimension two. If it is etale, multiplication
    by u has nullity equal to the total degree of its vanishing factors.
    For a repeated root only the reduced residue field counts.
    """
    if element_norm(u, trace, norm) % l:
        return 0
    if (trace**2 - 4*norm) % l == 0:
        return 1
    return 2 if all(c % l == 0 for c in u) else 1


def charge(disc, primes):
    """Compute exp(2T) from repeated roots of the integral basis polynomial."""
    tr = disc % 2
    constant = (tr*tr - disc) // 4
    cost = 1
    for l in primes:
        # A double root has derivative zero, including in characteristic two.
        if l == 2:
            repeated = tr % 2 == 0
        else:
            x = tr * pow(2, -1, l) % l
            repeated = (x*x - tr*x + constant) % l == 0
        if repeated:
            cost *= l  # one prime of norm l and e-1 = 1
    v2 = (disc & -disc).bit_length() - 1
    require(cost * 2**max(0, v2-1) == disc, "ramification charge versus discriminant")
    return cost


def one_sided(a, trace, norm, q):
    """The two roots of a's polynomial mod q must be 0 and a nonzero trace.

    Distinct roots force splitting even in a nonmaximal quadratic order.
    The norm fixes the entire exponent at the unique vanishing root.
    """
    N = element_norm(a, trace, norm)
    if N <= 0 or trace_of(a, trace) % q == 0:
        return False
    e = 0
    while N % q == 0:
        N //= q
        e += 1
    return e == 2*P and support_degree(a, q, trace, norm) == 1


def window():
    require(len(YS) == P-1, "number of windows")
    qs = [1 + B*y*y for y in YS]
    for i, q in enumerate(qs, 1):
        require((1 << (P*P+i)) < q < (1 << (P*P+i+1)) and gcd(q, 6*B) == 1,
                f"invalid window {i}")
    Q = prod(qs)
    A = Q**P
    v, w = 1, 0
    for y in YS:
        for _ in range(P):
            v, w = multiply((v, w), (1, y), 0, B)
    require(v*v + B*w*w == A and v*w != 0, "imaginary quadratic product")
    X, U = B*w*w - v*v, 2*abs(v*w)
    V, remainder = divmod(X+1, B)
    require(not remainder and gcd(Q, X*(C*X+2)) == 1, "congruence or pole trace")
    t, n = C*U, C*V-1
    D = t*t - 4*n
    require(nonsquare(D) and nonsquare(B*D), "square-class exclusions")
    require(B*D == (C*A)**2 - (C*X+2)**2, "discriminant factorization")
    r, s = C*v*v, C*B*w*w
    require(r+s == C*A and 4*r*s == B*t*t and 4*(r-1)*(s+1) == B*D,
            "two-pencil coordinates")
    require(gcd(r-1, s+1) == 1 and (r-1) % B == 0, "label gcd or divisibility")
    first, second, bn = map(candidates, ((r-1)//B, s+1, n))
    df = first + second + Counter({2: 2})
    require(value(df) == D and value(bn) == abs(n), "factor products")
    certify({P, 2, 3, 11, 157, *qs, *df, *bn})
    disc, index = fundamental(df)
    T = charge(disc, df)

    # Rebuild beta and a in the maximal order, not just in Z[beta].
    tr = disc % 2
    m = (tr*tr - disc) // 4
    require((t-index*tr) % 2 == 0, "beta coordinates")
    beta = ((t-index*tr)//2, index)
    require(trace_of(beta, tr) == t and element_norm(beta, tr, m) == n,
            "trace and norm of beta")
    u, v1 = multiply(beta, beta, tr, m)
    middle = (B*u, B*v1)
    last = (-1-middle[0], -middle[1])
    require(all(c % C == 0 for c in last), "integrality of a")
    a = tuple(-c//C for c in last)
    require(a == (B*U*beta[0]-X, B*U*beta[1]), "a against -X+bU beta")
    ta = trace_of(a, tr)
    require(element_norm(a, tr, m) == A*A and gcd(ta, Q) == 1, "norm or trace of a")
    require(nonsquare(ta+2*A) and nonsquare(ta-2*A), "square a would lower degree")
    for q in qs:
        require(disc % q and one_sided(a, tr, m, q), f"one-sided pole at {q}")

    # The real middle coordinates are positive (positive sum and product).
    # Thus both suprema are attained at the last coordinate in absolute value.
    require(trace_of(middle, tr) > 0 and element_norm(middle, tr, m) > 0,
            "real signs")
    height = element_norm(last, tr, m)
    require(height == (C*A)**2, "exp(2h)")
    contact = multiply(middle, last, tr, m)
    require(element_norm(contact, tr, m) == (B*n*C*A)**2, "radical support norm")
    primes = {2, 3, 11, 157, *qs, *bn}
    radical = prod(l**support_degree(contact, l, tr, m) for l in primes)
    require(radical == (6*B)**2 * Q * abs(n), "exact reduced support for this input")
    require(B*radical < (6*B)**2 * Q * C*A, "ABC radical estimate")
    require(T*4 == D == 4*disc, "charge and index on this input")
    return qs, Q, A, height, T, radical


def controls(qs, Q, A):
    # Keep the same windows, integrality, and norm, but make a rational.
    # beta0^2 = d, so a0 = A. Both primes over every q occur with order p.
    d, rem = divmod(C*A-1, B)
    require(not rem and nonsquare(d) and nonsquare(B*d), "excluded quadratic example")
    require(1+B*d == C*A and element_norm((A, 0), 0, -d) == A*A,
            "excluded integrality and norm")
    for q, y in zip(qs, YS):
        require((y*y-d) % q == 0 and 2*y % q != 0, "two distinct roots in control")
        require(not one_sided((A, 0), 0, -d, q), "rational a passed one-sided pole test")
    degree_product = prod(q**support_degree((A, 0), q, 0, -d) for q in qs)
    require(degree_product == Q**2, "both reductions must contribute in the control")

    # Q(sqrt(2)) and Q(sqrt(3)) realize both possible wild exponents.
    for d in (2, 3):
        factors = candidates(4*d)
        disc, _ = fundamental(factors)
        require(charge(disc, factors) == 2*d//gcd(2, d) < disc,
                "wild charge must discard excess dyadic multiplicity")
    require(support_degree((2, 0), 2, 0, -2) == 1, "double root counts once")
    require(support_degree((7, 0), 7, 0, -2) == 2, "both split primes must count")
    require(support_degree((3, 1), 7, 0, -2) == 1, "only one root of 2 is -3 mod 7")
    require(support_degree((5, 0), 5, 0, -2) == 2, "inert prime has norm 25")


def endpoints():
    eps = Fraction(1, 13)
    slope = 1/(1+eps) - Fraction(1, 2) - Fraction(1, 2*P)
    require(slope > Fraction(1, 3) and slope - Fraction(1, 4) > Fraction(1, 12),
            "uniform slope and cutoff at p=7")
    require(Fraction(2, 3)/slope <= 2 and 1/slope <= 3, "common intercept budget")
    M = 2**14
    error = Fraction(2**11*M**6, 2**103) + Fraction(2**16, 2**24) + Fraction(128, M)
    require(error < Fraction(1, 12)-Fraction(1, 15), "strict general height gap")
    # Worst permitted endpoint of 014's decreasing prescribed-phase errors.
    p = 512
    H = Fraction(p**4, 3)
    E = Fraction(42, 8192) + 210/H + Fraction(1, 2*p) + Fraction(3, p*p)
    require(Fraction(9, p*p)+5/H+2*E < Fraction(1, 60) and
            Fraction(5, p*p)+5/H+4*E < Fraction(1, 15), "prescribed-phase margins")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.add_argument("--integers", action="store_true")
    args = parser.parse_args()
    qs, Q, A, h2, t2, r2 = window()
    controls(qs, Q, A)
    endpoints()
    print("p=7, certified window primes", qs)
    print("exp(2h)=(1728 A)^2, exp(2T)=D_beta/4=d_k, exp(2rad)=(6 b)^2 Q |N beta|")
    print("Rational-a control has two poles per prime. Both wild dyadic cases give T < delta.")
    if args.integers:
        for name, number in (("exp(2h)", h2), ("exp(2T)", t2), ("exp(2rad)", r2)):
            print(name, number)


if __name__ == "__main__":
    main()
