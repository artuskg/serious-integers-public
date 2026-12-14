#!/usr/bin/env python3
"""Read-only finite controls for TwinGoldFqt. No external dependencies or floating point.

Run from any directory in the checkout with python3 -B. Each check evaluates
one predicate, sometimes over a whole histogram. Mutations are counted separately.
The arithmetic checks do not certify cohomological theorems or analytic continuation.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha1, sha256
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
import tarfile


ROOT = Path(__file__).resolve().parents[2]
TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
counts, mutations = Counter(), []
suite = ""


def check(ok, why):
    if not ok:
        raise AssertionError((suite, why))
    counts[suite] += 1


def mutant(why, would_pass):
    if would_pass or why in mutations:
        raise AssertionError(("surviving or duplicate mutation", why))
    mutations.append(why)


def git_hash(kind, data):
    return sha1(kind + b" " + str(len(data)).encode() + b"\0" + data).digest()


def custody():
    tar = ROOT / "attacks/wave-15r/statements_only.tar"
    base = ROOT / "statements_only/statements_only"
    check(tar.stat().st_size == 346624 and sha256(tar.read_bytes()).hexdigest() == TAR, "tar pin")
    with tarfile.open(tar, "r:") as stream:
        entries = [m for m in stream if m.isfile()]
        files = {m.name: stream.extractfile(m).read() for m in entries}
    paths = sorted(base.glob("*.lean"))
    check(len(entries) == len(files) == len(paths) == 41 and
          set(files) == {"statements_only/" + p.name for p in paths}, "exact member set")
    tree = b""
    for p in paths:
        data = p.read_bytes()
        check(not p.is_symlink() and files["statements_only/" + p.name] == data, p.name)
        tree += b"100644 " + p.name.encode() + b"\0" + git_hash(b"blob", data)
    check(git_hash(b"tree", tree).hex() == TREE, "Git tree")
    mutant("single altered byte", git_hash(b"tree", tree[:-1] + bytes([tree[-1] ^ 1])).hex() == TREE)


# Certified rational intervals. The remainder of the exponential series after
# degree 32 is at most 1/(33!) times (1 - 1/34)^(-1).
ELO = sum(F(1, factorial(i)) for i in range(33))
EHI = ELO + F(34, 33 * factorial(33))


def root(q):
    scale = 10**24
    r = isqrt(q * scale**2)
    return F(r, scale), F(r + 1, scale)


def tail(q, m, t, start=None):
    lo = max(t - 1 if start is None else start, 0)
    return tuple(2 * sum((comb(m, i) / r**i for i in range(lo, m + 1)), F(0))
                 for r in reversed(root(q)))


def rounded(interval, expected):
    digits = len(expected.partition(".")[2])
    half = F(1, 2 * 10**digits)
    return F(expected) - half < interval[0] <= interval[1] < F(expected) + half


def tails():
    for q, m, t, regime in [(11, 3, 2, False), (101, 3, 2, True), (29, 4, 2, False),
                             (31, 4, 2, True), (19, 4, 3, True), (31, 4, 3, True),
                             (729, 9, 2, True), (3**12, 9, 2, True)]:
        lo, hi = root(q)
        z = F(t, m)
        check(lo*z > EHI if regime else hi*z < ELO, ("decay threshold", q, m, t))
        check(lo*z > 1, "tail tilt")
        raw = tail(q, m, t)
        bound = (2 * ELO**t / (z**t * hi**(t-1)), 2 * EHI**t / (z**t * lo**(t-1)))
        check(raw[1] <= z*bound[0] <= bound[0], "discard t/M")
        if q in (11, 101):
            check(rounded(raw, "2.40934286" if q == 11 else "0.65839863"), "binomial")
            check(rounded(bound, "10.02547908" if q == 11 else "3.30857353"), "exponential")
    mutant("tail without tilt condition", tail(11, 25, 1)[0] <= 50 * EHI)
    mutant("replace t-1 by t in inequality", F(100**2, 101**3) <= tail(101, 3, 2, 2)[1]**2)
    mutant("q11 is in decay range", 3*ELO < 2*root(11)[1])
    mutant("confuse exponential and binomial budgets", rounded(tail(101, 3, 2), "3.30857353"))


def norm2(bins):
    """|sum b_j zeta^j|^2, reduced in Z[zeta] for a power of 5."""
    n = len(bins)
    step = n // 5
    autocorr = [sum(bins[i]*bins[(i+j) % n] for i in range(n)) for j in range(n)]
    # Phi_{5^a}(X) = sum_{j=0}^4 X^{j*step}
    return tuple(autocorr[i] - autocorr[4*step + i % step] for i in range(4*step))


def compare(q, t, m, h, main=(0, 1)):
    """Compare against rational independent mean. h[-1] is the number of zeros."""
    total, n = q**t, len(h)-1
    check(sum(h) == total and min(h) >= 0, "histogram mass")
    num, den = main
    b = [v * den for v in h[:-1]]
    b[0] -= total * num
    reduced = norm2(b)
    if n == 5:
        # In the real subfield zeta+zeta^-1 = (sqrt(5)-1)/2.
        check(reduced[1] == 0 and reduced[2] == reduced[3], "real autocorrelation")
        upper = max(reduced[0] - reduced[2]*(1+r)/2 for r in root(5))
    else:
        check(n == 25 and not any(reduced[1:]), "rational norm in order 25 case")
        upper = reduced[0]
    check(0 <= upper <= (total*den*tail(q, m, t)[0])**2, ("comparison", q, t, m))
    # Relative-cone refinement: sqrt(q) times the binomial tail from t, no factor 2.
    check(upper <= q*(total*den*tail(q, m, t, t)[0]/2)**2, "relative cone")
    return reduced


def logs(p, g, n):
    table = {pow(g, i, p): i % n for i in range(p-1)}
    check(len(table) == p-1 and (p-1) % n == 0 and table[g] == 1, "generator and order")
    return table


def split(p, t, g, n, weights, extra=False):
    log = logs(p, g, n)
    h = [0]*(n+1)
    for coeff in product(range(p), repeat=t):
        phase = 0
        for a, w in enumerate(weights):
            x = 0
            for v in reversed(coeff):
                x = (x*a + v) % p
            if not x or (extra and x == 1):
                h[-1] += 1
                break
            phase += w * log[x]
        else:
            h[phase % n] += 1
    return tuple(h)


def split_tests():
    for p, hist, digits in [(11, (40, 0, 10, 20, 20, 31), "0.27410122"),
                            (101, (1800, 2600, 1900, 2200, 1400, 301), "0.09851853")]:
        h = split(p, 2, 2, 5, (1, 1, 3))
        check(h == hist and h[-1] == 3*p-2, "three lines")
        check(compare(p, 2, 3, h) == (p*(p-1)**2, 0, 0, 0), "Jacobi norm")
        check(F((p-1)**2, p**3) <= (1/root(p)[1]+F(1, p))**2, "central arrangement cone")
        check(rounded(tuple((p-1)/(p*r) for r in reversed(root(p))), digits), "mean")
        print("order 5", p, "t=2 bins then zeros", h)
    mutant("F11 carries the reported zeros", split(11, 2, 2, 5, (1, 1, 3))[-1] == 301)
    mutant("third exponent 2", split(11, 2, 2, 5, (1, 1, 2)) == (40, 0, 10, 20, 20, 31))
    mutant("linear polynomials only", 11*10 == sum((40, 0, 10, 20, 20, 31)))
    h = split(101, 2, 2, 25, (1, 1, 23))
    check(compare(101, 2, 3, h) == (101*100**2,) + (0,)*19, "true prime power")
    # Each local character has one extra excluded argument 1, hence mean -1/p.
    h = split(11, 3, 2, 5, (1, 1, 3), True)
    check(h == (145, 146, 146, 146, 146, 602), "CRT with nonzero complete means")
    check(not any(compare(11, 3, 6, h, (-1, 11**3))), "CRT exact")
    mutant("ignore puncture with trivial factor", not any(norm2(h[:-1])))
    compare(11, 2, 6, split(11, 2, 2, 5, (1, 1, 3), True), (-1, 11**3))
    for t, expect in [(2, (150, 120, 180, 180, 210, 121)),
                      (3, (4620, 5760, 5400, 5220, 5130, 3661))]:
        h = split(31, t, 3, 5, (1, 1, 1, 2))
        check(h == expect, ("four sites", t))
        compare(31, t, 4, h)
    # Phi_5(1-X), with the constant term the norm of the uniformizer.
    poly = tuple((-1)**j*sum(comb(i, j) for i in range(j, 5)) for j in range(5))
    check(poly == (5, -10, 10, -5, 1), "Eisenstein polynomial at 5")
    mutant("use ell for the uniformizer", 5**(len(poly)-1) == poly[0])


def nonsplit():
    data = (
        (19, -1, 3, [(2, (144, 72, 36, 36, 72, 1)), (3, (1638, 1296, 1296, 1296, 1296, 37)),
                     (4, (25920, 25920, 25920, 25920, 25920, 721))]),
        (29, 2, 4, [(2, (168, 224, 112, 112, 224, 1)), (3, (5516, 4704, 4704, 4704, 4704, 57))]),
    )
    for p, d, a, tests in data:
        # u^2=d, g=a+u, roots u and 1+u of two distinct degree-two primes.
        check(pow(d, (p-1)//2, p) == p-1 and p % 5 == 4, "nonsquare and no base character")
        x, y = 1, 0
        log = {}
        for j in range(p*p-1):
            log[x, y] = j % 5
            x, y = (a*x + d*y) % p, (x + a*y) % p
        check(len(log) == p*p-1 and (x, y) == (1, 0) and log[a, 1] == 1, "primitive g")
        check(Counter(log.values()) == {j: (p*p-1)//5 for j in range(5)}, "local zero mean")
        for (x, y), j in log.items():
            check(log[x, -y % p] == p*j % 5, "Frobenius action")
        mutant("base norm gives order five at " + str(p), log[a, 1] == log[(a*a-d) % p, 0])
        mutant("unchanged character under Frobenius at " + str(p), log[a, p-1] == log[a, 1])
        for t, expected in tests:
            h = [0]*6
            for v in product(range(p), repeat=t):
                x = y = z = w = 0
                for c in reversed(v):
                    x, y = (d*y+c) % p, x
                    z, w = (z+d*w+c) % p, (z+w) % p
                if (x, y) not in log or (z, w) not in log:
                    h[5] += 1
                else:
                    h[(log[x, y]+log[z, w]) % 5] += 1
            check(tuple(h) == expected, ("two conjugate pairs", p, t))
            sq = compare(p, t, 4, h)
            check((not any(sq)) == (t == 4), "CRT boundary for these tests")
            print("quadratics", p, t, tuple(h))


def additive():
    cases = [(3, (1, 2)), (3, (0, 1, 2)), (5, (4, 1, 3, 2, 0)),
             (7, (2, 3, 5, 6)), (11, (0, 1, 2)), (11, (7, 10, 1, 9, 8)), (101, (0, 1, 2))]
    for p, sites in cases:
        t = len(sites)-1
        check(1 <= t < p and len(set(sites)) == t+1, "distinct sites")
        weights = [pow(prod(a-b for b in sites if a != b), -1, p) for a in sites]
        for c in weights:
            check(len({c*x % p for x in range(p)}) == p, "zero local mean")
        matrix = [[pow(x, j, p) for j in range(t+1)] for x in sites]
        for v in product(range(p), repeat=t):
            check(sum(c*sum(a*b for a, b in zip(row, v)) for c, row in zip(weights, matrix)) % p == 0,
                  "restricted phase")
        check(sum(c*row[t] for c, row in zip(weights, matrix)) % p == 1, "degree t boundary")
    mutant("t=q split sites", len(set(i % 3 for i in range(4))) == 4)
    mutant("omit last coefficient", sum(weights[:-1]) % p == 0)
    # Closed point at q=t=3. Multiplication by u modulo u^4+u+2.
    def times_u(v):
        a, b, c, d = v
        return d, (a-d) % 3, b, c

    one = (1, 0, 0, 0)
    orbit, v = [], one
    while v not in orbit:
        orbit.append(v)
        v = times_u(v)
    check(len(orbit) == 80 and v == one, "all nonzero elements are units, hence irreducible")
    check(tuple((i+j) % 3 for i, j in zip(orbit[4], orbit[1])) == one, "u P'(u)=1")
    tr = [sum(orbit[i+j][j] for j in range(4)) % 3 for i in range(4)]
    phases = Counter()
    for x in product(range(3), repeat=4):
        phase = sum(a*b for a, b in zip(tr, times_u(x))) % 3
        phases[phase] += 1
        if not x[-1]:
            check(phase == 0, "trace dual kills degrees below 3")
    check(phases == {0: 27, 1: 27, 2: 27}, "complete additive trace")
    # F_{3^6} as an additive vector space with first coordinate along 1.
    # Fibres over F_q/F_3 of size three. No field multiplication is needed.
    n = 3**5
    check(Counter(2*(x % 3) % 3 for x in range(3, 729)) == {0: 242, 1: 242, 2: 242},
          "punctured additive marginal")
    surviving = 0
    for a, b in product(range(729), repeat=2):
        if a < 3:
            continue
        if all((a//d + b//d) % 3 == 0 for d in (3, 9, 27, 81, 243)):
            continue
        if all((a//d + 2*(b//d)) % 3 == 0 for d in (3, 9, 27, 81, 243)):
            continue
        if 2*(a + (a+b) + (a+2*b)) % 3:
            raise AssertionError("nonzero additive phase")
        surviving += 1
    ratio = F(surviving, 729**2)
    check(surviving == 524898 and ratio == F((n-1)*(n-2), n*n), "punctured restriction")
    mutant("extend binomial bound to additive characters", ratio <= tail(729, 9, 2)[1])
    n = 3**11
    mutant("extend exponential bound to additive characters", F((n-1)*(n-2), n*n) <= EHI**2/18)
    print("punctured additive", ratio, ">", 2*((F(28, 27))**9-1))


# a+b*u, u=zeta_5+zeta_5^-1, u^2=1-u.
def lin(row, values):
    return tuple(sum(c*v for c, v in zip(row, col)) for col in zip(*values))


def positive(z):
    a, b = z
    return min(2*a-b+b*r for r in root(5)) > 0


def artin():
    def compose(g, h):
        return tuple(g[i] for i in h)

    def inv(g):
        return tuple(g.index(i) for i in range(5))

    def conjugate(g, h):
        return compose(compose(inv(h), g), h)

    G = [g for g in permutations(range(5)) if sum(g[i] > g[j] for i, j in combinations(range(5), 2)) % 2 == 0]
    e, h = tuple(range(5)), (1, 2, 3, 4, 0)
    H = [tuple((i+j) % 5 for i in e) for j in e]
    normal = {g for g in G if conjugate(h, g) in H}
    reps = (e, (1, 0, 3, 2, 4), (1, 2, 0, 3, 4), h, H[2])
    classes = [{conjugate(g, s) for s in G} for g in reps]
    cls = {g: i for i, orbit in enumerate(classes) for g in orbit}
    check(len(G) == len(cls) == 60 and len(normal) == 10 and
          list(map(len, classes)) == [1, 15, 20, 12, 12], "class labels")
    unit, zero, neg, u, v = (1, 0), (0, 0), (-1, 0), (0, 1), (-1, -1)
    rows = [
        (unit, (3, 0), (3, 0), (4, 0), (5, 0)),
        (unit, neg, neg, zero, unit),
        (unit, zero, zero, unit, neg),
        (unit, (1, 1), (0, -1), neg, zero),
        (unit, (0, -1), (1, 1), neg, zero),
    ]
    psi2 = (1, 0, -1, 1, 0)
    theta = (0, 1, -1, 0, 0)
    bad, good = (3, -1, 1, 0, 2), (3, 0, 2, 1, 0)
    q1, q2, pair = (0, 1, 0, 1, 1), (0, 0, 1, 1, 1), (0, 1, 1, 0, 0)

    def value(w, g):
        return lin(w, rows[cls[g]])

    def induce(g, j):
        terms = Counter(H.index(x)*j % 5 for s in G if (x := conjugate(g, s)) in H)
        check(terms[1] == terms[4] and terms[2] == terms[3] and
              all(k % 5 == 0 for k in terms.values()), "centralizer count")
        return lin([terms[i]//5 for i in range(3)], [unit, u, v])

    cyclic = set()
    for g in G:
        a, b = induce(g, 1), induce(g, 2)
        check(a == value(q1, g) and b == value(q2, g), "induction")
        check(lin((1, -1), (a, b)) == value(theta, g), "ordered difference")
        p = sum(1 if x in H else -1 for s in G if (x := conjugate(g, s)) in normal)
        check((p, 0) == lin((10,), (value(pair, g),)), "D10 induction")
        orbit, z = [], e
        while z not in orbit:
            orbit.append(z)
            z = compose(z, g)
        cyclic.add(frozenset(orbit))
        for i, z in enumerate(orbit):
            expected = (2, 0)
            if len(orbit) == 5:
                k = 1 if cls[g] == 3 else 2
                expected = ((2, 0), u, v, v, u)[(i*k) % 5]
                check(value(bad, z) == value(good, z), "collision on every C5")
            check(value(psi2, z) == expected, "cyclic restriction")
        check(positive(value(bad, g)) and positive(value(good, g)), "pointwise positive")
        if cls[g] < 3:
            check(value(bad, g) == value((3, 0, 0, 0, 2), g), "ordinary A4/S3")
    check(Counter(map(len, cyclic)) == {1: 1, 2: 15, 3: 10, 5: 6}, "cyclic subgroups")
    for g in normal:
        e1, e2 = ((2, 0), (2, 0)) if g == e else ((u, v) if cls[g] == 3 else
                                                  ((v, u) if cls[g] == 4 else (zero, zero)))
        check(value(bad, g) == lin((5, 1, 3), (unit, e1, e2)), "D10 genuine")
        check(value(psi2, g) == lin((1, -1, 1), (unit, unit if g in H else neg, e1)), "D10 virtual")
    check([value(theta, g) for g in reps] == [zero, zero, zero, (1, 2), (-1, -2)], "signs")
    mutant("label swap on 5A", value(theta, h) == lin((-1,), (value(theta, h),)))
    mutant("cyclic implies D10 genuine", sum(value(psi2, g)[0]*(1 if g in H else -1)
                                             for g in normal) >= 0)
    mutant("C5 determines triplet sign", (bad[1] >= 0) == (good[1] >= 0))
    for x, y, z, w in product(range(-3, 4), repeat=4):
        A, B, C = x+z+w, y+z+w, x+y
        check((abs(A-B) <= C) == (min(x, y) >= 0), "triplet criterion")
        check((x+y+w == A == B == 0) == (x == y == z and w == -2*x), "fixed-m kernel")
    packet = (2, 0, 1, -1, 1, 1, -1, 0, 1)
    m, x, y, z, w, a, b, c, d = packet
    R = x+y+4*z+3*w+2*a+2*b+4*c+2*d
    check((R, x+z+w, y+z+w, z, b) == (2, 0, 1, -1, -1), "full binary aggregate")
    # On the two lifts of each ordinary class, compare O and the two possible signs of Theta.
    ordinary = [lin(packet[:5], row) for row in rows]
    spin_abs = [(6, 0), zero, zero, (0, 2), (2, 2)]
    for O, S in zip(ordinary, spin_abs):
        gap = lin((1, -1), (O, S))
        check(gap == zero or positive(gap), "pointwise binary packet")
    # A doublet trace r may be negated by the other lift. Sym^j is computed
    # from the SL2 trace recurrence. This checks the spin values independently.
    for i, trace in enumerate(((2, 0), zero, unit, (1, 1), (0, -1))):
        a0, a1 = trace
        conjugate_trace = (a0-a1, -a1)
        sym = [unit, trace]
        for j in range(2, 6):
            b0, b1 = sym[-1]
            mul = (a0*b0+a1*b1, a0*b1+a1*b0-a1*b1)
            sym.append(lin((1, -1), (mul, sym[-2])))
        check(sym[2] == rows[i][1] and sym[4] == rows[i][4], "ordinary lifts")
        spin = lin(packet[5:], (trace, conjugate_trace, sym[3], sym[5]))
        check(spin_abs[i] in (spin, lin((-1,), (spin,))), "two spin lifts")
        if i in (0, 1, 3, 4):
            parity = (1, 0, 0, -1, -1)[i]
            check(spin == lin((2, 2*parity), (trace, unit)), "binary dihedral restriction")
    mutant("R73 detects every negative b", R < 0)
    mutant("aggregate drops ordinary four", R-4*z == 2)
    mutant("nonnegative Hecke orders force triplet signs", min(bad[1:3]) >= 0 or
           min(bad[1]+bad[2], bad[1]+bad[3]+bad[4], bad[2]+bad[3]+bad[4]) < 0)


def two_traces():
    # n=2, g=T. Compare the n-cycle fixed tuples with -det'(1)
    # and enumerate Bézout inverses. These are small algebra controls only.
    for p in (3, 5, 7, 11):
        d = next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)
        fixed = Counter(((-2*x) % p, (x*x-d*y*y) % p) for x, y in product(range(p), repeat=2))
        family = Counter()
        for b, c in product(range(p), range(1, p)):
            roots = sum((x*x+b*x+c) % p == 0 for x in range(p))
            cycles = ((2,), (1,), (1, 1))[roots]
            # Differentiate product over DISTINCT closed factors at 1 by expansion.
            derivative = sum((-1)**k * sum(s) for k in range(1, len(cycles)+1)
                             for s in combinations(cycles, k))
            check(fixed[b, c] == -derivative == 2-roots, "repeated/irreducible/split")
            family[c] += fixed[b, c]
            units = 0
            for a, u in product(range(p), repeat=2):
                # P=a+uT; Q=x+yT. Top coefficient of W is forced to be zero.
                invs = [(x, y) for x, y in product(range(p), repeat=2)
                        if (a*x-u*y*c-1) % p == 0 and (a*y+u*x-u*y*b) % p == 0]
                check(len(invs) == int((a*a-b*a*u+c*u*u) % p != 0), "regular inverse locus")
                units += len(invs)
            check(units == (p*p-1, p*(p-1), (p-1)**2)[roots], "unit fibres")
        check(sum(family.values()) == p*p-1, "remove T^2")
    mutant("count multiplicity of a repeated root", fixed[2, 1] == 2)
    # A cancelled large eigenvalue is invisible, even in all extension degrees.
    terms = [(3, 19), (-3, 19), (-2, 2), (1, -2)]
    grouped = Counter()
    for coeff, alpha in terms:
        grouped[alpha] += coeff
    radius = max(abs(a) for a, c in grouped.items() if c)
    price = sum(abs(c) for c in grouped.values())
    check((price, radius) == (3, 2), "grouped support")
    for s in range(1, 15):
        val = sum(c*a**s for c, a in terms)
        check(abs(val) <= price*radius**s and val == sum(c*a**s for a, c in grouped.items()),
              "power sums")
    mutant("bound raw support", max(abs(a) for c, a in terms) <= radius)
    mutant("use max coefficient for total multiplicity", abs(sum(c*a for c, a in terms)) <=
           radius*max(abs(c) for c in grouped.values()))
    mutant("omit s=1 sign flip", sum(c*a for c, a in terms) == sum(-c*a for c, a in terms))
    check(2**549 < (1800*ELO)**49, "exponential slack for all p>=3")
    for n in range(2, 32):
        D = n - 101*n//200
        check(100*D >= 49*n and 2**(2*n)*comb(D+3*n+1, 2*n+1) <= 2**(D+5*n+1), "price")
        for L in (2, 7):
            check(len({L**j for j in range(n+1)}) == n+1, "row separation")


def geometry():
    for r, d in product(range(7), repeat=2):
        for k in range(d+1):
            check(sum(comb(r+k, s)*comb(s, k) for s in range(k, r+k+1)) ==
                  2**r*comb(r+k, k), "subset count")
        check(sum(2**r*comb(r+k, k) for k in range(d+1)) == 2**r*comb(r+d+1, r+1),
              "hockey stick")
        for s in range(7):
            check(2**(r+s)*comb(r+d+s+1, d) <= 2**(2*r+d+2*s+1), "circuit price")
    for p in (3, 5, 7):
        # z=x^2, y=z^2. The (z,y) minor of the gate/output Jacobian is one.
        graph = [(x, y, z) for x, y, z in product(range(p), repeat=3)
                 if (z-x*x) % p == (y-z*z) % p == 0]
        check([(x, y) for x, y, z in graph] == [(x, pow(x, 4, p)) for x in range(p)], "projection")
        check(all((1*1 - 0*(-2*z)) % p == 1 for _, _, z in graph), "Jacobian")
    mutant("squared equation defines a smooth point",
           all(2*x % 5 != 0 for x in range(5) if x*x % 5 == 0))
    mutant("diagonal x^2+y^2 in characteristic two is smooth at (1,1)",
           any(2*z % 2 for z in (1, 1)))
    for i in range(11):
        A = 2**(2**i)
        check(gcd(A, -1) == 1 and A.bit_length()-1 == 2**i, "normal height in log base two")
    for p, dmax in [(3, 7), (5, 5), (7, 4)]:
        for d in range(1, dmax+1):
            t = (d+p-1)//p
            sizes = Counter(tuple((i*c) % p for i, c in enumerate(v+(1,)) if i)
                            for v in product(range(p), repeat=d))
            check(len(sizes) == p**(d-t) and set(sizes.values()) == {p**t}, "derivative fibres")
            check(all((j*p < d) == (j < t) for j in range(d+1)), "monic degree boundary")
        for k in range(1, 4):
            n = p**k
            check(all(comb(n, j) % p == 0 for j in range(1, n)), "fixed radical")
        # r=T^(p+1), s=T, at T=1 compare ordinary derivatives.
        def derivative_at_one(coeff):
            return sum(i*c for i, c in enumerate(coeff))
        before, after = (0,)*(p+1)+(1,), (0,)*p+(1, 1)
        diff = derivative_at_one(after) - derivative_at_one(before)
        check(diff == p and diff % p == 0, "missing derivative")
        mutant("characteristic-zero derivative p=" + str(p), diff == 0)
    mutant("truncate d/p", 4//3 == (4+2)//3)


def depth():
    for p in (5, 7):
        for k in range(1, 5):
            mod = p**k
            single = {}
            for a in range(1, 7):
                single[a] = len({p**a*x % mod for x in range(mod)})
                check(single[a] == p**max(0, k-a), "single depth")
            for a, b in combinations(range(1, 7), 2):
                # A unimodular change of target coordinates on one copy of U.
                image = {((x+y) % mod, (2*x+y) % mod)
                         for x in range(0, mod, p**a) for y in range(0, mod, p**b)}
                check(len(image)**2 == p**(2*(max(0, k-a)+max(0, k-b))), "two Smith depths")
            check(single[1]**2 == p**(2*(k-1)), "matrix row duplication")
    mutant("same reduction implies same image at level four", single[1] == single[4])
    mutant("drop duplicated coordinate", single[1] == single[1]**2)
    mutant("discard first image factor", 3*single[1]**2 == single[1]**2)


if __name__ == "__main__":
    for run in (custody, two_traces, tails, split_tests, nonsplit, additive, artin, geometry, depth):
        suite = run.__name__
        run()
    print("checks", dict(counts))
    print("PASS", sum(counts.values()), "predicates;", len(mutations), "mutants rejected")
    print("archive 41/41", TAR, TREE)
