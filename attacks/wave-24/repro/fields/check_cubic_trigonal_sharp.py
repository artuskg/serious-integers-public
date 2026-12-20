"""Exact small-field certificates for the sharp marked comparison. Python 3.10+."""
from fractions import Fraction as Q
from itertools import chain, islice, permutations, product
from math import factorial, gcd, isqrt, prod


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def primes(limit):
    return [p for p in range(2, limit + 1)
            if all(p % i for i in range(2, isqrt(p) + 1))]


def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * a * det([r[:i] + r[i+1:] for r in rows[1:]])
               for i, a in enumerate(rows[0]) if a)


def rem(a, f):
    """Ascending coefficients. The leading 1 of a modulus is implicit."""
    n = len(f)
    b = list(a) + [0] * (n - len(a))
    while len(b) > n:
        t = b.pop()
        for j, u in enumerate(f):
            b[len(b)-n+j] -= t*u
    return tuple(b)


def mul(a, b, f):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return rem(c, f)


def powercols(a, f):
    return [rem((0,)*j + a, f) for j in range(len(f))]


def norm(a, f):
    return det(powercols(a, f))


def trace(a, f):
    return sum(r[j] for j, r in enumerate(powercols(a, f)))


def value(a, z):
    v = 0
    for c in reversed(a):
        v = z*v+c
    return v


def at(a, z, f):
    v = ()
    for c in reversed(a):
        v = mul(v, z, f)
        v = (c + v[0],) + v[1:]
    return v


def roots(f, p):
    return [z for z in range(p) if value(f+(1,), z) % p == 0]


def divide(a, g, p):
    q = [0] * (len(a)-len(g))
    a = list(a)
    for j in reversed(range(len(q))):
        q[j] = a.pop() % p
        for k, t in enumerate(g):
            a[j+k] -= t*q[j]
    return tuple(q) if not any(t % p for t in a) else ()


def factor(f, p):
    """Monic irreducible factors with multiplicities for degree at most four."""
    a = f+(1,)
    fs = []
    for g in [((-t) % p,) for t in roots(f, p)]:
        while q := divide(a, g, p):
            fs.append(g)
            a = q
    if len(a) == 5:
        for g in product(range(p), repeat=2):
            if q := divide(a, g, p):
                fs.append(g)
                a = q
                break
    if len(a) > 1:
        fs.append(tuple(t % p for t in a[:-1]))
    return fs


def certify_order(f, d):
    n = len(f)
    df = tuple(i*c for i, c in enumerate(f+(1,)) if i)
    check((-1)**(n*(n-1)//2)*norm(df, f) == d, "discriminant")
    # Monic integral factors. Rule out linear factors, then quadratic pairs.
    a = f[0]
    for u in range(-abs(a), abs(a)+1):
        if not u or a % u:
            continue
        check(value(f+(1,), u), "linear factor")
        if n == 4:
            v = a//u
            # (x^2 + b*x + u)(x^2 + (f[3]-b)*x + v)
            delta = f[3]**2 - 4*(f[2]-u-v)
            if delta >= 0 and isqrt(delta)**2 == delta:
                for s in (-1, 1):
                    t = f[3] + s*isqrt(delta)
                    check(t % 2 or (v-u)*t + 2*u*f[3] != 2*f[1], "quadratic factor")
    for p in primes(isqrt(abs(d))):
        if d % (p*p):
            continue
        fs = factor(f, p)
        for g in set(fs):
            if fs.count(g) > 1:
                check(len(g) == 1 and value(f+(1,), -g[0]) % (p*p),
                      "Dedekind index test")


def places(f, d):
    """Isolate all real roots by disjoint sign changes and degree."""
    g = f+(1,)
    out = []
    for j in range(-32*16, 32*16):
        lo, hi = Q(j, 16), Q(j+1, 16)
        if value(g, lo)*value(g, hi) < 0:
            for _ in range(36):
                z = (lo+hi)/2
                if value(g, z)*value(g, lo) < 0:
                    hi = z
                else:
                    lo = z
            out.append((lo, hi))
    check(len(out) == len(f)-2*(d < 0), "real places")
    return out


def signs(a, intervals):
    s = []
    for l, h in intervals:
        u = v = 0
        for c in reversed(a):
            w = (l*u, l*v, h*u, h*v)
            u, v = c + min(w), c + max(w)
        check(u*v > 0, "sign unresolved")
        s.append(int(u < 0))
    return s


def base(f, d):
    n = len(f)
    b = Q(factorial(n), n**n) * (Q(200, 157) if d < 0 else 1)
    limit = isqrt(abs(d)*b.numerator**2)//b.denominator
    # Include every prime ideal below the Minkowski bound, and all siblings.
    places_by_p = {}
    for p in primes(limit):
        if p*p > limit and not roots(f, p):
            continue
        fs = factor(f, p)
        if len(fs) > 1:
            places_by_p[p] = fs
    keys = [(p, g) for p, fs in places_by_p.items() for g in sorted(set(fs))]
    rows = [[fs.count(g) if r == p else 0 for r, g in keys]
            for p, fs in places_by_p.items()]
    return keys, rows


def divisor(a, f, keys):
    """Use unique support or the minimum possible norm at each p."""
    left = abs(norm(a, f))
    if not left:
        return None
    v = [0]*len(keys)
    for p in sorted({p for p, _ in keys}):
        if left == 1:
            break
        if left % p:
            continue
        e = 0
        while left % p == 0:
            e += 1
            left //= p
        ix = [i for i, (r, g) in enumerate(keys)
              if p == r and not any(t % p for t in rem(a, g))]
        if len(ix) == 1:
            i = ix[0]
            degree = len(keys[i][1])
            check(e % degree == 0, "prime norm")
            v[i] = e//degree
        elif sum(len(keys[i][1]) for i in ix) == e:
            for i in ix:
                v[i] = 1
        else:
            return None
    return v if left == 1 else None


def triangular(rows, n):
    basis = {}
    for row in rows:
        x = list(row)
        for k in range(n):
            if not x[k]:
                continue
            if k not in basis:
                basis[k] = x
                break
            b = basis[k]
            while x[k]:
                q = b[k]//x[k]
                b, x = x, [u-q*v for u, v in zip(b, x)]
            basis[k] = b
    return abs(prod(basis[k][k] if k in basis else 0 for k in range(n)))


def packed(row):
    return sum((v & 1) << j for j, v in enumerate(row))


def rank(vecs):
    span = {}
    for x in vecs:
        while x:
            j = x.bit_length()
            if j not in span:
                span[j] = x
                break
            x ^= span[j]
    return len(span)


EX = (1, 14, 0)
EY = (1, -27, -24)
EZ = (-1, -14, -11)
KX = [(-3, -5, -3, -1), (16, -17, 2, 0), (15, -7, -4, 0)]
KY = [(5, -44, -27, -1), (47, 4, -15, -1), (36, -7, -15, 0)]
KZ = (9, 2, -7, -1)
FIELDS = [(d, e, size) for d, e, size in
          [(-11003, EX, 8), (565569, EY, 4), (26569, EZ, 4)]]
FIELDS += [(-11003, k, 1) for k in KX] + [(565569, k, 1) for k in KY] + [(26569, KZ, 1)]
SMALL = [(-31, (1, 1, 0), 1), (-283, (-1, 4, 0), 2), (-283, (-1, -1, 0, 0), 1),
         (16357, (-1, -16, 0), 4), (16357, (1, -1, -6, 0), 1)]



def probes(f):
    return [(p, t) for p in primes(320) if p > 170 for t in roots(f,p)]


def units_test(f, elements, vecs, intervals):
    """Subtract divisor rank to restrict signs and symbols to the parity kernel."""
    tests = probes(f)
    vv, ss, bb = [], [], []
    for a, row in zip(elements, vecs, strict=True):
        bits = signs(a, intervals)
        extra = [pow(value(a, t), (p-1)//2, p) for p, t in tests]
        check(all(extra), "residue zero")
        vv.append(packed(row))
        ss.append(packed(row+bits))
        bb.append(packed(row+bits+[int(x != 1) for x in extra]))
    return rank(ss)-rank(vv), rank(bb)-rank(vv)



# The root images list the quartics in the order of the marks.
MARKS = {
    (-1, 4, 0): [((0, 1), (-1, -1, 0, 0), (0, 2))],
    (-1, -16, 0): [((4, 1), (1, -1, -6, 0), (0, 2))],
    EX: [((1, -1), KX[1], (-45, 16, 6, 4)),
         ((1, 3), KX[2], (33, 4, -6, -4)),
         ((1, 2, -3), KX[0], (13, 6, 6, -4))],
    EY: [((8, 8, 1), KY[0], (24, 14, -2)),
         ((8, 7, 3), KY[1], (-86, 58, 18, -8)),
         ((2, 1), KY[2], (0, 2))],
    EZ: [((2, 1), KZ, (7, 2, -2)),
         ((0, -1, 1), KZ, (-10, 14, 6, -4)),
         ((1, 3, 2), KZ, (4, -18, -2, 2))],
}
UNITS = {EX: [(-1,), (14, 0, 1)],
         EY: [(-1,), (0, 1), (10, 9)],
         EZ: [(-1,), (0, 1), (1, 1)]}


def marked(f, intervals):
    codes = set()
    for a, k, w in MARKS[f]:
        r = isqrt(norm(a, f))
        check(norm(a, f) == r*r and not any(signs(a, intervals)), "positive norm")
        vals = [pow(value(a, t), (p-1)//2, p) for p, t in probes(f)]
        check(all(vals) and any(x != 1 for x in vals), "nontrivial mark")
        codes.add(tuple(vals))
        tr = trace(a, f)
        g = (2*trace(mul(a, a, f), f)-tr**2, -8*r, -2*tr, 0, 1)
        check(not any(at(g, w, k)), "marked polynomial")
        v = rem((1,), k)
        powers = []
        for _ in range(4):
            powers.append(v)
            v = mul(v, w, k)
        check(det(powers), "full quartic span")
    check(len(codes) == len(MARKS[f]), "distinct cubic classes")


def candidates(f):
    """A small deterministic list of elements. Only exact relations count."""
    shift = {EY: 24, EZ: 11, KY[0]: 27, KY[1]: 15, KY[2]: 15, KZ: 7}.get(f, 0)
    for d in range(1, 6):
        for a in product(range(-d, d+1), repeat=len(f)-1):
            if max(map(abs, a)) != d or next(x for x in reversed(a) if x) < 0:
                continue
            b = [0, *a]
            b[1] -= shift*a[-1]
            if f == KY[0]:
                b[-2] -= b[-1]
            if f == EY:
                b[0] -= 27*a[-1]
            for c in range(-max(14, 4*d), max(14, 4*d)+1):
                v = (c+b[0], *b[1:])
                if gcd(*v) == 1:
                    yield v


def groups(d, f, expected_order):
    n = len(f)
    intervals = places(f, d)
    keys, relations = base(f, d)
    elements = [(p,) for p in sorted({p for p, _ in keys})]
    for a in chain([(-1,)], islice(candidates(f), 800)):
        v = divisor(a, f, keys)
        if v is not None:
            relations.append(v)
            elements.append(a)
    # Principal divisors give an upper bound on the full class number.
    check(triangular(relations, len(keys)) == expected_order, "relation index")
    sign_dim, total = units_test(f, elements, relations, intervals)
    real = len(intervals)
    unit_dim = (n+real)//2
    if n == 3 and d in (-31, -283, 16357):
        if d == -31:
            return "[]", "[]"
        marked(f, intervals)
        # The relation index is only an upper bound. Compute its 2-rank too.
        check(len(keys)-rank(map(packed, relations)) == 1, "small ordinary rank")
        if d == -283:
            return "[2]", "[2]"
        y = (0, 1)
        check(norm(y, f) == 1 and sum(signs(y, intervals)) == 2, "narrow unit")
        check(not any(t % 4 for t in rem((0, -1, 0, 0, 1), f)), "y is square mod 4")
        check(sign_dim == 2 and total == 4, "small narrow rank")
        return "2-rank 1", "2-rank 2"
    if n == 3:
        # Three distinct ordinary marks give ordinary 2-rank at least two.
        marked(f, intervals)
        units = UNITS[f]
        check(all(abs(norm(a, f)) == 1 for a in units), "cubic units")
        u, span = units_test(f, units, [[0]]*len(units), intervals)
        check(span == unit_dim and sign_dim == real, "unit and ideal signs")
        if f == EX:
            # (1-y) is the fourth power of the prime at 2 with y=1.
            # If that prime squared were principal, 1-y would be a unit times a square.
            v = divisor((1, -1), f, keys)
            check(v and sum(v) == v[keys.index((2, (1,)))] == 4, "fourth power")
            check(not any(signs((14, 0, 1), intervals)), "positive generator")
            check(3 in roots(f, 7) and pow(1-3, 3, 7) == 6 and
                  pow(14+3**2, 3, 7) == 1, "no positive unit times square")
        check(total == unit_dim+2, "square ideal classes")
        check(2**(real-u) == (2 if f == EY else 1), "narrow kernel")
        # Signature rank real on square-ideal classes forces narrow 2-rank two.
        return "[4,2]" if f == EX else "[2,2]", "[2,2]" if f == EZ else "[4,2]"
    # Ordinary class group is trivial. Every even divisor gives a unit modulo squares.
    check(expected_order == 1 and total == unit_dim and
          sign_dim == real-(d != -283), "quartic unit signatures")
    if d == 16357:
        check(sum(signs((0, 1), intervals)) == 2 and f[0] == 1, "quartic unit")
        check(not any(t % 4 for t in rem((1, -1, -2, 0, 1), f)), "z is square mod 4")
    return "[]", ("[]" if d == -283 else "[2]")


def v2(a):
    check(a != 0, "zero valuation input")
    return (abs(a) & -abs(a)).bit_length()-1


def linear_two(f, a, t):
    for k in range(1, 24):
        if value(f+(1,), t) % (2**(k+1)):
            t += 2**k
    check(value(f+(1,), t) % 2**24 == 0, "simple dyadic lift")
    v = v2(value(a, t))
    check(v < 24, "dyadic precision")
    return v


def wrong_ratio():
    a, k, w = MARKS[EX][0]
    pairs = [((0, -1), (336, 188, 36), (5, 5, -1), (-66, -1, -2, 3)),
             ((28, -1, 3), (2533552, 738348, 271452),
              (8075, 141, 339), (342, 3683, 678, -99))]
    check(factor(k, 2) == [(0,), (1,), (1, 1)], "dyadic splitting")
    vals = []
    for p, q, c, theta in pairs:
        check(trace(p, EX) == trace(q, EX) == 0 and norm(c, EX) > 0 and
              mul(p, q, EX) == mul(mul(c, c, EX), a, EX), "pair")
        u = at(theta, w, k)
        ca = mul(c, a, EX)
        j = trace(ca, EX)
        expected = (0, 4*j, 32*trace(c, EX),
                    4*(3*trace(a, EX)*j-2*trace(mul(ca, a, EX), EX)))
        moments = []
        b = u
        for _ in range(4):
            moments.append(trace(b, k))
            b = mul(b, w, k)
        check(tuple(moments) == expected, "same root marking")
        v = [linear_two(k, u, t) for t in (0, 1)]
        z = v2(norm(u, k))-sum(v)
        check(z >= 0 and z % 2 == 0, "quadratic residue degree")
        vals.append(v+[z//2])
    check([b-a for a, b in zip(*vals)] == [1, 1, 2], "mixed valuation parity")
    r = (393, -3, 28)
    check(mul(r, pairs[0][0], EX) == pairs[1][0], "cubic ratio")
    check(norm(r, EX) == 2*7**2*59 and 59 in primes(59), "ratio norm")
    check(sum(value(r, t) % 7 == 0 for t in roots(EX, 7)) == 1 and
          len(roots(EX, 7)) == 3, "single prime above seven")
    check(factor(EX, 2) == [(1,), (1, 1)] and linear_two(EX, r, 1) == 1, "linear prime")
    # At the degree-two prime r has residue y^2, but r-y^2 has valuation one.
    diff = (393, -3, 27)
    check(all(t % 2 == 0 for t in rem(diff, (1, 1))) and v2(norm(diff, EX)) == 2,
          "unit has no square lift modulo four")
    odd_part = norm(r, EX)//(2*7**2)
    check(2**3 * 4**2 * odd_part == 7552, "relative discriminant norm")
    p, q, c, _ = pairs[0]
    c3 = tuple(3*v for v in c)
    check(mul(tuple(9*v for v in p), q, EX) == mul(mul(c3, c3, EX), a, EX)
          and norm(c3, EX) > 0 and roots(k, 3) and -11003 % 3,
          "odd valuation of bare ratio 3")
    print("dyadic valuations (1,1,2), relative discriminant norm 7552, bare ratio 3")


def gaussian():
    # In Q(sqrt(3),i) use 1 and (sqrt(3)+i)/2 over Q(sqrt(3)).
    # Write a sixth root as A+B*zeta with zeta^2=zeta-1.
    roots6 = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    x = y = 0
    for a, b, c, d in product(range(6), range(2), range(6), range(2)):
        j = a*a+3*b*b+c*c+3*d*d+3*(a*d+b*c)
        u, v = roots6[j % 6]
        x += u
        y += v
    check((x, y) == (-12, 0), "different character")
    print("different sum -12, normalized -1")


def transposition():
    # Even vectors in three binary coordinates, represented by three bits.
    plane = (0, 3, 5, 6)
    dot = lambda x, y: (x & y).bit_count() % 2
    actions = [{u: sum(((u >> j) & 1) << i for i, j in enumerate(g)) for u in plane}
               for g in permutations(range(3))]
    labels = list(product(actions, plane, plane, range(2)))

    def compose(s, t):
        g, w, x, b = s
        h, u, v, c = t
        return ({k: g[h[k]] for k in plane}, w ^ g[u], x ^ g[v], b ^ c ^ dot(w, g[v]))

    def swap(s):
        g, w, x, b = s
        return g, x, w, b ^ dot(w, x)

    negative = set()
    for i, s in enumerate(labels):
        g, w, x, b = s
        for t in labels:
            check(swap(compose(s, t)) == compose(swap(s), swap(t)), "cocycle swap")
        for v in plane:
            check(((v == 0) ^ (v == w)) == ((w != 0) ^ dot(w, v)), "indicator")
        for a, c in product(plane, repeat=2):
            if w != a ^ g[a] or x != c ^ g[c]:
                continue
            bit = b ^ dot(x, a)
            check(bit == swap(s)[3] ^ dot(w, c), "real fixed sign")
            if bit and compose(s, s) == labels[0]:
                negative.add(i)
            if not bit:
                inv = {g[u]: u for u in plane}
                for v in plane:
                    cob = dot(a, v) ^ dot(a, inv[v ^ x])
                    check(cob == swap(s)[3] ^ dot(w, v), "one inertia coboundary")
    check(len(negative) == 13, "negative fixed signs")
    print("affine laws on 192 labels, 13 involutions with negative fixed signs")


def main():
    for d, f, _ in FIELDS + SMALL:
        certify_order(f, d)
    for d, f, size in FIELDS + SMALL:
        ordinary, narrow = groups(d, f, size)
        print(d, f, "ordinary", ordinary, "narrow", narrow)
    wrong_ratio()
    gaussian()
    transposition()


if __name__ == "__main__":
    main()
