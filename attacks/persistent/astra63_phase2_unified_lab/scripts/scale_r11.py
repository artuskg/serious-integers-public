"""Orders, the connected conic, and support charged on primitive four-term units."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, prod
from common_r11 import Audit, F, commitment, dot, require, smith
from group_r11 import hecke, read, group, lin, negative


def lift(a, b):
    u, r = divmod(b-a, 4)
    if r or not 0 < a <= b:
        return
    v = (a+b)//2
    for w in range((u-v) % 2, (u+v)//3+1, 2):
        z = (u-v-w)//2
        m = max(v-2*w, -z+w)
        yield m, u//2-z-w, (u+1)//2-z-w, z, w


def project(u, v):
    a, b = u
    c, d = v
    return a*c, a*d, b*(c+d), -(a+b)*(c+d)


def summed(P, Q):
    return [p+q for p, q in zip(P, Q)]


def price(a, b, audit):
    x, y, z, t = project((a, b), (a, b))
    H = max(x, y, z)
    audit.check('conic and scale', x*z-x*y == y*y and sum([x, y, z, t]) == 0 and
                y*(z-y) == a*b**3 and x*y == a**3*b)
    if gcd(a, b) == 1:
        audit.check('primitive price', gcd(x, y, z) == 1 and
                    F(x*y*z, H**3)/abs(x*y*z*t) == F(1, H**3*(a+b)**2) <= F(1, H**4))
        values = []
        for i, j in product(range(-3, 4), repeat=2):
            if i == j == 0:
                continue
            normal = (b*i, -a*i-(a+b)*j, a*j)
            values.append(max(map(abs, normal)))
            audit.check('integer normals', dot(normal, (x, y, z)) == 0 and values[-1] >= max(a, b))
        audit.check('minimum height', min(values) == max(a, b))
        audit.reject('wrong normal sign', dot((b, a, 0), (x, y, z)) == 0)


def units(H, P):
    vals = [1]
    for p in P:
        step = []
        for v in vals:
            while v <= H:
                step.append(v)
                v *= p
        vals = step
    return sorted(vals)


def external(v, P):
    require(v > 0, 'unit support on zero')
    for p in P:
        while v % p == 0:
            v //= p
    return v


def denominators(z):
    a, b, c, d = z
    require(gcd(*z) == 1, 'unreduced input quadruple')
    return [abs(a+x)//(gcd(a, x)*gcd(y, w)) for x, y, w in ((b, c, d), (c, b, d), (d, b, c))]


def transport(z, P, audit):
    audit.check('unit admissibility', sum(z) == 0 and all(z) and gcd(*z) == 1
                and all(x+y for x, y in combinations(z, 2)))
    for x, y in combinations(z, 2):
        a, b = sorted([4*abs(x), 4*abs(y)])
        vec = next(lift(a, b))
        audit.check('raw doubled-pair labels', hecke(vec) and read(vec)[:2] == [b, -a])
    for i in range(4):
        t = z[i]
        v = [0]*4
        extra = [0]*4
        for j in range(4):
            if i == j:
                continue
            v[j] += t*z[j]
            v[i] -= t*z[j]
            k, h = [o for o in range(4) if o != i and o != j]
            f, g = gcd(t, z[j]), gcd(z[k], z[h])
            out = project((-(z[k]+z[h])//g, z[k]//g), (t//f, z[j]//f))
            r = (t+z[j])//(f*g)
            audit.check('one crossing content', gcd(f, g) == 1 and
                        tuple(r*z[o] for o in (i, j, k, h)) == out and gcd(*out) == abs(r))
            for o, x in zip((i, j, k, h), out):
                extra[o] += f*g*x
        audit.check('two crossings', v == [t*x for x in z] and gcd(*(16*x for x in v)) == 16*abs(t)
                    and external(abs(t), P) == 1)
        audit.check('all three', extra == [2*x for x in v])
        audit.reject('omit last cross term', [x if j != (i+1) % 4 else 0 for j, x in enumerate(v)]
                     == [t*x for x in z])


def census(H, P, audit):
    vals = units(H, P)
    pairs = defaultdict(list)
    for i, v in enumerate(vals):
        for w in vals[i:]:
            pairs[v+w].append((v, w))
    z = set()
    for i, x in enumerate(vals):
        for y in vals[i+1:]:
            for u, v in pairs.get(y-x, ()):
                if v <= x and gcd(u, v, x) == 1:
                    z.add((u, v, x, -y))
            for u, v in pairs.get(x+y, ()):
                if x < u and gcd(u, v, x) == 1:
                    z.add((x, y, -u, -v))
    cases = Counter()
    for row in sorted(z):
        transport(row, P, audit)
        cases[sum(external(d, P) > 1 for d in denominators(row))] += 1
    return dict(H=H, primes=P, smooth=len(vals), tuples=len(z),
                partition_counts=[cases[i] for i in range(4)], digest=commitment(sorted(z)),
                principal=max(z, key=lambda u: (max(map(abs, u)), u)))


def run():
    c = Audit()
    data = {}
    classes = sorted(set(group()[-1].values()))
    for k in [1, 2, 3, 4, 8, 16, 29]:
        u, v = (1, 1), (0, k)
        cols = [project(u, u)[:3], summed(project(u, v), project(v, u))[:3], project(v, v)[:3]]
        c.check('divided square', smith(cols) == [1, k, k*k])
        wrong = [cols[0], [x*2 for x in cols[1]], cols[2]]
        c.reject('charge a second mixed word', smith(wrong) == [1, k, k*k])
    # Compute the small image independently, without solving for p, z or w from a,b.
    table = {}
    for p, z, w in product(range(0, 45), range(-30, 0), range(15)):
        b, r, u, v, _ = read((0, 0, p, z, w))
        if 0 < -r <= b <= 32 and p+z >= 0:
            for x in range(-z-w, p+z+w+1):
                y = p-x
                m = max(-z, p-w, w-z)
                cand = (m, x, y, z, w)
                if hecke(cand) and all(not negative(lin(cand, row)) for row in classes):
                    key = -r, b
                    table[key] = min(table.get(key, 10**6), m)
    minima = []
    for a in range(1, 33):
        for b in range(a, 33):
            price(a, b, c)
            vs = list(lift(a, b))
            expected = (b-a) % 4 == 0 and (a, b) != (1, 1)
            c.check('converse range', bool(vs) == expected == ((a, b) in table))
            for vec in vs:
                m, x, y, z, w = vec
                c.check('admissible split', hecke(vec) and read(vec)[:2] == [b, -a] and
                        all(not negative(lin(vec, row)) for row in classes))
                below = (m-1, x, y, z, w)
                c.reject('one less base copy', hecke(below) and
                         all(not negative(lin(below, row)) for row in classes))
            if vs:
                best = min(v[0] for v in vs)
                c.check('both minima', best == table[(a, b)] and min(-v[3] for v in vs) == (3*a+b+7)//8)
                minima.append([a, b, best])
            if gcd(a, b) == 1:
                k = 2 if a == b else 4//gcd(4, b-a)
                c.check('least multiplier', k == next(j for j in range(1, 5) if list(lift(j*a, j*b))))
                for j in range(1, k):
                    c.reject('smaller multiplier', list(lift(j*a, j*b)))
    c.check('pointwise minima', [table[t] for t in ((2, 2), (1, 5), (5, 9))] == [2, 3, 6])
    c.reject('accept excluded pair', list(lift(1, 1)))
    c.reject('allow zero subsum', all(x+y for x, y in combinations((1, -1, 2, -2), 2)))
    witness = (2, 5, 9, -16)
    d = denominators(witness)
    c.check('primitive partition witness', d == [7, 11, 7])
    c.reject('one supported partition suffices', any(external(v, (2, 3, 5)) == 1 for v in d))
    c.check('supported case', 1 in denominators((1, 1, 2, -4)))
    data['minimum_digest'] = commitment(minima)
    data['first_minima'] = minima[:16]
    data['partitions'] = d
    data['census'] = [census(10**9, (2, 3), c), census(10**6, (2, 3, 5), c)]
    c.check('two and three prime counts', [row['tuples'] for row in data['census']] == [62, 1612]
            and data['census'][1]['partition_counts'] == [34, 174, 792, 612])
    return c.receipt(data)
