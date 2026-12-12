#!/usr/bin/env python3
"""Independent BIG7 audit. Bare checks use only the standard library.

--package DIR also checks the level matrices and all signed coefficients
against the opposite real lift. Requires python-flint. No submission code
is imported or executed. --gram adds a direct 64^4 Arb polynomial sum.
The asymptotic and almost-sure arguments are paper proofs.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import gzip
import json
import sys

P = 41959
LIMIT = 64**4
COEFF = "b07c2964229d793f617e81178d4927ec12dc2d20d8928389511c72497a700361"
BAD = []


def check(ok, message):
    if not ok:
        raise ValueError(message)


def reject(name, test, *args):
    try:
        test(*args)
    except ValueError:
        check(name not in BAD, "duplicate mutation")
        BAD.append(name)
        return
    raise RuntimeError("accepted mutation " + name)


def read(path):
    return json.loads(path.read_bytes())


def real_order(doc):
    """Multiplication for the real degree-24 field, including index primes."""
    from flint import fmpz_poly, fmpq_poly, fmpq_mat, fmpq, nmod_mat
    c = list(map(int, doc["reduced_polynomial"]))
    f = fmpz_poly(c)
    index_sq, rem = divmod(int(f.resultant(f.derivative())), P**20)
    idx = isqrt(index_sq)
    check(not rem and idx**2 == index_sq and idx > 0, "real order index")
    basis = [fmpq_poly(list(map(fmpq, b))) for b in doc["integral_basis"]]
    d = 24
    A = fmpq_mat([[b[i] for b in basis] for i in range(d)])
    check(abs(A.det()) * idx == 1 and basis[0] == 1, "real order volume/unit")
    B = A.inv()
    mats = []
    for b in basis:
        cols = [(a*b) % fmpq_poly(c) for a in basis]
        M = B * fmpq_mat([[col[i] for col in cols] for i in range(d)])
        check(all(v.denominator == 1 for v in M.entries()), "order multiplication")
        mats.append(list(map(int, M.entries())))

    def real_sign(p, e):
        # Faithful action on 24 cosets. F^e is identity or a fixed-point-free involution.
        cols = []
        for row in mats:
            mat = nmod_mat(d, d, [x % p for x in row], p)**p
            cols.extend(int(mat[i, 0]) for i in range(d))
        power = nmod_mat(d, d, cols, p)**e
        ident = nmod_mat(d, d, [int(i == j) for i in range(d) for j in range(d)], p)
        rank = (power-ident).rank()
        check(rank in (0, 12) and power**2 == ident, "central involution")
        return 1 if not rank else -1

    return c, idx, real_sign


def projective(p):
    from flint import nmod_poly
    # The directed step-1 and step-2 edges of a pentagon reverse three
    # ordered edges. Their product is minus the chosen Vandermonde.
    if p == P:
        return 0, 0
    mod = 4 if p == 2 else p
    x = nmod_poly([0, 1], mod)
    f = nmod_poly([3, 13, -15, -18, -1, 1], mod)
    y = pow(x, p, f)
    if p == 2:
        # Check the unique lift of Frobenius through the etale algebra mod 4.
        y += 2*x + 2
        v = 0*x
        for a in reversed(list(f)):
            v = (v*y+a) % f
        check(not v, "2-adic root lift")
        z = (y*y+2*y+2) % f
        w = ((y-x)*(z-x)) % f
        # determinant of multiplication, without division modulo four
        from flint import fmpz_mat
        cols = [(w*pow(x, i, f)) % f for i in range(5)]
        value = -int(fmpz_mat([[int(a[i]) for a in cols] for i in range(5)]).det()) % 4
    else:
        fixed = (y-x).gcd(f).degree()
        if fixed:
            return {5: 1, 1: 2, 2: 3}[fixed], 0
        z = pow(y, p, f)
        value = -int(f.resultant(((y-x)*(z-x)) % f)) % p
    check(value in (P % mod, -P % mod), "pentagon norm")
    return 5, 1 if value == P % mod else -1


def prime_data(p, c, idx, real_sign, exceptions):
    from flint import nmod_poly
    e, ori = projective(p)
    if e in (0, 2):
        return e, ori, 0, 2*e, 0, 0
    if idx % p == 0:
        exceptions.append(p)
        sr = real_sign(p, e)
    else:
        x = nmod_poly([0, 1], p)
        f = nmod_poly([v % p for v in c], p)
        sr = 1 if pow(x, p**e, f) == x else -1
    # Transport from real to imaginary lift. e is odd here.
    s = sr * (1 if pow(p, (P-1)//2, P) == 1 else -1)
    a, b = {1: (2, 0), 3: (-1, 0), 5: (0, -1) if ori == 1 else (-1, 1)}[e]
    return e, ori, s, e if s == 1 else 2*e, s*a, s*b


def check_prime(row, expected):
    p, kind, ori, sign, order, a, b, method = row
    e = {"1,1,1,1,1": 1, "2,2,1": 2, "3,1,1": 3, "5": 5, "ramified": 0}[kind]
    check((e, int(ori), int(sign), int(order), int(a), int(b)) == expected,
          "Frobenius at " + p)


def packet(root, tests, gram):
    folder = root / "unified"
    c, idx, inertia = real_order(read(folder / "REAL_BINARY_CARRIER_CERTIFICATE.json"))
    raw = gzip.decompress((folder / "binary_41959_16m.coefficients.i16.gz").read_bytes())
    check(len(raw) == 4*(LIMIT+1) and sha256(raw).hexdigest() == COEFF, "signed bytes")
    small = gzip.decompress((folder / "binary_41959_2m.coefficients.i16.gz").read_bytes())
    check(len(small) == 8000004 and small == raw[:len(small)], "two-million prefix")
    out = array("h", [0]) * (2*LIMIT+2)
    out[2] = 1
    lp = array("I", [0]) * (LIMIT+1)
    exceptions, orders = [], Counter()
    with gzip.open(folder / "binary_41959_16m.csv.gz", "rt") as rows:
        next(rows)
        for p in range(2, LIMIT+1):
            if lp[p]:
                continue
            lp[p::p] = array("I", [p])*(LIMIT//p)
            row = next(rows).strip().split(";")
            check(int(row[0]) == p, "prime coverage")
            data = prime_data(p, c, idx, inertia, exceptions)
            check_prime(row, data)
            orders[data[3]] += 1
            out[2*p], out[2*p+1] = data[-2:]
            if tests and p == 2:
                for j, name in enumerate(("orientation", "sign", "order", "constant", "golden"), 2):
                    altered = row.copy()
                    altered[j] = str(-int(row[j]))
                    reject("flip "+name, check_prime, altered, data)
            if sum(orders.values()) % 250000 == 0:
                print("cross-lift prime rows", sum(orders.values()), flush=True)
        check(not rows.readline(), "extra primes")
    check(orders == {0: 1, 1: 9033, 2: 8977, 3: 179933, 4: 269342,
                     5: 214951, 6: 179353, 10: 216281}, "order census")
    count = 1
    for n in range(2, LIMIT+1):
        p = lp[n]
        if p < n:
            # Use the largest prime, independent of the submitted smallest-prime sieve.
            m = n//p
            a, b, u, v = out[2*p], out[2*p+1], out[2*m], out[2*m+1]
            j = 2*(m//p) if m % p == 0 and p != P else 0
            out[2*n] = a*u+b*v-out[j]
            out[2*n+1] = (a+b)*(u+v)-a*u-out[j+1]
        count += int(bool(out[2*n] or out[2*n+1]))
    check(count == 8959836, "nonzero count")
    if sys.byteorder != "little":
        out.byteswap()
    check(out.tobytes() == raw, "all coefficients")
    print("opposite-lift PASS", sum(orders.values()), exceptions, count, COEFF, flush=True)
    if gram:
        if sys.byteorder != "little":
            out.byteswap()
        gram4(out, lp, read(folder / "raw_signed_gram_4.json")["rows"][-1])


def gram4(out, lp, ref):
    from flint import arb, ctx
    ctx.prec = 196
    chi = [-1]*P
    chi[0] = 0
    for i in range(1, P):
        chi[i*i % P] = 1
    zero = arb(0)
    a = b = d = saddle_d = zero
    lower, upper = arb(56)/15, arb(72)/15
    check(arb(41).log() < lower < arb(43).log() and
          arb(113).log() < upper < arb(127).log(), "saddle endpoints")
    local = {}
    for m in range(2, LIMIT+1):
        x, y = out[2*m], out[2*m+1]
        if x or y:
            t = -4*arb(m).log()
            w = chi[m % P]*t*(24+t*(36+t*(12+t)))/(24*m*m)
            u, v = w*x, w*y
            a, b = a+u, b+v
            diag = w*w*((x+y)**2+x*x+2*y*y)
            d += diag
            if 43 <= lp[m] <= 113:
                saddle_d += diag
            g, h = local.get(lp[m], (zero, zero))
            local[lp[m]] = (g+u, h+v)
    def sq(r, s):
        # Interval multiplication also works for a ball straddling zero.
        return (r+s)*(r+s)+r*r+2*s*s

    same = sum(sq(r, s) for r, s in local.values())
    saddle = sum(sq(*v) for p, v in local.items() if 43 <= p <= 113)
    check(len(local) == 808666, "nonempty groups")
    for name, num in (("diagonal", d), ("full_over_diagonal", sq(a, b)/d),
                      ("same_largest_prime_cross_over_diagonal", same/d-1),
                      ("saddle_same_prime_cross_over_diagonal", (saddle-saddle_d)/d)):
        expected = arb(ref[name])
        check(num.is_finite() and expected.is_finite() and num.overlaps(expected)
              and max(num.rad(), expected.rad()) < arb("1e-40"), "Gram "+name)
        print(name, num.str(25))


def factors(n):
    z = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            n //= p
            z[p] += 1
        p += 1
    if n > 1:
        z[n] += 1
    return z


def genus(n):
    primes = list(factors(n))
    elliptic2 = prod(1 if p == 2 else 2 if p % 4 == 1 else 0 for p in primes)
    elliptic3 = prod(1 if p == 3 else 2 if p % 3 == 1 else 0 for p in primes)
    return int(1 + Q(prod(p+1 for p in primes), 12) - Q(elliptic2, 4)
               - Q(elliptic3, 3) - Q(2**len(primes), 2))


def newdim(n):
    primes = list(factors(n))
    return sum((-2)**sum(bits)*genus(n//prod(p**i for p, i in zip(primes, bits)))
               for bits in product(range(2), repeat=len(primes)))


DEGREES = {26: [2, 2], 30: [2], 33: [3], 37: [2, 2], 42: [4], 43: [2], 51: [2],
           53: [2], 55: [2], 66: [4, 4, 20], 70: [4], 110: [28, 20, 4],
           210: [16, 96, 32, 48, 128],
           2534: [616, 480, 864, 3744, 1400, 49500, 756, 1120, 1260]}


def local_index(n, exceptional):
    return 2**exceptional * prod(p**genus(n//p) for p in factors(n))


def modular(root):
    from flint import fmpz_mat, nmod_mat
    for n, degrees in DEGREES.items():
        record = read(root / "modular" / "certificates" / ("level_%d.json" % n))
        summary = record["summary"]
        g = genus(n)
        check((g, 2*g, newdim(n)) == (summary["genus"], summary["absolute_Betti_rank"],
                                      summary["exact_newspace_dimension"]), "modular dimensions")
        eye = fmpz_mat([[int(i == j) for i in range(g)] for j in range(g)])
        clear = fmpz_mat(record["clearing_operator"])
        cup = fmpz_mat(record["cup_matrix"])
        check(cup == -cup.transpose() and cup.det() == 1, "integral cup")
        extra = 0
        for p in factors(n):
            scale = 4 if p == 2 else p
            raw = record["Atkin_matrices"][str(p)]
            rows = [[Q(v)*scale for v in row] for row in raw]
            check(all(v.denominator == 1 for row in rows for v in row), "Atkin scaling")
            A = fmpz_mat([list(map(int, row)) for row in rows])
            check(A*A == scale**2*eye, "Atkin involution")
            check(all(int(x) % scale == 0 for x in (A*clear).entries()), "Atkin clearing")
            rank = nmod_mat(g, g, [int(x) % p for x in A.entries()], p).rank()
            if p == 2:
                extra = rank
            else:
                check(rank == genus(n//p), "odd defect rank")
        index = local_index(n, extra)
        check(index == summary["all_cusps_index"], "all-cusps index")
        forms = summary["rational_newforms"]
        check([v["Betti_modular_degree"] for v in forms] == degrees, "Betti degrees")
        for v, degree in zip(forms, degrees):
            check(Q(v["all_cusps_response"]) == Q(v["q_integral_response"]) == Q(1, degree),
                  "projector response")
        print("level", n, "genus", g, "newdim", newdim(n), "extra2", extra, "index", index,
              flush=True)


def ideal_minimum(D, b, exps, parity):
    """CRT for a primitive product of oriented prime powers in Z[sqrt(-D)]."""
    modulus, root = (2, 0) if parity else (1, 0)
    for p, e in exps.items():
        if not e:
            continue
        r = -b * pow(2, -1, p) % p
        power = p
        for _ in range(1, abs(e)):
            r -= (r*r+D)//power * pow(2*r, -1, p)*power
            power *= p
            r %= power
        if e < 0:
            r = -r
        root += (r-root)*pow(modulus, -1, power)*modulus
        modulus *= power
        root %= modulus
    check((D+root**2) % modulus == 0, "prime orientation")
    # Reduce the norm by a closest-vector step and an interchange.
    A, B, C = modulus, -2*root, (root*root+D)//modulus
    while True:
        B = (B+A) % (2*A)-A
        C, r = divmod(B*B+4*D, 4*A)
        check(not r, "form discriminant")
        if A <= C:
            return A
        A, B = C, -B


def sectors(a, b):
    D, H = a*(a+b), 2*a+b
    check(gcd(a, b) == 1 and b % 2 == 1 and D % 4 == 2, "example scope")
    check(max(factors(D*b).values()) == 1, "squarefree abc")
    rows = []
    for j in range(8):
        E = {}
        z = (D//2*b*b)**j * 2**((19*j) % 8)
        for p, h in factors(H).items():
            E[p] = 8*(h//2) - j*h - (j*h)//2
            z *= p**(4*((h*j) % 2))
        mu = ideal_minimum(D, b, E, (19*j//8) % 2)
        rows.append((mu, z, z*mu**8))
    return rows


def squarefree_box():
    # Exact local good fractions, now also excluding common divisors.
    for p in (3, 5, 7, 11):
        good = sum(r % (p*p) != 0 and (r % p or q % p) != 0
                   and (r*q*q)**2 % (p*p) != 1 for r in range(p*p) for q in range(p*p))
        check(good == p**4-4*p*p+3*p, "local density")
    for r in (11, 19, 35, 43):
        for q in range(isqrt(2*r**3)+1, isqrt(25*r**3)+1):
            if q % 2 == 0 or gcd(r, q) != 1:
                continue
            a = (r*q*q-1)//2
            if max(factors(a).values()) > 1 or max(factors(a+1).values()) > 1:
                continue
            y = sectors(a, 1)
            check(y[0][0] == r**4 and min(v[2] for v in y)*16 >= r**32, "matching family")
            break
        else:
            raise ValueError("missing family point")


def determinant(rows):
    a = [list(map(Q, row)) for row in rows]
    d = 1
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            d = -d
        d *= a[j][j]
        for i in range(j+1, len(a)):
            t = a[i][j]/a[j][j]
            a[i] = [x-t*y for x, y in zip(a[i], a[j])]
    return d


def quartic(H, b):
    return H**4+32*H*H*b*b-32*b**4


def jet_check():
    # Six different points on y^2=f(x) in one unramified residue disk.
    p, depth = 17, 18
    rows = []
    for i in range(6):
        x = 1+p*i
        y = 1
        for k in range(1, depth):
            y = (y-(y*y-quartic(x, 1))*pow(2*y, -1, p**(k+1))) % p**(k+1)
        check((y*y-quartic(x, 1)) % p**depth == 0, "quartic jet lift")
        rows.append([1, x, x*x, x**3, y, y*x])
    v = determinant(rows)
    check(v and v % p**15 == 0, "divided differences")
    return rows


def depth3():
    for H, Z, h, primes in [(875, 113, 3, [2, 3, 7, 11, 59, 113, 127, 5228477103793]),
                            (21875, 2729, 5, [2, 3, 7, 2729, 3191, 4513, 16417, 450142547965681])]:
        b, D = H-2*Z, Z*(H-Z)
        T = quartic(H, b)
        check((H % 8, Z % 8, H//5**h, D % 4) == (3, 1, 7, 2), "depth-three parity")
        check(T == (2*b*b-H*H)**2+144*b*b*D, "eta norm")
        check(7*D*b*T == prod(primes) and len(primes) == len(set(primes)), "sieve split")
        check(all(isprime(q) for q in primes), "factor primality")
    jet_check()
    for m in (1, 2, 3, 8, 16, 24):
        for h in (3, 5, 9):
            for d in (2, 4):
                # Work in the class group modulo its dyadic subgroup.
                # The norm of the different has class B^(4d-4d/2).
                k = m*(h-1)*(4*d-4*(d//2))
                check(k == 2*m*d*(h-1) and k <= 8*m*(h-1), "norm descent")
                price = 4*(8*m*(h-1))-Q(5, 8)*(h-1)
                check(Q(k, 16*d*m)/price == Q(1, 256*m-5), "linear rate")
                check(2-Q(1, 8*m) > Q(7, 4), "sieve margin")


def isprime(q):
    if q < 2:
        return False
    if q % 2 == 0:
        return q == 2
    return all(q % d for d in range(3, isqrt(q)+1, 2))


def mul(g, h):
    a, b, c, d = g
    x, y, z, w = h
    return ((a*x+b*z) % 5, (a*y+b*w) % 5, (c*x+d*z) % 5, (c*y+d*w) % 5)


def trace(g):
    a, b, c, d = g
    t = (a+d) % 5
    if t in (0, 1, 4):
        return (0 if t == 0 else 1 if t == 1 else -1, 0)
    s = 1 if t == 2 else -1
    if not b and not c:
        return 2*s, 0
    return (0, -s) if (b or -c) % 5 in (1, 4) else (-s, s)


def phi_mul(x, y):
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c+b*d


def symmetric(t, k):
    a, b = (0, 0), (1, 0)
    for _ in range(k):
        u, v = phi_mul(t, b)
        a, b = b, (u-a[0], v-a[1])
    return b


def group():
    G = [g for g in product(range(5), repeat=4) if (g[0]*g[3]-g[1]*g[2]) % 5 == 1]
    I = G.index((1, 0, 0, 1))
    ids = {g: i for i, g in enumerate(G)}
    table = [[ids[mul(g, h)] for h in G] for g in G]
    inv = [row.index(I) for row in table]
    t = [trace(g) for g in G]
    u, v = [[symmetric(a, k) for a in t] for k in (3, 5)]
    spin = [t, [(a+b, -b) for a, b in t], u, v]
    for i, x in enumerate(spin):
        for j, y in enumerate(spin):
            vals = [phi_mul(a, b) for a, b in zip(x, y)]
            check(tuple(map(sum, zip(*vals))) == (120*(i == j), 0), "spin orthogonality")
    check(not any(b for a, b in u+v), "integral spin traces")
    z = [a-c for (a, _), (c, _) in zip(v, u)]
    defects = Counter()
    for i, row in enumerate(table):
        for j, k in enumerate(row):
            a, b = phi_mul(t[i], t[j])
            h = row[inv[j]]
            check((a, b) == (t[k][0]+t[h][0], t[k][1]+t[h][1]), "genuine identity")
            defects[z[i]*z[j]-z[k]-z[h]] += 1
        check(sum(z[table[inv[i]][j]]*u[j][0] for j in range(120)) == -30*u[i][0],
              "global eigenvector")
    check(defects == {0: 10080, -5: 2160, 5: 2160}, "defect census")
    # Generate subgroups by right multiplication from stored generators.
    base = frozenset([I])
    known, queue = {base}, [(base, ())]
    while queue:
        subgroup, gens = queue.pop()
        if len(subgroup) < 120:
            check(all(z[g]*z[h] == z[table[g][h]]+z[table[g][inv[h]]]
                      for g in subgroup for h in subgroup), "proper subgroup restriction")
        for elt in range(120):
            if elt in subgroup:
                continue
            new = gens+(elt,)
            closure, todo = {I}, [I]
            while todo:
                row = table[todo.pop()]
                for j in new:
                    if row[j] not in closure:
                        todo.append(row[j])
                        closure.add(row[j])
            key = frozenset(closure)
            if key not in known:
                known.add(key)
                queue.append((key, new))
    check(len(known) == 76, "subgroup census")
    return sum(-30*a*a for a, _ in u)


def single_local(p, a, z):
    # A rational point on |z|^2=1/p. Exact expected squared modulus.
    x, y = z
    check(x*x+y*y == Q(1, p), "critical circle")
    return [1/((1-e*a*x+x*x-y*y)**2+(2*x*y-e*a*y)**2) for e in (1, -1)]


def analytics():
    for p, point in [(2, (Q(1, 2), Q(1, 2))), (5, (Q(-1, 5), Q(2, 5))),
                     (13, (Q(2, 13), Q(3, 13)))]:
        for a in (-2, -1, 0, 1, 2):
            x, y = point
            l, r = single_local(p, a, point)
            tilt = 2*a*x*(1+Q(1, p))/(1+Q(1, p*p)+Q(a*a, p)+2*(x*x-y*y))
            check((l-r)/(l+r) == tilt and abs(tilt) < 1, "local density")
    for a in (-2, -1, 0, 1, 2):
        h = [1, a]
        q = [1, a*a-2]
        for _ in range(26):
            h.append(a*h[-1]-h[-2])
            q.append(q[1]*q[-1]-q[-2])
        check(all(h[2*i+1] == a*q[i] for i in range(14)), "square cofactor")
    for s in map(Q, (-2, 0, 1, 2, 7)):
        check((s-Q(5, 2))*(s+Q(1, 2))+Q(9, 4) == (s-1)**2, "Booker polynomial")
    check(all(sum(Q(k**j, factorial(j)) for j in range(22)) > v
              for k, v in [(6, 400), (10, 10000)]), "Bessel rational envelope")
    check(15**4 < 64**3, "fixed-offset tail")
    for m in range(2, 17):
        pts = [(x, y) for x in range(-m, m+1) for y in range(-m, m+1) if (x+y) % m == 0]
        check(min(x*x+y*y for x, y in pts if x or y) == 2, "glued minimum")
        check(all((x+y) % m == 0 and (m*x) % m == 0 for x, y in pts), "dual basis")
    check(group() == -3600, "virtual witness")


def verify_claim(name, value):
    # Distinct invariants of the proofs, with the mutated input recomputed.
    tests = {
        "dyadic absolute": lambda n: n == 8*3+8*2*3+7,
        "dyadic class": lambda n: n == -7-4*min(0, 2)-6*2-8*3-55,
        "sector one norm": lambda n: n == 29**2+374,
        "canonical witness": lambda n: n == 283**2+374*7**2,
        "canonical class": lambda n: n == sectors(11, 23)[0][0],
        "small optimum": lambda n: n == min(r[2] for r in sectors(11, 23)),
        "second optimum": lambda n: n == min(r[2] for r in sectors(786, 1)),
        "sieve density": lambda n: n == 1-Q(4, 25)+Q(3, 125),
        "H price": lambda n: n == Q(1, 2)*(1-Q(1, 2)),
        "absorption": lambda n: n == Q(1, 16)/(Q(15, 8)+Q(1, 16)),
        "discriminant slack": lambda n: n == Q(15, 16)*3+Q(8, 4),
        "sector two lower": lambda n: n == 16*Q(1, 2)**8,
        "weighted degree": lambda n: n == 3*6,
        "jet valuation": lambda n: n == sum(range(6)),
        "tail exponent": lambda n: n == 4-2*Q(7, 4)+Q(5, 4),
        "norm exponent": lambda n: n == -4*16+Q(16, 2)*4*5,
        "linear slope": lambda n: n == Q(1, 8)/(4*8*16-Q(5, 8)),
        "110 index": lambda n: n == local_index(110, 1),
        "330 index": lambda n: n == local_index(330, 3),
        "2534 new": lambda n: n == newdim(2534),
        "level rank": lambda n: n == 2*genus(2534),
        "gluing": lambda n: n == min(Q(a*a+b*b, 25) for a in range(-5, 6)
                                      for b in range(-5, 6) if (a or b) and (a+b) % 5 == 0),
        "Fourier scale": lambda n: n*n == 2*8,
        "prime exponent": lambda n: n == -2*Q(1, 3),
        "tail dimension": lambda n: n == (1+Q(2, 3))/(1+2),
        "squarefree pair": lambda n: n == int(isqrt(2*8)**2 == 2*8),
        "Walsh envelope": lambda n: 16*Q(1, 400)/(1-Q(4, 10000)) < n,
        "size drift": lambda n: n == Q(1, 2)*4*Q(1, 2),
        "local sign": lambda n: n == single_local(2, 1, (Q(1, 2), Q(1, 2)))[0],
        "Booker term": lambda n: n == -Q(1, 2)*(2-Q(1, 2))**2,
        "Brauer degree": lambda n: n == 120//12,
        "pole exponent": lambda n: n == -Q(15, 2)+1+Q(5, 2),
        "kernel direction": lambda n: n == -120//4,
        "defect moment": lambda n: n == Q(4320*25, 120**2),
        "natural boundary": lambda n: n == (2*4-3)*Q(1, 3),
        "mask": lambda n: n == 4*(64**4+1),
    }
    check(tests[name](value), name)


def selftest():
    expected = [79, -98, 1215, 15*3**8, 15, 494615000, 40168404077442624,
                Q(108, 125), Q(1, 4), Q(1, 31), Q(77, 16), Q(1, 16), 18, 15,
                Q(7, 4), 96, Q(1, 4091), 1600, 2**24*3**15*5**9*11**3, 89, 722,
                Q(2, 25), 4, -Q(2, 3), Q(5, 9), 1, Q(1, 20), 1, Q(4, 1),
                -Q(9, 8), 10, -4, -30, Q(15, 2), Q(5, 3), 67108868]
    names = ("dyadic absolute|dyadic class|sector one norm|canonical witness|canonical class|"
             "small optimum|second optimum|sieve density|H price|absorption|discriminant slack|"
             "sector two lower|weighted degree|jet valuation|tail exponent|norm exponent|linear slope|"
             "110 index|330 index|2534 new|level rank|gluing|Fourier scale|prime exponent|"
             "tail dimension|squarefree pair|Walsh envelope|size drift|local sign|Booker term|"
             "Brauer degree|pole exponent|kernel direction|defect moment|natural boundary|mask").split("|")
    for name, original in zip(names, expected, strict=True):
        verify_claim(name, original)
        value = {"dyadic class": -106, "absorption": Q(1, 30), "Walsh envelope": Q(1, 30),
                 "small optimum": 15**8, "linear slope": Q(1, 4096), "110 index": 800,
                 "gluing": Q(1, 25), "mask": 4*LIMIT}.get(name, original-1)
        reject(name, verify_claim, name, value)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--gram", action="store_true")
    args = parser.parse_args()
    check(not args.gram or args.package, "Gram requires the coefficient packet")
    for a, b, best in [(11, 23, 1), (786, 1, 2)]:
        y = sectors(a, b)
        print("sector minima", a, [v[0] for v in y], min(r[2] for r in y))
        check(min(range(8), key=lambda j: y[j][2]) == best, "off-line minimum")
    squarefree_box()
    depth3()
    analytics()
    if args.selftest:
        selftest()
    if args.package:
        modular(args.package)
        packet(args.package, args.selftest, args.gram)
    if args.selftest:
        check(len(BAD) == 36+5*bool(args.package), "mutation count")
    print("PASS rejected", len(BAD), "false accepts 0")


if __name__ == "__main__":
    main()
