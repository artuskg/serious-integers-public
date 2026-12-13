#!/usr/bin/env python3
"""Wave 21 D01–D12. Pure Python 3.11+ with exact integer/rational controls.

On the source machine: python3 -B CHECKER --source-root . --sources-only
On the worker: python3 -Bu CHECKER --state FRESH_DIRECTORY
Resume with the same checker and directory by adding --resume.
The optional local pass reads the archive in memory. The mathematical passes
need only this file. No source text or remote services are needed on the worker.
"""

import argparse
import hashlib
import json
import os
import tarfile
from pathlib import Path


PINS = {
    "attacks/wave-15r/statements_only.tar": "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8",
    "attacks/wave-21/private-response-archive/w21_d01_6pro_response.md": "0a065b2a3ae16a33b6cd744ba29f695caa1186b84ec1a5a3e60ef77c4321fdfd",
    "attacks/wave-21/private-response-archive/w21_d02_6pro_response.md": "da6960e8042a43b25a7697589e3d1cd95fa2a8ca6a25ab9edb1e18ac33674c3b",
    "attacks/wave-21/private-response-archive/w21_d03_6pro_response.md": "919218ba3f6a39e79742cc199b2a9fed3f343dd1a3bb0d55303fd3786c0e8a51",
    "attacks/wave-21/private-response-archive/w21_d04_6pro_response.md": "de89519007bd66401690653f8d27264f7f815a10ff1e953d9cdcdd491f17ff3a",
    "attacks/wave-21/private-response-archive/w21_d05_6pro_response.md": "9c647f9c926a5a79cc9527b35d1f1d3065c51fdc3f8cfcd93e1f023083bd964e",
    "attacks/wave-21/private-response-archive/w21_d06_6pro_response.md": "d75bd4ec41d944df8e7edd7fe409b7b72d21323d2c3a8ad7b64d6d5bc5c26eaa",
    "attacks/wave-21/private-response-archive/w21_d07_6pro_response.md": "444fd0b0640330bc429263acb0b5945a7e90c74678ece1db9cd10ed41eff6afe",
    "attacks/wave-21/private-response-archive/w21_d08_6pro_response.md": "819a00be1cfaa4d810fbc7d4b617f303e7f27043ae2d6937885e2e30a62fd266",
    "attacks/wave-21/private-response-archive/w21_d09_6pro_response.md": "b8f47ffce55db7e78532519ece04e64246e970b85a286df783f47766fd9cfa50",
    "attacks/wave-21/private-response-archive/w21_d10_6pro_response.md": "4b86579169c94a9c4f90fdd842a4cd5144b24f99673619b699a9213d3cbf106f",
    "attacks/wave-21/private-response-archive/w21_d11_6pro_response.md": "b602ab2f3a6c673b2fb08442890f084ce7d399a5be8f2f9e0cad62d4e53e7f42",
    "attacks/wave-21/private-response-archive/w21_d12_6pro_response.md": "42e9d9de345cfb771d1242b81b48022e50e5430a30e60df2dc93a3b2d0ae47c3",
    "attacks/wave-21/w21_step2_12x6pro_puremath_blueprint_draft.md": "7039fc590589eaaa50569b4176ccea8176118095fb8f2204ceefb23d9c95e3a3",
    "attacks/wave-20/fable52_bedrock_w20_4h_cycle2_reassessment_and_ee_metareview.md": "979946fdf6a953b9597537fa260776aa4b37c91b9c0a5f43fee6ad4055c290dd",
    "attacks/wave-20/astra63_w20_trusted_imports_closer2_r3_priced_obs_domino_and_audits.md": "6c0adca67af9f98b40ade2f6c585b4fe6938528fe412c9bcb1c7b6c8e8d11a66",
    "attacks/wave-20/astra63_w20_6subagent_quant_smasher_r2_bmy_shafarevich.md": "704ba29a27aef1d47df644208569332c7cddf223d0d3e2f8b932fe33d402f9c4",
    "attacks/wave-20/astra63_w20_r15_41959_25of25_universal_a5_and_c2_audit.md": "19ba1c7433feefdcfe857da5319b0a9f9d232acca7d485c49a0166e11255090f",
    "attacks/wave-20/astra63_w20_r16_universal_a5_primesum_central_residue_and_artin_bridge.md": "0e61800ba37daa128ca1dc7a6758ab0c81e15c25ae44766fce43d7f76b45b991",
    "attacks/wave-20/astra63_w20_6subagent_closure_pusher_r2_s1_s6.md": "f5736ab8433810652837ec3463990a68b18f187904800dafb943cac142fbac78"
}


def check_sources(root):
    for name, digest in PINS.items():
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
            raise ValueError("source changed: " + name)
    lean = root / "statements_only"
    with tarfile.open(root / "attacks/wave-15r/statements_only.tar", "r:") as archive:
        members = [entry for entry in archive if entry.isfile()]
        names = {ent.name for ent in members}
        if len(members) != 41 or len(names) != 41:
            raise ValueError("archive cardinality")
        for entry in members:
            path = Path(entry.name)
            if (path.parent != Path("statements_only") or path.suffix != ".lean"
                    or archive.extractfile(entry).read() != (lean / path).read_bytes()):
                raise ValueError("archive mismatch: " + entry.name)
    return {"pins": len(PINS), "responses": 12, "matched_lean": len(names)}


def cross_checks():
    """D01 + D06 isotypic supports and D08 block-price/projection controls."""
    from collections import Counter
    from fractions import Fraction
    from itertools import permutations
    from math import gcd

    survivors = []
    killed = []

    def mutate(label, rejected):
        (killed if rejected else survivors).append(label)

    group = [p for p in permutations(range(5))
             if sum(p[i] > p[j] for i in range(5) for j in range(i + 1, 5)) % 2 == 0]
    assert len(group) == 60
    chi = [[sum(a == b for a, b in zip(g, h)) - 1 for h in group] for g in group]

    def mul(matrix, vec):
        return [sum(a*b for a, b in zip(row, vec)) for row in matrix]

    def eigen(vec):
        return mul(chi, vec) == [15*x for x in vec]

    cols = [[int(g[i] == j) - int(g[i] == 4) - int(g[4] == j) + int(g[4] == 4)
             for g in group] for i in range(4) for j in range(4)]
    assert all(map(eigen, cols))
    assert all(eigen(row) for row in chi)
    assert sum(chi[i][i] for i in range(60)) == 16 * 15
    masks = [0]
    for col in cols:
        mask = sum((x % 2) << j for j, x in enumerate(col))
        masks += [x ^ mask for x in masks]
    distribution = Counter(x.bit_count() for x in masks)
    expected = {0: 1, 18: 200, 20: 360, 22: 1920, 24: 2950, 26: 7800,
                28: 15600, 30: 11320, 32: 9000, 34: 9600, 36: 4900,
                38: 1800, 44: 60, 48: 25}
    assert distribution == expected and len(set(masks)) == 65536
    f = [int(g[0] == 0) - int(g[1] == 1) for g in group]
    assert eigen(f) and sum(x*x for x in f) == 18
    assert sum(x*y for x, y in zip(f, mul(chi, f))) == 270
    mutate("cut one coset value", not eigen([x if k != f.index(1) else 0 for k, x in enumerate(f)]))
    mutate("forget constant cancellation", not eigen([abs(x) for x in f]))
    mutate("duplicate basis column", len(set(masks[:32768] + masks[:32768])) < len(masks))
    mutate("distance 19", any(w == 18 for w in distribution))
    mutate("distance 17", not any(0 < w <= 17 for w in distribution))
    N = 15**17 + 1
    bounds = [(60, 4), (30, 2), (20, 2), (12, 1), (15, 1),
              (10, 1), (6, 0), (5, 1), (1, 0)]
    assert min(N*i - 4*(N+1)*m for i, m in bounds) > 0
    assert N * Fraction(1, 15**16) > 15 and N*4 - 4*(N+1) == -4
    mutate("raise multiplicity at index five", N*5 - 4*(N+1)*2 < 0)

    def prod(x, y):
        a, b, c, d = x
        e, f0, g, h = y
        return tuple(z % 5 for z in (a*e+b*g, a*f0+b*h, c*e+d*g, c*f0+d*h))

    def inv(x):
        a, b, c, d = x
        r = pow(a*d-b*c, -1, 5)
        return tuple(z*r % 5 for z in (d, -b, -c, a))

    def conjugate(x, y):
        return prod(prod(x, y), inv(x))

    from itertools import product
    binary = [x for x in product(range(5), repeat=4) if (x[0]*x[3]-x[1]*x[2]) % 5 == 1]
    one = (1, 0, 0, 1)
    g, h = (4, 4, 0, 4), (4, 0, 1, 4)
    flip = (2, 0, 0, 1)
    trios = []
    for orient in (one, flip):
        a, b = conjugate(orient, g), conjugate(orient, h)
        cl = {conjugate(x, a) for x in binary}
        assert len(cl) == 12 and {b, prod(inv(a), b), inv(a)} <= cl
        z = one
        for j in range(1, 11):
            z = prod(z, a)
            assert (z == one) == (j == 10)
        trios.append(cl)
    assert trios[0].isdisjoint(trios[1])
    mutate("orientation-free", conjugate(flip, g) not in trios[0])
    mutate("negate single lift", tuple(-z % 5 for z in h) not in trios[0])

    # a + b sqrt(5)
    def times(x, y):
        return (x[0]*y[0]+5*x[1]*y[1], x[0]*y[1]+x[1]*y[0])

    def trace6(t):
        x, y = (1, 0), t
        for _ in range(4):
            z = times(t, y)
            x, y = y, (z[0]-x[0], z[1]-x[1])
        return y

    t, u = (Fraction(1, 2), Fraction(-1, 2)), (Fraction(1, 2), Fraction(1, 2))
    assert trace6(t) == trace6(u) == (-1, 0)

    def form(b, sign_d=1):
        r, s = trace6(t)
        return (3*(2+2*b+6) + 6*(t[0]+b*u[0]+sign_d*r),
                6*(t[1]+b*u[1]+sign_d*s))

    assert form(-1) == (12, -6) and 12**2 < 5*6**2 and form(1) == (30, 0)
    mutate("spin 6 sign", form(-1, -1)[0]**2 >= 5*form(-1, -1)[1]**2)
    mutate("positive doublet as pole", form(1)[1] == 0 and form(1)[0] > 0)

    # B denotes singleBound. All comparisons are made BEFORE exponentiation.
    def logb(r, R, d, t):
        return (16*(r+R+1))**(3*r+70) * (d+1)**7 * t**6 * ((d+1)*t).bit_length()**7

    ledgers = 0
    for r in range(3, 35):
        for R in (r, r+1, 2*r+3, 1000):
            for d in (1, 2, 7, 31, 1024):
                for t0 in (1, 2, 3, 7, 31, 1023, 1024, 4097):
                    for b in range(1, r//2+1):
                        top = logb(r, R, d, t0)
                        # even allowing m=R gives a valid sufficient upper bound
                        bottom = logb(2, R, d, 2*b*t0)
                        assert top > 2*bottom
                        assert top-bottom > (64*r*R*t0).bit_length()
                        ledgers += 1
    assert logb(3, 4, 1, 2) == 128**79*2**13*3**7
    mutate("floor at power of two", logb(3, 4, 1, 2) != 128**79*2**13*2**7)
    mutate("scale t but keep rank", logb(3, 4, 1, 2) < logb(3, 4, 1, 4))
    mutate("lose lift row heights", 144*(1+3*100) > 144*(1+100))

    # Independent valuation and exact fraction computations on the two frames.
    def support(x):
        p, primes = 2, []
        while p*p <= x:
            if x % p == 0:
                primes.append(p)
                while x % p == 0:
                    x //= p
            p += 1
        return primes + ([x] if x > 1 else [])

    def abs_p(x, p):
        den = 1
        while x % p == 0:
            x //= p
            den *= p
        return Fraction(1, den)

    examples = 0
    for a in range(2, 90):
        for b in range(2, 90):
            if gcd(a, b) != 1:
                continue
            for c in (a+b, a+b+a*b):
                vol = Fraction(a*b*a*b, (a*b)**3)
                for p in set(support(a)+support(b)+support(c)):
                    frame = (a if c % p else c, b, a*b)
                    for val in frame:
                        vol *= abs_p(val, p)
                assert vol == Fraction(1, (a*b)**3*c) and vol**2*(a*b)**7 <= 1
                examples += 1
    mutate("same prime set for both circuits", set(support(2+3)) != set(support(2+3+6)))
    mutate("forget duplicated finite valuations", Fraction(1, 6**2*5)**2*6**7 > 1)
    return {"killed": len(killed), "survivors": survivors, "labels": killed,
            "binary_weight_counts": dict(sorted(distribution.items())),
            "tested_masks": len(masks), "spin_classes": list(map(len, trios)),
            "block_price_tests": ledgers, "valuation_products": examples}


def t1():
    """D01/02/03/10. Exact finite controls, independent of the archive readers."""
    from collections import Counter, deque
    from fractions import Fraction as F
    from itertools import combinations, combinations_with_replacement, permutations, product
    from math import gcd, isqrt, prod

    checks, killed, survivors, out = Counter(), [], [], {}

    def test(cond, what):
        if not cond:
            raise ArithmeticError(slot + " " + what)
        checks[slot] += 1

    def challenge(label, validator, correct, mutation):
        test(validator(correct), label + " control")
        (survivors if validator(mutation) else killed).append(slot + " " + label)

    slot = "D01"

    def mul(a, b):
        return tuple(a[i] for i in b)

    def inv(a):
        return tuple(a.index(i) for i in range(5))

    def parity(a):
        return sum(x > y for i, x in enumerate(a) for y in a[i + 1:]) % 2

    group = [x for x in permutations(range(5)) if parity(x) == 0]
    one, a, b = group[0], (0, 2, 1, 4, 3), (1, 3, 4, 2, 0)
    witness = [one, a, b, mul(b, a)]
    five = {mul(mul(x, b), inv(x)) for x in group}
    test(len(five) == 12 and mul(a, b) not in five and
         mul(a, b) == mul(mul((0, 1, 4, 2, 3), mul(b, b)), (0, 1, 3, 4, 2)),
         "split 5-cycles")

    def standard(x):
        return sum(i == j for i, j in enumerate(x)) - 1

    def theta(x, sign):
        z, zz = standard(x), standard(mul(x, x))
        return 5 + 3 * ((z*z-zz)//2) + sign*3*z + (z*z+zz)//2 - 1 - z

    def gram(points, sign):
        return [[theta(mul(inv(x), y), sign) for y in points] for x in points]

    neg = gram(group, -1)
    test(Counter(neg[0]) == {16: 1, 0: 15, 1: 20, 11: 24}, "negative row")
    test(Counter(gram(group, 1)[0]) == {40: 1, 0: 15, 7: 20, 5: 24}, "positive row")
    test(all(16**2 > neg[i][j]**2 for i, j in combinations(range(60), 2)), "pairs")
    tri = Counter()
    for i, j, k in combinations(range(60), 3):
        u, v, w = neg[i][j], neg[i][k], neg[j][k]
        tri[4096 - 16*(u*u+v*v+w*w) + 2*u*v*w] += 1
    test(sum(tri.values()) == 34220 and min(tri) > 0, "all triples")
    # Eliminate the first diagonal pivot, retaining integer numerators.
    quad = Counter()
    for i, j, k in combinations(range(1, 60), 3):
        u, v, w = neg[0][i], neg[0][j], neg[0][k]
        d, e, f = 256-u*u, 256-v*v, 256-w*w
        x, y, z = 16*neg[i][j]-u*v, 16*neg[i][k]-u*w, 16*neg[j][k]-v*w
        raw = d*e*f + 2*x*y*z - d*z*z - e*y*y - f*x*x
        test(raw % 256 == 0, "integral 4-minor")
        quad[raw//256] += 15  # each four-set has four choices of translated origin
    test(sum(quad.values()) == 487635 and min(quad) < 0, "all four-sets by translation")

    def energy(pts):
        return [sum(h*k*v for h, row in zip((1, 1, -1, -1), gram(pts, s))
                    for k, v in zip((1, 1, -1, -1), row)) for s in (-1, 1)]

    challenge("replace ba by b^2", lambda p: energy(p) == [-24, 120],
              witness, [one, a, b, mul(b, b)])
    challenge("triple inferred negative", lambda n: (min(tri) < 0) == n, False, True)
    challenge("eleven-point diagonal dominance extrapolated to twelve",
              lambda n: 260-25*(n-1) > 0, 11, 12)
    challenge("formal Hecke tests imply positive four-block",
              lambda z: 60 * (6*4-25) == 4*z, -15, 15)
    # Restrict the deleted five-letter permutation character to every subgroup.
    # A linear isotypic component is fixed by the commutator group.
    idx = {v: i for i, v in enumerate(group)}
    table = [[idx[mul(v, w)] for w in group] for v in group]
    inverse = [idx[inv(v)] for v in group]

    def closure(gens):
        hit = {0}
        pending = [0]
        while pending:
            i = pending.pop()
            for j in gens:
                k = table[i][j]
                if k not in hit:
                    hit.add(k)
                    pending.append(k)
        return frozenset(hit)

    trivial = frozenset([0])
    subgroups = {trivial: []}
    queue = [trivial]
    while queue:
        H = queue.pop()
        for i in range(60):
            if i in H:
                continue
            gens = subgroups[H]+[i]
            big = closure(gens)
            if big not in subgroups:
                subgroups[big] = gens
                queue.append(big)
    test(len(subgroups) == 59, "all A5 subgroups")
    margins = []
    for H in subgroups:
        derived = closure({table[table[i][j]][table[inverse[i]][inverse[j]]]
                           for i in H for j in H})
        # For abelian H, decompose the five letters into transitive orbits.
        # A linear character occurs once per orbit whose stabilizer kills it.
        # For nonabelian H, first quotient the letter set by H'.
        blocks = {frozenset(group[k][v] for k in derived) for v in range(5)}
        ab_orbits = {frozenset(frozenset(group[k][x] for x in B) for k in H) for B in blocks}
        # Trivial character: number of orbits minus one. Nontrivial:
        # at most one copy on each non-singleton orbit.
        upper = max(len(ab_orbits)-1, sum(len(O)>1 for O in ab_orbits))
        margins.append(6*(60//len(H))-25*upper)
    test(min(margins) == 5, "uniform positive Hecke margin")
    challenge("strict Hecke margin after larger negative block",
              lambda coeff: 6*5-coeff > 0, 25, 31)
    # If Q=(3,5) on y^2=x^3-2 were twice a rational point, its x-coordinate
    # preimage would solve this monic quartic. A root modulo 5 is necessary.
    challenge("equality of point fields under doubling",
              lambda has: any((x**4-12*x**3+16*x+24) % 5 == 0 for x in range(5)) == has,
              False, True)
    cases, sharp = 0, 0
    for n in range(2, 13):
        for mask in range(1 << n):
            E = {j for j in range(n) if mask >> j & 1}
            for step in range(1, n):
                orbit = {i*step % n for i in range(n)}
                if orbit <= E:
                    continue
                cases += 1
                index = next(i for i in range(1, n+1) if i*step % n not in E)
                Y = E
                for i in range(1, index):
                    Z = {x for x in Y if (x+step) % n in Y}
                    test(Z == {x for x in Y if (x+i*step) % n in E} and len(Z) < len(Y),
                         "strict shift descent until escape")
                    Y = Z
                test(index <= len(E)+1, "point-set escape")
                sharp += index == len(E)+1
    challenge("drop final escape step", lambda slack: all(i in {1, 2, 3} for i in range(1, 4)) and
              min(i for i in range(1, 6) if i not in {1, 2, 3}) <= 3+slack, 1, 0)
    challenge("replace all degrees by top-dimensional degree",
              lambda degree: degree >= 1 + len({(i, 1) for i in range(6)}), 7, 1)
    challenge("linear rather than quadratic loss",
              lambda power: F(1, 49) >= F(1, 7**power), 2, 1)
    for k in range(4, 101):
        m = 10**k
        x, y = 3*m+1, 4*m+3
        u = pow(x, -k, y)
        test(0 < 2*u <= y and 3*u == y-4*(-8)**k and x*x+y*y == 1+(5*m+3)**2,
             "lattice preimage congruence")
    p = [2236133941+223092870*i for i in range(16)]
    test(all(all(z % j for j in range(2, isqrt(z)+1)) for z in p), "16 AP primes")
    challenge("AP collision index", lambda j: p[0]*p[5]+p[4]*p[11] ==
              p[1]*p[2]+p[3]*p[j] == 22167799636599219962, 14, 13)
    out["D01"] = dict(triples=sum(tri.values()), min_det3=min(tri),
                      min_det4=min(quad), negative4=sum(v for k, v in quad.items() if k < 0),
                      energies=energy(witness), cyclic_cases=cases, sharp=sharp,
                      subgroups=len(subgroups), Hecke_margin=min(margins))

    slot = "D02"

    def cr(r, j):
        x, y, z, w = (r[i % 6] for i in j)
        return (x-z)*(y-w), (x-w)*(y-z)

    def cross(sign, a, t):
        r = (-1, 1, t-2, t+2, 4*t-4, 4*t+4)
        J = (0, 1, 2, 4 if (sign, a) == (-1, 3) else 3)
        x, y = cr(r, J)
        u, v = cr(r, (a+sign*i for i in J))
        return x*v-y*u

    def certificate(sign, a, t, constant):
        u = t-6
        P = 3*u**3+36*u**2+117*u+constant
        Q = 4*u**3+69*u**2+342*u+393
        R = 12*u**3+171*u**2+753*u+980
        return (2*(t-3)*(23*t*t-14), -(t+1)*P, 40*t*t,
                (t+3)*R, 56*(2*t*t-1), (t-1)*Q)[(a+(3 if sign < 0 else 0)) % 6]

    for sign, a in product((1, -1), range(6)):
        if (sign, a) == (1, 0):
            continue
        for t in range(6, 11):  # degree at most four, hence an identity
            test(cross(sign, a, t) == certificate(sign, a, t, 52) != 0, "cross-ratio")
    challenge("cubic constant", lambda n: all(cross(1, 1, t) == certificate(1, 1, t, n)
                                               for t in range(6, 11)), 52, 53)
    roots = (-4, -2, -1, 1, 2, 4)
    challenge("branch points collide", lambda q: len({r % q for r in roots}) == 6, 7, 5)
    test(prod((r-s)**2 for r, s in combinations(roots, 2)) % 7 != 0, "good branch locus")
    # Exclude ALL prime divisors >5 of the branch discriminant.
    test(all(2**8*3**8*5**8 % (r-s) == 0 for r, s in combinations(roots, 2)), "all differences")

    def rho(g, s):
        return 3*s if 3*s <= g-1 else 2*g-2 - F((g-1)**2, 3*s)

    def tau(g, lengths):
        return min([F(2*g-2)] + [rho(g, sum(F(1, m) for m in row)) for row in lengths])

    challenge("smooth after extension treated as ground smooth",
              lambda models: tau(2, models) >= F(6, 13), [], [()])
    challenge("sum rho nodewise", lambda price: price == tau(2, [(1, 1)]),
              F(11, 6), 2*rho(2, F(1)))
    challenge("omit semistable different", lambda cost: cost <= tau(2, [(5,)]),
              F(0), 2*F(2, 3))
    challenge("uncorrected crossing", lambda s: 2-rho(2, F(1, 3)) <=
              2*(2-rho(2, F(6, 5)))+s, F(4, 9), F(0))
    for g in range(2, 10):
        for size in (1, 2, 3):
            for row in combinations_with_replacement(range(1, 17), size):
                s = sum(F(1, m) for m in row)
                a0 = min(F(1), F(g-1, 3*s))
                t = tau(g, [row])
                test(t == (2*g-2)*(1-a0)+3*s*a0*a0, "Q3 variational rho")
                test(t >= max(F(12-sum(row), 13), (2*g-2)*(1-sum(row)) +
                              sum(row)*rho(g, F(1))), "node inequalities using aggregate rho")
                test(t >= rho(g, F(1, sum(row))), "chain contraction")

    # Paired coordinates (e1,f1,e2,f2). Enumerate all ordered symplectic frames.
    vec = list(product(range(3), repeat=4))
    ident = (27, 9, 3, 1)

    def index(v):
        x, y, z, w = v
        return 27*(x % 3)+9*(y % 3)+3*(z % 3)+w % 3

    def form(v, w):
        return (v[0]*w[1]-v[1]*w[0]+v[2]*w[3]-v[3]*w[2]) % 3

    pair = [[form(v, w) for w in vec] for v in vec]
    frames = set()
    for i, j in product(range(1, 81), repeat=2):
        if pair[i][j] != 1:
            continue
        W = [k for k in range(1, 81) if pair[i][k] == pair[j][k] == 0]
        frames.update((i, j, k, l) for k, l in product(W, repeat=2) if pair[k][l] == 1)
    test(len(frames) == 51840, "order of Sp4(F3)")

    def diag(signs):
        return [index(a*b for a, b in zip(v, signs)) for v in vec]

    def act(t, v):
        return tuple(t[i] for i in v)

    minus, inertia = diag((-1, -1, -1, -1)), diag((1, 1, -1, -1))
    classes = {min(v, act(minus, v)) for v in frames}

    def fixed(z):
        return sum(min(act(z, v), act(minus, act(z, v))) == v for v in classes)

    test(len(classes) == 25920 and all(act(inertia, act(inertia, v)) == v and
         act(inertia, v) in frames for v in classes), "inertia permutation")
    challenge("replace inertia by a twist scalar", lambda z: fixed(z) == 0, inertia, minus)
    challenge("charge a boundary hit after smoothing",
              lambda hits: F(1+hits, 2) == F(1, 2), 0, 1)
    out["D02"] = dict(cross_rows=11, symplectic_frames=len(frames), level_classes=len(classes),
                      inertia_orbits=len(classes)//2, tau_ground=str(tau(2, [])),
                      tau_two_simple=str(tau(2, [(1, 1)])))

    slot = "D03"

    # Cofactor-free Sylvester determinant over the integers.
    def det(M):
        M = [list(row) for row in M]
        d, sign = 1, 1
        for k in range(len(M)-1):
            if not M[k][k]:
                j = next((j for j in range(k+1, len(M)) if M[j][k]), None)
                if j is None:
                    return 0
                M[k], M[j] = M[j], M[k]
                sign = -sign
            pivot = M[k][k]
            for i in range(k+1, len(M)):
                for j in range(k+1, len(M)):
                    t = pivot*M[i][j]-M[i][k]*M[k][j]
                    if t % d:
                        raise ArithmeticError("nonexact Bareiss division")
                    M[i][j] = t//d
            d = pivot
        return sign*M[-1][-1]

    def disc(f):
        n = len(f)-1
        derivative = [a*(n-i) for i, a in enumerate(f[:-1])]
        syl = [[0]*i + f + [0]*(n-2-i) for i in range(n-1)]
        syl += [[0]*i + derivative + [0]*(n-1-i) for i in range(n)]
        return (-1)**(n*(n-1)//2)*det(syl)//f[0]

    q5, q6 = [1, 0, 0, 0, -1, 0], [1, 0, 0, 0, 0, 1, 2]
    liu = [disc([4*x for x in f])*4**(2*(7-len(f)))//4096
           for f in (q5, q6)]
    test(liu == [-65536, -381405952] and gcd(disc(q6), 15) == 1, "signed binary Liu")
    challenge("drop infinity branch", lambda factor:
              disc([4*x for x in q5])*factor == liu[0]*4096, 16, 1)
    challenge("erase sign by absolute theta product",
              lambda pair: pair == liu, liu, list(map(abs, liu)))
    challenge("wild different replaced by tame",
              lambda bound: F(2*(3+2)+1+1, 6) <= bound, 2, 1)

    def adj(A):
        return tuple(A[i].conjugate() for i in (0, 2, 1, 3))

    def mm(A, B):
        return tuple(A[i]*B[j]+A[i+1]*B[j+2] for i in (0, 2) for j in (0, 1))

    def ip(A, B):
        return sum(x*y.conjugate() for x, y in zip(A, B))

    def exact(z):
        # Gaussian integer arithmetic, with a conservative exact binary64 range.
        if z.imag or z.real != int(z.real) or abs(z.real) >= 2**40:
            raise ArithmeticError("non-integral or oversized trace")
        return int(z.real)

    def norm(A):
        return exact(ip(A, A))

    def bis(A, B):
        return exact(ip(mm(A, adj(A)), mm(B, adj(B))))

    matrices = [(u, v, v, w) for u, v, w in product((0, 1, -1, 1j, -1j), repeat=3)
                if u or v or w]
    strict, equality = 0, 0
    for A in matrices:
        a, t = norm(A), bis(A, A)
        test(a*a <= 2*t <= 2*a*a, "two-dimensional HSC")
        for B in matrices:
            s = bis(A, B)
            test(s >= 0 and s == norm(mm(adj(A), B)) == norm(mm(B, adj(A))),
                 "both Kähler cross terms")
            C = tuple(a*y-ip(B, A)*x for x, y in zip(A, B))
            if norm(C):
                delta = t*norm(C)+bis(A, C)*a-a*a*norm(C)
                test(ip(A, C) == 0 and delta >= 0, "g=2 tangent-plane Ricci")
                strict += delta > 0
                equality += delta == 0
    test(strict > 0 and equality > 0, "sharp surface inequality")
    challenge("replace adjoint by transpose",
              lambda op: mm((1j, 0, 0, 1j), op((1j, 0, 0, 1j))) == (1, 0, 0, 1),
              adj, lambda A: A)
    # Write L'/L(0) + L'/L(1) = -log q + fixed terms.
    challenge("reverse CM log derivative",
              lambda coefficient: -F(1, 2)*(-1) == coefficient, F(1, 2), -F(1, 2))
    challenge("wrong Hodge curvature scale", lambda c: c*F(1, 4) == F(1, 2), 2, 1)
    challenge("surface coefficient (k+1)/g", lambda c: 2-3*c >= 0, F(2, 3), F(3, 4))
    challenge("loss of log frame divisor", lambda pole:
              all((1+j)**2 <= 4*j*j*F(1, 2**(pole*j)) for j in range(1, 10)), 0, 2)
    for g in range(3, 10):
        for j in range(101):
            x = F(j, g*100)
            test((1-x)**2/(g-1)+x*x+x >= F(1, g-1), "first two Ricci summands")
    for ell in range(1, 6):
        for v in product((1, 2, 5, 100, 10**6), repeat=ell):
            test((1+sum(v))**2 <= (ell+1)**2*prod(v)**2, "simultaneous collar bound")
    out["D03"] = dict(signed_Liu=liu, bisectional_pairs=len(matrices)**2,
                      projected_planes_strict=strict, projected_planes_equal=equality)

    slot = "D10"

    # Transvections (including one mixing the two planes) as commutators.
    C = diag((1, -1, 1, -1))

    def transvection(v, a):
        return [index(x+a*pair[i][v]*y for x, y in zip(u, vec[v])) for i, u in enumerate(vec)]

    generators = []
    for v in (*ident, 30):
        t, b = transvection(v, 1), transvection(v, 2)
        test([b[C[t[C[i]]]] for i in range(81)] == t, "[T_v(1/2),C]=T_v(1)")
        generators.append(t)
    seen, todo = {ident}, deque([ident])
    while todo:
        frame = todo.popleft()
        for gen in generators:
            w = act(gen, frame)
            if w not in seen:
                seen.add(w)
                todo.append(w)
    test(seen == frames, "Sp4(3) from five commutators")
    challenge("p=3 commutator vanishes", lambda c:
              all((c*x) % 3 == 2*x % 3 for x in range(3)), 2, 0)

    def points(p, a1, a4, a6):
        return 1+sum((y*y+a1*x*y-x**3-a4*x-a6) % p == 0
                     for x, y in product(range(p), repeat=2))

    test([points(p, 1, 0, 1) for p in (3, 5)] == [6, 10], "product witness")
    challenge("wrong Frobenius trace", lambda t:
              [points(p, 0, -1, 1) for p in (3, 11)] == [4-t, 10], -3, -2)
    test(2 not in {j*j % 5 for j in range(5)} and 10 % 25, "nonsplit and transvection")
    test(disc([1, 0, -1, 1]) == -23 and 29 % 5, "good at 29")
    challenge("mod-2 full image forces real conjugation nontrivial",
              lambda nontrivial: (disc([1, 0, -4, 1]) < 0) == nontrivial, False, True)
    test(disc([1, 0, -4, 1]) == 229 and 15**2 < 229 < 16**2 and
         all(x**3-4*x+1 for x in (-1, 1)), "totally real S3")

    # A constructive S24 certificate for the no-real-place diagonal field.
    # Polynomials here are coefficient lists in ascending order.
    def times(f, g):
        y = [0]*(len(f)+len(g)-1)
        for i, a in enumerate(f):
            for j, b in enumerate(g):
                y[i+j] += a*b
        return y

    def rem(f, g, p):
        f = [a % p for a in f]
        while f:
            if f[-1] == 0:
                f.pop()
            elif len(f) < len(g):
                break
            else:
                k, t = len(f)-len(g), f[-1]*pow(g[-1], -1, p) % p
                for i, v in enumerate(g):
                    f[i+k] = (f[i+k]-t*v) % p
        return f

    def irreducible(f, p):
        x, n = [0, 1], len(f)-1
        for d in range(1, n+1):
            u = [1]
            for _ in range(p):
                u = rem(times(u, x), f, p)
            x = u
            if d <= n//2:
                z = x+[0, 0]
                z[1] -= 1
                a, b = f, rem(z, f, p)
                while b:
                    a, b = b, rem(a, b, p)
                if len(a) > 1:
                    return False
        return x == [0, 1]

    def candidate(p, n):
        for u in range(1, p**8):
            f = [(u//p**j) % p for j in range(n)]+[1]
            if f[0] and irreducible(f, p):
                return f
        raise ArithmeticError("no finite-field certificate")

    def roots_poly(scale):
        z = [1]
        for j in range(1, 25):
            z = times(z, [-j*scale, 1])
        return z

    a24, b23 = candidate(2, 24), candidate(3, 23)
    challenge("linear factor at zero", lambda a: irreducible(a, 2), a24, [0]+a24[1:])
    f29 = [-29, 0, 1]
    for j in range(1, 23):
        f29 = times(f29, [-j, 1])
    modulus = 2*3*29**2
    R = 4**24*modulus*24*25**23
    f = roots_poly(R)
    for j, vals in enumerate(zip(a24, [0]+b23, f29)):
        t = sum(r*(modulus//m)*pow(modulus//m, -1, m)
                for m, r in zip((2, 3, 29**2), vals))
        f[j] += (t-f[j]+modulus//2) % modulus - modulus//2
        test(all((f[j]-r) % m == 0 for m, r in zip((2, 3, 29**2), vals)), "CRT")
    test(f[-1] == 1, "monic CRT")
    for j in range(1, 25):
        test(prod(sum(a*(j*R+s*R//4)**i for i, a in enumerate(f)) for s in (-1, 1)) < 0,
             "distinct real sign brackets")
    challenge("lose simple discriminant at 29",
              lambda z: disc(list(reversed(z))) % (29**2) != 0, f29,
              [v % 29 if i == 0 else v for i, v in enumerate(f29)])
    def apply2(mat, point, m):
        a, b, c, d = mat
        x, y = point
        return (a*x+b*y) % m, (c*x+d*y) % m

    vectors = list(product(range(5), repeat=2))[1:]
    gl5 = {tuple(apply2(u, v, 5) for v in vectors)
           for u in product(range(5), repeat=4) if (u[0]*u[3]-u[1]*u[2]) % 5}
    test(len(gl5) == 480 and all(len(set(row)) == 24 for row in gl5), "faithful GL2 action")
    challenge("second projection of conjugation trivial in diagonal",
              lambda row: (tuple(vectors), row) in {(v, v) for v in gl5},
              tuple(vectors), tuple(apply2((1, 0, 0, -1), v, 5) for v in vectors))

    # Lattices between m Z^2 and Z^2 in Hermite normal form. Restrict to
    # subgroups of exponent m, as in the Cayley-Hamilton argument.
    def modules(m):
        div = [d for d in range(1, m+1) if m % d == 0]
        for a, c in product(div, repeat=2):
            for b in range(a):
                if (b*(m//c)) % a or gcd(a, b, c) != 1:
                    continue
                yield {((i*a+j*b) % m, j*c) for i in range(m//a) for j in range(m//c)}

    def order(v, m):
        return m//gcd(m, *v)

    def ratio(T, mat, m):
        # mat has trace zero and determinant -1 modulo m.
        a, b, c, d = mat
        def side(sign, shift):
            if m % 2 or any(u % 2 for u in (a-1, b, c, d-1)):
                return {(x, y) for x, y in T if apply2(mat, (x, y), m) ==
                        (sign*x % m, sign*y % m)}
            A = (1+sign*(a-shift), sign*b, sign*c, 1+sign*(d-shift))
            return {apply2(A, v, m) for v in T}

        shifts = (0, m//2) if m % 2 == 0 else (0,)
        for shift in shifts:
            plus, minus = (side(s, shift) for s in (1, -1))
            if any(max(order(v, m) for v in H) != len(H) for H in (plus, minus)):
                continue
            C = len(plus & minus)
            if C > 2:
                continue
            deg = len(plus)*len(minus)//C**2
            if len(T) <= (1 if m % 2 else 4)*deg:
                return F(len(T), deg), shift
        test(m == 4 and (a, b, c, d) != (1, 0, 0, 3), "sole exponent-four fallback")
        return F(len(T)), -1

    counts, worst_real, worst_lift = {}, 0, 0
    for m in (2, 4, 8, 16, 3, 5, 7, 9):
        sets = list(modules(m))
        test(len(sets) == len({frozenset(z) for z in sets}), "distinct HNF subgroups")
        active, shifted, fallback, real = 0, 0, 0, 0
        for x, y, z in product(range(m), repeat=3):
            if (x*x+y*z-1) % m:
                continue
            M = x, y, z, -x % m
            for T in sets:
                if not all(apply2(M, v, m) in T for v in T):
                    continue
                q, shift = ratio(T, M, m)
                active += 1
                fallback += shift < 0
                shifted += shift > 0
                genuine = x == 1 and z == 0
                real += genuine
                test(q <= (1 if m % 2 else (4 if genuine or m != 4 else 16)),
                     "primary cost for cyclic composite")
                worst_lift = max(worst_lift, q)
                if genuine:
                    worst_real = max(worst_real, q)
        counts[str(m)] = [len(sets), active, real, shifted, fallback]
    challenge("improve real ratio to 2 for the same construction",
              lambda q: worst_real <= q, 4, 2)
    challenge("remove exponent-four exception", lambda q: worst_lift <= q, 16, 4)
    M, R0 = (1, 2, 2, 3), (0, 1, 1, 1)
    test(all(apply2(M, apply2(M, v, 4), 4) == v and
             apply2(M, apply2(R0, v, 4), 4) == apply2(R0, apply2(M, v, 4), 4)
             for v in product(range(4), repeat=2)), "central residual involution")
    test(all(apply2(R0, v, 2) != v for v in ((1, 0), (0, 1), (1, 1))),
         "irreducible residual order-three action")
    # Test the isotropic graph over a pair of conjugate factors, including at 2.
    for m in (2, 4, 5, 7, 9):
        for x, y, z, w in product(range(m), repeat=4):
            test((x*w-y*z+x*(-w)-(-y)*z) % m == 0, "paired Weil forms cancel")
    challenge("forget swapped factor inversion",
              lambda s: all((1+s) % m == 0 for m in (2, 4, 5, 7, 9)), -1, 1)
    # One equation on an m-fold grid. Each nonzero slice cuts a divisor of
    # degree e=bv on a simple abelian surface. Check the refined budget.
    for b, v in product(range(1, 31), range(1, 31)):
        e = b*v
        test(e*(e+1)+1 <= e*e+b*b*v+3, "D01 grid price vs QM_PUSH")
    for C1 in range(1, 250):
        m = 12*(C1+1)+2
        test((m+1) % 3 == 0 and F(m+1, 3)-F(m, 12)-C1 > 0, "amplified H slope")
    challenge("pay discriminant once per coordinate",
              lambda r: F(27, 3)-F(26, 12)-r > 0, 1, 26)
    challenge("replace Cartesian grid by diagonal",
              lambda grid: any(x != y for x, y in grid), list(product(range(4), repeat=2)),
              [(x, x) for x in range(4)])
    ambient = set(product(range(4), range(3)))
    fibre = {(1, v) for v in range(3)}
    enlarged = fibre | {(0, 0)}
    challenge("proper subset excludes vertical fibre",
              lambda Z: fibre <= Z < ambient, enlarged, enlarged-{(1, 2)})
    challenge("replace relative e-1 by wild different",
              lambda charge: charge == F(6-1, 6), F(5, 6), F(11, 6))
    out["D10"] = dict(Sp4_3=len(seen), modules=counts, real_ratio=str(worst_real),
                      lift_ratio=str(worst_lift),
                      CRT_low_coefficients=[a24[:5], b23[:5]])
    out.update(checks=sum(checks.values()), checks_by_slot=dict(checks),
               killed=len(killed), killed_by_slot=dict(Counter(t.split()[0] for t in killed)),
               survivors=survivors)
    return out


def t2():
    """T2. Integer and rational checks. Infinite and analytic steps are in the report."""
    import math
    import itertools
    from collections import Counter
    from fractions import Fraction as Q
    from functools import lru_cache

    killed, survivors, evidence = [], [], {}

    def require(ok, tag):
        if not ok:
            raise ArithmeticError("T2 control failed: " + tag)

    def plant(tag, would_accept):
        if tag in killed or tag in survivors:
            raise ValueError("T2 duplicate mutation")
        (survivors if would_accept else killed).append(tag)

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b, strict=True))

    # D05. Euler acceleration of Mellin kernels, all approximations as scaled integers.
    S = 1 << 256

    def log_atanh(u, v):
        return sum((2*S*u**k)//(k*v**k) for k in range(1, 240, 2))

    @lru_cache(None)
    def logn(n):
        b = n.bit_length()-1
        return b*log_atanh(1, 3)+log_atanh(n-2**b, n+2**b)

    def mul(z, w, den=1):
        a, b = z
        c, d = w
        return ((a*c-b*d)//den, (b*c+a*d)//den)

    def phase(n, t16):
        y = (logn(n)*t16)//1024  # t log(n)/64
        require(abs(y) < S, 'Taylor interval')
        ar, ai, br, bi = S, 0, S, 0
        for j in range(1, 81):
            ar, ai = (-ai*y)//(S*j), (ar*y)//(S*j)
            br += ar
            bi += ai
        z = br, bi
        for j in range(6):
            z = mul(z, z, S)
        return z

    def eval_mellin(coeff, den, t16):
        a, b = 0, 0
        for n, c in enumerate(coeff, 1):
            if c:
                x, y = phase(n, -t16)
                r = math.isqrt((S*S)//n)
                a += c*x*r
                b += c*y*r
        return (a//(den*S), b//(den*S))

    # P = z sum ((1-z)/2)^i /2, Q = z(1-z^2) sum (1-D(z)/5)^i /5.
    def accelerated(poly, q, m, first):
        out = []
        for j in range(m):
            v = [0]*max(len(first), len(out)+len(poly)-1)
            for r, t in enumerate(out):
                for k, x in enumerate(poly):
                    v[r+k] += x*t
            for k, x in enumerate(first):
                v[k] += x*q**j
            out = v
        require(sum(map(abs, out)) < (1 << 71)*q**m, 'coefficient mass')
        return out, q**m

    et = accelerated((1, -1), 2, 40, (1,))
    lc = accelerated((4, -1, -1, -1, -1), 5, 100, (1, 0, -1))
    require(math.factorial(81) > 2*S and Q(3**11, 2**40) < Q(1, 10**6) and
            3**11*Q(4, 5)**100 < Q(1, 10000), 'Mellin errors')
    grid = {}
    for t16 in range(96, 113):
        e = eval_mellin(*et, t16)
        require(25*256*dot(e, e) > S*S*(64+t16*t16), 'eta lower grid')
        grid[t16] = e
    require(Q(1, 5)-Q(2, 1000)-Q(4, 32) > 0, 'eta interpolation')
    scores = {}
    for t16 in (96, 112):
        e0, e1 = grid[t16]
        c = eval_mellin(*lc, t16)
        a, b = phase(2, -t16)
        root2 = math.isqrt(2*S*S)
        w = S-(root2*a)//S, -(root2*b)//S
        # C = Re((1 - 2^(1-s)) exp(it log(5)/2) L_chi(s) conj(eta(s))).
        v = mul(mul(w, phase(5, t16//2)), mul(c, (e0, -e1)))[0]
        require(dot(c, c) < 4*S*S and dot((e0, e1), (e0, e1)) < 4*S*S,
                'endpoint modulus')
        require(v < -4*S**4 if t16 == 96 else v > S**4, 'opposite endpoint signs')
        scores[t16//16] = v*1000//S**4
        plant('D05 negate character endpoint '+str(t16), -v < -4*S**4 if t16 == 96 else -v > S**4)
        no_factor = mul(phase(5, t16//2), mul(c, (e0, -e1)))[0]
        if t16 == 96:
            plant('D05 missing eta to zeta factor', no_factor < -4*S**3)
    plant('D05 undersized Mellin tail ticket', 3**11*Q(4, 5)**50 < Q(1, 10000))
    plant('D05 coarsen mesh to 1/8 under same budget', Q(1, 5)-Q(2, 1000)-Q(4, 16) > 0)
    evidence['chi5_endpoint_floor1000'] = [scores[6], scores[7]]

    # D05-D06. Enumerate generated subgroups and actual incidences, not just conjugacy types.
    def census(tag, elements, one, law):
        idx = {x: i for i, x in enumerate(elements)}
        n = len(elements)
        unit = idx[one]
        prod = [[idx[law(a, b)] for b in elements] for a in elements]
        inv = [r.index(unit) for r in prod]
        conjugates = [[prod[prod[inv[a]][g]][a] for a in range(n)] for g in range(n)]

        def generate(gens):
            found = {unit}
            todo = [unit]
            for a in todo:
                for g in gens:
                    b = prod[a][g]
                    if b not in found:
                        todo.append(b)
                        found.add(b)
            return frozenset(found)

        cyclic = [generate([a]) for a in range(n)]
        order = list(map(len, cyclic))
        subs = {generate([]): ()}
        queue = list(subs)
        for h in queue:
            for a in range(n):
                if a not in h:
                    gens = subs[h]+(a,)
                    k = generate(gens)
                    if k not in subs:
                        subs[k] = gens
                        queue.append(k)
        require(len(subs) == {'A5': 59, 'SL25': 76, 'SL23': 15}[tag], tag+' subgroup count')
        hcosets = {}
        perms = {}
        for h in subs:
            owners = [-1]*n
            reps = []
            for g in range(n):
                if owners[g] < 0:
                    for x in h:
                        owners[prod[g][x]] = len(reps)
                    reps.append(g)
            hcosets[h] = owners, reps
            perms[h] = tuple(sum(owners[prod[a][b]] == i for i, b in enumerate(reps)) for a in range(n))
            require(all(perms[h][a]*len(h) == sum(x in h for x in conjugates[a]) for a in range(n)),
                    tag+' fixed cosets')
        whole = frozenset(range(n))
        pairs, nested = Counter(), set()
        for h, k in itertools.product(subs, repeat=2):
            i, j = h & k, generate(subs[h]+subs[k])
            row = tuple(a+b-c-d for a, b, c, d in zip(perms[i], perms[j], perms[h], perms[k]))
            pairs[row] += 1
            if h <= k:
                nested.add(tuple(x-y for x, y in zip(perms[h], perms[k])))
            # Independently reconstruct number of components by edge unions.
            oh, rh = hcosets[h]
            ok, rk = hcosets[k]
            labels = list(range(len(rh)+len(rk)))

            def root(x):
                while x != labels[x]:
                    x = labels[x]
                return x

            for x in hcosets[i][1]:
                labels[root(oh[x])] = root(len(rh)+ok[x])
            components = len({root(x) for x in range(len(labels))})
            require(components == n//len(j) and
                    row[unit] == len(hcosets[i][1])-len(labels)+components >= 0 and sum(row) == 0,
                    tag+' coset H1')
            if tag == 'A5':
                require((row[unit] == 37) == (len(h) == len(k) == 5 and h != k),
                        'A5 classification')
            if tag == 'SL25':
                require((row[unit] == 73) == (len(h) == len(k) == 5 and h != k),
                        'binary classification')
        evidence[tag] = [n, len(subs), sum(pairs.values()), len(pairs), len(nested), len(set(pairs)|nested)]
        plant(tag+' omit component term', all(sum(row)-n == 0 for row in pairs))
        if tag == 'A5':
            require((len(pairs), len(nested), len(set(pairs)|nested)) == (28, 23, 40),
                    'number of distinct labels')
            plant('D05 count by family as distinct', len(set(pairs)|nested) == 50)

        def only(order_h):
            return next(a for h, a in perms.items() if len(h) == order_h)

        def indicator(row):
            return sum(row[prod[a][a]] for a in range(n))//n

        bydeg = {r[unit]: r for r in pairs}
        if tag == 'SL23':
            m = bydeg[9]
            g = order.index(3)
            require(m[g] == m[prod[g][g]] == -3, 'tetrahedral cubic trace')
            plant('D05 tetrahedral coefficient positivity', m[g] >= 0)
            return
        if tag == 'A5':
            p2, p5, p12 = (only(u) for u in (2, 5, 12))
            r = bydeg[37]
            four = [i-1 for i in p12]
            five = [a-1 for a in only(10)]
            triplepair = [(four[g]**2-four[prod[g][g]])//2 for g in range(n)]
            test = [1+b-c for b, c in zip(triplepair, four)]
            split = set(conjugates[order.index(5)])
            orient = [(1 if g in split else -1) if order[g] == 5 else 0 for g in range(n)]
            require(len(split) == 12 and dot(orient, orient) == 24 and
                    all(dot(v, orient) == 0 for v in perms.values()), 'theta invisibility')
            require(all(dot(v, four) >= 0 and dot(v, five) >= 0 and dot(v, triplepair) >= 0
                        and sum(v) == 0 for v in set(pairs)|nested), 'pair positivity as characters')
            require(tuple(four) in nested and indicator(r) == 9 and indicator(orient) == 0,
                    'quintic test and square signs')
            require(pairs[r] == 30 and all(u == v+2*w-3 for u, v, w in zip(r, p2, p12)),
                    'permutation formula')
            require(all(x+2 == a+2*b+2*c+3*d for x, a, b, c, d in zip(r, triplepair, four, p12, five)),
                    'monomial decomposition')
            require(all(x == {1: 37, 2: 1, 3: 1, 5: -3}[o] for x, o in zip(r, order)),
                    '37 pointwise')
            require(all(z == {1: 3, 2: -1, 3: 0, 5: 3}[o] for z, o in zip(test, order)) and
                    (sum(test), dot(test, four), dot(test, r)) == (60, -60, -120),
                    'proper subgroup order witness')
            require(all(len(h) in (6, 10, 12) for h in subs if h != whole and
                        all(not h < j or j == whole for j in subs)), 'maximal subgroups')
            require(all(dot(test, v) >= 0 for v in perms.values()), 'W1 subfield positivity')
            require(all(5+3*u-3*v+w >= 0 for u, v, w in zip(triplepair, four, five)), 'D05 detector')
            g = order.index(5)
            require(all(perm[g] >= 0 for perm in perms.values()), 'permutation constraint')
            plant('D06 exponent two in permutation cone', r[g]+2 >= 0)
            plant('D06 exponent one on monomial cone', dot(r, test)+sum(test) >= 0)
            plant('D06 replace C2 by C5', all(x == y+2*z-3 for x, y, z in zip(r, p5, p12)))
            plant('D06 exchange A4 and D10', all(x == y+2*z-3 for x, y, z in zip(r, p2, only(10))))
            plant('D06 delete matched unit in 37', all(x == y+2*z-2 for x, y, z in zip(r, p2, p12)))
            plant('D06 orientation one-sided', all(dot(v, [max(a, 0) for a in orient]) == 0
                                                     for v in perms.values()))
            # Explicit inertia averaging at every cyclic pair I,F with F normalizing I.
            nchecks = 0
            for h in set(cyclic):
                for f in range(n):
                    if any(conjugates[x][f] not in h for x in h):
                        continue
                    a, b, c = (sum(v[prod[f][x]] for x in h) for v in (r, p2, p12))
                    require(a == b+2*c-3*len(h), 'inertia trace')
                    nchecks += 1
            evidence['cyclic_inertia_normalizer_traces'] = nchecks
            alt = [(1, 1, 0, -1, 1), (0, -1, 1, 0, 1), (0, 0, 0, 0, 1)]
            for m, x, y, z, w in alt:
                require(min(m, m+z, x+y, x+y+z, w, x+z+w, y+z+w) >= 0, 'cone')
            plant('D06 nonnegative R implies z>=0', all(z >= 0 for m, x, y, z, w in alt
                                                          if x+y+4*z+3*w >= 0))
            return
        # Binary cover. Independent ordinary projection and spin-four, spin-six values.
        centre = order.index(2)
        qord = [o//math.gcd(2, o) for o in order]
        ev = [{1: 37, 2: 1, 3: 1, 5: -3}[o] for o in qord]
        sr = bydeg[73]
        require(pairs[sr] == 30 and bydeg[37] == tuple(ev) and
                all(sr[g]+sr[prod[g][centre]] == 2*ev[g] for g in range(n)), 'spin projection')
        require((indicator(sr), indicator(ev)) == (-1, 9), 'binary square signs')
        # t^3-2t, t^5-4t^3+3t with t=2cos(2*pi*k/order).
        c = [{1: 4, 2: -4, 3: 1, 4: 0, 5: -1, 6: -1, 10: 1}[o] for o in order]
        d = [{1: 6, 2: -6, 3: 0, 4: 0, 5: 1, 6: 0, 10: -1}[o] for o in order]
        ab = [{1: 4, 2: -4, 3: -2, 4: 0, 5: -1, 6: 2, 10: 1}[o] for o in order]
        require(all(x == y+2*z+4*u+2*v for x, y, z, u, v in zip(sr, ev, ab, c, d)) and
                dot(sr, c) == 4*n and dot(sr, d) == 2*n, 'faithful row')
        require(all(dot(ev, v) == 0 for v in (ab, c, d)), 'inflation loses spin')
        plant('D06 same prime squares', indicator(sr) == indicator(ev))
        plant('D06 spin regularity from R,B', dot(sr, d)-dot(sr, c) >= 0)
        plant('D06 all binary C5 pairs inflated', sr == tuple(ev))
        for a, b, c0, d0 in ((1, 1, 0, 1), (1, -1, 0, 1), (0, 0, -1, 1)):
            require(min(d0, c0+d0, a+c0+d0, b+c0+d0, a+b+d0) >= 0, 'spin cone')
        plant('D06 spin lines alone force b', all(b >= 0 for b in (1, -1)
                                                  if min(1, 2, b+1, b+2) >= 0))

    even = [x for x in itertools.permutations(range(5))
            if sum(x[i] > x[j] for j in range(5) for i in range(j)) % 2 == 0]
    census('A5', even, tuple(range(5)), lambda x, y: tuple(x[i] for i in y))
    for p in (3, 5):
        sl = [(a, b, c, d) for a, b, c, d in itertools.product(range(p), repeat=4)
              if (a*d-b*c) % p == 1]

        def mm(g, h):
            a, b, c, d = g
            x, y, z, w = h
            return (a*x+b*z) % p, (a*y+b*w) % p, (c*x+d*z) % p, (c*y+d*w) % p

        census('SL2'+str(p), sl, (1, 0, 0, 1), mm)

    def determinant(rows):
        a = [list(row) for row in rows]
        sign = d = 1
        for j in range(len(a)-1):
            pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
            if pivot is None:
                return 0
            if pivot != j:
                a[pivot], a[j] = a[j], a[pivot]
                sign = -sign
            for i in range(j+1, len(a)):
                for k in range(j+1, len(a)):
                    v = a[i][k]*a[j][j]-a[i][j]*a[j][k]
                    if v % d:
                        raise ArithmeticError("T2 nonintegral elimination")
                    a[i][k] = v//d
            d = a[j][j]
        return sign*a[-1][-1]

    # D06. The actual field, its ramified prime, and unramified prime powers.
    P = 41959
    f = [3, 13, -15, -18, -1, 1]

    def fx(x):
        return sum(c*x**k for k, c in enumerate(f))

    def discriminant(v):
        deriv = [j*v[j] for j in range(1, len(v))]
        rows = []
        for coeff, r in ((v, 4), (deriv, 5)):
            rows.extend([0]*i+coeff[::-1]+[0]*(r-1-i) for i in range(r))
        return determinant(rows)

    require(discriminant(f) == P**2 and all(P % i for i in range(2, math.isqrt(P)+1)), 'disc')
    choices = [Q(j, 8) for j in range(-64, 65)]
    require(sum(fx(x)*fx(y) < 0 for x, y in zip(choices, choices[1:])) == 5, 'real roots')
    roots = [r for r in range(P) if fx(r) % P == 0]
    bad = [r for r in roots if sum(i*c*r**(i-1) for i, c in enumerate(f) if i) % P == 0]
    require(len(roots) == 3 and bad == [P-4302] and fx(bad[0]) % P**2 != 0, 'tame cubic')
    plant('D06 perturb quintic', discriminant([4]+f[1:]) == P**2)
    plant('D06 bad prime unramified', len(bad) == 0)
    plant('D05 erase ramification indices distinction', sum((1, 1, 3))-1 == len(roots)-1)

    def factors_at(p):
        def mulp(x, y):
            v = [0]*9
            for i, a in enumerate(x):
                for j, b in enumerate(y):
                    v[i+j] += a*b
            for i in range(8, 4, -1):
                for j in range(5):
                    v[i-5+j] -= f[j]*v[i]
            return [u % p for u in v[:5]]

        def gcd_deg(v):
            x, y = f[:], v[:]
            while True:
                while y and not y[-1]:
                    y.pop()
                if not y:
                    return len(x)-1
                c = pow(y[-1], -1, p)
                while len(x) >= len(y):
                    w = (x[-1]*c) % p
                    for k in range(1, len(y)+1):
                        x[-k] = (x[-k]-w*y[-k]) % p
                    x.pop()
                x, y = y, x
        # The first two gcds count cycles of lengths 1 and 2 independently.
        u = [0, 1, 0, 0, 0]
        for j in (1, 2):
            v, w, e = [1], u, p
            while e:
                if e & 1:
                    v = mulp(v, w)
                w, e = mulp(w, w), e >> 1
            u = v[:]
            v[1] = (v[1]-1) % p
            a = gcd_deg(v)
            if j == 1:
                first = a
        return {(5, 5): (1, 1, 1, 1, 1), (1, 5): (1, 2, 2), (2, 2): (1, 1, 3),
                (0, 0): (5,)}[(first, a)]

    prime_counts = Counter()
    for p in range(2, P):
        if any(p % i == 0 for i in range(2, math.isqrt(p)+1)):
            continue
        shape = factors_at(p)
        o = max(shape)
        prime_counts[o] += 1
        if p in (2, 3):
            require(o == (5 if p == 2 else 3), 'small primes')
        for k in range(1, 31):
            actual = sum(r for r in shape if k % r == 0)-1
            expected = {1: 4, 2: 0, 3: 1, 5: -1}[o//math.gcd(o, k)]
            require(actual == expected, 'Frobenius powers')
    evidence['41959_counts_ord_1_2_3_5'] = [prime_counts[o] for o in (1, 2, 3, 5)]
    plant('D05 inert positivity', sum(r for r in factors_at(2) if 1 % r == 0)-1 >= 0)
    plant('D06 inert trace constant', sum(r for r in factors_at(2) if 5 % r == 0)-1 == -1)
    r = Q(21, 20000)
    u = Q(99, 70)
    require(u*u > 2 and 2-u-8*Q(1, 4)**2 > 0 and
            (2-u-8*r*r)/(2*(1+u)) == Q(204996913, 1690000000) > Q(3, 25), 'eta certificate')
    plant('D06 extend eta proof to 3/10', 2-u-8*Q(3, 10)**2 > 0)
    # Check shifted-comb logarithmic derivative by formal powers at cos(b)=3/5.
    angle = Q(3, 5)
    cosine = [Q(1), angle]
    for j in range(2, 41):
        cosine.append(2*angle*cosine[-1]-cosine[-2])
    seq = [2*(1-c) for c in cosine]
    # x dlog((1-2cx+x^2)/(1-x)^2)/dx.
    for j in range(1, 41):
        v = sum(seq[j-i]*a for i, a in enumerate([1, -1-2*angle, 1+2*angle, -1]) if i <= j)
        require(v == (2*(1-angle) if j in (1, 2) else 0), 'comb derivative')
    plant('D06 shifted comb bounded trace', all(2**j*t <= 8 for j, t in enumerate(seq)))
    # k=1.. shifts for Chebyshev powers, central finite differences and signed Abel response.
    for k in range(2, 20):
        eps = Q(11, 13000)
        integ = k*(k-1)*(1+(-1)**k)*(eps*eps**(k-1)/(k-1)-eps**k/k)
        require(integ == eps**k+(-eps)**k and abs(integ) <= eps**2*k*(k-1)*eps**(k-2),
                'symmetric difference on monomials')
    def signed_choose(z, j):
        return math.prod(z-i for i in range(j))//math.factorial(j)
    require([signed_choose(z, j) for j in (4, 5) for z in (-1, 4)] == [1, 1, -1, 0],
            'Abel calibration')
    plant('D19 even derivative separates', signed_choose(-1, 4) < signed_choose(4, 4))
    grid = [-1]+[0]*1000
    excess = sum(max(0, -i) for i in grid)
    require(excess == 1, 'fixed pole remains')
    plant('D06 average threshold below 1/1000 certifies regular', not
          (Q(excess, len(grid)) < Q(1, 1000) and min(grid) < 0))
    # D05. The order-375 Sylow pairs by explicit multiplication.
    def heis(g, h):
        a, b, z, t = g
        c, d, w, u = h
        for _ in range(t):
            c, d = -d, c-d
        return ((a+c) % 5, (b+d) % 5, (z+w+3*(a*d-b*c)) % 5, (t+u) % 3)
    rotation = (0, 0, 0, 1)
    sylow = {heis(heis((a, b, 0, 0), rotation), (-a, -b, 0, 0))
             for a, b in itertools.product(range(5), repeat=2)}
    require(len(sylow) == 25, '375 orbit size')
    for r0 in sylow-{rotation}:
        orbit, seen = [(0, 0, 0, 0)], set()
        for a in orbit:
            for b in (rotation, r0):
                y = heis(a, b)
                if y not in seen:
                    orbit.append(y)
                    seen.add(y)
        require(len(seen) == 375, 'order-375 generation')
    triples = [p for p in itertools.combinations_with_replacement(range(6), 3)
               if sum(p) == 5 and 3*dot(p, p)-25 == 2]
    require(triples == [(1, 2, 2)] and tuple(5-2*x for x in triples[0]) == (3, 1, 1),
            'order-375 twist block')
    plant('D05 cyclic sum sufficient', sum((-3, 2, 2)) < 0 or dot((3, 1, 1), (-3, 2, 2)) >= 0)
    plant('D05 drop cubic extension twists', 2+8*3+4*(5*3) == 375+1-2*125)
    # Local factors of the virtual Euler counterexample including the bad prime.
    for p, ch in ((2, -1), (5, 0), (11, 1)):
        coeff = [1]+[1-ch]*32
        require(all(k*coeff[k] == sum((1-ch**i)*coeff[k-i] for i in range(1, k+1))
                    for k in range(1, 33)), 'positive logarithmic recurrence '+str(p))
    require(Q(7, 12)-Q(6, 10) == -Q(1, 60), 'chi5 s=4')
    plant('D05 drop conductor in s=4 proof', Q(7, 12) < -Q(1, 60))

    # D11. Primitive-height determinant identity, collision, and exponents.
    tests = 0
    for deg in range(2, 8):
        for b in range(1, 22):
            for a in range(1, 10):
                # Distinct projective conjugates simulated by y -> (ay+b)/(by-a).
                coords = [(a*i+b, b*i-a) for i in range(1, deg+1)]
                mat = [[x**(deg-1-j)*y**j for j in range(deg)] for x, y in coords]
                det = determinant(mat)
                prod = math.prod(x*w-y*z for (x, y), (z, w) in itertools.combinations(coords, 2))
                bound = 2**(deg*(deg-1))*math.prod(max(abs(x), abs(y)) for x, y in coords)**(2*deg-2)
                require(det and det*det == prod*prod <= bound, 'Vandermonde')
                tests += 1
    evidence['D11_determinants'] = tests
    # Ring of integers x+y*gamma with gamma^2=gamma-36, HNF membership via minor gcd.
    def ideal_mul(a, b):
        return [(x*z-36*y*w, x*w+y*z+y*w) for x, y in a for z, w in b]

    def ideal_eq(a, b):
        def norm(span):
            return math.gcd(*(x*w-y*z for (x, y), (z, w) in itertools.combinations(span, 2)))
        return norm(a) == norm(b) == norm(a+b) > 0

    def square(x):
        return ideal_mul(x, x)

    pp, qq, qc = [(2, 0), (0, 1)], [(3, 0), (0, 1)], [(3, 0), (1, -1)]
    ga = [(0, 1), (-36, 1)]
    require(143 == 11*13 and 3**4 < 143 and ideal_eq(ga, square(ideal_mul(pp, qq)))
            and ideal_eq(ideal_mul(ga, square(qc)), [(9*x, 9*y) for x, y in square(pp)]),
            'quadratic collision')
    require(143 > 4*6 and math.isqrt(6)**2 != 6, 'nonprincipal')
    plant('D11 forget conjugate', ideal_eq(ideal_mul(ga, square(qq)), [(9*x, 9*y) for x, y in square(pp)]))
    plant('D11 constant one injection', not ideal_eq(ga, square(ideal_mul(pp, qq))))
    for d, ell, g in itertools.product(range(2, 32), range(2, 33), range(12)):
        m = ell*(d-1)
        require((Q(m-1, 2*m) <= Q(1, g+1)) == ((m-1)*g <= m+1), 'EV plateau')
    plant('D11 omit d-1 cubic', Q(1, 2)-Q(1, 4) == Q(3, 8))
    plant('D11 A5 primitive exponent reaches 1/4', Q(1, 2)-Q(1, 16) <= Q(1, 4))
    require(Q(13, 144) < Q(2, 3)/6 and (Q(1, 13)+Q(1, 2))**2 < Q(1, 3) <
            (Q(1, 12)+Q(1, 2))**2, 'feedback endpoints')
    require(Q(1, 4)+Q(1, 6) == Q(5, 12) and Q(7, 8)*Q(7, 25)+Q(1, 200) == Q(1, 4)
            and Q(1, 2)+Q(1, 8) == Q(5, 8), 'PAIR S2 prices')
    require(2**15 < 6**6 and 3*512 > 4*80, 'PAIR degree-six height and slope')
    plant('D11 lose sextic tower square', Q(3*512, 8*60) > 4)
    plant('D11 use halved product', Q(3*256, 8*30) > 4)
    plant('D11 constant 16 per large prime at 251', 16**2 <= 251)
    plant('D11 conflate D5 pointwise and cumulative', (1+Q(2, 5))/2 == Q(1, 5))
    plant('D11 impose Malle index 2 on S4', 4-3 >= 2)

    # D04. Residues a=e(j/6n) and y=e(k/6). Check 1+a^n=y by exact reduction
    # modulo z^2-z+1 at z=e(1/6). Also test constant and trivial character lattices.
    mu = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    lines = 0
    for n in range(2, 501):
        sols = [(j, mu.index((x+1, y))) for j in range(6*n)
                for x, y in (mu[j % 6],) if (x+1, y) in mu]
        require(len(sols) == 2*n and Counter(k for j, k in sols) == {1: n, 5: n}, 'torsion lines')
        lines += len(sols)
        # Primitive normal to span(e1+n e2, e3, 2H-e2) in the given marking.
        a = [[0, 1, n, 0], [0, 0, 0, 1], [2, 0, -1, 0]]
        v = [(-1)**j*determinant([u[:j]+u[j+1:] for u in a]) for j in range(4)]
        require(v[0] in (-1, 1) and v == [v[0]*x for x in (1, -2*n, 2, 0)],
                'mixed Lie generator bound')
    evidence['D04_lines'] = lines
    plant('D04 only one branch', lines == sum(range(2, 501)))
    plant('D04 level 12 resolves', math.gcd(3, 12) != math.gcd(9, 12))
    plant('D04 level 24 resolves', math.gcd(3, 24) != math.gcd(9, 24))
    require(math.gcd(3, 36) != math.gcd(9, 36), 'level 36')
    plant('D04 replacing exact fibre by saturation', math.gcd(3, 36) == math.gcd(1, 36))
    plant('D04 ignore half translate', (-1)**1 == 1)
    plant('D04 degree one allows any mode with R=5', any(a-b == 11
          for a, b in itertools.product(range(-5, 6), repeat=2)))
    plant('D04 quotient by all centre preserves dim three', 4-1-3 == 3)
    # Exterior transport after a marked coordinate shear. Include rank-loss as an exclusion.
    for n in range(1, 31):
        a = [[1, n, 0], [0, 1, -n], [n, 0, 1], [0, 0, 1]]
        b = [[1, n+1], [2, 0], [0, n]]
        ab = [[dot(r, c) for c in zip(*b)] for r in a]
        source = [determinant([b[i], b[j]]) for i, j in itertools.combinations(range(3), 2)]
        for i, j in itertools.combinations(range(4), 2):
            coeff = [a[i][r]*a[j][t]-a[i][t]*a[j][r] for r, t in itertools.combinations(range(3), 2)]
            require(determinant([ab[i], ab[j]]) == dot(coeff, source) and
                    abs(dot(coeff, source)) <= 6*n*n*max(map(abs, source)), 'marked rank-two transport')
    plant('D04 rank-drop preserves nonzero rank-two image', determinant([[1, 0], [2, 0]]) != 0)
    evidence['mutations'] = killed
    return dict(killed=len(killed), survivors=survivors, **evidence)


def t3():
    """Exact finite checks for D07, D08, D09 and D12. All parameters are deterministic."""
    from collections import Counter, defaultdict
    from fractions import Fraction as F
    from itertools import combinations, product
    from math import comb, factorial, gcd, isqrt, lcm, prod
    from random import Random

    rng = Random(210712)
    hits = Counter()
    trials = {}
    killed = []
    survivors = []

    def check(key, ok):
        if not ok:
            raise ArithmeticError(key)
        hits[key] += 1

    def challenge(key, test, baseline, changed):
        if key in trials or changed == baseline or not test(baseline):
            raise ArithmeticError('invalid control: ' + key)
        trials[key] = True
        (survivors if test(changed) else killed).append(key)

    def factors(x):
        d = {}
        p = 2
        while p*p <= x:
            while x % p == 0:
                x //= p
                d[p] = d.get(p, 0) + 1
            p += 1
        if x > 1:
            d[x] = 1
        return d

    def dot(a, b):
        return sum(u*v for u, v in zip(a, b))

    def det(matrix):
        # Fraction-free Bareiss for integral input, exact rational pivots otherwise.
        a = [list(row) for row in matrix]
        sign = prev = 1
        for k in range(len(a)-1):
            pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
            if pivot is None:
                return 0
            if k != pivot:
                a[k], a[pivot] = a[pivot], a[k]
                sign *= -1
            for i in range(k+1, len(a)):
                for j in range(k+1, len(a)):
                    num = a[i][j]*a[k][k] - a[i][k]*a[k][j]
                    if isinstance(num, int) and isinstance(prev, int):
                        if num % prev:
                            raise ArithmeticError('inexact Bareiss division')
                        a[i][j] = num // prev
                    else:
                        a[i][j] = F(num, prev)
                a[i][k] = 0
            prev = a[k][k]
        return sign*a[-1][-1]

    def hensel(n, a, m, z):
        q = 3
        for _ in range(m+1):
            roots = [r for r in (z, z+q, z+2*q) if (pow(r, n, 3*q)-(a-2)*r+a) % (3*q) == 0]
            if len(roots) != 1:
                raise ArithmeticError('bad Hensel multiplicity')
            z, q = roots[0], q*3
        return z

    for n in (5, 11, 17, 23, 29):
        for m in range(1, 11):
            a = 2*3**m
            p = [1]+[0]*(n-2)+[2-a, a]
            dp = [c*(n-i) for i, c in enumerate(p[:-1])]
            syl = [[0]*i+row+[0]*(copies-1-i)
                   for row, copies in ((p, n-1), (dp, n)) for i in range(copies)]
            u, v = n**n*a**(n-1), (n-1)**(n-1)*(a-2)**n
            g = gcd(u, v)
            check('07.Sylvester', det(syl) == u-v and (u-v) % 3 and a % 4 == 2 and sum(p) == 3)
            z0, z1 = [hensel(n, a, m, z) for z in (0, 1)]
            check('07.contact', gcd(z0, 3**(m+1)) == 3**m and gcd(z1-1, 9) == 3)
            check('07.disc_cost', g <= 2**(n-1)*n**n and v*16**n >= g*a**n
                  and abs(u-v) <= (n*a)**n and F(7*n, 16)-1 >= F(n, 5))
    challenge('07.trinomial_sign', lambda s: 3125*54**4+s*256*52**5 == det(
        [[0]*i+p+[0]*(k-i-1) for p,k in (([1,0,0,0,-52,54],4),([5,0,0,0,-52],5)) for i in range(k)]), -1, 1)
    challenge('07.unramified_three', lambda n: all((pow(z, n, 3)-z) % 3 or
              (n*pow(z, n-1, 3)-1) % 3 for z in range(3)), 5, 7)
    challenge('07.two_norm_three_primes', lambda r: r == 2*3*3, 18, 6)
    challenge('07.contact_vs_height', lambda e: 2*3**3*3 == 18*3**e, 2, 1)
    challenge('07.gcd_cannot_drop_n', lambda bound: gcd(5**5*162**4, 4**4*160**5) <= bound,
              2**4 * 5**5, 2**4)
    for b in range(4, 40):
        exps = factors(factorial(b))
        for p, e in exps.items():
            l = (3*e+1)//2
            check('07.modulus', 2*(l-1) < 3*e <= 2*l)
            if p == 2:
                for n in (5, 11, 17):
                    check('07.ramified_two', max(0, n*l-3) == n*(l-1)+n-3)
            if p == 3:
                for m in range(1, 2*e+5):
                    # valuation contacts at 0, 1 and elsewhere above 3, in log 3 units.
                    for n in (5, 11):
                        direct = max(0, min([m]+([-2*m] if m <= e else []))+l-1) + l + (n-2)*(l-1)
                        correction = m if m > e else max(-2*m, 1-l)
                        check('07.active_chart', direct == n*(l-1)+1+correction)
    challenge('07.spread_rounding', lambda v: 2*v >= 3*3, 5, 4)
    challenge('07.omit_other_chart', lambda d: max(0,d+4-1) == 1, -2, 1)
    challenge('07.floor_n5', lambda c: F(7*5,16)-1 >= F(5,c), 5, 4)
    for g in range(2, 16):
        d = 2*g+1
        for a in (d+1, d+7, 2*d+11):
            coeff = [comb(d,i)*(-a)**(d-i) for i in range(d+1)]
            coeff[0] += 1
            check('07.Belyi_translation', max(map(abs,coeff)) == a**d-1
                  and sum(c*a**i for i,c in enumerate(coeff)) == 1 and 3*(d-1)-2*d == 2*g-2)
    challenge('07.ramification', lambda r: 3*5-r-2*5 == 2*2-2, 3, 2)
    challenge('07.translated_cut', lambda a: (a-17)**7+1 == 1, 17, 0)
    for m in range(2,18):
        coeff=[1]
        for j in range(1,m+1):
            A=2*3**j
            old=coeff
            coeff=[0]*(len(old)+5)
            for i,c in enumerate(old):
                coeff[i]+=A*c
                coeff[i+1]+=(2-A)*c
                coeff[i+5]+=c
        check('07.cut_price',len(coeff)==5*m+1 and coeff[0]==2**m*3**(m*(m+1)//2)
              and coeff[-1]==1)
    challenge('07.galois_cut',lambda deg:deg>=len(coeff)-1,5*m,m)
    for box in range(1,21):
        for v in range((3*box+1)//2,3*box+1):
            for lam in range(1,2*box+1):
                for mu in range(-3,lam+2):
                    cost=max(0,v+(min(-lam-mu,2*lam-mu) if lam<=box else 2*lam-mu))
                    expected=v+2*lam-mu-(min(3*lam,v+2*lam-mu) if lam<=box else 0)
                    check('07.arch_clipping', cost==expected)
    challenge('07.index_factor',lambda charge: prod(factors(5*3**2*7))**2 <=
              5*3**2*7 * charge, 5*7, 1)
    challenge('07.precision_boundary', lambda e: 5 > 3*(1+e), F(1,2), F(2,3))

    def projective(nums):
        nums = tuple(nums)
        den = lcm(*(a.denominator for a in nums))
        vals = [int(x*den) for x in nums]
        return max(map(abs,vals)) // gcd(*vals)

    def solve(coeff, rhs):
        aug = [list(map(F,row))+[F(v)] for row, v in zip(coeff,rhs)]
        for j in range(len(coeff)):
            i = next(i for i in range(j,len(coeff)) if aug[i][j])
            aug[i], aug[j] = aug[j], aug[i]
            s = aug[j][j]
            aug[j] = [v/s for v in aug[j]]
            for i in range(len(coeff)):
                if i != j:
                    aug[i] = [v-aug[i][j]*w for v,w in zip(aug[i],aug[j])]
        return tuple(row[-1] for row in aug)

    for r in range(2, 6):
        for k in range(1,r):
            for trial in range(16):
                rows = [tuple(rng.choice((1,2,3)) if i == j else 0 for j in range(r)) for i in range(r)]
                rows.append(tuple(rng.choice((-2,-1,1,2,3)) for j in range(r)))
                basis = [tuple(int(i==j) if j<k else rng.randint(-3,3) for j in range(r)) for i in range(k)]
                p = projective(det([[row[j] for j in J] for row in basis]) for J in combinations(range(r),k))
                rest = [tuple(dot(row,g) for g in basis) for row in rows]
                pivots = {}
                for I in combinations(range(r+1),k):
                    minor = det([rest[i] for i in I])
                    if minor:
                        pivots[I] = minor
                th = tuple(map(abs,pivots.values()))
                d = F(max(th)*lcm(*th), min(th)*gcd(*th))
                gamma = (k+1)*d
                a = projective(c for row in rows for c in row)
                u = len(th)
                check('08.determinant_price', d <= projective(th)**u <=
                      (factorial(k)*comb(r,k)*a**k*p)**comb(r+1,k))
                family = set(rows)
                for I in pivots:
                    for i in set(range(r+1))-set(I):
                        alpha = solve(tuple(zip(*(rest[j] for j in I))),rest[i])
                        resid = tuple(F(rows[i][v])-sum(c*rows[j][v] for j,c in zip(I,alpha)) for v in range(r))
                        family.add(resid)
                        orig = [rows[j] for j in I]+[rows[i]]+[rows[j] for j in range(r+1) if j not in I and i != j]
                        x = tuple(rng.randint(-8,8) for _ in range(r))
                        if not any(x):
                            x = (1,)*r
                        new = orig[:k]+[resid]+orig[k+1:]
                        check('08.pivot', all(dot(resid,b)==0 for b in basis)
                              and det(orig[:r]) == det(new[:r])
                              and all(abs(c)*min(th) <= max(th) and lcm(*th) % (gcd(*th)*c.denominator) == 0 for c in alpha))
                        # Earlier pivots have smaller weights. Test at infinity with Q=11.
                        def weighted(rows_):
                            return max(F(abs(dot(x,row)),11**j) for j,row in enumerate(rows_[:r]))
                        check('08.weight', weighted(new) <= gamma*weighted(orig))
                check('08.family', len(family) <= r+1+(r+1-k)*comb(r+1,k)
                      and projective(c for row in family for c in row) <= gamma*a)
    challenge('08.drop_finite_prices', lambda d: d >= 3*3, 9, 3)
    challenge('08.replace_joint_by_row', lambda a: 11**2 <= (2*a)**2, 11, 1)
    challenge('08.affine_max', lambda a: a >= projective([F(1,2),F(1,3),F(1,5)]), 15, 5)
    challenge('08.drop_triangle', lambda c: abs(-1-1) <= c*max(1,1), 2, 1)
    challenge('08.reverse_pivots', lambda weights: 3**weights[0] <= 2*3**weights[1], (0,2), (2,0))
    challenge('08.Q_endpoint', lambda q: F(1,q)<F(1,4), 5, 4)
    challenge('08.det_normalization', lambda delta: delta == abs(F(1,5))**2, F(1,25), F(1))
    for h in range(1, 15):
        for j in range(8):
            b = (16*6)**76*(h+1)**7*(j+1)**6*((h+1)*(j+1)).bit_length()**7
            e = 2**64*(j+1)**6*((h*(j+1)).bit_length()+1)**5
            check('08.Roth_budget', b>e)
    for a,b in [(a,b) for a in range(2,75) for b in range(a+1,120) if gcd(a,b)==1] + [(2**1800,3**1200)]:
        for c in (a+b,a+b+a*b):
            lhs = F(a*b*a*b,(a*b)**3) * F(1,(a*b)**2*c)
            check('08.B46', gcd(a*b,c)==1 and lhs == F(1,(a*b)**3*c) and lhs**2*(a*b)**7 <= 1)
    challenge('08.connected_mark', lambda c: c == dot((1,1,1),(5,7,35)),47,12)
    challenge('08.B46_coprime', lambda ab: gcd(*ab)==1, (21,22),(21,24))

    def cf(x):
        a,b = x.numerator,x.denominator
        ret = []
        p0,p1,q0,q1 = 0,1,1,0
        while b:
            d, r = divmod(a,b)
            p0,p1,q0,q1 = p1,p0+d*p1,q1,q0+d*q1
            ret.append((F(p1,q1), d))
            a,b = b,r
        return ret

    def lower_digit(x, y):
        seq = cf(x)
        return next((d for (p,_),(_,d) in zip(seq,seq[1:]) if p == y and p < x), None)

    for n in range(401):
        z = 1 << (4*n+30)
        q = 1 << (12*n+90)
        check('09.k_budget', z**3 == q and (z-1)**3+1 <= q and 50*64000*(n+3) > (4*n+30).bit_length())
    challenge('09.k_floor', lambda k: k**3 < 1<<90, (1<<30)-1, 1<<30)
    challenge('09.eta_role', lambda e: F(1,3)/(1+2*F(1,3)) == e, F(1,5), F(1,3))
    challenge('09.slope_saved', lambda eps: 1/(1-F(1,5)) == 1+eps, F(1,4), F(1,5))
    for B in range(2,24):
        for r in range(2,8):
            tensor = [B**i.bit_count() for i in range(1<<r)]
            check('09.kernel', tensor[0] == 1 and -B*tensor[0]+tensor[1]==0 and gcd(*tensor[1:])==B)
        v = (1-2*B,2)
        x = (1,0)
        for i in range(1,20):
            phi = (1,B+i-1)
            next_sigma = (1-(B+i)*(i+2),i+2)
            v = tuple(c*dot(phi,v) for c in next_sigma)
            x = (2*x[0]+x[1], x[0]+x[1])
            check('09.transport', v == next_sigma and x[0]>=1<<i)
    challenge('09.unweighted', lambda weights: dot(weights,(2,7,-3)) == 0, (16,7,27),(1,1,1))
    challenge('09.kernel_growth', lambda upper: x[0] <= upper, 3**19, 1)
    for T in range(90, 90001, 90):
        q = T**7
        p = q//3+T**6+T**4+1
        D = 9*q-25*p
        a,b,c = 9+108000*p*D,16+108000*(q-p)*D,25+108000*q*D
        check('09.addition', a+b == c and gcd(a,c)==1 and 0<D<q and c<108001*T**14)
        A,B,C = a//3,b//8,c//5
        check('09.valuations', a%27==9 and b%32==16 and c%125==25 and
              3*A+8*B==5*C and A+B-C==-900*D**2 and 0<A<C and 0<B<C)
        trip = [(F(1), F(1,3), T//9), (F(1,3), F(T//3+1,3*T), T//3),
                (F(5,3), F(T**3//3+T**2+1, 3*T**3//5),5*T//3)]
        for scale,rat,nxt in trip:
            err = scale*F(a,c)-rat
            Q = rat.denominator
            check('09.digits', lower_digit(scale*F(a,c),rat)==nxt-1
                  and 0 < nxt-1/(Q*Q*err) < F(1,Q))
        check('09.normalized', [y/w for w,y,_ in trip] ==
              [F(1,3), F(1,3)+F(1,T), F(1,3)+F(1,T)+F(1,T**3)])
    challenge('09.digit_off_by_one', lambda z: z==lower_digit(F(a,c),F(1,3)), T//9-1,T//9)
    challenge('09.first_error', lambda strict: (F(225,224)-1 < F(1,224) if strict else
              F(225,224)-1 <= F(1,224)), False, True)
    challenge('09.rescaling', lambda pair: lower_digit(*pair) is not None,
              (F(3,8),F(1,3)), (F(3,4),F(2,3)))
    challenge('09.real_largest_blocks', lambda blocks: sorted((p**k for p,k in factors(224*225).items()),
              reverse=True)[:3]==blocks,[32,25,9],[32,25,7])
    check('09.coincidence', all(lower_digit(F(225,224)*r,r)==l for r,l in
          [(1,224),(2,112),(F(2,3),37),(F(2,15),7)]))
    check('09.threshold_constants', 108001**3*90**42 < 16**90 and
          F(84,90) == F(14,15) and 16**15 == 4**15*(1<<30))

    def divisors(z):
        for d in range(1,isqrt(z)+1):
            if z%d==0:
                yield d
                if d*d!=z:
                    yield z//d

    def signed(a,b,c,A,B,C):
        x,y = a//A,b//B
        s = (-A*pow(B,-1,C))%C
        t,res = divmod(s*x-y,C)
        l = lower_digit(F(s,C),F(t,x))
        check('09.signed', res==0 and x*t>=0 and gcd(x,t)==1 and
              l is not None and l*x*y<=C<(l+2)*x*y)
        return x,y,s,t

    def nested(a,b,c,A,B,C):
        if A*B*C<=2*a*b:
            return
        x,y,s,t = signed(a,b,c,A,B,C)
        for al in divisors(A):
            for be in divisors(B):
                if 2*al*be*x*y>=C:
                    continue
                for ga in divisors(C):
                    w = al*be*ga
                    if w == 1 or 2*w*x*y>=C:
                        continue
                    xx,yy,ss,tt = signed(a,b,c,A//al,B//be,C//ga)
                    j,rem = divmod(al*ss-be*s,C//ga)
                    check('09.nested', rem==0 and xx==al*x and yy==be*y and
                          tt==be*ga*t+j*x and F(xx*yy,C//ga)==w*F(x*y,C)
                          and (al*F(tt,xx)-j)/(be*ga)==F(t,x))
                    if j and t and tt and al>1 and be>1 and ga>1:
                        check('09.nontrivial_translation', al*F(tt,xx)/(be*ga)!=F(t,x))
    rad = [1]*1001
    for p in range(2,len(rad)):
        if rad[p]==1:
            for i in range(p,len(rad),p):
                rad[i] *= p
    for c in range(3,len(rad)):
        for a in range(1,(c+1)//2):
            b=c-a
            if gcd(a,b)>1:
                continue
            nested(a,b,c,a//rad[a],b//rad[b],c//rad[c])
            if c<=160:
                nested(a,b,c,a,b,c)
    a,b,c = 2, 3**10*109, 23**5
    check('09.witness', a+b==c)
    x,y,s,t = signed(a,b,c,1,3**9,23**4)
    xx,yy,ss,tt = signed(a,b,c,1,3**8,23**3)
    check('09.excess_69', (x,y,s,t,xx,yy,ss,tt)==(2,327,140084,1,2,981,6574,1))
    challenge('09.drop_gamma', lambda w:(F(tt,xx)+34)/w==F(t,x),69,3)
    challenge('09.invert_weight', lambda w: F(xx*yy,23**3)==w*F(x*y,23**4),69,F(1,69))
    nested(a,b,c,1,3**9,23**4)
    nested(a,b,c,1,3**10,23**5)
    # Three selected prime powers: 2^5,7^2,3^4. Both marked signed errors are compelled.
    nested(32,49,81,32,49,81)
    nested(8,115,123,4,115,123)
    challenge('09.shift', lambda j: (2*F(3,4)-j)/15 == F(1,2), -6,0)

    def cube(primes):
        return [prod(p for j,p in enumerate(primes) if i>>j&1) for i in range(1<<len(primes))]

    def energy(P,h):
        A=cube(P)
        N=len(A)
        buckets=defaultdict(list)
        for side in product(A, repeat=h):
            buckets[sum(side)].append(side)
        E=sum(len(v)**2 for v in buckets.values())
        reps=Counter()
        for v in buckets.values():
            for left,right in product(v,repeat=2):
                if h==2 and left in (right,right[::-1]):
                    continue
                y=left+right
                g=gcd(*y)
                z=tuple(a//g for a in y)
                reps[z]+=1
        total=2*N*N-N if h==2 else 0
        for z,mult in reps.items():
            radz=lcm(*z)
            k=sum(radz%p==0 for p in P)
            check('12.height_lift', max(z)<=radz and prod(P)%radz==0 and mult==N>>k)
            total+=N>>k
        check('12.energy', total==E and
              len({prod(side) for side in product(A,repeat=h)})==(h+1)**len(P))
        return E,len(buckets),len(reps)

    for r in range(1,7):
        P=[2,3,5,7,11,13][:r]
        energy(P,2)
        if r<=4:
            energy(P,3)
        for x in product(cube(P), repeat=3):
            g=gcd(*x)
            check('12.unconstrained', all(prod(P)%(a//g)==0 for a in x))
    check('12.collision_seed',energy([3,5],2)==(32,9,4))
    P=[3,5]
    for p in (31, 937, 900001):
        check('12.lacunarity',p>2*prod(P) and factors(p)=={p:1})
        P.append(p)
        N=2**len(P)
        check('12.collision_growth',energy(P,2)==(2*N**2,N*N//2+N//4,4))
    AP=[2236133941+223092870*j for j in range(16)]
    check('12.AP_primes', all(factors(p)=={p:1} for p in AP))
    for blocks in [((0,5),(4,11),(1,2),(3,14)), ((0,4,5),(8,9,13),(1,2,6),(7,11,12))]:
        x,y,z,w=[prod(AP[i] for i in group) for group in blocks]
        check('12.AP_sums', x+y==z+w and gcd(x*y,z*w)==1)
    challenge('12.AP_raw', lambda total: total==8*(2**(16-8)+2**(16-12)),2176,16)
    challenge('12.repetitions', lambda h: len(list(product((1,2),repeat=2))) == h,4,2)
    x6=(1,2,11,-3,-5,-6)
    proper = [I for j in range(1,6) for I in combinations(x6,j) if sum(I)==0]
    challenge('12.omit_degenerate',lambda count: count==len(proper) and sum(x6)==0,2,0)

    def tree(S, i):
        if len(S)<2:
            return Counter({0:len(S)})
        high = [x for x in S if x>>i&1]
        low = [x for x in S if not (x>>i&1)]
        if not high or not low:
            return tree(high or low,i+1)
        return tree(high,i+1)+Counter({j+1:k for j,k in tree(low,i+1).items()})

    for r in range(1,13):
        S=range(1<<r)
        check('12.full_tree',tree(S,0)==Counter({i:comb(r,i) for i in range(r+1)}))
        check('12.prefix_tree',tree([(1<<i)-1 for i in range(r+1)],0)==Counter({0:1,1:r}) and
              tree([((1<<i)-1)<<(r-i) for i in range(r+1)],0)==Counter({i:1 for i in range(r+1)}))
        for k in range(1,r+1):
            check('12.layer',tree([x for x in S if x.bit_count()==k],0)==
                  Counter({j:comb(k+j-1,k-1) for j in range(r-k+1)}))
    for m in range(2,101):
        check('12.tree_cost',(2*m)**m < 2*(2*m-1)**m)
    for t in range(2,10):
        M,L=t*t,4*t
        p=next(a for a in range(2*M+1,4*M) if factors(a)=={a:1})
        A=[a*p**j for j in range(L) for a in range(1,M+1)]
        sums=Counter(a+b for a in A for b in A)
        check('12.fibers',len(sums)==L*(2*M-1)+comb(L,2)*M*M and
              sum(s*s for s in sums.values())==L*(2*M**3+M)//3+2*L*(L-1)*M*M)
    for h in range(16,257):
        check('12.ManyTerms',comb(2*h-1,h) < 4**h and 4**(2*h) <= h**h <
              2**(h*h) and h*h < 10**9*h**4+2)
    challenge('12.factorial_direction',lambda e: comb(31,16)**2 < 16**e,31,8)
    challenge('12.cutoff_vs_multiplier',lambda y: y>=16**16,2**256,1)
    challenge('12.h2_product', lambda c: c == len({x*y for x,y in product(cube([2,3,5]),repeat=2)}),
              3**3, 2**6)
    challenge('12.diagonal_overlap',lambda x:x+4==32,2*4**2-4,2*4**2)
    challenge('12.reduced_support',lambda cnt:cnt==sum(1 for bits in product((0,1),repeat=4)
              if bits.count(0)!=1 and 0 in bits and 1 in bits),10,12)
    challenge('12.unary_free',lambda c:c==tree([0,4],0), Counter({0:1,1:1}), Counter({2:1,3:1}))
    for t in range(2,61):
        x,y,z,u=t**3,-(t-1)**3,-3*t*(t-1),-1
        check('12.nonlinear_cut',x+y+z+u==0 and z**3+27*x*y*u==0 and
              all(a<0 for a in (y,z,u)) and max(x,-y,-z,-u)==t**3)
    return {'killed':len(killed), 'survivors':survivors, 'cases':sum(hits.values()),
            'tests':dict(hits), 'mutations':killed}


def main():
    if not __debug__:
        raise SystemExit("assertions are required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--state", type=Path)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.source_root:
        print(json.dumps(check_sources(args.source_root)), flush=True)
    if args.sources_only:
        if not args.source_root:
            parser.error("--sources-only requires --source-root")
        return

    if not args.state:
        parser.error("specify --state with a fresh path or --state PATH --resume")
    if not args.resume:
        args.state.mkdir(parents=True, exist_ok=False)
    elif not args.state.is_dir():
        parser.error("no existing state directory")
    digest = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    parts = {"cross": cross_checks, "T1": t1, "T2": t2, "T3": t3}
    results = {}

    def encode(v):
        return json.dumps(v, sort_keys=True, ensure_ascii=True, allow_nan=False).encode("ascii")

    def checked(v):
        if (not isinstance(v.get("killed"), int) or v["killed"] <= 0
                or v.get("survivors") != []):
            raise RuntimeError("mutation failure: " + str(v))

    def read_part(name):
        files = sorted(args.state.glob(name + ".*.json"))
        for file in files:
            raw = file.read_bytes()
            if not raw.endswith(b"\n"):
                # A truncated final record survives for inspection.
                continue
            rec = json.loads(raw)
            expect = hashlib.sha256(encode(rec["payload"])).hexdigest()
            if (expect != rec["digest"] or rec["payload"]["checker"] != digest
                    or rec["payload"]["name"] != name):
                raise ValueError("untrusted checkpoint: " + str(file))
            checked(rec["payload"]["result"])
            return rec["payload"]["result"]
        return None

    print(json.dumps({"checker": digest, "resume": args.resume}), flush=True)
    for name, run in parts.items():
        result = read_part(name) if args.resume else None
        resumed = result is not None
        if not resumed:
            result = json.loads(json.dumps(run(), allow_nan=False))
            checked(result)
            payload = {"checker": digest, "name": name, "result": result}
            rec = {"payload": payload, "digest": hashlib.sha256(encode(payload)).hexdigest()}
            i = 0
            while (args.state / f"{name}.{i}.json").exists():
                i += 1
            with (args.state / f"{name}.{i}.json").open("xb") as out:
                out.write(encode(rec) + b"\n")
                out.flush()
                os.fsync(out.fileno())
        results[name] = result
        print(json.dumps({"part": name, "resumed": resumed, "result": result}), flush=True)
    print(json.dumps({"completed": list(results), "killed": sum(v["killed"] for v in results.values()),
                      "survivors": [], "evidence_sha256": hashlib.sha256(encode(results)).hexdigest()}))


if __name__ == "__main__":
    main()
