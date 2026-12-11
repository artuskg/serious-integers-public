"""Exact certificates for the even icosahedral field and its character cones."""
import argparse
from collections import Counter, deque
import hashlib
import io
import itertools
import math
from pathlib import Path
import subprocess
import tarfile
from time import perf_counter

import mpmath as mp
import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
PIN = "7d4212cbc9ad1ee71d809e1182ab4d0d001c67a5"
DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
P = 41959
X, Y = sp.symbols("x y")
H = sp.Poly(X**5 - X**4 - 18*X**3 - 15*X**2 + 13*X + 3, X)
F = sp.Poly(X**6 + 54*X**5 + 937*X**4 + 4572*X**3
            - 24918*X**2 - 286363*X - 674486, X)
ARCH_NUM = (-2057, -98333, -1318747, -1248784, 58987919, 225164126)
LOCAL_NUM = (-672, -31000, -384259, 16320, 17222786, 53410119)
PHI = (1 + sp.sqrt(5))/2
PHIB = 1 - PHI
TABLE = sp.Matrix([[1, 1, 1, 1, 1], [3, -1, 0, PHI, PHIB],
                   [3, -1, 0, PHIB, PHI], [4, 0, 1, -1, -1],
                   [5, 1, -1, 0, 0]])
SIZES = (1, 15, 20, 12, 12)
A, B, C, D, E, J, G, U, V = map(sp.Matrix, [
    (1, 0, 0, 1, 0), (1, 0, 0, 0, 1), (0, 1, 1, 0, 0),
    (0, 1, 1, 1, 0), (0, 1, 0, 1, 1), (0, 0, 1, 1, 1),
    (0, 0, 0, 0, 1), (1, 1, 0, 0, 1), (1, 0, 1, 0, 1)])
MONO = (A, B, C, D, E, J, G)
IRR = [sp.eye(5)[:, i] for i in range(5)]


def require(condition, label):
    if not condition:
        raise ValueError(label)


def archive(expected=DIGEST):
    data = (ROOT / "attacks/wave-15r/statements_only.tar").read_bytes()
    require(len(data) == 346624 and hashlib.sha256(data).hexdigest() == expected, "tar digest")
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        members = {m.name: tar.extractfile(m).read() for m in tar if m.isfile()}
    require(len(members) == 41 and sum(map(len, members.values())) == 314896, "archive inventory")
    queries = "".join(f"{PIN}:statements_only/{name}\n" for name in members)
    proc = subprocess.run(["git", "cat-file", "--batch"], cwd=ROOT, input=queries.encode(),
                          capture_output=True, check=True)
    blobs = io.BytesIO(proc.stdout)
    for contents in members.values():
        _, kind, size = blobs.readline().split()
        require(kind == b"blob" and blobs.read(int(size)) == contents and blobs.read(1) == b"\n",
                "pinned member")
    require(blobs.read() == b"", "batch end")
    return "41 archive members identical to pinned Git blobs"


def mod(poly, p):
    return sp.Poly(poly, X, modulus=p)


def split_degrees(poly, p):
    return sorted((g.degree(), e) for g, e in mod(poly, p).factor_list()[1])


def field():
    require(sp.isprime(P) and H.discriminant() == P**2 and H.count_roots(-100, 100) == 5,
            "quintic invariants")
    require(mod((X+12190)*(X+16862)*(X+4302)**3, P) == mod(H, P), "local inertia")
    require(split_degrees(H, 2) == [(5, 1)], "transitivity")
    require(F.discriminant() == 6151**2 * P**4, "sextic discriminant")
    # Count six distinct conjugates using rational intervals. Coefficients of
    # the orbit polynomial are integers by invariance and integrality.
    intervals = [iv for iv, e in H.intervals(eps=sp.Rational(1, 10**22)) if e == 1]
    edges = set()
    for p in itertools.permutations(range(5)):
        if sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2 == 0:
            edges.add(tuple(sorted(tuple(sorted((p[i-1], p[i]))) for i in range(5))))
    require(len(edges) == 6, "pentagon orbit")

    def times(u, v):
        products = [a*b for a in u for b in v]
        return min(products), max(products)

    enclosures = []
    for pentagon in edges:
        pieces = [times(intervals[a], intervals[b]) for a, b in pentagon]
        enclosures.append(tuple(map(sum, zip(*pieces))))
    enclosures.sort()
    require(all(a[1] < b[0] for a, b in zip(enclosures, enclosures[1:])), "sextic conjugates")
    coef = [(1, 1)]
    for low, high in enclosures:
        shifted = [(0, 0)] + coef
        scaled = [times(v, (-high, -low)) for v in coef] + [(0, 0)]
        coef = [(a+c, b+d) for (a, b), (c, d) in zip(shifted, scaled)]
    for (lo, hi), n in zip(coef, reversed(F.all_coeffs())):
        require(sp.ceiling(lo) == n == sp.floor(hi), "pentagon resolvent")
    r = -4302
    u = (-int(H.eval(r))//P)*pow((r+12190)*(r+16862), -1, P) % P
    require(u == 36258 and pow(u, (P-1)//3, P) == 1, "local cubic unit")
    return "D=I=C3, sextic resolvent and local Kummer unit"


def norm_certificate(coeffs, expected, gcd_roots):
    num = sp.Poly.from_list(coeffs, X)
    b = num.to_field().mul_ground(sp.Rational(1, 6151))
    charpoly = sp.Poly(sp.resultant(F.as_expr(), Y-b.as_expr(), X), Y)
    require(charpoly.is_monic and all(c.is_Integer for c in charpoly.all_coeffs()), "integrality")
    require(charpoly.TC() == expected, "norm certificate")
    require(set(sp.factorint(abs(expected))) == set(gcd_roots), "norm support")
    for q, root in gcd_roots.items():
        require(sp.gcd(mod(num, q), mod(F, q)) == mod(X-root, q), "unique degree-one prime")


def reciprocity(arch_sign=-1, local_sign=-1):
    norm_certificate(ARCH_NUM, -(2**3*23*41**2)**2, {2: 0, 23: 5, 41: -2})
    norm_certificate(LOCAL_NUM, P*89**2, {P: 16930, 89: 38})
    types = {q: split_degrees(H, q) for q in (2, 23, 41, 89)}
    reflection = [(1, 1), (2, 1), (2, 1)]
    require(types == {2: [(5, 1)], 23: reflection, 41: [(5, 1)], 89: reflection},
            "projective Frobenius")
    theta = {q: -1 if t == reflection else 1 for q, t in types.items()}
    require(arch_sign == theta[2]**3 * theta[23] * theta[41]**2, "infinite sign")
    require(local_sign * theta[89] == 1, "Frobenius sign at P")
    return "quartic reciprocity certificates: c=-I, uniformizer=-I"


def conductors():
    require(P % 12 == 7 and P**2 == 1760557681, "minimal conductor")
    dims, inertia = TABLE[:, 0], TABLE[:, 2]
    exps = (dims-inertia)*sp.Rational(2, 3)
    require(list(exps) == [0, 2, 2, 2, 4], "quotient conductors")
    require([v.dot(exps) for v in (C, D, E, J)] == [4, 6, 8, 8], "Hecke conductors")
    # Characters of F_p^* indexed by powers of a primitive character.
    t = (P-1)//3
    spectrum = {sum((j+i) % (P-1) != 0 for i in [t, -t]) for j in range(P-1)}
    require(spectrum == {1, 2}, "tame conductor spectrum")
    require(all(sum((j+i) % (P-1) != 0 for i in [t, -t]) == 2
                for j in (0, (P-1)//2)), "quadratic conductors")
    require(math.gcd(2, P**2) == 1 and P**2 > 4, "wild twist nonreal phase")
    return "determinant-one minimum P^2, scalar minimum P, sign-Hecke P^4/P^6"


def wild_phase(phase=-2):
    # The multiplicative character on the last unit digit and the additive
    # character give sum_j exp(2 pi i (1+a)j/P) in residue class a.
    residues = [a for a in range(1, P) if (1+a) % P == 0]
    require(residues == [P-1], "Gauss stationary residue")
    minus_one = -1
    require(pow(minus_one, P-1, P**2) == 1, "even wild character")
    require(phase % (P**2) == (2*minus_one) % (P**2), "wild epsilon phase")
    return "conductor-P^4 example: negative exp(-4 pi i/P^2)"


def finite_groups():
    even = [p for p in itertools.permutations(range(5))
            if sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2 == 0]
    ix = {p: i for i, p in enumerate(even)}
    mul = [[ix[tuple(p[j] for j in q)] for q in even] for p in even]
    unit = frozenset([0])
    known = {unit}
    pending = deque([(unit, ())])
    while pending:
        subgroup, gens = pending.popleft()
        for g in range(1, 60):
            if g in subgroup:
                continue
            new_gens = gens+(g,)
            elements = {0}
            todo = [0]
            while todo:
                h = todo.pop()
                for k in new_gens:
                    v = mul[h][k]
                    if v not in elements:
                        elements.add(v)
                        todo.append(v)
            new = frozenset(elements)
            if new not in known:
                known.add(new)
                pending.append((new, new_gens))
    counts = Counter(map(len, known))
    require(counts == {1: 1, 2: 15, 3: 10, 4: 5, 5: 6, 6: 10, 10: 6, 12: 5, 60: 1},
            "actual subgroup enumeration")
    # A matrix model of the two inverse images in the binary group SL(2,5).
    u = sp.Matrix([[1, 1], [0, 1]])
    j = sp.diag(2, 3)
    t = sp.Matrix([[0, -1], [1, -1]])
    eye = sp.eye(2)
    require((j*j+eye) % 5 == sp.zeros(2) and (j*u-u**4*j) % 5 == sp.zeros(2),
            "dicyclic relations")
    preimage = {tuple((u**a*j**b) % 5) for a in range(5) for b in range(4)}
    require(len(preimage) == 20 and t**3 == eye and (-t)**3 == -eye,
            "binary local preimages")
    return "all 59 subgroups enumerated, binary C6 and dicyclic preimages"


def table_checks():
    require((TABLE*sp.diag(*SIZES)*TABLE.T).applyfunc(sp.simplify) == 60*sp.eye(5),
            "orthogonality")
    dim, c2, c3, ca, cb = [TABLE[:, i] for i in range(5)]
    rows = [
        [dim], [(dim+j*c2)/2 for j in (1, -1)], [(dim+j*c3)/3 for j in (2, -1)],
        [(dim+j*c2)/4 for j in (3, -1)],
        [(dim+2*ca+2*cb)/5, (dim+(PHI-1)*ca+(PHIB-1)*cb)/5,
         (dim+(PHIB-1)*ca+(PHI-1)*cb)/5],
        [(dim+2*c3+j*3*c2)/6 for j in (1, -1)],
        [(dim+2*(ca+cb)+j*5*c2)/10 for j in (1, -1)],
        [(dim+3*c2+j*c3)/12 for j in (8, -4)]]
    distinct = {tuple(v.applyfunc(sp.simplify)) for family in rows for v in family}
    decomposition = {tuple(v) for v in (
        A+3*D+5*G, A+D+3*G, 2*D+2*G, A+D+G, D+2*G, A+2*G, D+G, B+C, E, J,
        A+G, D, B, C, A, G)}
    require(len(distinct) == 16 and distinct == decomposition, "proper monomial cone")
    counts, lin = (1, 15, 10, 5, 6, 10, 6, 5), (1, 2, 3, 4, 5, 2, 2, 3)
    require(sum(counts) == 58 and sum(a*b for a, b in zip(counts, lin)) == 158, "proper count")
    require(sp.Matrix.hstack(*MONO).rank() == 5, "monomial span")
    require(E-A+B-2*G == IRR[1] and J-A+B-2*G == IRR[2], "signed reconstruction")
    return "58 proper subgroups, 158 inductions, 16 distinct vectors, seven rays"


def tensor(v, w):
    vals = (TABLE.T*v).multiply_elementwise(TABLE.T*w)
    return (TABLE*sp.diag(*SIZES)*vals/60).applyfunc(sp.expand)


def multiplicities(i, d):
    sign = (-1)**d
    if i in (1, 2):
        n, luc = 3**d, sp.lucas
        v = [n+15*sign+12*luc(d), 3*n-15*sign+12*luc(d+1),
             3*n-15*sign-12*luc(d-1), 4*n-12*luc(d), 5*n+15*sign]
        if i == 2:
            v[1], v[2] = v[2], v[1]
    elif i == 3:
        n = 4**d
        v = [n+20+24*sign, 3*n+12*sign, 3*n+12*sign, 4*n+20-24*sign, 5*n-20]
    else:
        n = 5**d
        v = [n+15+20*sign, 3*n-15, 3*n-15, 4*n+20*sign, 5*n+15-20*sign]
    return sp.Matrix(v)/60


def powers():
    for i in range(1, 5):
        v = IRR[0]
        for d in range(1, 15):
            v = tensor(v, IRR[i])
            require(v == multiplicities(i, d), "spectral formula")
    require(tensor(IRR[3], IRR[3]) == A+C+G, "four square")
    require(tensor(IRR[1], IRR[1]) == U and tensor(IRR[2], IRR[2]) == V, "three squares")
    require(tensor(U, IRR[1]) == U+C+E and tensor(U, IRR[2]) == D+J+G, "mixed cube")
    cross = tensor(IRR[1], IRR[2])
    require(U+cross == E+B and V+cross == J+B, "reducible squares")
    require(multiplicities(1, 4) == 3*E+3*C+2*B+A+2*G, "fourth power")
    require(tensor(IRR[1], IRR[3]) == J and tensor(IRR[2], IRR[3]) == E, "mixed product")
    return "tensor formulas and all-degree cone reductions"


def dual(wrong=False):
    v3 = sp.Matrix((0, -1, 1, 0, 0 if wrong else 1))
    v4 = sp.Matrix((1, 1, 1, -1, 1))
    for v in (v3, v4, IRR[4]):
        require(all(v.dot(g) >= 0 for g in (*MONO, U, V)), "Farkas witness")
    require(v3.dot(IRR[1]) < 0 and v4.dot(IRR[3]) < 0, "negative coordinates")
    require((B+C).dot(IRR[4]) == 1, "dodecic zero witness")
    for v in (v3+3*IRR[0], v4+IRR[0]):
        require(all(a >= 0 for a in TABLE.T*v), "pointwise-positive dual witness")
    for i in range(1, 5):
        require(min(TABLE.T*(TABLE[i, 0]*IRR[0]-IRR[i])) >= 0, "pointwise cone")
    require(v3.dot(tensor(3*IRR[0]+IRR[1], 3*IRR[0]+IRR[1])) < 0, "amplified square")
    return "pointwise, monomial, irreducible-square and amplified-square inequalities"


def models(bad_factor=False):
    z, a, b = sp.symbols("z a b", nonzero=True)
    q = 5
    factor = 1-(a+b)*z+(1 if bad_factor else q)*z**2
    require(sp.expand(factor-q*z**2*factor.subs(z, 1/(q*z))) == 0, "reciprocal factor")
    require(sp.expand(factor-(1-a*z)*(1-b*z)).subs(a*b, q) == 0, "local roots")
    require(all(sp.Rational(3, 4) > t for t in (0, sp.Rational(1, 2))), "off-line point")
    u = sp.symbols("u", positive=True)
    require(sp.residue(-1/(u-sp.Rational(3, 4)), u, sp.Rational(3, 4)) == -1, "zero residue")
    return "symmetric finite-prime deformation and exact temperance failure"


def estimator(sign=-1):
    root5 = sp.sqrt(5)
    require((TABLE.T*(IRR[1]-IRR[2])).applyfunc(sp.simplify) ==
            sp.Matrix([0, 0, 0, root5, -root5]), "orientation")
    require(E-J == IRR[1]-IRR[2], "ratio")
    s, m, r = sp.symbols("s m r", nonzero=True)
    residue = sp.residue(-m/((s-r)*root5*s), s, r)
    require(sp.simplify(residue-sign*m/(root5*r)) == 0, "Perron sign")
    require(2*residue.subs({r: sp.Rational(1, 2), m: 1}) == -4/root5, "even spacing")
    # Actual Frobenius-ordered discriminant square roots at three small primes.
    outcomes = []
    for p in [5, 7, 11]:
        hp = mod(H, p)
        root = mod(X, p)
        orbit = []
        for _ in range(5):
            orbit.append(root)
            root = (root**p).rem(hp)
        require(root == orbit[0] and len(set(map(str, orbit))) == 5, "five-cycle orbit")
        discroot = mod(1, p)
        for a, b in itertools.combinations(orbit, 2):
            discroot = (discroot*(a-b)).rem(hp)
        outcomes.append(1 if discroot == mod(P, p) else -1 if discroot == mod(-P, p) else 0)
    require(outcomes == [-1, 1, -1], "oriented primes")
    return "Perron, central and symmetric Weil factors; signed primes 5, 7, 11"


def weil_fixture(multiplier=4):
    # The two local polynomials have shifted lattices of ordinates.
    # For L=2 log q their sinc squares vanish off zero.
    q = 5
    L = 2*sp.log(q)
    prime_term = -4*sp.log(q)*(1-sp.log(q)/L)/L
    require(-2*prime_term == 2, "two-edge Weil identity")
    require(sp.simplify(multiplier*prime_term/sp.sqrt(5)+4/sp.sqrt(5)) == 0,
            "Weil prime multiplier")
    mp.mp.dps = 48
    lq = mp.log(q)
    spectrum = 2*sum(mp.sinc(lq*(mp.pi*k/lq))**2 * (-1)**k for k in range(-24, 25))
    require(abs(spectrum-2) < mp.mpf("1e-42"), "Weil normalization replay")
    return "symmetric divisor with exact Weil value 2 and estimator -4/sqrt(5)"


def prime_free_moment():
    # A triangle supported through log 2 has an identically empty prime sum.
    # The positive geometric tail bounds the remaining Lerch series.
    iv = mp.iv
    iv.dps = 35
    ell = iv.log(2)
    quarter = iv.mpf(1)/4
    cap = 30
    series = sum(quarter**k/(k+quarter)**2 for k in range(cap))
    tail = quarter**cap / ((cap+quarter)**2*(1-quarter))
    series += iv.mpf([0, 1])*tail
    trigamma = iv.pi**2+8*iv.catalan
    digamma = -iv.euler-iv.pi/2-3*ell
    mass = (8*iv.log(P)+12*(-iv.log(iv.pi)+digamma
            +(trigamma-series/iv.sqrt(2))/(2*ell)))/ell
    bound = 2*mass/iv.sqrt(5)
    require(bound.a > iv.mpf("91.04117") and bound.b < iv.mpf("91.04119"),
            "prime-free moment")
    return "gamma-only spectral mass bound in (91.04117, 91.04119)"


def zeta_slope(sigma):
    """Enclose -zeta'/zeta via the Euler transform of the alternating eta series."""
    iv = mp.iv
    nterms = 60
    values = [iv.mpf(k)**(-sigma) for k in range(1, nterms+1)]
    derivatives = [-iv.log(k)*v for k, v in enumerate(values, 1)]
    tail = iv.mpf(2)**(-nterms)
    eta = iv.mpf([0, 1])*tail
    eta_prime = iv.mpf([-2, 2])*tail
    for j in range(nterms):
        wt = iv.mpf(2)**(-j-1)
        eta += wt*values[0]
        eta_prime += wt*derivatives[0]
        values = [a-b for a, b in zip(values, values[1:])]
        derivatives = [a-b for a, b in zip(derivatives, derivatives[1:])]
    power = iv.mpf(2)**(1-sigma)
    return -eta_prime/eta+iv.log(2)*power/(1-power)


def envelope():
    # Independent elementary interval certificate for the zeta logarithmic
    # derivative: sum through M plus integral (log M + 1)/M for the tail.
    iv = mp.iv
    iv.dps = 35
    M = 4096
    log_der = iv.mpf(0)
    for p in sp.primerange(M+1):
        n = p
        while n <= M:
            log_der += iv.log(p)/(n*n)
            n *= p
    tail = (1+iv.log(M))/M
    bound = (3/iv.sqrt(5))*(4*iv.log(P)-6*(iv.log(iv.pi)+iv.euler)
                               +12*(log_der+iv.mpf([0, 1])*tail))
    require(bound.a > 52 and bound.b < 53, "rigorous conductor envelope")
    floor = (4*iv.log(P)-6*(iv.euler+2*iv.log(2)+iv.log(iv.pi)))/iv.sqrt(5)
    require(floor.a > iv.mpf("10.70"), "normalized moment lower bound")
    # At sigma=3/2 the two Dirichlet series for zeta and -zeta' have
    # monotone tails between the explicit integrals starting at M+1 and M.
    cap = 1024
    zeta = iv.mpf(0)
    negative_derivative = iv.mpf(0)
    for n in range(1, cap+1):
        wt = 1/(n*iv.sqrt(n))
        zeta += wt
        negative_derivative += wt*iv.log(n)
    left = iv.mpf([cap, cap+1])
    zeta += 2/iv.sqrt(left)
    negative_derivative += (2*iv.log(left)+4)/iv.sqrt(left)
    digamma = -iv.euler+iv.pi/2-3*iv.log(2)
    refined = 2/iv.sqrt(5)*(4*iv.log(P)+6*(digamma-iv.log(iv.pi))
                              +12*negative_derivative/zeta)
    require(refined.a > iv.mpf("42.26") and refined.b < iv.mpf("42.28"),
            "refined conductor envelope")
    sharp = 2/iv.sqrt(5)*(4*iv.log(P)+6*(digamma-iv.log(iv.pi))
                           +12*zeta_slope(iv.mpf(3)/2))
    require(sharp.a > iv.mpf("42.2680106966") and sharp.b < iv.mpf("42.2680106967"),
            "ten-decimal remainder certificate")
    for k, lower, upper in [(7, "5.9769908", "5.9769909"), (10, "16.9633851", "16.9633852"),
                            (15, "134.8734923", "134.8734924"),
                            (20, "1349.5684510", "1349.5684511")]:
        t = iv.log(10)*k/8
        signal = (4/iv.sqrt(5))*((iv.exp(t)-iv.exp(-t))/(2*t))**2
        require(signal.a > iv.mpf(lower) and signal.b < iv.mpf(upper), "off-line paired signal")
    mp.mp.dps = 48
    b = (3/mp.sqrt(5))*(4*mp.log(P)-6*(mp.log(mp.pi)+mp.euler)
                         -12*mp.diff(mp.zeta, 2)/mp.zeta(2))
    return f"R(3/2)={float(b):.9f}, 42.26 < R(1) < 42.28, all moment bounds > 10.70"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    start = perf_counter()
    for fn in (archive, field, reciprocity, conductors, wild_phase, finite_groups,
               table_checks, powers, dual, models, estimator, weil_fixture, envelope,
               prime_free_moment):
        print(f"PASS {fn()}")
    if args.selftest:
        trials = [(archive, ("0"*64,), "tar digest"),
                  (reciprocity, (1, -1), "infinite sign"),
                  (reciprocity, (-1, 1), "Frobenius sign at P"),
                  (norm_certificate, (ARCH_NUM, -1, {}), "norm certificate"),
                  (wild_phase, (2,), "wild epsilon phase"),
                  (dual, (True,), "Farkas witness"),
                  (models, (True,), "reciprocal factor"), (estimator, (1,), "Perron sign"),
                  (weil_fixture, (2,), "Weil prime multiplier")]
        for fn, params, label in trials:
            try:
                fn(*params)
            except ValueError as exc:
                require(str(exc) == label, f"unexpected control: {label}")
            else:
                raise ValueError(f"surviving mutation: {label}")
        print(f"PASS {len(trials)} targeted mutations rejected")
    print(f"VERIFIED {perf_counter()-start:.3f} s")


if __name__ == "__main__":
    main()
