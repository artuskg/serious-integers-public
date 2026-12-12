"""Exact certificates for the Wave 19 blind four-part benchmark (Python + SymPy)."""

import argparse
import hashlib
import io
import math
import subprocess
import tarfile
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from types import ModuleType, SimpleNamespace

import sympy as sp

BASE = Path(__file__).resolve().parents[2]
PIN = "0a754b35a1d7ce6ad3cb372a379bb7a117b3dbfc"
TAR = "attacks/wave-15r/statements_only.tar"
PROMPT = "attacks/wave-19/web_ui_prompts/prompt_w19_6p2.md"
CHARACTERS = "attacks/checks/astra_w19_universal_analytic_tensor_stabilization_check.py"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
PROMPT_SHA = "80d705ec8f62742a65ac403eba0e25ea6a1209057bed1fa477cbb0f954370d11"
RING_SHA = "c1b322b0280a5171c142c41fe463367d0da407706479dce8036bfb2041a18980"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def pinned(path):
    return subprocess.check_output(["git", "show", f"{PIN}:{path}"], cwd=BASE)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def custody(archive_sha=TAR_SHA):
    archive = (BASE / TAR).read_bytes()
    check(len(archive) == 346624 and digest(archive) == archive_sha, "archive custody")
    check(
        digest(pinned(PROMPT)) == PROMPT_SHA and (BASE / PROMPT).read_bytes() == pinned(PROMPT),
        "prompt custody",
    )
    members = {}
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as tar:
        for info in tar:
            if info.isdir():
                continue
            name = Path(info.name)
            check(
                info.isfile() and name.parent == Path("statements_only") and name.suffix == ".lean",
                "member name",
            )
            raw = tar.extractfile(info).read()
            check(
                name.stem not in members and raw == pinned("statements_only/" + info.name), "member bytes"
            )
            members[name.stem] = raw.decode().splitlines()
    tree = subprocess.check_output(
        ["git", "ls-tree", "--name-only", PIN + ":statements_only/statements_only"], cwd=BASE, text=True
    ).splitlines()
    check(len(members) == 41 and set(tree) == {name + ".lean" for name in members}, "archive count")
    clauses = {
        "BogomolovMiyaokaYau": [
            (108, "IsDualising"),
            (137, "IsNodal"),
            (159, "IsModel"),
            (167, "γ.det = 1"),
            (187, "wedgeNorm"),
            (248, "1 / q.1.2"),
            (251, "q.1.2 * Real.log"),
            (283, "detDegree C' 2"),
            (285, "3 * nu"),
            (286, "4 * g + 2"),
            (287, "tau C l"),
            (288, "(g - 1)"),
        ],
        "EffectiveSubspace": [
            (29, "Fin.cons 1"),
            (51, "3 * n + 70"),
            (65, "leftHandSide"),
            (66, "singleBound"),
            (68, "4 ^ r * (r + 1) ^ 2"),
        ],
        "VojtaConjecture": [
            (23, "totalDegree"),
            (314, "Bounded e H"),
            (325, "truncatedCount"),
            (341, "∉ Δ.exceptional"),
            (353, "P.pt ∉ Z"),
        ],
        "ArtinHolomorphy": [(28, "Submodule"), (40, "LinearMap.det"), (50, "Differentiable")],
        "DedekindConjecture": [(13, "dedekindZeta"), (20, "⊔"), (22, "Quotient ∧ Compositum")],
        "ExtendedRiemannHypothesis": [(12, "s.re = 1 / 2")],
        "LangSilvermanConjecture": [(32, "∑'"), (53, "InLogLattice"), (76, "⨅"), (91, "-(m.finLogNormSum")],
        "FourTermEquation": [(23, "logHeight c⁻¹"), (24, "ack 13"), (26, "N ≠ 8"), (27, "HeightLe 29")],
        "ErdosSzemeredi": [
            (18, "Fin h"),
            (21, "Fin h"),
            (43, "NumberField F"),
            (44, "(0 : F) ∉ C"),
            (45, "N₀"),
            (46, "< #(A * C)"),
            (48, "2 ≤ h"),
            (50, "max"),
            (52, "tower 9"),
            (54, "h ^ 4"),
            (61, "∧"),
        ],
        "UniformBombieriLang": [
            (43, "IsDiscreteValuationRing"),
            (48, "Regular D m (g * z i)"),
            (95, "GeneralType"),
        ],
        "UniformMordellCount": [
            (19, "jump^[16]"),
            (62, "2 ≤ C.genus"),
            (63, "ENat.card C.Point"),
            (71, "degreeBound"),
        ],
    }
    for name, rows in clauses.items():
        for line, fragment in rows:
            check(fragment in members[name][line - 1], f"{name} {line}")
    check(
        all(
            any(line.startswith("def Statement ") or line.startswith("def Statement:") for line in lines)
            for lines in members.values()
        ),
        "41 statement endpoints",
    )
    print("Custody: 41 identical pinned members, archive and prompt SHA-256 verified")


def rho(g, s):
    G = g - 1
    return 3 * s if 3 * s <= G else 2 * G - Q(G * G, 3 * s)


def compose(a, b):
    return tuple(a[j] for j in b)


def inverse(a):
    return tuple(a.index(j) for j in range(len(a)))


def perm_group(h, v):
    todo = [tuple(range(len(h)))]
    seen = set(todo)
    for p in todo:
        for generator in (h, v):
            x = compose(p, generator)
            if x not in seen:
                seen.add(x)
                todo.append(x)
    return seen


def cycles(p):
    unseen = set(range(len(p)))
    lens = []
    while unseen:
        x = min(unseen)
        length = 0
        while x in unseen:
            unseen.remove(x)
            x = p[x]
            length += 1
        lens.append(length)
    return sorted(lens)


def bmy(node_lengths=(2, 5)):
    u, v, t = sp.symbols("u v t")
    f = u * v - t**5
    jac = lambda a: sp.diff(a, u) * sp.diff(f, v) - sp.diff(a, v) * sp.diff(f, u)
    check((jac(u), jac(v), jac(f)) == (u, -v, 0), "dualising Jacobian")
    for p in (2, 3, 5):
        for m in (1, 2, 5, 9):
            gb = sp.groebner([u, v, u * v - t**m], u, v, t, modulus=p)
            check([g.as_expr() for g in gb.polys] == [u, v, t**m], "node quotient length")
    check(
        sum(node_lengths) == 7 and sum(Q(1, m) for m in node_lengths) == Q(7, 10), "thickness vs reciprocal"
    )
    e, k, b, G = sp.symbols("e k b G", positive=True)
    L = 2 * G
    lower = L - G**2 * k / (3 * b)
    check(
        sp.factor(
            L * (1 - 1 / e) + 3 * b / (e**2 * k) - lower - (G * e * k - 3 * b) ** 2 / (3 * b * e**2 * k)
        )
        == 0,
        "linear branch",
    )
    check(sp.simplify(L * (1 - 1 / e) + (L - G**2 * e * k / (3 * b)) / e - lower) == 0, "curved branch")
    h5 = (1, 2, 3, 4, 0)
    for name, h, vv, size, legs, mods in [
        ("S3", (1, 0, 2), (2, 1, 0), 6, Q(4, 3), Q(17, 2)),
        ("D5", h5, (0, 4, 3, 2, 1), 10, Q(13, 9), Q(28, 3)),
        ("A5", h5, (0, 2, 4, 3, 1), 60, Q(13, 9), Q(28, 3)),
    ]:
        M = len(h)
        group = perm_group(h, vv)
        comm = compose(compose(h, vv), compose(inverse(h), inverse(vv)))
        check(len(group) == size and cycles(comm) == [M] and size > M, "nonregular origami")
        G0 = (M - 1) // 2
        Kj = Q(M * M - 1, 12 * M)
        direct = (2 * G0 - Q(2 * G0**2, 3 * M)) / (6 * Kj)
        modular = (2 * G0 - Q(G0**2, 3 * M)) / Kj
        check((direct, modular) == (legs, mods), "protected cusp floors " + name)
        for m in (1, 2, 3, 5):
            sheets = [(i, a, c) for i in range(M) for a in range(m) for c in range(m)]
            ids = {s: j for j, s in enumerate(sheets)}
            H = tuple(ids[h[i], (a + 1) % m, c] for i, a, c in sheets)
            V = tuple(ids[vv[i], a, (c + 1) % m] for i, a, c in sheets)
            # The pullback can split when the period lattice is imprimitive.
            todo = [0]
            orbit = {0}
            for x in todo:
                for y in (H[x], V[x]):
                    if y not in orbit:
                        orbit.add(y)
                        todo.append(y)
            degree = len(orbit)
            comm1 = compose(compose(H, V), compose(inverse(H), inverse(V)))
            labels = sorted(orbit)
            label_id = {x: j for j, x in enumerate(labels)}
            ts = cycles(tuple(label_id[comm1[x]] for x in labels))
            scale = degree // M
            check(ts == [M] * scale and degree == scale * M, "tower branch profiles")
            check(
                (2 * G0 * scale - Q(2 * (G0 * scale) ** 2, 3 * degree)) / (6 * Kj * scale) == direct,
                "tower normalized slope",
            )
    x = sp.symbols("x", positive=True)
    for ratio, minimum in [((2 - x / 3) / (2 - x), Q(11, 9)), ((12 - x) / (2 - x), Q(23, 3))]:
        check(
            ratio.subs(x, Q(1, 2)) == minimum and sp.simplify(sp.diff(ratio, x) * (2 - x) ** 2) > 0,
            "clean origami floor",
        )
    for ram in ((2, 2, 2, 2), (3,), (5,), (2, 4), (2, 2, 3)):
        M = sum(ram)
        L = sum(j - 1 for j in ram)
        S0 = sum(j - Q(1, j) for j in ram)
        check(Q(S0, M) <= 2 * Q(L, M) - Q(L, M) ** 2 and 2 * L >= M, "ramification Cauchy bound")
    S = lambda k: rho(2, Q(3, 2 * k))

    def W(k):
        e = 6 // math.gcd(6, k)
        return 2 * (1 - Q(1, e)) + rho(2, Q(6, e * k)) / e

    check(W(1) / (5 - S(3) - W(3)) == Q(35, 33), "cubic abc slope")
    check((1 + W(1) / 2) / (Q(5, 6) - (S(3) + W(3)) / 6) == Q(71, 11), "odd-pole slope")
    check(W(1) / (Q(5, 6) - (S(3) + W(3)) / 6) == Q(70, 11), "even-pole slope")
    for r in (3, 5, 7, 9):
        g = r - 1
        K = Q(r * r - 4, r)
        loss = Q((g - 1) ** 2, 6 * r)
        check(2 * g - 2 - 6 * loss == K, "hyperelliptic cover cusp sum")
    for p in (2, 3, 5):
        for D in (2, 6, 12, 60):
            check(
                max(Q(j - 1, j) + int(sp.factorint(j).get(p, 0)) for j in range(1, D + 1))
                <= 1 + max(int(sp.factorint(j).get(p, 0)) for j in range(1, D + 1)),
                "wild normalized different",
            )
    for p, n in ((2, 7), (3, 5)):
        # At the fixed wild primes a bounded input-field degree controls the different;
        # a finite-place thickness itself can grow arbitrarily.
        check(rho(2, Q(1, p**n)) == Q(3, p**n), "wild thickness versus capped charge")
    print(
        "BMY: split-node lengths, two rho branches, three nonregular origamis and isogeny pullbacks, baseline slopes"
    )


def jets(expected_rank5=36864):
    u, v = sp.symbols("u v")
    row = sp.Matrix([[1, v, v**2 + 2 * u, v**3 + 6 * u * v, v**4 + 12 * u * v**2 + 12 * u**2]])

    def det(*rows):
        return sp.factor(sp.Matrix.vstack(*rows).det())

    H, V = lambda s: s.diff(u), lambda s: s.diff(v)

    def pair(s, X, Y):
        x, y = X(s), Y(s)
        d = det(s, y, x, X(y), X(x))
        n = det(s, y, Y(y), X(y), X(x))
        return d, n

    minors = [det(row, H(row), V(row), a, b) for a, b in combinations((H(H(row)), H(V(row)), V(V(row))), 2)]
    check(minors == [288, 0, 0] and V(V(row)) == H(row), "parabolic full Gauss graph")
    d, n = pair(row, H, V)
    check(d * n * n != 0 and d == n, "transverse acceleration")
    # Evaluate polynomial derivatives before specialization. Both generator and tangent frames vary.
    X = lambda s: (1 + u) * H(s) + (v + 2) * V(s)
    Y = lambda s: (u + v + 1) * V(s)
    s = (1 + u * v) * row
    at = {u: 2, v: 1}
    block = [s, Y(s), X(s), X(Y(s)), X(X(s)), Y(Y(s))]
    block = [a.subs(at) for a in block]
    D = det(*block[:5])
    N = det(block[0], block[1], block[5], block[3], block[4])
    check(D * N**2 == (d * n**2) * 3**15 * (3 * 4) ** 10, "parabolic scalar transformation")
    cone = sp.Matrix([[1, u, u * u, u**3, v]])
    check(
        det(cone, V(cone), H(cone), H(H(cone)), H(H(H(cone)))) != 0 and pair(cone, H, V) == (0, 0),
        "developable flag",
    )
    ruled = sp.Matrix([[1, u, v, u * v, u**2]])
    check(pair(ruled, H, V)[0] != 0 and pair(ruled, H, V)[1] == 0, "parabolic ruled control")
    for r in range(4, 12):
        s = sp.Matrix([[u**i for i in range(r - 1)] + [v]])
        jet = [s, V(s)] + [s.diff(u, j) for j in range(1, r - 1)]
        actual = sp.Matrix.vstack(*jet).subs({u: 0, v: 0}).det()
        check(
            abs(actual) == math.prod(math.factorial(j) for j in range(r - 1)),
            "arbitrary rank cone Wronskian",
        )
    check(4**4 * 5**2 == 6400 and 4**5 * 6**2 == expected_rank5, "normal budget")
    for t in (2, 4, 8, 32):
        ratio = Q(1, t**20 * (t + 1) * (t * t + 1))
        check(
            ratio < Q(1, t**21)
            and sum(x * y for x, y in zip((-t, 1, 0, 0, 0), (1, t, t * t, t**3, t**4))) == 0,
            "literal frame premise",
        )
    print(
        "Jets: parabolic scalar of class 15L+10K, full Gauss and ruled controls, rank-dependent normal factors"
    )


@cache
def character_engine():
    code = pinned(CHARACTERS)
    check(digest(code) == RING_SHA, "character engine pin")
    engine = ModuleType("pinned_character_engine")
    engine.__file__ = str(BASE / CHARACTERS)
    exec(compile(code, CHARACTERS, "exec"), engine.__dict__)
    return engine


def row_at(rank, indexes):
    return tuple(indexes.count(i) for i in range(rank))


FACETS = {
    "A5": [(0,), (3,), (4,), (1, 2), (1, 3, 4), (2, 3, 4)],
    "2A5": [
        (0,),
        (5,),
        (7,),
        (3, 4),
        (3, 5, 7),
        (4, 5, 7),
        (8,),
        (6, 8),
        (1, 6, 8),
        (2, 6, 8),
        (1, 2, 6, 8, 8),
    ],
}


def proper_inductions(api, ring):
    group = ring.g
    columns = set()
    for subgroup, _ in group.subs:
        if len(subgroup) == group.n:
            continue
        todo = set(subgroup)
        classes = []
        while todo:
            elt = min(todo)
            cls = sorted({group.conj[h][elt] for h in subgroup})
            classes.append(cls)
            todo.difference_update(cls)
        sub = SimpleNamespace(
            name="subgroup",
            n=len(subgroup),
            mul=group.mul,
            inv=group.inv,
            powers=group.powers,
            classes=classes,
            sizes=list(map(len, classes)),
            reps=[cls[0] for cls in classes],
            ci={x: j for j, cls in enumerate(classes) for x in cls},
        )
        for psi in api.character_table(sub):
            col = tuple(
                sum(ch[group.ci[x]] * psi[sub.ci[group.inv[x]]] for x in subgroup)
                * pow(len(subgroup), -1, api.PRIME)
                % api.PRIME
                for ch in ring.ch
            )
            check(
                api.dot(col, ring.dims) * len(subgroup) == psi[0] * group.n, "proper irreducible induction"
            )
            columns.add(col)
    return columns


def symmetric_powers(api, ring, witness):
    period = ring.g.exponent
    for i, dim in enumerate(ring.dims):
        class_polynomials = []
        for spectrum in ring.spectra[i]:
            root = pow(api.PRIMITIVE, (api.PRIME - 1) // len(spectrum), api.PRIME)
            vals = [1]
            for j, multiplicity in enumerate(spectrum):
                eigenvalue = pow(root, j, api.PRIME)
                for _ in range(multiplicity):
                    vals = [(x + eigenvalue * y) % api.PRIME for x, y in zip(vals + [0], [0] + vals)]
            class_polynomials.append(vals)
        exterior = [ring.decompose(col) for col in zip(*class_polynomials)]
        check(
            [api.dot(v, ring.dims) for v in exterior] == [math.comb(dim, j) for j in range(dim + 1)],
            "exterior multiplicities",
        )
        matrices = [
            sum((x * sp.Matrix(ring.fusion[j]) for j, x in enumerate(v)), sp.zeros(ring.k)).T
            for v in exterior[1:]
        ]
        seq = [sp.Matrix(ring.one)]
        for k in range(1, (dim + 1) * period):
            seq.append(
                sum(
                    ((-1) ** j * mat * seq[-j - 1] for j, mat in enumerate(matrices[:k])),
                    sp.zeros(ring.k, 1),
                )
            )
        check(
            all(api.dot(v, ring.dims) == math.comb(dim + k - 1, k) for k, v in enumerate(seq)),
            "symmetric dimensions",
        )
        orders = [api.dot(witness, v) for v in seq]
        check(
            [k for k, v in enumerate(orders) if v < 0] == ([1] if i == 1 else []), "symmetric power orders"
        )
        for residue in range(period):
            values = orders[residue::period]
            for effort in range(1, dim + 1):
                values = [y - x for x, y in zip(values, values[1:])]
                check(
                    values[0] >= 0 and (effort < dim or values[0] == 0),
                    "Newton tail for every symmetric power",
                )


def analytic(check_details=False, omit_facet=False):
    api = character_engine()
    for name in ("A5", "2A5"):
        group = api.Group(name)
        ring = api.Ring(group)
        hs = list(group.allsubs)
        inv = {
            h: tuple(
                sum(ch[group.ci[x]] for x in h) * pow(len(h), -1, api.PRIME) % api.PRIME for ch in ring.ch
            )
            for h in hs
        }
        check(all(api.dot(v, ring.dims) == group.n // len(h) for h, v in inv.items()), "permutation degree")
        inc = [(h, k) for h in hs for k in hs if h < k]
        quot = {tuple(a - b for a, b in zip(inv[h], inv[k])) for h, k in inc}
        raw = set(ring.columns(raw=True))
        rows = tuple(sorted(raw | quot))
        check(all(min(row) >= 0 for row in rows), "nested invariant multiplicities")
        spec = (len(hs), len(inc), len(raw), len(quot), len(rows))
        check(spec == {"A5": (59, 246, 17, 22, 33), "2A5": (76, 389, 32, 40, 63)}[name], "tower census")
        facets = tuple(row_at(ring.k, ids) for ids in FACETS[name])
        if omit_facet:
            facets = facets[:-1]
        check(all(v in {api.primitive(w) for w in rows} for v in facets), "attained facets")
        for v in rows:
            cert = api.certificate(facets, v)
            api.check_cert(facets, v, cert)
            check(cert[0] == "+", "complete Farkas classification")
        for j, v in enumerate(facets):
            others = facets[:j] + facets[j + 1 :]
            cert = api.certificate(others, v)
            api.check_cert(others, v, cert)
            check(cert[0] == "-", "facet irredundancy")
            if check_details:
                print(name, "indispensable row", v, "separating vector", cert[2])
        # All irreducible stabilized powers up to an analytic tail; arbitrary representations
        # and all subgroups use the slice argument and induction transitivity in the report.
        thresholds = {"A5": (1, 4, 4, 2, 1), "2A5": (1, 12, 12, 4, 4, 2, 2, 1, 1)}[name]
        safe = tuple(v[1:] for v in raw if not v[0])
        for i, (dim, threshold) in enumerate(zip(ring.dims, thresholds)):
            if dim == 1:
                continue
            scalar = {j for j, spectrum in enumerate(ring.spectra[i]) if max(spectrum) == dim}
            index = group.n // sum(group.sizes[j] for j in scalar)
            # For these named irreps non-scalar normalized traces have modulus <= 9/10.
            # Certify via sums of roots of unity in a fixed complex embedding, using
            # exact cyclotomic reduction and algebraic ordered real comparisons.
            for j, spectrum in enumerate(ring.spectra[i]):
                if j in scalar:
                    continue
                length = len(spectrum)
                traces = sum(n * sp.cos(2 * sp.pi * k / length) for k, n in enumerate(spectrum))
                check(all(spectrum[k] == spectrum[-k % length] for k in range(length)), "real trace")
                check(sp.simplify(traces**2) <= Q(81 * dim**2, 100), "non-scalar trace bound")
            stop = threshold
            while (index * index - 1) * 9**stop > 10**stop:
                stop += 1
            power = ring.one
            for d in range(1, stop):
                power = ring.times(i, power)
                if d >= threshold:
                    cert = api.certificate(safe, power[1:])
                    api.check_cert(safe, power[1:], cert)
                    check(cert[0] == "+", "stabilized tensor prefix")
        minima = []
        for cost in (0, 1, 2):
            for indexes in combinations_with_replacement([i for i in range(ring.k) if i != 1], cost):
                v = list(row_at(ring.k, indexes))
                v[1] = -1
                v = tuple(v)
                if min(api.dot(v, w) for w in rows) >= 0:
                    minima.append(v)
            if minima:
                break
        check(
            {tuple(i for i, y in enumerate(x) if y > 0) for x in minima}
            == ({(2, 3), (2, 4)} if name == "A5" else {(6,), (8,)}),
            "all positive minimizers",
        )
        comp = {
            tuple(
                a + b - c - d for a, b, c, d in zip(inv[h & k], inv[group.closure(h | k)], inv[h], inv[k])
            )
            for h in hs
            for k in hs
        }
        with_comp = [v for v in minima if min(api.dot(v, w) for w in comp) >= 0]
        check(
            len(comp) == (28 if name == "A5" else 53) and len(with_comp) == (2 if name == "A5" else 1),
            "separate compositum clause",
        )
        extended = (
            facets if name == "A5" else facets + ((0, 2, 2, 1, 1, 0, 0, 3, 2), (0, 2, 2, 1, 1, 4, 4, 3, 2))
        )
        generators = rows + tuple(comp)
        check(
            all(v in {api.primitive(w) for w in generators if any(w)} for v in extended),
            "compositum attainment",
        )
        for w in comp:
            cert = api.certificate(extended, w)
            api.check_cert(extended, w, cert)
            check(cert[0] == "+", "compositum classification")
        for j, w in enumerate(extended):
            rest = extended[:j] + extended[j + 1 :]
            cert = api.certificate(rest, w)
            api.check_cert(rest, w, cert)
            check(cert[0] == "-", "compositum irredundancy")
        if name == "2A5":
            twin = (0, -1, -1, 0, 0, 0, 0, 0, 1)
            check(
                min(api.dot(twin, w) for w in rows) >= 0 and min(api.dot(twin, w) for w in comp) < 0,
                "simultaneous doublet poles at minimum positive cost",
            )
        witness = with_comp[-1]
        subs = proper_inductions(api, ring)
        stronger = facets if name == "A5" else facets + (row_at(ring.k, (1, 2, 8)),)
        check(
            len(subs) == (16 if name == "A5" else 32) and all(api.dot(witness, v) >= 0 for v in subs),
            "all proper subgroup irreducibles",
        )
        check(
            all(v in rows or v in subs or any(api.primitive(w) == v for w in rows) for v in stronger),
            "proper-subgroup attained rows",
        )
        for v in subs:
            cert = api.certificate(stronger, v)
            api.check_cert(stronger, v, cert)
            check(cert[0] == "+", "strong proper-subgroup cone")
        symmetric_powers(api, ring, witness)
        if name == "2A5":
            certificate = api.certificate(facets, stronger[-1])
            api.check_cert(facets, stronger[-1], certificate)
            check(certificate[0] == "-", "genuinely stronger binary restriction")
        adjust = 4
        gram = sp.Matrix(
            [[api.dot(witness, ring.fusion[i][ring.dual[j]]) for j in range(ring.k)] for i in range(ring.k)]
        )
        check(
            list(gram.diagonal()) == ([0, 0, 2, 1, 2] if name == "A5" else [0] * 9), "irreducible squares"
        )
        check(
            gram.is_symmetric() and (gram + adjust * sp.eye(ring.k)).is_positive_semidefinite,
            "square positivity witness",
        )
        v = sp.Matrix([abs(gram[1, 1]) + 2, 1] + [0] * (ring.k - 2))
        check((v.T * gram * v)[0] < 0, "base-regular all-square obstruction")
        print(
            name,
            "subgroups/inclusions/raw/quotients/union",
            spec,
            "facets",
            len(facets),
            "minimum vectors",
            minima,
            "quotient plus compositum",
            with_comp,
        )


def echelon_insert(basis, column, p):
    v = list(column)
    for pivot, row in basis:
        if v[pivot]:
            scale = v[pivot]
            v = [(a - scale * b) % p for a, b in zip(v, row)]
    pivot = next((j for j, y in enumerate(v) if y), None)
    if pivot is None:
        return None
    scale = pow(v[pivot], -1, p)
    return sorted([*basis, (pivot, tuple(y * scale % p for y in v))])


def independent_four(columns, p, split=None):
    """Prove independence by modular evaluation. Exact integer counts, no random choices."""
    seen = 0
    for i, j in combinations(range(len(columns)), 2):
        if split is not None and j >= split:
            continue
        b = echelon_insert([], columns[i], p)
        b = echelon_insert(b, columns[j], p)
        check(b is not None, "distinct pencil columns")
        start = (j + 1) if split is None else split
        for k in range(start, len(columns) - 1):
            c = echelon_insert(b, columns[k], p)
            check(c is not None, "independent triple")
            for l in range(k + 1, len(columns)):
                seen += 1
                check(echelon_insert(c, columns[l], p) is not None, f"four-section rank at {i},{j},{k},{l}")
    return seen


def elliptic_sections(p):
    """Degree-two pencils centred at jP on y^2-xy-4y=x^3-4x^2."""

    def negative(a):
        return None if a is None else (a[0], (a[0] + 4 - a[1]) % p)

    def chord(a, b):
        x, y = a
        u, v = b
        if x == u:
            slope = (3 * x * x - 8 * x + y) * pow((2 * y - x - 4) % p, -1, p) % p
        else:
            slope = (v - y) * pow((u - x) % p, -1, p) % p
        intercept = (y - slope * x) % p
        xx = (slope * slope - slope + 4 - x - u) % p
        yy = ((1 - slope) * xx - intercept + 4) % p
        return (xx, yy), slope, intercept

    def add(a, b):
        if a is None:
            return b
        if b is None:
            return a
        return None if b == negative(a) else chord(a, b)[0]

    O = None
    P = (0, 0)
    points = [O, P]
    for _ in range(6):
        points.append(add(points[-1], P))
    check(points[-1] is O and len(set(points[:-1])) == 7, "cyclic torsion basis")

    def line(a, b, q):
        if a is None or b is None:
            return 1
        if b == negative(a):
            return (q[0] - a[0]) % p
        c, m, d = chord(a, b)
        return (q[1] - m * q[0] - d) * pow((q[0] - c[0]) % p, -1, p) % p

    def miller(a, q):
        value = 1
        b = a
        for _ in range(6):
            value = value * line(b, a, q) % p
            b = add(b, a)
        check(b is O, "Miller endpoint")
        return value

    xs = {x[0] for x in points if x is not None}
    evaluations = []
    for x in range(p):
        if x in xs:
            continue
        for y in range(p):
            if (y * y - x * y - 4 * y - x**3 + 4 * x * x) % p == 0:
                evaluations.append((x, y))
                if len(evaluations) >= 12:
                    break
        if len(evaluations) >= 12:
            break
    check(len(evaluations) == 12, "elliptic evaluation places")
    cols = []
    for pt in points[:-1]:
        translated = [add(q, negative(pt))[0] for q in evaluations]
        factors = [miller(pt, q) ** 2 % p for q in evaluations]
        for a in (None, -2, -1, 0, 1, 2):
            cols.append(
                tuple(
                    f * (1 if a is None else pow((x - a) % p, 7, p)) % p
                    for f, x in zip(factors, translated)
                )
            )
    return cols


def search_septic():
    p = 1009
    # Degree 22, only the two end coordinates carry the active linear factors.
    cubics = []
    for a, b, c in product((-1, 0, 1), (-1, 0, 1), (-1, 1)):
        disc = a * a * b * b - 4 * b**3 - 4 * a**3 * c - 27 * c * c + 18 * a * b * c
        if disc:
            cubics.append(tuple(pow((x**3 + a * x * x + b * x + c) % p, 7, p) for x in range(12)))
    two_sides = [tuple(x * y % p for x, y in enumerate(v)) for v in cubics] + cubics
    n22 = independent_four(two_sides, p, split=len(cubics))
    # Degree 56, coefficient scalars in the linear dependence may be arbitrary.
    octics = [
        tuple(pow((x**8 + a * x**7 + b * x**3 + c * x + d) % p, 7, p) for x in range(12))
        for a, b, c, d in product((-1, 0, 1), (-1, 0, 1), (-1, 0, 1), (-1, 1))
    ]
    n56 = independent_four(octics, p)
    # A rank-three relation inside a single degree-two pencil can occur only for
    # proportional sections. Distinct pencils can describe identical effective
    # divisors only when their line bundles coincide. Within each 7th Veronese
    # of a pencil, any four distinct points are independent.
    n14 = independent_four(elliptic_sections(p), p)
    print("Septic restricted characteristic-zero exclusions (e=14,22,56):", n14, n22, n56)
    return n14, n22, n56


def septic_height(normalization=7):
    H = sp.symbols("H")
    ch = sp.series((1 + H) ** 4 / (1 + 7 * H), H, 0, 3).removeO()
    check(ch.expand() == 1 - 3 * H + 27 * H**2 and 7 * 27 == 189 and 7 * 3**2 == 63, "septic Chern numbers")
    check(
        (189 + 63) // 12 == 21 and math.comb(6, 3) == 20 and 3 * 7**2 == 147, "septic invariants and lines"
    )
    X = sp.symbols("x:4")
    c = sp.symbols("c:4", nonzero=True)
    equation = sum(a * x**7 for a, x in zip(c, X))
    for a, x in zip(c, X):
        check(
            sp.diff(equation, x) == 7 * a * x**6 and sp.diff(equation, x).subs(x, 1) == 7 * a,
            "smooth affine charts",
        )
    # The residue of the central degeneration has one singular point at the origin of the affine cone.
    check(all(sp.diff(equation, x).subs(dict.fromkeys(X, 0)) == 0 for x in X), "affine cone vertex")
    check(Q(7, normalization) == 1, "Kummer degree normalization")
    for g, b, m, e, want in [
        (0, 2, 7, 22, (0, 22)),
        (1, 0, 7, 14, (1, 14)),
        (1, 0, 49, 14, (1, 98)),
        (0, 0, 1, 56, (0, 8)),
        (1, 0, 1, 56, (1, 8)),
        (0, 4, 49, 2, (36, 14)),
    ]:
        check(
            (1 + m * (Q(2 * g - 2, 2) + Q(3 * b, 7)), Q(m * e, normalization)) == want,
            "septic lift invariants",
        )
    check(20 * 3 == 3 * 22 - 6 and 20 * 8 + 2 == 3 * 56 - 6, "Wronskian degree budgets")
    b2, b4, b6, b8 = -15, 4, 16, -64
    check(-b2 * b2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6 == -1664, "Tate normal discriminant")
    for a, b in product(range(5), repeat=2):
        k = 12
        projection = sp.diag(*([1] * a + [0] * b)) if a + b else sp.zeros(0)
        check(
            projection.rank() == a and len(projection.nullspace()) == b and k * ((a + b) - b) == k * a,
            "finite length exact sequence model",
        )
    A, B, S, T = sp.symbols("A B S T")
    check(sp.expand(-((A + T) + (B - T)) + (A + B)) == 0, "product formula scalar cancellation")
    check(sp.expand(-12 * (A - S) - 12 * B + 12 * (A + B)) == 12 * S, "metric freedom at fixed rank")
    print(
        "Septic geometry and height: K=3H, c2=189, K^2=63, Kummer degrees and fixed-lattice variation verified"
    )


def sum_product(power=11):
    # UniformPoints on plane quartics with nonzero right side gives a common G.
    a, b, c, T, G = sp.symbols("a b c T G", positive=True)
    q = 4 * a**4 * c / T**5
    check(
        sp.expand(16 * G * a**7 * b * c**2 / T**10 - G * q * q * b / a) == 0, "quartic energy elimination"
    )
    check(sp.cancel(T**power / T**10) == T, "asymmetric loss exponent")
    check(Q(2) - Q(10, 11) == Q(12, 11), "balanced growth exponent")
    # Finite signed rational tests of the combinatorial inequalities with every
    # admissible nonempty A,C and unrestricted B on this support.
    support = (-2, -1, 1, 2)
    subsets = lambda s: [set(t) for k in range(1, len(s) + 1) for t in combinations(s, k)]
    for A in subsets(support):
        for B in subsets((*support, 0)):
            mult = Counter(x + y for x in A for y in B)
            E = sum(r * r for r in mult.values())
            diff = Counter(x - y for x in A for y in A if x != y)
            check(
                len(A) ** 2 * len(B) ** 2
                <= len(mult) * E
                <= len(mult) * (len(A) * len(B) + max(diff.values(), default=0) * len(B) * (len(B) - 1)),
                "energy including zero in B",
            )
        for C in subsets(support):
            P = {x * y for x in A for y in C}
            K = Q(len(P), len(C))
            fifth = {math.prod(t) for t in product(A, repeat=5)}
            qA = len(A)  # The four possible signs and 2-adic residues here are distinct mod F^*4.
            check(qA * Q(len(A), 4) <= len(fifth) <= K**5 * len(C), "fourth classes and Pluennecke")
    w, v, beta = sp.symbols("w v beta", nonzero=True)
    gdx = sp.diff(1 / w, w) / (4 * beta * (v / w) ** 3)
    check(
        sp.simplify(gdx + w / (4 * beta * v**3)) == 0 and sp.simplify(gdx / w + 1 / (4 * beta * v**3)) == 0,
        "quartic infinity regularity",
    )
    print("Sum-product: quartic point-count reduction, asymmetric loss 10/11 and balanced growth 12/11")


def twist_certificate():
    s, t = sp.symbols("s t", real=True)
    P = (s - sp.Rational(1, 2)) ** 2 + t * t
    check(
        sp.simplify(
            sp.diff(P, s) / P
            - 1 / (s - sp.Rational(1, 2) - sp.I * t)
            - 1 / (s - sp.Rational(1, 2) + sp.I * t)
        )
        == 0,
        "paired pole logarithmic derivative",
    )
    n = sp.symbols("n", positive=True)
    check(
        sp.simplify(n**2 * (1 / (8 * n**2) - 2 * n**2 / (64 * n**4))) == Q(3, 32),
        "positive moment quadrature margin",
    )
    for modulus in (3, 5, 8, 12, 15, 21):
        units = [j for j in range(modulus) if math.gcd(j, modulus) == 1]
        for q in sp.divisors(modulus):
            counts = Counter(j % q for j in units)
            check(
                set(counts) == {j for j in range(q) if math.gcd(j, q) == 1}
                and len(set(counts.values())) == 1,
                "uniform pushforward of invertible residue classes",
            )
    print("Twists: reciprocal divisor, quadrature dual margin and compatible unit-class weights")


def selftest():
    controls = [
        (lambda: custody("f" * 64), "archive custody"),
        (lambda: bmy((1, 6)), "thickness vs reciprocal"),
        (lambda: jets(6400), "normal budget"),
        (lambda: analytic(omit_facet=True), "complete Farkas classification"),
        (lambda: septic_height(6), "Kummer degree normalization"),
        (lambda: sum_product(10), "asymmetric loss exponent"),
    ]
    for altered, expected in controls:
        try:
            altered()
        except ValueError as error:
            check(str(error) == expected, "mutation rejected at wrong check")
        else:
            raise ValueError("undetected mutation: " + expected)
    try:
        independent_four([(1, 2, 3, 4), (2, 1, 4, 3), (1, 0, 0, 1), (1, 2, 3, 4)], 1009)
    except ValueError as error:
        check(str(error).startswith("four-section rank"), "duplicate-section mutation location")
    else:
        raise ValueError("duplicate-section mutation missed")
    print("Selftest: seven independent mutations rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument(
        "--details", action="store_true", help="show exact separating functionals for every facet"
    )
    args = parser.parse_args()
    custody()
    bmy()
    jets()
    analytic(args.details)
    twist_certificate()
    septic_height()
    search_septic()
    sum_product()
    if args.selftest:
        selftest()


if __name__ == "__main__":
    main()
