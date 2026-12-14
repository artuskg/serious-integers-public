#!/usr/bin/env python3
"""Wave 21 Brox sweep 2. Standard library, exact finite checks, no upstream code.

Run with Python -B in the SI tree. Optional --mirror PATH adds a read-only
git log/diff census of the frozen bare mirror. No checkout or fetch.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb, gcd, isqrt, prod
from pathlib import Path
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[2]
COUNTS = Counter()
MUTANTS = Counter()
LANE = ""


def check(ok, detail):
    if not ok:
        raise AssertionError((LANE, detail))
    COUNTS[LANE] += 1


def mutate(corrupt_ok, detail):
    if corrupt_ok:
        raise AssertionError(("surviving mutation", LANE, detail))
    MUTANTS[LANE] += 1


def digest(raw):
    return sha256(raw).hexdigest()


def archive():
    tar = ROOT / "attacks/wave-15r/statements_only.tar"
    folder = ROOT / "statements_only/statements_only"
    check(digest(tar.read_bytes()) == "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8", "tar")
    with tarfile.open(tar, "r:") as tf:
        members = [m for m in tf if not m.isdir()]
        check(len(members) == 41 and all(m.isfile() for m in members), "41 regular members")
        files = {m.name: tf.extractfile(m).read() for m in members}
    check(len(files) == 41 and set(files) == {"statements_only/" + p.name for p in folder.iterdir() if p.is_file() or p.suffix == '.lean'}, "paths")
    for name, raw in files.items():
        p = folder / Path(name).name
        check(p.is_file() and not p.is_symlink() and raw == p.read_bytes(), name)
    mutate(files["statements_only/SkolemPositivity.lean"] + b" " == (folder / "SkolemPositivity.lean").read_bytes(),
           "one extra byte")
    adapter = ROOT / "attacks/lean_direct/DirectArrow_Tier1_SkolemPositivity_Row31_v2.lean"
    ev = ROOT / "trusted_imports/openai_math_0a7d702b/ComparatorChallenges/EffectiveVojta.lean"
    check(digest(adapter.read_bytes()) == "f83b183c31012721f6856dead119ecdd62ed60f206a445d0e7bff3deeea3e8d5", "v2")
    check(digest(ev.read_bytes()) == "f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e", "EV")
    check("fromTrusted (charts : ArithmeticCharts) (tests : PhaseTests)" in adapter.read_text(), "both binders")
    check("∀ u (P : Problem) (α : P.K), P.Encoded α u →" in ev.read_text(), "partial domain")
    expected = ("singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| + "
                "∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x")
    clause = " ".join((folder / "EffectiveSubspace.lean").read_text().split())
    check(expected in clause, "singleBound scope")
    mutate(expected.replace("| + ∑", "|) + ∑").replace(")) <", ") <") in clause, "unscaled primes")
    mutate(expected.replace("<", "≤") in clause, "weak threshold")


# Parent, tip, counts and SHA-256 of raw blob/mode/path diff, without rename heuristics.
DELTAS = [
    ("M", "0de1eb34370c979fd11f9d58a76cc00c2c22576e", "47b4dfa66ea4ff19304bdda0d527523572f5788d",
     5, 32, "662293253f73bc819324b1df4f7a784b484adc62ddd2ca473f9fbc19b9e3536b"),
    ("29", "47b4dfa66ea4ff19304bdda0d527523572f5788d", "049018bb916873be5ccaf0b0480f6b9f4ed0afdc",
     13, 11, "888e78736482388ecd3351de866d66c9cbea0f0a45a266a370af09a996778659"),
    ("S6", "c62783876819e311faf8730f06d6e0cf69c45078", "052ec17e72e0bf67f0d9a36c23cf3a1867b56133",
     4, 4, "597fa6f5c2cab1b4226d9070f72550d1e9fb8507a4b615d5f924e82468b53ba1"),
    ("25", "feabebe2a32923657e3bd864d8918e83ca1c8757", "4d39ac0a589535681dd117daefca7a4d997e4a9c",
     1, 8, "0f3e44c7862dd1c1250a08b9c74d75867cbdff8b7db1ae204afcc5499047b6f4"),
    ("27", "feabebe2a32923657e3bd864d8918e83ca1c8757", "cddcb9bc282d7e141296f5f846d0efb9b2abfa6f",
     14, 13, "13ac369b86290edb6712ebc4b2af55764f2ca77f4410b6ce0b13f63144f51cef"),
    ("19", "fe71dd9a85feb4555cd7dfcdb8b4047f8706126f", "4ec0a090953c76ad3f5e1b2ccc6c543ccd936b1c",
     2, 16, "af21e6067e2d11208a59075c1b2476f93b6169c7a2ead90cdc63edcebeac4cf2"),
    ("23", "48dadc331fdf00e5157b0b936763bbcf6013807e", "2deb367864ff6528f152463d4a5607ea0c339c65",
     30, 123, "73a53e67d39d64e20f01688621dd5ac7a4a78d97001db878170e512394a09d89"),
    ("9", "3a87dff68e9fc4bae46e994df17c5521a24142a9", "0145dc1ce106ac583f2cb8e4a5a3babeafd64039",
     7, 14, "4078958e76f026c15cd19de4a508c7ce90b74894a13331188698be1b0224b943"),
    ("E", "65ef8d73a418d0bf1ed0e43fdadbabb6d37d2030", "68fb1b2791dfb84db3963228457ea4ae011ff9a3",
     6, 17, "02153c0e8ad0d17e81cec0d53f5ad0664f70317b98d779385cc89c86eae7e87b"),
    ("A", "67a65dfce3237340fb7c76946ab20baee8dfb576", "90b1031bc68bd6a997325c56457c421f8938c187",
     3, 32, "ad5a3b4cf4b7c2f4ca1e43e26fb6802176179e211aceb39f827d33f1c08f022d"),
    ("S4", "270534f7fbd422b7e55f006fb1e8a28285e9fc56", "63679bc25af7ac9bec56a34cf0945f17eefb551d",
     1, 9, "d505a7bfde22c126f5489bea1f7d06083c1331b284f0139588ae6ff4e08cb454"),
]
REFS = {
    "refs/heads/docs/conditional-lean-target-roadmap": "332c5a02ea1e1040e5e1b8bd0c2bb0e319962d57",
    "refs/heads/main": "47b4dfa66ea4ff19304bdda0d527523572f5788d",
    "refs/heads/research/F0-5c-C-additive-period-geometry": "0145dc1ce106ac583f2cb8e4a5a3babeafd64039",
    "refs/heads/research/F0-5c-E-relative-addition-geometry": "68fb1b2791dfb84db3963228457ea4ae011ff9a3",
    "refs/heads/research/F0-5c-F-unified-logarithmic-shtukas": "20a5fcbc9129d543831461940afce7990f11a1ed",
    "refs/heads/research/F0-5c-capacitary-leaves": "3c21ca74de239ac28a04db8a4fe868e2d6fb7e3c",
    "refs/heads/research/F0-5c-kummer-frobenius": "90b1031bc68bd6a997325c56457c421f8938c187",
    "refs/heads/research/F0-5c-positivity-strategies": "88400d0e95c3800d97d83afad546e4b0289fa3ad",
    "refs/heads/research/F0-7a-H-arithmetic-hodge-extension": "4ec0a090953c76ad3f5e1b2ccc6c543ccd936b1c",
    "refs/heads/research/independent-all-bottlenecks": "328e472550620b4750ca10b53ce7845e4556503f",
    "refs/heads/research/support-IR60-effective-towers": "4d39ac0a589535681dd117daefca7a4d997e4a9c",
    "refs/heads/research/support-IR77-transport": "63679bc25af7ac9bec56a34cf0945f17eefb551d",
    "refs/heads/research/support-S004-IR76": "8967e6f0b6a98127edb47d05a755b91979e27466",
    "refs/heads/research/support-S006-foundation-audit": "052ec17e72e0bf67f0d9a36c23cf3a1867b56133",
    "refs/heads/research/support-S007-skolem-audit": "049018bb916873be5ccaf0b0480f6b9f4ed0afdc",
    "refs/heads/research/support-alex-partial-results": "cddcb9bc282d7e141296f5f846d0efb9b2abfa6f",
    "refs/remotes/pr/1": "73645f7975f9049a41c6d362e1ae42d0a9de75da",
    "refs/remotes/pr/13": "20a5fcbc9129d543831461940afce7990f11a1ed",
    "refs/remotes/pr/15": "7f15a48ac6372f351d2fc8112b939946e5f1e98f",
    "refs/remotes/pr/16": "c06a6fd3198c96478decf0125c7729a87947c9e2",
    "refs/remotes/pr/19": "4ec0a090953c76ad3f5e1b2ccc6c543ccd936b1c",
    "refs/remotes/pr/21": "328e472550620b4750ca10b53ce7845e4556503f",
    "refs/remotes/pr/22": "a47b418da29840fdd2f058ee33a03018c8d219c2",
    "refs/remotes/pr/23": "2deb367864ff6528f152463d4a5607ea0c339c65",
    "refs/remotes/pr/25": "4d39ac0a589535681dd117daefca7a4d997e4a9c",
    "refs/remotes/pr/27": "cddcb9bc282d7e141296f5f846d0efb9b2abfa6f",
    "refs/remotes/pr/29": "049018bb916873be5ccaf0b0480f6b9f4ed0afdc",
    "refs/remotes/pr/3": "88400d0e95c3800d97d83afad546e4b0289fa3ad",
    "refs/remotes/pr/6": "0e01328cf3f0f08742fcdde703128b5bceb15966",
    "refs/remotes/pr/7": "f564a95ad3460328a04bc61ebcbfc3e8f02afc9f",
    "refs/remotes/pr/9": "0145dc1ce106ac583f2cb8e4a5a3babeafd64039",
}


def mirror_census(path):
    def git(kind, *args):
        if kind not in ("log", "diff"):
            raise ValueError(kind)
        return subprocess.check_output(["git", "-C", str(path), kind, *args])

    refs = {}
    for line in git("log", "--all", "--no-walk", "--decorate=full", "--format=%H %D").decode().splitlines():
        for ref in re.findall(r"refs/(?:heads|remotes)/[^, ]+", line):
            refs[ref] = line[:40]
    check(refs == REFS, "exact mirror inventory")
    commits, paths, tips = set(), set(), set()
    pairs = 0
    for label, a, b, n, f, expected in DELTAS:
        tips.add(b)
        revisions = set(git("log", "--format=%H", a+".."+b).decode().splitlines())
        check(len(revisions) == n and not commits.intersection(revisions), label+" log")
        commits.update(revisions)
        raw = git("diff", "--no-renames", "--raw", "--no-abbrev", "-z", a, b)
        check(digest(raw) == expected, label+" blobs, modes, paths")
        names = raw.split(b"\0")[1::2]
        check(len(names) == len(set(names)) == f, label+" tree")
        paths.update(names)
        pairs += len(names)
        if label == "23":
            check({int(s.split(b"/")[3]) for s in names if b"/rounds/" in s} == set(range(142,171)),
                  "round coverage")
            check(sum(s.endswith(b".lean") for s in names) == 56, "source only")
        print(label, n, f, expected)
    old = set(refs.values()) - tips
    old.update(a for key, a, *_ in DELTAS if key in ("M", "9", "19", "23", "A", "E"))
    # S4 was branched off an ancestor of the unchanged PR21.
    new = set(git("log", "--all", "--format=%H", "--not", *sorted(old)).decode().splitlines())
    check(new == commits and len(new) == 86, "no missed commits")
    check(len(paths) == 269 and pairs == 279, "distinct paths and ref-path pairs")
    mutate(REFS["refs/remotes/pr/6"] == REFS["refs/heads/research/F0-5c-kummer-frobenius"], "stale PR = branch")
    mutate(len(new) == sum(n for key, a, b, n, *_ in DELTAS if key != "A"), "ignore A48-50")


def factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def places(xs):
    return [0] + sorted({p for x in xs if x for t in (abs(x.numerator), x.denominator) for p in factors(t)})


def norm(x, p):
    if not p or not x:
        return abs(x)
    a, b = abs(x.numerator), x.denominator
    value = Q(1)
    while a % p == 0:
        a //= p
        value /= p
    while b % p == 0:
        b //= p
        value *= p
    return value


def det(A):
    if not A:
        return Q(1)
    return sum((-1)**i * x * det([row[:i] + row[i+1:] for row in A[1:]])
               for i, x in enumerate(A[0]))


def minor(A, rows, cols):
    return det([[A[i][j] for j in cols] for i in rows])


def subspace_and_frames():
    for r in (2, 3):
        for xs in product((Q(2,3), Q(-1,2), Q(1), Q(-3), Q(2)), repeat=r):
            z = xs + (-sum(xs),)
            if not z[-1]:
                continue
            lhs = full = base = Q(1)
            for p in places(z):
                mags = sorted(norm(t,p) for t in z)
                mx = max(norm(t,p) for t in xs)
                lhs *= prod(mags[:-1]) / mx**r
                full *= mags[-1]
                base *= mx
            check(lhs * full * base**r == 1 and lhs * base**(r+1) <= 1, "omission with denominators")
        rows = [[int(i == j) for i in range(r)] for j in range(r)] + [[-1]*r]
        for selection in combinations(rows, r):
            check(abs(det(selection)) == 1, "frame")
    mutate(Q(2,3)*Q(1,2)*Q(1,3) <= Q(1,27), "omit support of final term 5")
    matrices = [list(map(list, zip(z[:2], z[2:]))) for z in product((Q(-1), Q(0), Q(1,2), Q(2)), repeat=4)]
    matrices += [[[Q(1),Q(i),Q(1,3)], [Q(-1),Q(0),Q(2)], [Q(0),Q(3),Q(j)]]
                 for i,j in product(range(-2,3), repeat=2)]
    for a in matrices:
        d = det(a)
        if not d:
            continue
        n = len(a)
        S = set(range(n))
        inv = [[(-1)**(i+j)*minor(a, sorted(S-{j}), sorted(S-{i}))/d for j in range(n)] for i in range(n)]
        fw, bw = [], []
        for j in range(n+1):
            for I,J in product(combinations(range(n),j), repeat=2):
                x = minor(inv, I, J)
                y = minor(a, sorted(S-set(J)), sorted(S-set(I)))
                check(x*d == (-1)**(sum(I)+sum(J))*y, "complement including empty")
                fw.append(y)
                bw.append(x)
        u = v = Q(1)
        for p in places(fw+bw):
            f, b = (max(norm(x,p) for x in seq) for seq in (fw,bw))
            check(f == b*norm(d,p) and f >= 1 and b >= 1, "common local envelope")
            u *= f
            v *= b
        check(u == v, "product formula")
    shear = [[1,11],[0,1]]
    mutate(max(map(max,shear)) <= abs(det(shear)), "two full frames only")
    mutate(max(norm(Q(1,2),0),norm(Q(1,4),0)) >= 1, "omit empty chart")
    mutate(det([[3,0],[0,3]]) <= 3, "omit full minor")


def skolem():
    check((126-1)**2 == (26-1)**3 and 26*126 % 5 != 0, "interior cusp")
    mutate(26 % 5 == 0, "interior contact charged to n")
    for m in range(1,20):
        check(Q(1,2)**m < Q(3,4)**m, "G2 needs local unit")
    mutate(Q(1,2)**8 >= Q(3,4)**8, "drop local unit")
    # Independent integer recurrence of the repeated-root example.
    coeff = [1]
    for f in ([-5,1], [25,-6,1])*2:
        coeff = [sum(coeff[j]*f[i-j] for j in range(len(coeff)) if 0 <= i-j < len(f))
                 for i in range(len(f)+len(coeff)-1)]
    seq = []
    x, y = 1, 0
    for m in range(81):
        seq.append(m*(5**m-x)-5**m)
        check(x*x+y*y == 25**m and 5**m >= x, "nonnegative leading part")
        if m >= 6:
            check(sum(a*b for a,b in zip(coeff, seq[-7:])) == 0, "order six")
        x,y = 3*x-4*y,4*x+3*y
    mutate(all(t >= 0 for t in seq[2:]), "plain lead sign")
    # t=1 tests boundary 7, not a numerical substitute for irrational recurrence.
    def negative(A,B,E):
        return E < 0 or (E == 0 and 7*A <= B)
    for A in (1,2,5):
        check(negative(A,0,-1) and negative(A,7*A,0) and not negative(A,7*A-1,0), "circle split")
        mutate(negative(A,7*A,0) == (7*A > 7*A), "exclude equality")
        for B,E in product(range(9), range(1,4)):
            k = (B*B + 2*A*E-1)//(2*A*E)
            for a in range(-16,17):
                c,s = Q(1-a*a,1+a*a), Q(2*a,1+a*a)
                check(A*k*(1-c)-B*s+E >= 0, "stable circle")
    mutate({(-1)**j for j in range(8)} == {1}, "saturate phase relations")
    mutate((-2)**2 != 2**2, "keep colliding powered roots")
    # Height after allowing a slow negative power.
    for n in range(1,12):
        check(2**n * n**2 >= 2**n and Q(2**n,n**2).numerator*n**2 >= 2**n, "height lower bound")


def lattice():
    # Path shortening for relations. Test short relations using a smaller, actual point count.
    for x,y in ((Q(2), Q(-4)), (Q(-1), Q(-1)), (Q(1,3), Q(3)), (Q(2,3), Q(-8,27))):
        def height(z):
            return max(abs(z.numerator), z.denominator)
        M = height(x)*height(y)
        for a,b in product(range(-18,19), repeat=2):
            h = max(abs(a),abs(b))
            if not h or x**a*y**b != 1:
                continue
            seen = {}
            for k in range(h+1):
                i,j = ((2*k*t+h)//(2*h) for t in (a,b))
                z = x**i*y**j
                check(height(z)**2 <= M, "relation path height")
                if z in seen:
                    l,s,t = seen[z]
                    check(max(abs(a-i+s),abs(b-j+t)) < h and max(abs(i-s),abs(j-t)) <= k-l,
                          "two shorter parts or full path")
                    break
                seen[z] = k,i,j
    mutate(Q(2)**(-2)*(-4) == 1, "saturation loses sign")

    # Real quadratic Q(sqrt(2)), I=(t), with unequal radii 2L,L.
    # Compare a+b sqrt(2) to rational bounds entirely by sign and squaring.
    def nonnegative(a,b):
        if b < 0:
            return a >= 0 and a*a >= 2*b*b
        return a >= 0 or 2*b*b >= a*a

    def inside(a,b,L):
        return all(nonnegative(scale*L+sg*a, sg*sign*b)
                   for scale,sign in ((2,1),(1,-1)) for sg in (1,-1))
    for t in (Q(1), Q(1,2), Q(2)):
        L = 16
        R = (2*L,L)
        # (1,sqrt(2))*t, rd=sqrt(8), R_geo=sqrt(2)*L. New coordinate bounds (4t,2t).
        for a,b in ((t,0), (0,t)):
            check(inside(a,b,2*t), "anisotropic complementary basis")
        # Old rho=4 sqrt(2)t/L, upper bound for rho using sqrt(2)<3/2.
        # Use the improved rho=2t/L (strict enough for nontrivial strip counts).
        rho = 2*t/L
        W = int(2*L/t)
        points = [(i*t,j*t) for i,j in product(range(-W,W+1), repeat=2) if inside(i*t,j*t,L)]
        for u in (Q(0),Q(1,32),Q(1,8),Q(3,4),Q(1)):
            missing = sum(not inside(i,j,L*(1-u)) for i,j in points)
            check(Q(missing,len(points)) <= min(1,2*(u+2*rho)), "full O_L ideal strip")
        for a,b in product((Q(1,4),Q(2,3),Q(4,5)), repeat=2):
            mean = [0,0]
            for i,j in product(range(2),repeat=2):
                w = (a if i else 1-a)*(b if j else 1-b)
                mean[0] += w*i*t
                mean[1] += w*j*t
                check(inside((a-i)*t,(b-j)*t,4*t), "random round both embeddings")
            check(mean == [a*t,b*t], "exact expectation")
            check(inside((a-round(a))*t,(b-round(b))*t,2*t), "nearest")
    # Gaussian I=(1+i)/2. rd=2, N(I)=1/2, (2/pi)>7/11. Real rank two.
    gaussian = [(Q(1,2), Q(1,2)), (Q(-1,2), Q(1,2))]
    check(det(gaussian) == Q(1,2), "Gaussian covolume")
    check(all(x*x+y*y <= (2*Q(7,11))**2/2 for x,y in gaussian), "complex pair counted twice")
    for k in (8,16,24):
        pts = [(i,j) for i,j in product(range(-2*k,2*k+1),repeat=2) if i*i+j*j <= 2*k*k]
        check(Q(sum(16*(i*i+j*j) > 2*(3*k)**2 for i,j in pts),len(pts)) <=
              2*(Q(1,4)+Q(2,k)), "Gaussian disk, rho <= 1/k")
    # Integral power bases in Q(2^(1/d)), d=2,3 and 4 (index one by Eisenstein at 2).
    for d in (2,3,4):
        disc = d**d*2**(d-1)
        check(2**(d-1) <= disc, "power basis house bound after taking dth powers")
        for a in range(1,d+1):
            check({(i+j)%d for i in range(a) for j in range(d+1-a)} == set(range(d)), "span products")
        mutate({(i+j)%d for i in range(1) for j in range(d-1)} == set(range(d)), "drop complementary +1")
        for N in (2,6,10,30):
            # m=1+(N/2)*theta, theta^d=2, residues 1 at all p|N incl ramified 2.
            shifts = [d*(N//2)*(2*d if i==d-1 else 0) for i in range(d)]
            check(any(shifts) and all(x % N == 0 for x in shifts), "trace difference")
            check((N//2)**d * 2 * d**(2*d)*disc >= N**d, "trace lower bound centered at 1")
    for d in range(1,257):
        m = d//2+1
        check(d <= 2*(d-m+1) and 2*m > d, "middle minimum")
        for i in range(5):
            rho,u = Q(i,10),Q(1,7)
            check(1-((1-u-rho)/(1+rho))**d <= min(1,d*(u+2*rho)), "strip volume")
    mutate(2*(4//2) > 4, "floor alone")
    mutate(Q(1,3) == 1, "normalize trace of single distinguished lift")
    mutate(3-1-2 > 0, "accept equality in chunk hypothesis")


def widths():
    # All subspaces of F_2^4 by adjoining vectors and closing under addition.
    S = {frozenset([0])}
    for x in range(1,16):
        S |= {U | {z ^ x for z in U} for U in S}
    check(len(S) == 67, "Gaussian binomial sum")
    def dim(space):
        return len(space).bit_length()-1
    for theta in ((0,0,1,3),(0,1,2,3),(1,1,1,1)):
        widths = {}
        for U in S:
            weights = [sum(theta[j] for j in sel) for sel in combinations(range(4),dim(U))
                       if len({z & sum(1<<j for j in sel) for z in U}) == len(U)]
            widths[U] = max(weights)-min(weights)
        for K in S:
            def k(i,j):
                mask = sum(1<<a for a in range(i,j+1))
                return dim({z for z in K if z & mask == z})
            ws = []
            for i in range(4):
                for j in range(i,4):
                    n = k(i,j)-k(i+1,j)-k(i,j-1)+k(i+1,j-1)
                    check(0 <= n <= 1, "interval complement")
                    ws += [theta[j]-theta[i]]*n
            check(len(ws) == dim(K) and sum(ws) == widths[K], "Plucker")
            for r in range(dim(K)+1):
                check(min(widths[U] for U in S if U <= K and dim(U)==r) == sum(sorted(ws)[:r]),
                      "minimum width")
            for c in (1,2,4):
                endpoints = sorted(set(theta) | {z-c for z in theta})
                value = 0
                for l,h in zip(endpoints,endpoints[1:]):
                    idx = [j for j,t in enumerate(theta) if 2*t >= l+h and 2*t <= l+h+2*c]
                    value += (h-l)*k(min(idx),max(idx)) if idx else 0
                check(value == sum(max(0,c-w) for w in ws), "interval integral")
    # d=3, c=2, alpha=beta=3, gaps=1.5. Singletons pass, adjacent repeats fail.
    def stable(lam):
        gaps = [Q(3,2),Q(3,2)]
        return sum(max(0,2-g) for g in gaps) <= 3 and sum(gaps) >= 2 and all(
            sum(gaps[i:j]) >= 2 for i,j in combinations(range(3),2) if lam[i]==lam[j])
    check(stable((1,2,1)), "nonadjacent repeat")
    mutate(stable((1,1,2)), "treat repeated rows as distinct")
    # For the line (1,1), sum of character widths is just the spread.
    def width(t):
        return max(t)-min(t)
    mutate(width((0,Q(1,3))) == width((0,Q(4,3))), "shift one character by an integer for free")


def transport():
    # Exact optimization on square shifted costs, including the empty chain.
    for ell in range(5):
        for roots in product((1,2,5,17), repeat=ell):
            S = 3+sum(roots)
            apertures = [(Q(1,1+ell)+Q(t,S))/4 for t in roots]
            check(sum(apertures) <= Q(1,2) and all(a>=Q(1,4*(1+ell)) for a in apertures),
                  "normalized floor")
            check(sum(t*t/a for t,a in zip(roots,apertures)) <= 4*S*S, "adaptive cost")
    mutate(sum([Q(1,4)]*5) <= Q(1,2), "forget length in floor")
    # Hermite digit extraction over F_p. Shifting before/after picking exponent P-1 mod P.
    for p,P in ((2,4),(3,3),(5,5)):
        for n in range(4*P):
            for x,j in product(range(p),range(4)):
                a,b = divmod(n,P)
                l = (j+1)*P-1
                lhs = comb(n,l)*x**(n-l) if n>=l else 0
                rhs = comb(a,j)*x**(a-j) if b == P-1 and a>=j else 0
                check((lhs-rhs)%p==0, "shift over prime field")
    mutate((1+1)**3 == 1**3+1**3, "ignore Witt carry over integers")
    mutate(2*2 >= 2*1*2+2, "old IR79a cutoff")
    # Horizontal UT3 family b=X, a=X^r-2, c=X^(r+1)/(r+1)-2X.
    for r in (2,3,5,7):
        for t in range(6):
            check((r+1)*Q(1,r+1)*t**r-2 == t**r-2, "dc=a db")
        check(2*Q(1,r+1)-2 == -Q(2*r,r+1), "nonbase pure corner at degree r+1")
    # In Q[X]/(X^3-2), h(X)=X^4/4-2X reduces to -3X/2.
    h = [Q(0),Q(-2),Q(0),Q(0),Q(1,4)]
    h[1] += 2*h.pop()
    mutate(not any(h[1:]), "force K-valued corner at D-1")
    # Same-parameter, changing lower root. x^4=x+1, y=x^2, v=(x^3+2x^2)/3.
    # Irreducible mod 2, mod 7 irreducible cubic times a linear, discriminant -283.
    check(all((x**4-x-1)%2 for x in range(2)) and 0b10011 != 0b10101,
          "quartic no linear or repeated quadratic mod 2")
    check(sum((x**4-x-1)%7==0 for x in range(7))==1 and list(factors(283))==[283], "primitive quartic")
    # Binary boxes and every nonempty down-set in 4 dimensions. P=max column weight.
    for n in range(1,150):
        check(((n+1)**2 >= 4*(4*n+30)) == (n>=20), "full cube threshold")
        check(((n-1)**2 >= 16*(4*n+30)) == (n>=73), "down-set RMS threshold")
    ideals = {frozenset()}
    for z in range(16):
        prior = {y for y in range(z) if y & z == y}
        ideals |= {S | {z} for S in ideals if prior <= S}
    check(len(ideals) == 168, "Dedekind number")
    for S in ideals:
        if not S:
            continue
        P = max(z.bit_count() for z in S)
        for w in ((1,1,1,1),(1,2,0,5),(1,0,0,0)):
            x = [Q(sum(c for i,c in enumerate(w) if z >> i & 1),sum(w)) for z in S]
            check(4*P*len(x)*sum((y-Q(1,2))**2 for y in x) >= sum(x)**2, "down-set price")
    mutate(frozenset({1,2}) in ideals, "antidiagonal is downward closed")
    mutate(2**62 >= 2**109, "cardinality surrogate suffices at D=4")


def check_groups(check, mutate):
    """Independent exact action tests for CP-S07 §4, nine groups including mixed Sylow blocks."""
    from itertools import permutations, product

    s3, s4 = list(permutations(range(3))), list(permutations(range(4)))
    a4 = [g for g in s4 if sum(x > y for i, x in enumerate(g) for y in g[i+1:]) % 2 == 0]
    v = list(product(range(3), repeat=2))
    gl = [tuple(3*((a*x+b*y) % 3) + (c*x+d*y) % 3 for x, y in v)
          for a,b,c,d in product(range(3), repeat=4) if (a*d-b*c) % 3]
    def affine(p):
        return [tuple((a*x+b) % p for x in range(p)) for a in range(1,p) for b in range(p)]
    dihedral = [tuple((a*i+b) % 4 for i in range(4)) for a in (-1,1) for b in range(4)]
    mixed = [g + tuple(3+(i+t) % 5 for i in range(5)) for g in s3 for t in range(5)]
    wreath = [tuple(3*(j^t)+g[i] for j,g in enumerate(pair) for i in range(3))
              for pair in product(s3, repeat=2) for t in range(2)]
    families = [('S3', s3, 6, 3), ('A4', a4, 12, 4), ('S4', s4, 24, 4),
                ('GL2(3)', gl, 48, 8), ('AGL1(5)', affine(5), 20, 5),
                ('AGL1(7)', affine(7), 42, 7), ('S3xC5', mixed, 30, 15),
                ('S3wrC2', wreath, 72, 9), ('D8', dihedral, 8, 8)]
    ns = na = nm = nc = np = nx = 0
    for name, perms, n, fit in families:
        ix = {g:i for i,g in enumerate(sorted(perms))}
        check(len(ix) == n, name+' order')
        G = range(n)
        mul = [[ix[tuple(g[j] for j in h)] for h in ix] for g in ix]
        inv = [row.index(0) for row in mul]
        conj = [{mul[mul[y][x]][inv[y]] for y in G} for x in G]
        def extend(H, x):
            # Grow <H,x> by x and entire right translates of H.
            seen, todo = set(H), list(H)
            while todo:
                y = mul[todo.pop()][x]
                if y not in seen:
                    z = [mul[y][h] for h in H]
                    seen.update(z)
                    todo.extend(z)
            return frozenset(seen)
        one = frozenset([0])
        sub, todo = {one}, [one]
        while todo:
            H = todo.pop()
            left = set(G)-H
            while left:
                x = min(left)
                left.difference_update(mul[x][h] for h in H)
                U = extend(H,x)
                if U not in sub:
                    sub.add(U)
                    todo.append(U)
        ns += len(sub)
        normal = [H for H in sub if all(conj[x] <= H for x in H)]
        primes = [p for p in range(2,n+1) if n%p == 0 and all(p%q for q in range(2,p))]
        cores = {p:max((H for H in normal if p**n % len(H) == 0), key=len) for p in primes}
        P = {0}
        for C in cores.values():
            P = {mul[x][y] for x in P for y in C}
        M = n//len(P)
        check(P in normal and len(P) == fit, name+' Fitting')
        ords = [len(extend(one,x)) for x in G]
        gens = {}
        for x in set(G)-P:
            H, selected = P, []
            for y in sorted(conj[x]):
                if y not in H:
                    selected.append(y)
                    H = extend(H,y)
            check(0 < len(selected) <= M.bit_length()-1, name+' conjugate count')
            gens[x] = selected
        def orbits(H,A):
            rem, blocks = set(A), []
            while rem:
                i = min(rem)
                B = frozenset(act[x][i] for x in H)
                blocks.append(B)
                rem -= B
            return blocks
        for H in sub:
            if any(x and conj[x] <= H for x in H):
                continue
            na += 1
            reps, where = [], {}
            for x in G:
                if x not in where:
                    where.update((mul[x][h], len(reps)) for h in H)
                    reps.append(x)
            d = len(reps)
            A = range(d)
            act = [[where[mul[x][y]] for y in reps] for x in G]
            moved = [{i for i in A if row[i] != i} for row in act]
            # F* corresponds to H intersection P. Count fixed cosets independently.
            Hp = H & P
            for x in G:
                fixed = sum(mul[mul[inv[y]][x]][y] in Hp for y in G)
                check(fixed*d == (n*(d-len(moved[x])) if x in P else 0), name+" compositum motion")
            Bset = orbits(P,A)
            J = {x for x in G if all(act[x][min(B)] in B for B in Bset)}
            check(len(Bset)*len(J) <= n and P <= J, name+' block kernel')
            for p,C in cores.items():
                Q = {x for x in P if ords[x] % p}
                for B in Bset:
                    parts = set(orbits(Q,B))
                    check(len(parts)==len({act[x][min(B)] for x in C})
                          and all(frozenset(act[x][i] for i in part) in parts
                                  for x in J for part in parts), name+' Sylow coordinates')
                for B in orbits(C,A):
                    for x in G:
                        fixed = B - moved[x]
                        if x and ords[x] % p and fixed:
                            i = min(fixed)
                            check(fixed == {act[u][i] for u in C if mul[u][x]==mul[x][u]}
                                  and (fixed==B or p*len(fixed)<=len(B)), name+' coprime lift')
                m = n//len(C)
                for x in set(G)-C:
                    np += 1
                    check(2*m*m*len(moved[x])>=d, name+' F9')
                    if ords[x]%p:
                        nx += 1
                        check(2*m*len(moved[x])>=d, name+' coprime motion')
            for x, selected in gens.items():
                nm += 1
                union = set().union(*(moved[y] for y in selected))
                check(all(3*len(B&union)>=(2 if x in J else 3)*len(B) for B in Bset),
                      name+' union on every block')
                check(3*(M.bit_length()-1)*len(moved[x])>=2*d and
                      all(c*len(moved[x])>=d for c in (2*M*M,M,2*(M.bit_length()-1))),
                      name+' F10 and strengthened motions')
            for I in sub:
                nc += 1
                cost = d-len(orbits(I,A))
                out = len(I-P)
                direct = sum(d if x not in P else len(moved[x]) for x in I)
                check(2*direct <= max(2,3*(M.bit_length()-1))*cost*len(I), name+" direct bound")
                check(cost*len(I)==sum(len(moved[x]) for x in I), name+' orbit codimension')
                check(3*(M.bit_length()-1)*cost*len(I)>=2*d*out and
                      all(c*cost*len(I)>=d*out for c in (2*M*M,M,2*(M.bit_length()-1))),
                      name+' inflated regular conductor')
        if name=='S3':
            mutate(len(P)-1 == len(P-P), 'full regular conductor for I=P')
            H = min((U for U in sub if len(U)==2), key=sorted)
            x = next(x for x in H if x)
            motion = sum(i != j for i,j in enumerate(sorted(perms)[x]))
            mutate(motion >= 3*len(H-P), 'unit conductor multiplier on S3 reflections')
        if name=='S3wrC2':
            mutate(all(2*sum(i!=j for i,j in enumerate(g))>=6 for g,x in ix.items() if x not in P),
                   'every element outside Fitting moves half the points')
    check((ns,na,np+nm,nx,nm,nc)==(275,205,29308,8286,8977,14447),
          'group census '+str((ns,na,np+nm,nx,nm,nc)))

def pell():
    def divisors(m):
        return [d for d in range(1,m+1) if m%d == 0]

    def xy(m, p=0):
        x,y,u,v = 1,0,3,2
        while m:
            if m & 1:
                x,y = x*u+2*y*v, x*v+y*u
            u,v = u*u+2*v*v, 2*u*v
            if p:
                x,y,u,v = x%p,y%p,u%p,v%p
            m //= 2
        return x,y

    def primitive(p,m):
        return (p > 2 and xy(m,p)[1] == 0 and
                all(xy(m//q,p)[1] for q in factors(m)))

    cyclo = {}
    for m in range(2,193):
        x,y = xy(m)
        check(x*x-2*y*y == 1 and y == 2*xy(m//2)[0]*xy(m//2)[1] if m%2==0 else
              x*x-2*y*y == 1, "norm and doubling")
        other = prod(cyclo[d] for d in divisors(m) if 1 < d < m)
        c,rem = divmod(y,2*other)
        cyclo[m] = c
        phi = sum(gcd(i,m)==1 for i in range(m))
        check(not rem and c*c >= 32**phi > m*m and 2*phi*phi>=m, "cyclotomic bound")
        if m <= 18:
            for p in factors(c):
                if primitive(p,m):
                    chi = 1 if p%8 in (1,7) else -1
                    check((p-chi)%(2*m)==0, "norm one square")
                else:
                    check(p==max(factors(m)) and c%(p*p)!=0, "exceptional prime")
    check(cyclo[6]==33 and primitive(11,6), "C6")
    mutate(primitive(3,6), "imprimitive 3")
    mutate(11 >= 2*6, "remove -1")
    check(xy(7)[1] % 169 == xy(15)[1] % 961 == 0, "seed squares")
    for n in range(1,17):
        x,y = xy(n)
        odd_rad = prod(p for p in factors(x*y) if p>2)
        ds = divisors(2*n)
        check(prod(ds)**2 == (2*n)**len(ds), "divisor product")
        check(odd_rad >= prod(2*m-1 for m in ds[1:]), "radical product")
    for ell in (2,3):
        for j in range(5):
            n = 105*ell**j
            x,y = xy(n)
            check(len(divisors(2*n)) == 8*(j+2), "both divisor counts")
            check(all(x*y % (p**2)==0 for p in (13,31)), "powers persist")
            for p in factors(n):
                a = n
                while a%p == 0:
                    a //= p
                check(x*y % ((n//a)*p)==0, "lifting")
            check(y % (4*2**j if ell==2 else 4) == (2*2**j if ell==2 else 2), "dyadic valuation")
    mutate(len(divisors(2*105*3**2)) == 16*(2+1), "count 3 twice")
    paid = [m for m in divisors(210) if m>30]
    check(paid == [35,42,70,105,210], "strict BHV range")
    mutate(paid == [m for m in divisors(210) if m>=30], "use BHV at 30")


def contacts():
    for h in (1,2,3):
        for z in (Q(1,10), Q(-1,3), Q(3,5), Q(4,3)):
            a = z**h
            da = h*z**(h-1)
            A,B = (1+a)**3,2*(1+3*a*a)
            dA,dB = 3*(1+a)**2*da,12*a*da
            P = (1+a)/2
            check(P*(dA*B-A*dB)==A*(dA-dB), "IR30 pullback")
            check(B-2 == 6*z**(2*h) and A-B/2 == 3*z**h+z**(3*h), "contact e=h, remainder 2h")
        check(2*h<=3*h, "degree restriction")
    mutate(P*(A*dB-dA*B) == A*(dA-dB), "reverse Wronskian orientation")
    # Cubic genus-3 substitution and exact discriminant via roots-of-unity resultant.
    for a,b in ((1,2),(2,-3),(3,5)):
        for v in range(-3,4):
            x = v**3
            rhs = v*(x-a)*(x-b)
            check(v*v*rhs == x*(x-a)*(x-b), "Q from (v,w)")
        check((-27*a*a)*(-27*b*b)*(a*b)**2*(a-b)**6 == 729*a**4*b**4*(a-b)**6,
              "discriminant product")
    x,y = 0,0
    check((y*y-x*(x-1)*(x-2))%5==0, "nonidentity two-torsion reduction")
    mutate(gcd(x,5)==1, "cube-root unit directly at (0,0)")
    t,z = Q(1,3),Q(2,5)
    mutate(z/t == 1/z, "old R157 frame")
    for x in (Q(1,4),Q(2,3),Q(7,4)):
        for b,y in ((-2,1/x-Q(1,2)),(Q(1,4),1-1/(2*x))):
            check((x-1)**2*(x-b)/x**3 == (1+4*y**3-3*y)/2, "cubic Chebyshev chart")
    check((7+10+1+6+2+6)%8==0 and sum((t>>2)&1 for t in (3,0,5,5))%2==0, "offsets only")
    mutate(sum((t>>2)&1 for t in (3,0,5))%2==0, "discard fourth offset")
    mutate((1**3-2**3)%7 != 0, "unique cube root class")
    # The same residue class gives determinant spacing, different classes need not.
    for q in (5,7,8,9):
        for a,b,c,d in product(range(1,8),repeat=4):
            if gcd(b*d,q)==1 and (a*pow(b,-1,q)-c*pow(d,-1,q))%q==0 and a*d!=b*c:
                check(abs(a*d-b*c)>=q, "spacing")


def reuse():
    L = 3
    states = list(product(range(L),range(L),range(2)))
    # M=2, nu=1, Phi evaluation at 1,-1, theta=2.
    def traverse(state,sign):
        c,d,j = state
        out = Counter()
        for a,b in product(range(2),repeat=2):
            start = Q(3 if j==a else -1,2)
            end = Q(3 if a==b else 1,4)
            out[((c+sign*(a==0))%L,(d+sign*(a==1))%L,b)] += start*end
        return out
    for mid in (lambda c,d,a: (c+d)%L, lambda c,d,a:a, lambda c,d,a:c):
        constant = all(len({mid(c,d,a) for c,d,a in states if (c+d)%L==i})==1 for i in range(L))
        diagonal = True
        for s in states:
            out = Counter()
            for t,w in traverse(s,-1).items():
                for r,v in traverse(t,1).items():
                    out[r] += w*mid(*t)*v
            diagonal &= all(v==0 or r==s for r,v in out.items())
            if constant:
                check(out[s] == (s[0]+s[1]-1)%L, "reused cancellation")
        check(bool(diagonal)==constant, "sum versus node or counter")
    mutate((1%2,(-1)%2) != ((-1)%2,1%2), "isolate ordered jump at L=2")


def orders():
    # Independently close exponent costs under multiplication by Z and the marks.
    for M in range(1,16):
        for marks in ((), (0,), (4,), (-2,6), (6,9)):
            g = gcd(M,*marks)
            for v in (1,2,7):
                dist = [0]+[None]*(M-1)
                for _ in range(M):
                    for j in range(M):
                        if dist[j] is None:
                            continue
                        for k,w in [(1,v)]+[(t,0) for t in marks]:
                            i = (j+k)%M
                            if dist[i] is None or dist[i]>dist[j]+w:
                                dist[i] = dist[j]+w
                check(dist == [v*(i%g) for i in range(M)], "generated algebra")
                check(2*sum(dist)==v*M*(g-1), "determinant")
                for j in range(M):
                    check(max(dist[(j+k)%M] for k in range(M))==v*(g-1), "conductor")
                for N in (1,2,4):
                    # Uniformizer layers below p^N, independent kernel and image counts.
                    ranks = sum(sum(i+t < M*N for t in range(M*N)) for i in dist)
                    h0 = M*M*N-ranks
                    h1 = sum(sum(i+t >= M*N for t in range(M*N)) for i in dist)
                    check(h0==h1==M//g*sum(min(N*M,v*i) for i in range(1,g)), "two homology lengths")
                    if g==M:
                        s = min(M-1,(M*N-1)//v)
                        check(2*h0==2*M*N*(M-1-s)+v*s*(s+1), "raw formula")
    # Enumerate the actual two-root algebra modulo r^2, r=2, V^2=1, W^2=1-2V.
    # a+bV+cW+dVW in (Z/4)^4 belongs to C' iff b,d are even.
    for a,b,c,d in product(range(4),repeat=4):
        times_v = (b,a,d,c)
        times_w = (c-2*d,d-2*c,a,b)
        times_vw = (d-2*c,c-2*d,b,a)
        good = all((q[1]%2,q[3]%2)==(0,0) for q in ((a,b,c,d),times_v,times_w,times_vw))
        check(good == all(x%2==0 for x in (a,b,c,d)), "monic second root")
    mutate(gcd(5,4) != 1, "keep raw order after unit mark")
    mutate(sum(min(5,i) for i in range(1,5)) == 0, "omit Tor")
    mutate(sum(min(5,i) for i in range(1,5)) == 5*10, "ignore monic multiplicity")


def auxiliary():
    # H07 reference quartics. Product formula for the resultant via C=27P'.
    pairs = [(3,2),(3,6),(7,2),(7,6),(3,4),(7,4),(3,8),(7,8),(11,8),(15,8)]
    sizes = []
    for (a,b),p in zip(pairs,(11,5,5,5,5,5,5,17,5,11)):
        A,B = b-a,-a*b
        P = [-27*B*B,0,18*B,4*A,1]
        def evaluate(z):
            return sum(c*z**i for i,c in enumerate(P))
        check(all(evaluate(x)%p for x in range(p)), "no linear factor")
        for i,j in product(range(p),repeat=2):
            rem = P[:]
            for k in (4,3,2):
                rem[k-1] -= i*rem[k]
                rem[k-2] -= j*rem[k]
            check(rem[0]%p or rem[1]%p, "no monic quadratic factor")
        disc = 4**4*prod(evaluate(z) for z in (0,3*a,-3*b))
        check(disc == -3**9*(16*a*a*b*b*(a+b)**2)**2, "disc")
        sizes.append((3**60*6**24*abs(disc)**7).bit_length())
    check(max(sizes)==634, "ten fields")
    mutate(max(sizes)<=8*79, "round this discriminant certificate down a bit")
    # Isolated tame transposition template for the logarithmic coefficient.
    check(all((x**3-3*x+1)%5 for x in range(5)), "irreducible at 5")
    for p in (7,11,13,17,19):
        t = 1+p
        disc = 108*(1-t*t)
        check(disc%p == 0 and disc%(p*p) and all(
              (x**3-3*x+2*t-(x-1)**2*(x+2))%p == 0 for x in range(p)), "single tame collision")
    for b in (5,7,11,17,29,47):
        M = (1<<b)*b
        check(3*b <= 3*(M.bit_length()-1), "conductor ratio")
    mutate(3*b <= 2*(M.bit_length()-1), "leading coefficient one")
    # Truncated cyclic modules at N=1, r^M=p, W degree M.
    M,v = 25,5
    values = [sum(min(M,v*(i%g)) for i in range(M)) for g in (1,5,25)]
    check(values == [0,250,550], "two-root lengths")
    mutate(values[1] == values[-1], "intermediate order costs same as raw")
    # R155 slope polynomials, four variables encoded by base 8 (total degree <= 5).
    def add(*args):
        out = Counter()
        for f in args:
            out.update(f)
        return out
    def mul(*args):
        out = {0:1}
        for g in args:
            z = Counter()
            for i,c in out.items():
                for j,b in (g if isinstance(g,dict) else {0:g}).items():
                    z[i+j] += c*b
            out = z
        return out
    a,j,u,v = ({8**i:1} for i in range(4))
    t = add(j,mul(2,v))
    f = add(t,u)
    W = mul(add(u,v),add(u,v))
    B,D = mul(f,add(a,f)),mul(t,add(a,t,mul(2,u)))
    R = add(D,mul(u,u),W)
    J = add(mul(2,B,u,add(R,mul(2,W))),mul(a,add(mul(2,B,D),mul(-1,R,R))))
    P = add(mul(2,f,add(mul(D,a),mul(u,add(R,mul(2,W))),mul(t,R))),mul(-1,R,R))
    for poly,n,total in ((J,44,1431),(P,29,415)):
        cs = [c for c in poly.values() if c]
        check(len(cs)==n and min(cs)>0 and sum(cs)==total, "positive curvature")
    mutate(all(c>=0 for c in add(J,mul(-2,B,u,add(R,mul(2,W)))).values()), "erase first J term")


def check_cheb(check, mutate):
    """Independent R156 / R158 enclosures using directed fixed-point integers."""
    from fractions import Fraction
    from math import factorial, isqrt

    scale = 1 << 112

    class Box:
        __slots__ = ('lo', 'hi')

        def __init__(self, lo, hi):
            if lo > hi:
                raise ArithmeticError("reversed interval")
            self.lo, self.hi = lo, hi

        def __add__(self, other):
            other = box(other)
            return Box(self.lo + other.lo, self.hi + other.hi)

        __radd__ = __add__

        def __neg__(self):
            return Box(-self.hi, -self.lo)

        def __sub__(self, other):
            return self + (-other)

        def __rsub__(self, other):
            return other + (-self)

        def __mul__(self, other):
            if isinstance(other, int) and other >= 0:
                return Box(self.lo * other, self.hi * other)
            other = box(other)
            products = (self.lo * other.lo, self.lo * other.hi,
                        self.hi * other.lo, self.hi * other.hi)
            return Box(min(products) // scale, -(-max(products) // scale))

        __rmul__ = __mul__

        def __truediv__(self, other):
            other = box(other)
            if other.lo <= 0:
                raise ArithmeticError("unproved positive denominator")
            return self * Box(scale**2 // other.hi, -(-scale**2 // other.lo))

        def sqrt(self):
            if self.lo < 0:
                raise ArithmeticError("unproved nonnegative radicand")
            return Box(isqrt(self.lo * scale), isqrt(self.hi * scale) + 1)

        def square(self):
            return Box(0 if self.lo <= 0 <= self.hi else
                       min(self.lo**2, self.hi**2) // scale,
                       -(-max(self.lo**2, self.hi**2) // scale))

        def hull(self, other):
            return Box(min(self.lo, other.lo), max(self.hi, other.hi))

        def avoids_zero(self):
            return self.lo > 0 or self.hi < 0

    def box(value):
        if isinstance(value, Box):
            return value
        if isinstance(value, int):
            return Box(value * scale, value * scale)
        if not isinstance(value, Fraction):
            raise TypeError("only exact inputs allowed")
        return Box(value.numerator * scale // value.denominator,
                   -(-value.numerator * scale // value.denominator))

    # Machin's formula and two consecutive partial sums of each alternating series.
    def atan_inverse(k):
        terms = [Fraction((-1)**i, (2*i + 1) * k**(2*i + 1)) for i in range(25)]
        return box(sum(terms[:-1])).hull(box(sum(terms)))

    pi = 16 * atan_inverse(5) - 4 * atan_inverse(239)
    check(314159 * scale < 100000 * pi.lo <= 100000 * pi.hi < 314160 * scale,
          "R156 Machin enclosure")
    check((3*pi.hi)**2 < 99*scale**2 and 300*scale < 97*pi.lo,
          "R156 x <= 1/10 gives 3q < sqrt(q(1-q))/pi and q + 1/pi < 1/3")
    check(sum(Fraction(10**k, factorial(k)) for k in range(15)) > 6*48*5*6,
          "R156 x >= 5 tail, x(x+1)exp(-2x) decreases from x=5")

    # For x <= 5 the ratio in the exp(2x) tail after term 72 is < 1/2.
    def tanh(x):
        z = 2 * x
        if not 0 < z <= 10:
            raise ArithmeticError("outside exponential estimate")
        low = high = a = b = scale
        for k in range(1, 73):
            den = k * z.denominator
            a = a * z.numerator // den
            b = -(-b * z.numerator // den)
            low, high = low + a, high + b
        exponential = Box(low, high + b)
        return (exponential - 1) / (exponential + 1)

    # Gauss AGM identities for parameter t. K=pi/(2M), 1-E/K equals
    # t/2 + sum_{j>=1} 2^(j-1) c_j^2 with c_j=(a_(j-1)-b_(j-1))/2.
    # c_(j+1)/c_j <= 1/2 since sqrt(a*b)>=b. Bound the omitted terms
    # by twice the first omitted term, and bracket M by b_j and a_j.
    def periods(t):
        a, b = box(1), (1-t).sqrt()
        c, d = box(1), t.sqrt()
        g = t / 2
        for j in range(9):
            g = g + (1 << j) * ((a-b)/2).square()
            a, b = (a+b)/2, (a*b).sqrt()
            c, d = (c+d)/2, (c*d).sqrt()
        tail = (1 << 10) * ((a-b)/2).square()
        w = a.hull(b) * c.hull(d) / pi
        return g + Box(0, tail.hi) + w, a.hull(b), c.hull(d)

    def endpoint(x, exterior):
        h = tanh(x) if exterior else box(x)
        t = h.square() if exterior else h
        return (h, t, *periods(t))

    # f increases by the period ODE. AGM is increasing in each input, so
    # the two AGM means have opposite monotonicities. Enclose them separately.
    def enclose(left, right):
        h, t, f, a, b = (l.hull(r) for l, r in zip(left, right))
        return h, t, f, (a * b / pi).square()

    def slope_numerator(t, f, W):
        return (f-t)*(1-f) - W

    def certify(lo, hi, left, right, exterior, depth=0):
        h, t, f, W = enclose(left, right)
        label = ("R156 exterior " if exterior else "R158 interior ") + str((lo, hi))
        if exterior:
            # C>h. Multiply C+xC'-1 by the positive f^2 to avoid division.
            slope = slope_numerator(t, f, W)
            positive = slope.lo > 0 or (f*(h-f) + box(lo).hull(box(hi))*slope).lo > 0
            ok = 0 < h.lo and 0 < f.lo and f.hi < scale and positive
        else:
            D, V, u2 = t*(1-t), f*(1-f)-W, (f-t).square()
            # Also discharge the cyclic argument's f < sqrt(t) on [1/32,1/2].
            ok = D.lo > 0 and V.lo > 0 and (32*hi <= 1 or f.square().hi < t.lo)
            if ok:
                U = (D + u2)/V
                ok = 5*U.hi < 7*scale
                if ok:
                    r = u2 / D
                    Q = (1 + 3*r/4).sqrt()
                    # d=3, sign +, mark 1/2. Clear the positive degree denominator.
                    diff = 4*U*Q - 6*Q + 3
                    if not diff.avoids_zero():
                        y = (r/2 + Q)/(1+r)
                        cubic = (1 + y*(4*y.square()-3))/2
                        ok = (cubic-t).avoids_zero() and (cubic+t-1).avoids_zero()
        if ok:
            check(ok, label)
            return 1
        if depth >= 32:
            raise ArithmeticError("unresolved " + label)
        mid = (lo+hi)/2
        center = endpoint(mid, exterior)
        return (certify(lo, mid, left, center, exterior, depth+1) +
                certify(mid, hi, center, right, exterior, depth+1))

    for lo, hi, exterior in ((Fraction(1, 10), Fraction(5), True),
                             (Fraction(1, 128), Fraction(1, 2), False)):
        left, right = endpoint(lo, exterior), endpoint(hi, exterior)
        if not exterior:
            check(100*left[2].hi < 18*scale and 127*(28*scale)**2 > (100*pi.hi)**2,
                  "R158 small-end hypotheses")
            check(4*(28+18) < 3*(100-2*18), "R158 small-end U below 3/4")
            _, t, f, W = enclose(right, right)
            U = (t*(1-t) + (f-t).square())/(f*(1-f)-W)
            mutate(4*U.lo <= 5*scale, "R158 false stronger U <= 5/4 at midpoint")
        else:
            point = endpoint(Fraction(1), True)
            _, t, f, W = enclose(point, point)
            mutate(slope_numerator(t, f, W).hi >= 0,
                   "R156 false C' nonnegative everywhere at x=1")
        certify(lo, hi, left, right, exterior)


def main():
    global LANE
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mirror", type=Path, help="optional frozen bare Git mirror")
    args = parser.parse_args()
    jobs = [archive, subspace_and_frames, skolem, lattice, widths, transport,
            check_groups, pell, contacts, reuse, orders, auxiliary, check_cheb]
    if args.mirror is not None:
        LANE = "mirror"
        mirror_census(args.mirror)
    for job in jobs:
        LANE = job.__name__
        if job in (check_groups, check_cheb):
            job(check, mutate)
        else:
            job()
    for label in COUNTS:
        print(f"{label:24} {COUNTS[label]:7} checks {MUTANTS[label]:3} rejected")
    print("PASS", sum(COUNTS.values()), "checks,", sum(MUTANTS.values()), "mutations rejected")


if __name__ == "__main__":
    main()
