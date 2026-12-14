"""Finite checks of the three-reader and archive reductions. No import assumptions."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product, permutations
from math import comb, isqrt, ceil, prod
from pathlib import Path
import json
import tarfile

LAB = Path(__file__).resolve().parents[1]
ARCHIVE = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'


def ck(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(v):
    return sha256(v).hexdigest()


def archive(root):
    f = root / 'attacks/wave-15r/statements_only.tar'
    ck(digest(f.read_bytes()) == ARCHIVE, 'archive root')
    names = ('ArtinHolomorphy', 'DedekindConjecture', 'ExtendedRiemannHypothesis',
             'AbcInequalityRationals', 'FourTermEquation')
    files, marks = {}, {}
    with tarfile.open(f, 'r:') as tar:
        for m in tar:
            if m.isdir():
                ck(m.name == 'statements_only', 'directory')
                continue
            key = Path(m.name).stem
            ck(m.isfile() and m.name == f'statements_only/{key}.lean' and
               key not in files, 'member')
            raw = tar.extractfile(m).read()
            ck(raw == (root / 'statements_only' / m.name).read_bytes(), key)
            files[key] = len(raw)
            a = b'def Statement : Prop :='
            b = b'theorem statement : Statement := sorry'
            ck(raw.count(a) == raw.count(b) == 1 and raw.index(a) < raw.index(b), 'span')
            if key in names:
                marks[key] = [len(raw), digest(raw), digest(raw[raw.index(a):raw.index(b)+len(b)])]
    ck((len(files), sum(files.values()), len(marks)) == (41, 314896, 5), 'archive count')
    return dict(tar=ARCHIVE, files=len(files), bytes=sum(files.values()), marks=marks)


def det(h):
    # Fraction-free elimination with the exact-divisibility check retained.
    h = [row[:] for row in h]
    n, prev, sign = len(h), 1, 1
    for k in range(n-1):
        l = next((i for i in range(k, n) if h[i][k]), None)
        if l is None:
            return 0
        if l != k:
            h[l], h[k] = h[k], h[l]
            sign = -sign
        a = h[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                b = h[i][j]*a-h[i][k]*h[k][j]
                ck(b % prev == 0, 'Bareiss')
                h[i][j] = b//prev
        prev = a
    return sign*h[-1][-1]


def rigidity():
    sets = [[5*x+(a*x*x+b*x+c) % 5 for x in range(5)]
            for a, b, c in product(range(5), repeat=3)]
    signs = [[(-1)**((i+j)*(i+j+1)//2) for i in s] for j, s in enumerate(sets)]
    # 1024 times a contraction of the diagonal minus the all-ones tensor / 1024.
    # Take G_{ijk}=8(i+1)(j+1)(k+1), Z=D-G-E.
    hist, off, diag = Counter(), 0, []
    for i, s in enumerate(sets):
        for j, t in enumerate(sets):
            z = dict(zip(t, signs[j]))
            if i != j:
                hist[len(set(s).intersection(t))] += 1
            d = det([[1024*int(u == v)*z.get(u, 0)-sum(signs[j]) for v in s] for u in s])
            if i == j:
                ck(d == prod(signs[j])*1024**4*(1024-sum(signs[j])**2), 'signed diagonal')
                diag.append(abs(d))
            else:
                off += int(d != 0)
    ck(max(hist) == 2 and not off and min(diag) > 0, 'separated subsets')
    # A separate low-slice tensor. Its contractions have a common linear factor,
    # so terms with zero G rows span only one evaluated row.
    small = [[3*x+(a*x+b) % 3 for x in range(3)] for a, b in product(range(3), repeat=2)]
    t = [(-1)**i*(i+1) for i in range(9)]
    h, low = [], []
    for s in small:
        a = [[int(u == v)+1 for v in s] for u in s]
        h.append([])
        low.append([])
        for z in small:
            v = sum(t[j] for j in z)
            # Contraction matrix of 2(Z+G) with Z=A tensor t / 2 and G=16D.
            u = det([[a[r][c]*v+32*int(r == c and s[r] in z)
                      for c in range(3)] for r in range(3)])
            h[-1].append(u)
            low[-1].append(det(a)*v**3)
            ck((u-low[-1][-1]) % 32 == 0, 'high minor')
    ck(all(x == low[0] for x in low), 'low span')
    d = abs(det(h))
    ck(d > 0, 'high determinant nonzero')
    v = (d & -d).bit_length()-1-27
    ck(v >= 2*8-3, 'high determinant charge')
    margins = []
    for B in [0, 1, 4, 9]:
        k, s = 480, 2
        # theta=(B+1)/(B+2), h=(theta+1)/2
        theta = F(B+1, B+2)
        h0 = (1+theta)/2
        t0 = int(h0*k)+1
        m = k*2**(20*(B+2))
        bound = sum(comb(m+j-1, j)*comb(s+k-j-1, k-j)
                    for j in range(int(theta*k)+s+1))
        greedy = (m//k)**t0//2**k
        gap = ceil(theta*k)-B*(k-ceil(theta*k))
        ck(bound*100 < greedy and gap > 0, 'packing beats low-degree span')
        margins.append([B, k, s, t0, gap, greedy.bit_length()-bound.bit_length()])
    return dict(contraction=[len(sets), sorted([a, b] for a, b in hist.items()), off,
                             min(diag), max(diag)], high=[len(small), d, v, 13], entropy=margins)


def behrend():
    u, d = 3, 5
    sphere = Counter(sum(y*y for y in a) for a in product(range(u), repeat=d))
    r = max(sphere, key=sphere.get)
    values = [1+sum(y*(2*u)**i for i, y in enumerate(a))
              for a in product(range(u), repeat=d) if sum(y*y for y in a) == r]
    table = Counter(x+y-2*z for x, y, z in product(values, repeat=3))
    ck(table[0] == len(values), 'no nontrivial progressions')
    k = 53
    edges = [(x, x+t, x+2*t) for x in range(1, k+1) for t in values]
    left = {(x, y): i for i, (x, y, _) in enumerate(edges)}
    mid = {(y, z): i for i, (_, y, z) in enumerate(edges)}
    right = {(x, z): i for i, (x, _, z) in enumerate(edges)}
    ck(all(len(w) == len(edges) for w in [left, mid, right]), 'pair collisions')
    triangles = 0
    for (x, y), i in left.items():
        for t in values:
            z = y+t
            if (y, z) in mid and (x, z) in right:
                ck(mid[y, z] == i == right[x, z], 'unwanted triangle')
                triangles += 1
    ck(triangles == len(edges), 'matching')
    modulus = 4*max(values)+1
    ck(len({a % modulus for a in table}) == len(table), 'transform alias')
    return [u, d, r, len(values), len(table), modulus, k, triangles]


def exposure():
    # h >= H/sqrt(n), |delta y| <= n^-2. For alpha <= 2, a nonzero
    # frequency gains at least (1+H^2/(16n))^(-n/2).
    n, H = 2**30, 21
    m = isqrt(n)//H**2
    block = ceil(F(16*n, H**2))
    power = n//(2*block)
    ck(block*H**2 >= 16*n and m*100 < 2**power, 'off-diagonal suppression')
    # Finite chain, successive poles no farther than current one.
    chain = [(F(1, 4), 0), (F(1, 2), F(2, 3)), (F(3, 4), 1), (F(4, 5), F(6, 5))]
    total = F(0)
    for (a, b), (c, d) in zip(chain, chain[1:]):
        ck((2-a)**2 >= (2-c)**2+(b-d)**2 and (b-d)**2 <= 4*(c-a), 'closer step')
        total += (b-d)**2
    ck(total <= 4*(chain[-1][0]-chain[0][0]), 'bounded variation')
    return [n, H, m, block, power, str(total)]


def group():
    A = [p for p in permutations(range(5))
         if sum(w > v for j, v in enumerate(p) for w in p[:j]) % 2 == 0]
    def mul(a, b):
        return tuple(a[t] for t in b)
    def inverse(a):
        return tuple(a.index(t) for t in range(5))
    def cls(a):
        return sum(i == j for i, j in enumerate(a))
    def ops(s):
        return tuple(int(w)-1 for w in str(s))
    chi = {5: 37, 1: 1, 2: 1, 0: -3}
    nu = F(sum(chi[cls(mul(g, g))] for g in A), 60)
    ck(nu == 9 and len(A) == 60, 'FS index')
    z = Counter()
    for weight, perm in [(3, [12345, 13254, 24531, 25413]), (4, [12345, 12453, 23514, 24531])]:
        for v in [(7, 5, -7, -5), (5, 7, -7, -5)]:
            for i, j in product(range(4), repeat=2):
                u = mul(inverse(ops(perm[i])), ops(perm[j]))
                for g in A:
                    z[mul(mul(g, u), inverse(g))] += weight*v[i]*v[j]
    ck(all(z[g] == 8*60*7*chi[cls(g)] for g in A), 'average group algebra')
    examples = []
    for x, y in product(range(1, 5), repeat=2):
        m, h, w = 1, -1, 0
        rank = x+y+4*h+3*w
        if rank >= 0:
            continue
        top = m+3*(x+y)+4*h+5*w
        examples.append([m, x, y, h, w, top, -rank, rank*(top-m)**3])
    ck([z[-1] for z in examples] == [-16, -125, -125], 'order witnesses')
    # Exact phase exponents of the four windows (constant and width term).
    phases = [[sum(a), sum(j*w*3 for j, w in enumerate(a))]
              for a in product([-1, 1], repeat=4)]
    ck(phases.count([0, 0]) == 2 and phases[9] == [0, 0], 'phase cancellation')
    ck(all(abs(F(j)+nu/2) >= F(1, 2) for j in range(-100, 101)), 'Gaussian normalization')
    return dict(order=len(A), average=[z[ops(12345)]//480, 7],
                square_correction=str(nu/2), phases=[i for i, t in enumerate(phases) if t == [0, 0]],
                witnesses=examples)


def run(root):
    return dict(archive=archive(root), rigidity=rigidity(), matching=behrend(),
                grid=exposure(), four=group())


if __name__ == '__main__':
    import sys
    data = run(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else LAB.parents[2])
    (LAB/'atg_r10.json').write_text(json.dumps(data, separators=(',', ':'), sort_keys=True)+'\n')
    print(data)
