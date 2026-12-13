#!/usr/bin/env python3
"""Wave 20, intake 6. Run with Python 3.10+ and -B. Standard library, read only.

By default replay the finite controls. --repo DIR binds the SI archive, queue and
prior reports. Add --openai CHECKOUT for the pinned PDF tree and --intake DIR
for adjacent source locks. --seals REPORT INBOX checks the final pair of cards.
Only --checkpoint DIR writes, appending per-section results under the code hash.
No Lean invocation, theorem search, upstream proof check or network request.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import tarfile


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=True, separators=(",", ":")).encode()


CODE = sha(Path(__file__).read_bytes())
OPENAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"
SI = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
QUEUE = "attacks/wave-20/external_math_drops_ingestion_queue.md"
PINS = {
    QUEUE: "deabcbc1169b028df9f946e654597fde078edaff8c8850c0e13605f5cc215e5f",
    "attacks/wave-20/astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md":
        "c8b24337b2cd1d5560562067512690c54f7d06473f720e4e8df6cd66d0f9f701",
    "attacks/wave-20/astra63_w20_intake3_batch_a_379_deepmind_g01_g05.md":
        "fe6ebd7441a1a6d3ad8aa56bb407ea227c81fe086e6d61a51da4b4cf786f2612",
    "attacks/wave-20/astra63_w20_41file_skolem_s_fourterm_f_polyval_p_audit.md":
        "4c9d753675f689d3bc6b8c1d61e7ecf5247d2ee5dea55862cb006ce4380e516a",
}
ADJACENT = {
    "D4/AD13/HexLLLMathlib/ShortVector.lean":
        "1ff193e152456be6de98a6b213252a0700fc923809616f7d36c8495e1202e444",
    "D5/SkolemMahlerLech.lean":
        "13f27cbe9539d75fc65e25b39d1ee78e5d7a5f52e57044ba6dc86fb416636d3c",
    "D6/2611.39117v1.tar.gz":
        "12132649945b2e127ae73d2346377fc5dbbee38eb477d65e29cf5072938eb7d2",
    "D6/2611.30820v1.tar.gz":
        "dd44d584be74e1fe48b365f9a3b8e22f01b59eccc3cce67be3e495769712e31e",
    "D6/2611.39117v1/anc/lean/QuadraticPi/NAlgTheorem.lean":
        "0b4d9ea20d8bfdc7a2d3c3db885c2b6e735df6ba317d8dd5b4324f9ba1303d99",
    "D6/2611.39117v1/anc/lean/QuadraticPi/NAlgTarget.lean":
        "8a7614b9e312377e9dac1139846869ab2f06581cdf5fdc292e7609490df774f6",
}



def observation_lock(repo):
    """Bind the two embedded data arrays to R11 as text, without importing it."""
    import ast
    from fractions import Fraction as F

    def constants(body, wanted):
        return {s.targets[0].id: ast.literal_eval(s.value) for s in body
                if isinstance(s, ast.Assign) and isinstance(s.targets[0], ast.Name)
                and s.targets[0].id in wanted}

    path = repo / "attacks/checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py"
    check(sha(path.read_bytes()) == "4add699e54d0620f1c11e242da6116f279bbbaef94d77a6707fcb728b1f352d3",
          "R11 digest")
    r11 = constants(ast.parse(path.read_bytes()).body, {"SEEDS", "GOALS"})
    own = next(f for f in ast.parse(Path(__file__).read_bytes()).body
               if isinstance(f, ast.FunctionDef) and f.name == "seat_d3")
    data = constants(own.body, {"seeds", "goals"})
    for raw, line in zip(r11["GOALS"][0][:39], data["goals"].splitlines(), strict=True):
        check(list(map(F, raw.strip("[]").split(" +/- "))) == list(map(F, line.split())), "spline")
    for rows, marks in zip(r11["SEEDS"], data["seeds"], strict=True):
        for row, packed in zip(rows.strip().splitlines(), marks, strict=True):
            x, y, multiplicity = map(F, row.split())
            check((int(10**6*x), int(10**6*y)) == divmod(packed, 10**8), "seed rounding")
            check(multiplicity == (4 if x else 2), "orbit multiplicity")
    print("R11 anchored", len(data["goals"].splitlines()), list(map(len, data["seeds"])))


def locks(repo, checkout, intake):
    if intake:
        for path, digest in ADJACENT.items():
            check(sha((intake / path).read_bytes()) == digest, path)
        print("adjacent files", len(ADJACENT), sha(encode(ADJACENT)))
    if not repo:
        check(not checkout, "--openai requires --repo")
        return
    for path, digest in PINS.items():
        check(sha((repo / path).read_bytes()) == digest, path)
    archive = repo / "attacks/wave-15r/statements_only.tar"
    check(sha(archive.read_bytes()) == SI, "SI tar")
    with tarfile.open(archive) as tar:
        files = [item for item in tar if item.isfile()]
        names = [item.name for item in files]
        folder = repo / "statements_only"
        actual = {p.relative_to(folder).as_posix() for p in (folder / "statements_only").glob("*.lean")}
        check(len(files) == len(actual) == 41 and set(names) == actual, "SI names")
        for item in files:
            check(tar.extractfile(item).read() == (folder / item.name).read_bytes(), item.name)
    observation_lock(repo)
    print("SI", SI, len(names), "prior locks", len(PINS))
    if checkout:
        pattern = (r"\| P1 \| ((?:017|029|090|097|107|130)\.\d\d|379\.0[467])[YL]? \| .*?"
                   + OPENAI + r"/(preprints/[^)]+\.pdf)\)")
        paths = re.findall(pattern, (repo / QUEUE).read_text())
        check(len(paths) == len(dict(paths)) == 16, "dispatch paths")
        # Tree metadata only. A sparse checkout need not materialize PDF blobs.
        def git(*args):
            return subprocess.check_output(["git", "-C", str(checkout), *args],
                                           env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))
        check(git("rev-parse", "HEAD").decode().strip() == OPENAI, "OpenAI revision")
        tree = git("ls-tree", OPENAI, "--", *(p for _, p in paths))
        check(len(tree.splitlines()) == 16 and
              sha(tree) == "559c7f5ed28611ae51c778a3d7dfda29c678d70f8ae36e965ff123353dc3e6d9",
              "queue PDF blobs")
        print("OpenAI", OPENAI, "PDF entries", len(paths), sha(tree))


def seals(report, inbox):
    fields = ("proved open_assumptions hunches refuted do_not_redo gate_c_delta "
              "research_leverage audit_needed next_attack deliverables_sha256").split()
    rx = re.compile(rb'^    (report|inbox|verifier): "(\S+) ([0-9a-f]{64})"$', re.M)
    stem = "astra63_w20_intake6_batch_d_p1_tensors_and_effectiveness"
    names = ["attacks/wave-20/" + stem + ".md", "attacks/checks/" + stem + "_check.py",
             "wiki/inbox/" + inbox.name]
    check(re.fullmatch(r"\d{8}-\d{6}_astra63-w20_intake6-batch-d-tensors-eff_[0-9a-f]{4}\.md",
                       inbox.name), "inbox name")
    check(report.name == Path(names[0]).name and Path(__file__).name == Path(names[1]).name,
          "file names")
    bodies = [report.read_bytes(), inbox.read_bytes()]
    def clear(m):
        return m[0] if m[1] == b"verifier" else m[0][:-65] + b"0" * 64 + b'"'
    canonical = [sha(rx.sub(clear, b)) for b in bodies]
    expect = list(zip(["report", "verifier", "inbox"], names, [canonical[0], CODE, canonical[1]]))
    for b in bodies:
        check([tuple(s.decode() for s in row) for row in rx.findall(b)] == expect, "digest slots")
        check(b.count(b"\ncompletion_record:\n") == 1, "record count")
        record = b.split(b"\ncompletion_record:\n")[1].decode()
        check(re.findall(r"^  ([a-z_0-9]+):", record, re.M) == fields, "record fields")
        check(b.count(b"\n## ") == 5 and b"[trusted_external_import]" in b, "buckets and trust")
    check(bodies[0].split(b"\ncompletion_record:")[1] == bodies[1].split(b"\ncompletion_record:")[1],
          "same completion record")
    print("sealed", canonical, "literal", list(map(sha, bodies)), "verifier", CODE)


def seat_d1():
    from copy import deepcopy
    from itertools import product
    from math import comb, gcd
    from fractions import Fraction

    def require(ok):
        if not ok:
            raise ValueError("invalid D1 certificate")

    def character(n, p):
        # Signed coordinates of a power of a primitive p^a-th root.
        stride = n // p
        rank = n - stride
        return [[int(i == j) if i < rank else -int(j % stride == i - rank)
                 for j in range(rank)] for i in range(n)]

    def prepare(a, b, digits, r, s, base=2):
        codes = list(product(range(base), repeat=digits))
        coeff, residue = [], 1
        for i in range(digits):
            power = s ** (digits - i)
            c = residue * pow(power, -1, r) % r
            coeff.append(c)
            residue = (residue - c * power) // r
        coeff.append(residue)
        rings = [character(r, 2), character(s, 3)]
        freqs = [list(product(*([range(r)] * i + [range(s)] * (digits - i))))
                 for i in range(digits + 1)]
        # Old local table has h,v coefficients in the linear phase,
        # ||h||^2, h.v in grade one, and ||v||^2 in grade two.
        old = [[-b, -(a-1), -b, -2*(a-1), -(a-1)]] + [[0,1,0,2,1] for _ in range(a-1)]
        budget = 2 * r ** (digits + 1) * (
            (r // 2) * (2*s // 3) * (2 * (b+2*(a-1)) * digits * (base-1)**2 + 1) ** 2) ** (a+b-1)
        return dict(a=a, b=b,base=base, codes=codes, digits=digits, r=r, s=s, coeff=coeff,
                    rings=rings, freqs=freqs, old=old, budget=budget, projection=(r//2 * (2*s//3)) ** (a+b-1),
                    high=16, low=Fraction(1,16), copies=1, normal=[[1]*len(codes), [1]+[0]*(len(codes)-1)],
                    point=[1,-len(codes)], height_factor=len(codes), cw=[3,7,22,0,125,1,18865],
                    sample=[3,2,9,18,54], wire_copies=len(codes), price=[6,Fraction(8,3),Fraction(9,4),Fraction(2,3)])

    def verify(w):
        a,b,r,s,d = (w[key] for key in ('a','b','r','s','digits'))
        codes = w['codes']
        base=w['base']
        M = len(codes)
        require(a>=2 and b>=1 and d>=1 and len(set(codes))==M and M>=2)
        require(all(len(t)==d and set(t)<=set(range(base)) for t in codes))
        require(r>=2*s and s>(a+b-1)*(base-1) and len(w['old'])==a)
        projections = []
        dim = 1
        for n,p,rows in zip((r,s),(2,3),w['rings'],strict=True):
            k=n
            while k>1 and k%p==0:
                k//=p
            require(k==1 and n>1 and len(rows)==n)
            rank=n-n//p
            dim*=rank
            require(all(len(row)==rank and all(x in (-1,0,1) for x in row) for row in rows))
            f=[row[0] for row in rows]
            sparse=[[(j,x) for j,x in enumerate(row) if x] for row in rows]
            # One projected multiplication, checked at every residue.
            # Iteration is valid for any number of active legs.
            for e,t in product(range(n),repeat=2):
                require(sum(x*f[(j+t)%n] for j,x in sparse[e]) == f[(e+t)%n])
            for e in range(n):
                require(sum(f[e*t%n] for t in range(n))==n*int(e==0))
            projections.append(f)
        require(w['projection']==dim**(a+b-1))
        c=w['coeff']
        require(len(c)==d+1 and all(isinstance(x,int) and abs(x)<=r for x in c))
        require(sum(x*r**i*s**(d-i) for i,x in enumerate(c))==1)
        require(len(w['freqs'])==d+1)
        for i,grid in enumerate(w['freqs']):
            require(len(grid)==r**i*s**(d-i) and all(len(t)==d for t in grid))
        copies=sum(abs(x)*len(grid) for x,grid in zip(c,w['freqs']))
        bound=(b+2*(a-1))*d*(base-1)**2
        require(copies*w['projection']*(2*bound+1)**(2*(a+b-1)) <= w['budget'])
        f,g=projections
        def dot(x,y):
            return sum(j*k for j,k in zip(x,y))
        masks={}
        def mask(e):
            if e not in masks:
                masks[e]=sum(c[i]*sum(f[dot(freq[:i],e[:i])%r]*g[dot(freq[i:],e[i:])%s]
                                        for freq in grid) for i,grid in enumerate(w['freqs']))
            return masks[e]
        for e in product(range((1-a-b)*(base-1),(a+b-1)*(base-1)+1),repeat=d):
            require(mask(e)==int(not any(e)))
        surviving_mismatch=0
        killed_mismatch=0
        for word in product(codes,repeat=2*a+b):
            h,v,new=word[:a],word[a:2*a],word[2*a:]
            e=[sum(u[t] for u in new) for t in range(d)]
            first=sum(dot(u,u) for u in new)
            second=0
            for j,(lh,lv,hh,hv,vv) in enumerate(w['old']):
                for t in range(d):
                    e[t]+=lh*h[j][t]+lv*v[j][t]
                q1=hh*dot(h[j],h[j])+hv*dot(h[j],v[j])
                q2=vv*dot(v[j],v[j])
                require(abs(q1)<=bound and abs(q2)<=bound)
                first+=q1
                second+=q2
            entry=mask(tuple(e))*int(first==0 and second==0)
            require(entry in (0,1))
            # On a repeated input, errors are shared over the same direct copies.
            require((entry*w['high'])%16==0 and abs(entry*w['low'])<=Fraction(1,16))
            if len(set(h))==1:
                require(entry==int(all(u==h[0] for u in new) and len(set(v))==1))
            elif entry:
                surviving_mismatch+=1
            else:
                killed_mismatch+=1
        require(surviving_mismatch>0 and killed_mismatch>0)

        # Difference normals in the kernel, and sharp nonzero pullback over Q.
        def height(vec):
            return Fraction(max(map(abs,vec)),gcd(*vec))
        normal=w['normal']
        require(all(len(row)==M for row in normal))
        pulled=list(map(sum,normal))
        require(any(pulled) and dot(pulled,w['point'])==0)
        require(height(pulled)==w['height_factor']*height(sum(normal,[])) and w['height_factor']<=M)
        require(height([1,-1]+[0]*(M-2))==1 and sum([1,-1]+[0]*(M-2))==0)

        # The free-copy counterexample uses the X | YZ unfolding.
        before=[[1]*M]
        after=[[int(i==j) for j in range(M)] for i in range(M)]
        require(len(before)==1 and all(dot(row,after[i])==int(i==j)
                                       for j,row in enumerate(after) for i in range(M)))
        require(len(before)*w['copies']<len(after))  # one copy cannot suffice
        # On a single old-reader cut, matched pairs have rank M^2 in the output.
        require(M*w['wire_copies']>=len(set(product(codes,codes))))
        perimeter,D,exponent,increment=w['price']
        require(perimeter==sum([2]*3) and D==3-Fraction(1,3))
        require(exponent==perimeter/D and increment==D-2)

        # Raw 107.01 integer-node Bini specialization, including the z-leg denominator.
        m,j,n,arch,den2=w['sample']
        require(m>=3 and j>=1 and n==j*(m-1)**2+1)
        for k in range(n):
            require(sum((-1)**(i-1)*comb(n,i)*i**k for i in range(1,n+1))==int(k==0))
        require(arch==j*m*m)  # log base n of the X entry at node n
        def val(x,p):
            v=0
            while x%p==0:
                v+=1
                x//=p
            return v
        require(den2==max(j*val(5*m,2)+j*m*m*val(t,2) for t in range(1,n+1)))

        # Exact CW_5 raw leg heights and grade count. Enumerate x words and coordinates
        # by side type: elementary, sum, or last. All x_0 or shifted x coordinates.
        m,degree,nodes,needed,arch,finite,rank=w['cw']
        require(m==3 and degree==max(-2+3,-3+6,-3+9,-2+9) and nodes==m*degree+1)
        leg=[{-2:1},{-1:1},{-3:-1},{-1:-1},{-3:1,-2:-5},{0:1,1:-5}]
        coeffs=set()
        for choices in product(leg,repeat=m):
            poly={0:1}
            for q in choices:
                out={}
                for i,x in poly.items():
                    for k,y in q.items():
                        out[i+k]=out.get(i+k,0)+x*y
                poly=out
            coeffs.update(poly.values())
        pairs=[(u,v) for u in range(3*m+1) for v in range(3*m+1-u)]
        require(max(map(abs,coeffs))==arch and gcd(*coeffs)==finite==1)
        require(rank==7**m*len(pairs) and needed==0 and (6,0) in pairs)

    first=prepare(2,1,2,8,3)
    second=prepare(3,2,1,32,9,3)
    verify(first)
    verify(second)
    alt=deepcopy(first)
    alt['codes'].reverse()
    alt['coeff']=[1,-3,1]
    verify(alt)
    rejected=[]
    for name,change in [
        ('mixed length scalar',lambda x:x['coeff'].__setitem__(1,4)),
        ('lost Fourier frequency',lambda x:x['freqs'][1].__setitem__(0,x['freqs'][1][1])),
        ('lost cyclotomic sign',lambda x:x['rings'][0][4].__setitem__(0,1)),
        ('project one leg short',lambda x:x.update(projection=8)),
        ('merged original labels',lambda x:x['codes'].__setitem__(0,x['codes'][1])),
        ('detached linear phase',lambda x:x['old'][0].__setitem__(0,0)),
        ('missing h dot v',lambda x:x['old'][1].__setitem__(3,0)),
        ('dropped second grade',lambda x:[row.__setitem__(4,0) for row in x['old']]),
        ('free copied third reader',lambda x:x.update(copies=4)),
        ('one fewer source label',lambda x:x.update(wire_copies=3)),
        ('height paid once',lambda x:x.update(height_factor=1)),
        ('fiber difference as normal',lambda x:x.update(normal=[[1,-1,0,0],[0,0,0,0]])),
        ('broken normal',lambda x:x.update(point=[1,-3])),
        ('high error loses a bit',lambda x:x.update(high=8)),
        ('low error doubles',lambda x:x.update(low=Fraction(1,8))),
        ('forgotten wire',lambda x:x['price'].__setitem__(3,Fraction(8,3))),
        ('flat exponent',lambda x:x['price'].__setitem__(2,2)),
        ('one fewer sample',lambda x:x['sample'].__setitem__(2,8)),
        ('omitted dyadic pole',lambda x:x['sample'].__setitem__(4,0)),
        ('unit archimedean CW coefficient',lambda x:x['cw'].__setitem__(4,1)),
        ('lost outer CW grade',lambda x:x['cw'].__setitem__(6,54*343)),
    ]:
        bad=deepcopy(second if name=='dropped second grade' else first)
        change(bad)
        try:
            verify(bad)
        except ValueError:
            rejected.append('D1 '+name)
        else:
            raise AssertionError(name)
    return rejected


def seat_d2():
    from collections import Counter, defaultdict
    from copy import deepcopy
    from fractions import Fraction
    from itertools import combinations, product
    from math import comb, factorial, isqrt, prod

    def need(ok, reason):
        if not ok:
            raise ValueError(reason)

    def prime(q):
        return q > 1 and all(q % j for j in range(2, isqrt(q) + 1))

    def transform(w):
        n, p, q, z = (w[key] for key in ("length", "pascal", "field", "root"))
        t = n
        need(prime(p) and n > 1, "prime power")
        while t % p == 0:
            t //= p
        need(t == 1, "prime power")
        I = range(n)
        need(all(comb(sum(xs), n-1) % p == int(sum(xs) % n == w["residue"])
                 for xs in product(I, repeat=4)), "prescribed sum")
        need(prime(q) and n % q != 0, "unit order")
        need(pow(z, n, q) == 1 and all(pow(z, i, q) != 1 for i in range(1, n)),
             "primitive root")
        f = [[pow(z, j*k, q) for k in I] for j in I]
        g = [[w["scale"] * pow(z, w["sign"]*j*k, q) % q for k in I] for j in I]
        for u, v in ((f, g), (g, f)):
            need(all(sum(u[i][k]*v[k][j] for k in I) % q == int(i == j)
                     for i in I for j in I), "inverse")
        code = set(w["code"])
        need(len(code) == n*n and all(x == x2 for x, _, x2, _ in code), "repeated coordinate")
        for x, y, _, b in code:
            for j in I:
                need(sum(g[j][k]*f[k][x]*f[k][y] for k in I) % q == int(j == b),
                     "translation")
                need(sum(g[j][k]*g[k][x]*f[k][y] for k in I) % q ==
                     w["scale"] * int(j == (y-x) % n) % q, "inverse phase")
        for mask in range(1, 15):
            def size(bits):
                return len({tuple(row[j] for j in range(4) if bits >> j & 1) for row in code})
            rank = Fraction(size(mask)*size(15^mask), len(code))
            need(rank == (n*n if mask in (3, 6, 9, 12) else n), "cut rank")
        h, b, d = w["rectangle"]
        need(h > 0 and b > 0 and d > 0 and d*d == h*h+b*b, "diagonal")
        bits = n.bit_length()-1
        need(n == 2**bits and w["sum_bits"] == bits*(h+b), "sum code")
        need(w["phase_bits"] == w["inverse_bits"] == bits*(h+d), "phase price")
        need(w["log_phi"] == Fraction(w["phase_bits"], h+b), "flat normalization")
        # Actual quadratic character of the four units modulo five, in generator order.
        units = [pow(z, j, q) for j in I]
        signs = [1 if pow(u, (q-1)//2, q) == 1 else -1 for u in units]
        need(len(set(units)) == q-1 and len(w["weights"]) == n and
             sum(w["weights"]) == 2*n and sum(signs) == 0, "character domain")
        need(sum(s*a for s, a in zip(signs, w["weights"])) == w["coefficient"],
             "arithmetic coefficient")

    def leaf(w):
        m, k, r, n = (w[key] for key in ("m", "k", "petals", "n"))
        need(n >= 0 and k >= 1 and m == 2*(n+1) and r >= 3, "orders")
        atoms, op = w["atoms"], w["op"]
        need(op in ("+", "*") and all(x > 0 for x in atoms), "positive rational control")
        fold = sum if op == "+" else prod
        # The test ranges over multisets, even when a single chosen word is simple.
        supports = defaultdict(set)
        for c in product(range(m+1), repeat=len(atoms)):
            if 0 < sum(c) <= m*k:
                v = fold(x for x, copies in zip(atoms, c) for _ in range(copies))
                supports[sum(c), v].add(frozenset(i for i, j in enumerate(c) if j))
        for fam in supports.values():
            for sets in combinations(fam, r):
                need(sum(map(len, sets)) != len(set().union(*sets)), "disjoint multisets")
        labels = w["labels"]
        need(all(len(S) == len(set(S)) == k and all(0 <= i < len(atoms) for i in S)
                 for S in labels), "subset label")
        A = [fold(atoms[i] for i in S) for S in labels]
        B, weights = w["B"], w["weights"]
        need(len(A) == len(set(A)) == len(weights) > 0, "single representative")
        need(len(B) == len(set(B)) > 0 and all(b > 0 for b in B), "second set")
        def project(x):
            if op == "+":
                return x % w["mod"]
            val = []
            for p in (2, 3, 5):
                j = 0
                while x % p == 0:
                    x //= p
                    j += 1
                val.append(j % w["mod"])
            need(x == 1, "valuation support")
            return tuple(val)
        mixed = Counter(fold((a, b)) for a in A for b in B)
        counts, weighted, profiles = Counter(), Counter(), defaultdict(Counter)
        for word in product(range(len(A)), repeat=m):
            x = fold(A[i] for i in word)
            counts[x] += 1
            weighted[x] += prod(weights[i] for i in word)
            c = Counter(j for i in word for j in labels[i])
            slots = frozenset((j, t) for j, v in c.items() for t in range(1, v+1))
            profiles[x][slots] += 1
        values = set(A) | set(B) | set(counts) | set(mixed)
        need(len({project(x) for x in values}) == len(values), "quotient wrap")
        budget = factorial(m*k)*(r-1)**(m*k)
        R = budget * m**(m*k)
        need(all(len(p) <= budget and max(p.values()) <= m**(m*k)
                 for p in profiles.values()), "profile allocations")
        need(max(counts.values()) <= R and max(counts.values()) == w["largest"],
             "ordered multiplicity")
        # Orthogonality computes the normalized complex moment by coefficient extraction.
        moment = sum(a*a for a in weighted.values())
        need(moment == w["moment"] and moment <= R*sum(a*a for a in weights)**m,
             "weighted moment")
        a, b = len(A), len(B)
        E = sum(c*c for c in mixed.values())
        need(E**m <= R*a**m*b**(m+1) and len(mixed)**m*R*b >= (a*b)**m
             and len(mixed) == w["image"], "mixed Holder")
        need(len(counts)*R >= a**m, "many terms")
        # d=1, h=m. Compare to a single level below each printed tower, in bits.
        need(R.bit_length() <= 10**9*(n+1)**2+1 and
             R.bit_length() <= 10**9*m**4*(n+1)**2+2, "printed budgets")
        need(R < w["strict_cap"], "strict sufficient cap")

    def verify(w):
        transform(w["fourier"])
        for data in (w["add"], w["mul"]):
            leaf(data)

    common = dict(m=4, k=2, petals=3, n=1, labels=[(0,1),(0,2),(0,3),(1,3),(2,3)],
                  weights=[1,-2,3,1,-1], B=[1,2,3,4], strict_cap=2**40)
    good = dict(
        fourier=dict(length=4, pascal=2, residue=3, field=5, root=2, scale=4, sign=-1,
                     code=[(x,y,x,(x+y)%4) for x in range(4) for y in range(4)],
                     rectangle=(3,4,5), phase_bits=16, inverse_bits=16, sum_bits=14,
                     log_phi=Fraction(16,7), weights=[3,1,3,1], coefficient=4),
        add=dict(common, op="+", atoms=[20,21,400,401], mod=4096,
                 largest=61, moment=187312, image=14),
        mul=dict(common, op="*", atoms=[3,6,5,10], mod=32,
                 largest=61, moment=187312, image=16))
    verify(good)
    second = deepcopy(good)
    second["fourier"].update(root=3, weights=[2]*4, coefficient=0)
    verify(second)
    code = good["fourier"]["code"]
    trials = [
        ("non-power Pascal", "fourier", "pascal", 3, "prime power"),
        ("untranslated target", "fourier", "residue", 0, "prescribed sum"),
        ("nonunit order", "fourier", "field", 2, "unit order"),
        ("unit without splitting", "fourier", "field", 3, "primitive root"),
        ("imprimitive phase", "fourier", "root", 4, "primitive root"),
        ("unscaled inverse", "fourier", "scale", 1, "inverse"),
        ("wrong inverse sign", "fourier", "sign", 1, "inverse"),
        ("split reader", "fourier", "code", [(x,y,y,b) for x,y,_,b in code], "repeated coordinate"),
        ("drop shift", "fourier", "code", [(x,y,x,y) for x,y,_,_ in code], "translation"),
        ("diagonal for inverse", "fourier", "inverse_bits", 14, "phase price"),
        ("normalize by diagonal", "fourier", "log_phi", Fraction(16,5), "flat normalization"),
        ("infer cancellation", "fourier", "coefficient", 0, "arithmetic coefficient"),
        ("short moment", "add", "m", 3, "orders"),
        ("simple subsets only", "add", "atoms", [3,2,4,1,5], "disjoint multisets"),
        ("repeat an atom", "add", "labels", [(0,0)] + common["labels"][1:], "subset label"),
        ("duplicate presentation", "mul", "labels", common["labels"][:-1]+[(1,2)], "single representative"),
        ("wrap additive fibers", "add", "mod", 4, "quotient wrap"),
        ("wrap valuations", "mul", "mod", 2, "quotient wrap"),
        ("forget permutations", "mul", "largest", 1, "ordered multiplicity"),
        ("erase signed weights", "add", "weights", [1]*5, "weighted moment"),
        ("all products distinct", "mul", "image", 20, "mixed Holder"),
        ("weak cap at equality", "add", "strict_cap", factorial(8)*8**8, "strict sufficient cap")]
    rejected = []
    for name, group, key, value, reason in trials:
        altered = deepcopy(good)
        altered[group][key] = value
        try:
            verify(altered)
        except ValueError as error:
            if str(error) != reason:
                raise
            rejected.append("D2 " + name)
        else:
            raise AssertionError(name)
    return rejected


def seat_d3():
    """All Fourier prices, R11 intervals and marked lattices use integer arithmetic."""
    from fractions import Fraction as F
    from math import comb, factorial
    from copy import deepcopy

    def need(ok, msg):
        if not ok:
            raise ValueError(msg)

    # First 39 R11 upper endpoints, rounded up to 1e-11 by Intake 3.
    upper = [
        4835414948391, 2063721245034, -148452015064, -188045915692, -68514181103, 17990311550, -62059157543,
        -137851942421, 56600882942, 528345964337, 718370031416, 336004924937, 84340935903, 59787527129,
        -263138988443, -615376610490, -304801230253, 183769668512, 187557591006, -494746934039, -716630456043,
        -399683428988, -142354039701, 22764412373, 366809347328, 369174570739, 243028273441, 498286375543,
        821022473068, 243575501473, -208214672308, -147178072962, -468850103131, -209760618557, 113126478637,
        -216096047156, -165542536134, 288616858892, -77819417322]
    # R11 GOALS[0][:39], in source order. Bind every upper rounding.
    goals = """48.3541494839071895295740498562848477132213736345082872130911 1.44e-14
20.6372124503319220200303512339794605153950484762450837163510 1.67e-14
-1.48452015064573113058636460056976601400195676612619012883011 1.78e-14
-1.88045915692171937638514495981503557958994371308852437213978 2.13e-14
-0.685141811039784118574511259280848429548868297675000780808943 2.82e-14
0.179903115496202622869982237606393583531666816603115469194609 3.63e-14
-0.620591575434523714962784452648711490076869534296137682030707 5.34e-14
-1.37851942421103243372691460809776927833876735375505013005148 1.05e-13
0.566008829418659715508606264502589670388107723049507654246889 2.27e-13
5.28345964336916228395852134472712615425177207297122594743695 2.75e-13
7.18370031415260640037051663330865105367656629432339129492954 3.01e-13
3.36004924936080853165275352264765260663843678249988051128030 3.25e-13
0.843409359028904965209465458963307885384854014417439245424528 5.49e-13
0.597875271283473070500407599250824920725992587155697583579095 1.01e-12
-2.63138988443575307141767883020444524508523628259619036834634 1.48e-12
-6.15376610490839704985296342080622267557072308590018568892068 2.11e-12
-3.04801230254178723646265576625283074749676415633124918613088 3.17e-12
1.83769668510946764908904635122705781711052131776739119054409 4.90e-12
1.87557591004385653941513351363419558615674858248266735610221 7.87e-12
-4.94746934040356959364535981240026436024056177468945237555146 1.29e-11
-7.16630456045227299891574726376338380194812092378763289172113 2.05e-11
-3.99683428991926450033527106994091732818179258153206529360105 3.19e-11
-1.42354039706354058777410678963753508408539915242066932735317 4.96e-11
0.227644123650854567265028864288704519123049202635485127809448 7.76e-11
3.66809347315120104494810923009002671270454708527031757677695 1.23e-10
3.69174570719012870146980303115202287565540277618535851242476 1.96e-10
2.43028273409389048101959647399002446258247314369459388207820 3.15e-10
4.98286375492154971326728417121403308679180212681091210452696 5.04e-10
8.21022472986849700932199722262693649994790902849042371372864 8.07e-10
2.43575501343552876559573381535707493776557505087492447548711 1.29e-9
-2.08214672514074007904317877726064129033060603616035151440361 2.06e-9
-1.47178073290343471468218872801610533135290697369604502536872 3.28e-9
-4.68850103655081362601967635160426547124936667761430909395549 5.24e-9
-2.09760619395345666970406503496971758106198573781099142933285 8.38e-9
1.13126477286589883297275858005139433575304752142354543457488 1.35e-8
-2.16096049306356249766073040284718514723112158961960783580346 2.15e-8
-1.65542539584924305074541182504105463579276652916971476931842 3.45e-8
2.88616853361163590986785192514815221469701459828953442783262 5.53e-8
-0.778194262125176740842033616069652145259193153690704040053021 8.89e-8"""
    for line,cap in zip(goals.splitlines(),upper,strict=True):
        m,e = map(F,line.split())
        need(cap-1 < 10**11*(m+e) <= cap, "R11 endpoint")
    # Nonnegative rows are scaled by 10^12. Label 0 denotes exp(17 z^2 / 2).
    Q = 10**12
    dual = {
        0: ([
            51104962661, 96609344490, 94324866119, 89459260111, 83900540376, 78104458900, 71582408920,
            64810960657, 57914371615, 50973678015, 44253452956, 37870515501, 31916556083, 26503912524,
            21680953868, 17466420325, 13859309751, 10829950840, 8334018157, 6315265654, 4711420215,
            3460450075, 2501546664, 1779479677, 1245457271, 857110268, 579954783, 385580847,
            251428310, 160894294, 100835370, 61554032, 36718560, 21271628, 11775275,
            6360129, 3175491, 1337523, 687442], 200000000, [
            0]),
        21: ([
            109400790143, 210735100952, 200493614283, 184851608825, 167562389326, 150481608782, 133967252326,
            118742479631, 104890513136, 92280388956, 80868951647, 70475768514, 60943782247, 52204513875,
            44205898073, 36933414920, 30400907240, 24620891086, 19598363168, 15320371672, 11752806669,
            8842899355, 6521948852, 4712667388, 3334450914, 2308428234, 1562603834, 1033122031,
            666081939, 418302701, 255244072, 150730792, 85999897, 47092121, 24461219,
            12053196, 5415677, 2078291, 805159], 600000000, [
            0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 37433051342, 80084004173, 62140255050,
            78191036325, 0, 41952444987, 0, 236007920806, 299929713873, 1000000000000,
            0]),
        38: ([
            406472330148, 768093576114, 725726820437, 658070753217, 585522764751, 517828691244, 455731589987,
            402926674531, 358972161672, 322147579764, 291715684160, 266325533987, 244795434934, 226325091769,
            209871345808, 194347078885, 178815229098, 162562473106, 145270200470, 127050200997, 108371687107,
            89924945355, 72450860757, 56600291277, 42829319943, 31361181883, 22202552670, 15180525833,
            10009778597, 6355920077, 3876675939, 2263322499, 1260659888, 665300558, 329189378,
            151490796, 62642151, 21987267, 6952455], 5000000000, [
            0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0,
            451741246763, 178125646401, 308860221218, 84861603976, 0, 0, 0,
            216595019027, 355500785501, 646719225436, 794538180477, 987747846750, 1000000000000, 995288043450,
            824541141865, 647894553624, 377740470062, 178401530472, 0, 0, 139870841202,
            492970220106, 1000000000000, 1000000000000, 0]),
    }
    # R11 SEEDS at units of 10^-6 truncated toward zero. Encode x * 10^8 + y.
    seeds = [
        [
            26593400422815, 34392200754208, 41331401038534, 45044801305284, 46373001572744, 46824401849313, 47351402121137, 46536102381985, 43635602639040, 37455402895382,
            3097235, 21656903198459, 6070503207576, 23413203610347, 3740718, 3812604, 20960003952640, 10094404284278, 5469604337841, 4405529,
            23080004675624, 23076404944352, 2385705129234, 17788505270289, 5551527, 9283505584071, 5779144, 5792510, 6789506127377, 6161982,
            6397830, 4782006437633, 6514715, 2147006819841, 6826967, 2025907056835, 2073407056998, 7158868, 7692767, 7724930,
            615807773163, 817107773243, 7829362, 8142859, 8206483, 8274718, 8445701, 8518255, 8584721, 8669360,
            8778378, 8852643, 8919839, 8986545, 9066308, 9169154, 9291054, 9422333, 9545340, 9651613,
            9731759, 9796965, 9862669, 9947265, 10020592, 10104769, 10206328, 10289357, 10399439, 10479737,
            10574379, 10638358, 10727359, 10800808, 10904642, 11048171, 11174804, 11338375, 11467397, 11570936,
            11665648, 11725654, 11773582, 11806627, 11839605, 11872249, 11915794, 11967300, 12044114, 12128762,
            12240848, 12360417, 12509618, 12665296, 12829955, 12976405, 13119989, 13262700, 13375529, 13473098,
            13560127, 13635413, 13682366, 13727618, 13754297, 13774941, 13789633, 13805109, 13847372, 13884747,
            13934581, 13997654, 14073849, 14162397, 14262068, 14371279, 14488154, 14610654, 14736780, 14864766,
            14993187, 15120919, 15247012, 15370543, 15490520, 15605857, 15715419, 15818108, 15912966, 15999292,
            16076756, 16145527, 16206357, 16260602, 16310130, 16357139, 16403891, 16452456, 16504505, 16561196,
            16623167, 16690591, 16763293, 16840857, 16922737, 17008344, 17097104, 17188497, 17282079, 17377485,
            17474432, 17572703, 17672130, 17772583, 17873944, 17976098, 18078929, 18182321, 18286130, 18390156,
            18494145, 18597823, 18700916, 18803148, 18904205, 19003724, 19101325, 19196665, 19289446, 19379384,
            19466206, 19549700, 19629763, 19706422, 19779830, 19850267, 19918146, 19984005, 20048466, 20112197,
            20175859, 20240062, 20305326, 20372060, 20440549, 20510963, 20583371, 20657765, 20734080, 20812215,
            20892051, 20973459, 21056308, 21140468, 21225808, 21312196, 21399491, 21487548, 21576211, 21665316,
            21754692, 21844167, 21933570, 22022741, 22111535, 22199826, 22287518, 22374535, 22460833, 22546389,
            22631203, 22715289, 22798674, 22881394, 22963487, 23044999, 23125979, 23206481, 23286570, 23366322,
            23445824, 23525179, 23604503, 23683924, 23763581, 23843614, 23924161, 24005357, 24087318, 24170145,
            24253914, 24338672, 24424438, 24511200, 24598912, 24687496, 24776845, 24866820, 24957257, 25047970,
            25138757, 25229409, 25319717, 25409480, 25498514, 25586661, 25673790, 25759799, 25844621, 25928217,
            26010577, 26091714, 26171666, 26250487, 26328247, 26405028, 26480919, 26556015, 26630414, 26704213,
            26777504, 26850375, 26922907, 26995168, 27067222, 27139120, 27210906, 27282614, 27354273, 27425909,
            27497542, 27569189, 27640867, 27712589, 27784368, 27856211, 27928126, 28000115, 28072177, 28144309,
            28216505, 28288757, 28361060, 28433406, 28505791, 28578213, 28650675, 28723181, 28795736, 28868350,
            28941033, 29013793, 29086640, 29159581, 29232623, 29305768, 29379020, 29452377, 29525838, 29599401,
            29673061, 29746817, 29820663, 29894596, 29968614, 30042715, 30116897, 30191160, 30265502, 30339924,
            30414425, 30489007, 30563668, 30638409, 30713230, 30788128, 30863103, 30938152, 31013276, 31088472,
            31163739, 31239073, 31314472, 31389936, 31465463, 31541051, 31616697, 31692401, 31768162, 31843977,
            31919846, 31995769, 32071745, 32147772, 32223851, 32299979, 32376156, 32452381, 32528651, 32604966,
            32681322, 32757718, 32834150, 32910618, 32987117, 33063647, 33140205, 33216791, 33293403, 33370042,
            33446707, 33523399, 33600118, 33676866, 33753642, 33830446, 33907279, 33984138, 34061023, 34137930,
            34214856, 34291799, 34368754, 34445717, 34522686, 34599658, 35047681, 35125188, 35202674, 35280139,
            35357583, 35435006, 35512408, 35589789, 35667150, 35744490, 35821809, 35899108, 35976387, 36053645,
            36130882, 36208100, 36285297, 36362474, 36439631, 36516768, 36593885, 36670981, 36748058, 36825116,
            36902153, 36979171, 37056169, 37133147, 37210106, 37287046, 37363966, 37440866, 37517748, 37594610,
            37671452, 37748276, 37825081, 37901866, 37978632, 38055380, 38132109, 38208818, 38285509, 38362182,
            38438835, 38515470, 38592086, 38668684, 38745263, 38821824, 38898367, 38974891, 39051397, 39127884,
            39204354, 39280805, 39357238, 39433653, 39510050, 39586429, 39662790, 39739134, 39815459, 39891767,
            39968057, 40044329, 40120584, 40196821, 40273041, 40349243, 40425428, 40501595, 40577745, 40653878,
            40729993, 40806091, 40882172, 40958236, 41034282, 41110312, 41186325, 41262320, 41338299, 41414261,
            41490206, 41566134, 41642046, 41717940, 41793819, 41869680, 41945525, 42021353, 42097165, 42172960,
            42248739, 42324502, 42400248, 42475978, 42551691, 42627389, 42703070, 42778735, 42854384, 42930017,
            43005634, 43081234, 43156819, 43232388, 43307941, 43383479, 43459000, 43534506, 43609996, 43685470,
            43760928, 43836371, 43911799, 43987210, 44062607, 44137987, 44213353, 44288703, 44364037, 44439357,
            44514661, 44589949, 44665223, 44740481, 44815724, 44890952, 44966165, 45041363, 45116546, 45191714,
            45266867, 45342005, 45417128, 45492236, 45567329, 45642408, 45717472, 45792521, 45867555, 45942575,
            46017580, 46092571, 46167547, 46242509, 46317456, 46392388, 46467306, 46542210, 46617099, 46691975,
            46766835, 46841682, 46916514, 46991332, 47066136, 47140925, 47215701, 47290462, 47365210, 47439943,
            47514663, 47589368, 47664060, 47738737, 47813401, 47888051, 47962687],
        [
            142159, 736217, 1080961, 1459477, 1546008, 1785371, 2248545, 2770587, 3238399, 3474027,
            3884296, 3992140, 4290417, 4685290, 4997209, 5345117, 2306205544382, 5996487, 6457923, 6839140,
            12937907175321, 7646212, 291108111811, 8378456, 1387708867759, 9137564, 9650507, 9952075, 10115359, 10651520,
            2682110794541, 11700412, 11717168, 11717569, 11742422, 11817123, 12646642, 13171582, 13386022, 13541699,
            13734175, 14034909, 14294136, 14484271, 14831151, 14918787, 15568273, 16068668, 16097090, 16464894,
            16579758, 16811961, 16983854, 17191853, 17420224, 17709650, 18022240, 18356973, 18681557, 18983098,
            19255424, 19529126, 19771508, 20003854, 20237376, 20484599, 20748879, 21028672, 21314728, 21617487,
            21905392, 22166192, 22457121, 22696595, 22935449, 23164550, 23425004, 23683891, 23947954, 24222180,
            24509901, 24811650, 25122677, 25432816, 25731382, 26012320, 26275283, 26523443, 26760977, 26991378,
            27217549, 27442213, 27661795, 27887236, 28119942, 28346589, 28581502, 28815247, 29050719, 29286580,
            29523675, 29761427, 30000017, 30239376, 30479512, 30720369, 30962001, 31204245, 31447675, 31691957,
            31937624, 32184315, 32432123, 32680903, 32930607, 33180958, 33432170, 33683401, 33935854, 34186793,
            34439419, 35086860, 35340869, 35594732, 35848447, 36102018, 36355446, 36608731, 36861875, 37114879,
            37367744, 37620471, 37873062, 38125518, 38377839, 38630027, 38882084, 39134009, 39385804, 39637471,
            39889009, 40140421, 40391706, 40642867, 40893904, 41144817, 41395609, 41646279, 41896829, 42147260,
            42397572, 42647766, 42897844, 43147805, 43397652, 43647384, 43897002, 44146508, 44395902, 44645185,
            44894358, 45143421, 45392375, 45641221, 45889959, 46138591, 46387117, 46635537, 46883853, 47132065,
            47380174, 47628181, 47876085],
        [
            243936, 894884, 1162721, 1493980, 1921572, 2203335, 2528621, 2955584, 3087126, 3201929,
            3742627, 4160076, 4306202, 4882503, 5110750, 5265164, 5557909, 5711789, 5846164, 6445311,
            6445581, 6795884, 6952382, 7394658, 7834600, 8102257, 8394200, 8750925, 9219859, 9377472,
            9638005, 10014949, 10224512, 10657070, 10831946, 11062132, 11142184, 11606941, 12048344, 12286867,
            12448056, 12663891, 12973098, 13316072, 13593474, 13775551, 13918924, 14117175, 14362642, 14730262,
            15182327, 15570079, 15841575, 16000525, 16088267, 16285833, 16497407, 16831126, 17265093, 17586519,
            17940283, 18241218, 18497178, 18723290, 18954256, 19193714, 19449246, 19706393, 19970303, 20229323,
            20528864, 20816469, 21101780, 21385098, 21663797, 21939471, 22207221, 22467580, 22720141, 22968381,
            23215108, 23462104, 23714627, 23976151, 24250784, 24540878, 24843865, 25153501, 25460631, 25756206,
            26034801, 26295539, 26540745, 26774392, 27001198, 27224063, 27446004, 27668447, 27892187, 28118110,
            28346067, 28576062, 28807458, 29041060, 29275960, 29513162, 29751172, 29988268, 30225842, 30463085,
            30700364, 30938065, 31176602, 31416625, 31658253, 31901823, 32147183, 32394134, 32642281, 32891114,
            33140995, 33390451, 33640103, 33889707, 34139527, 34389507, 35086854, 35340865, 35594728, 35848445,
            36102016, 36355444, 36608730, 36861874, 37114878, 37367743, 37620471, 37873062, 38125518, 38377839,
            38630028, 38882084, 39134010, 39385805, 39637472, 39889011, 40140422, 40391708, 40642869, 40893905,
            41144819, 41395611, 41646281, 41896831, 42147261, 42397573, 42647768, 42897845, 43147807, 43397653,
            43647386, 43897004, 44146510, 44395904, 44645187, 44894360, 45143423, 45392377, 45641223, 45889961,
            46138593, 46387119, 46635539, 46883855, 47132068, 47380177, 47628183, 47876087],
    ]
    S = 10**64
    unit = (S, 0)

    def mul(a, b):
        x, y = a
        u, v = b
        return ((x*u-y*v)//S, (x*v+y*u)//S)

    def cexp(x, y, den):
        # Horner at argument /16, magnitude <= 5, then 4 squarings.
        need(x*x + y*y <= (80*den)**2 and 8*x <= 17*den, "exponential range")
        a, b = unit
        for j in range(96, 0, -1):
            v = den * 16 * j
            a, b = S+(x*a-y*b)//v, (y*a+x*b)//v
        z = (a, b)
        for _ in range(4):
            z = mul(z,z)
        return z

    def spline(x, y, den):
        e = cexp(x,y,4*den)
        f = cexp(-x,-y,4*den)
        a,b = e[0]-f[0], e[1]-f[1]
        r = x*x+y*y
        g = (2*den*(a*x+b*y)//r, 2*den*(b*x-a*y)//r)
        for _ in range(3):
            g = mul(g,g)
        e,f = mul(e,e),mul(f,f)
        vals = [g[0]]
        h = g
        for j in range(38):
            g,h = mul(e,g),mul(f,h)
            vals.append((g[0]+h[0])//2)
        return vals

    def power(z):
        p = [unit]
        for _ in range(39):
            p.append(mul(p[-1],z))
        return p

    def node(x,y,den,kind,prices):
        a,b = x*x-y*y,2*x*y
        d = den*den
        u,v = 9*d-4*a,4*b
        K = 6*d*S*u//(u*u+v*v)
        h = spline(x,y,den)
        if kind < 2:
            r = (d-a)**2+b*b
            t = ((d-a)*d*S//r,b*d*S//r)
            p,q = power(t),power((S-t[0],-t[1]))
        out = []
        for n,(c,k,weights) in prices.items():
            margin = k*K + sum(u*v for u,v in zip(c,h,strict=True))
            if n==0:
                if kind==0:
                    margin -= Q*cexp(17*a,17*b,2*d)[0]
            elif kind < 2:
                margin -= sum(w*comb(n,j)*mul(p[j+1],q[n-j])[0]
                              for j,w in enumerate(weights) if w)
            out.append(margin - Q*(S//10**8))
        return out

    deg = 20

    def lagrange(i):
        p = [(-1)**(deg-i)*comb(deg,i)]
        for j in range(deg+1):
            if j!=i:
                p = [(deg-j)*u-j*v for u,v in zip([0]+p,p+[0])]
        return p

    mat = list(zip(*(lagrange(i) for i in range(deg+1))))

    def certify(coeff,depth=0):
        if min(coeff)>0:
            return 1
        need(depth<12 and min(coeff[0],coeff[-1])>0, "edge price")
        # On the two half intervals, use (2U+V,V) and (U,U+2V).
        left = [2**(deg-k)*sum(coeff[i]*comb(deg-i,k-i) for i in range(k+1))
                for k in range(deg+1)]
        right = [2**k*sum(coeff[i]*comb(i,k) for i in range(k,deg+1))
                 for k in range(deg+1)]
        return certify(left,depth+1)+certify(right,depth+1)

    def panels(prices):
        count=leaves=0
        for x,y,dx,dy,m,kind in [(0,331,500,0,64,0), (500,331,0,2669,342,0),
                                  (500,3000,0,3000,32,1),(500,6000,0,44000,470,2)]:
            den=1000*m*deg
            for s in range(m):
                samples = [node(x*m*deg+dx*j,y*m*deg+dy*j,den,kind,prices)
                           for j in range(s*deg, (s+1)*deg+1)]
                for vals in zip(*samples):
                    coeff = [sum(a*b for a,b in zip(row,vals)) for row in mat]
                    leaves += certify(coeff)
                    count += 1
        return count,leaves

    def caps(prices):
        for n,(c,u,w) in prices.items():
            need(len(c)==39 and min(c)>0 and 0<u<Q,"budget signs")
            need(len(w)==n+1 and min(w)>=0 and max(w)<=Q and not any(w[:11])
                 and w[n]==0,"Bernstein range")
            cap = (sum(q*(F(m,10**11)-5) for q,m in zip(c,upper)) + F(89,3)*u)/Q
            L = sum(q*(F(9,7)**j+1) for j,q in enumerate(c))/(2*Q)
            need(L < 200 and (2*L*F(4,50)**8 + F(1,50**8)) * 2504 < F(u,Q),"tail")
            need(cap < -F({0:33482, 21:15224, 38:422732}[n], 100000), "dual price")

        need(3**5*5**97*10**64 < factorial(97),"exponential remainder")
        need(20**20*2**20*10**13 < factorial(20)*10**30,"roundoff")
        near = 2*F(89,39)**38 * F(1,16)**21
        far = 2*F(17,9)**38 * F(1,16)**21
        base = F(400,factorial(21))*F(63,32)**21 + F(3,32)**21
        need(base+max(near,far)<F(1,10**9),"interpolation")
        need(all(2**n * F(1,36)**(k+1) * F(37,36)**(n-k) < F(1,10**9)
                 for n,k in [(21,11),(38,14)]),"rational omission")
        need(not any(prices[38][2][:14]),"far order")
        need(all(2**n * F(1,50)**(2*k-6) * F(2501,2500)**(n-k) < 1
                 for n,k in [(21,11),(38,14)]),"rational tail")

    def boxes(groups,radii):
        den=10**6
        eps=F(1,10**40)
        need(len(groups)==len(radii)==3,"linked companions")
        for ids,(orbits,R,count,rmin,nq) in enumerate(zip(groups,radii,[537,173,178],
                                                         [432,282,457],[28,5,0])):
            need(len(orbits)==count and R>=rmin,"motion and coverage")
            quartets=last=0
            lo=[F(0)]*3
            hi=[F(0)]*3
            for data in orbits:
                x,y=divmod(data,10**8)
                need(y>last and R<y<48*den-R and x+R<den//2 and
                     (not x or x>R),"reflected strip")
                last=y
                quartets+=bool(x)
                m=4 if x else 2
                if y-R>=3*den:
                    err=F(1,2**74)
                    c=mag=F(0)
                else:
                    v=17*(x*x-y*y)
                    c=F(cexp(v,34*x*y,2*den*den)[0],S)
                    mag=F(cexp(v,0,2*den*den)[0],S)
                    rad=F(3*R,2) if x else R
                    b=F(17,2*den*den)*rad*(2*(x+y)+rad)
                    need(b<1,"box exponential remainder")
                    err=eps+(mag+eps)*b/(1-b)
                for j,d in enumerate([c,abs(c),mag]):
                    lo[j]+=m*(d-err)
                    hi[j]+=m*(d+err)
            need(quartets==nq,"orbit count")
            # The three signed, absolute-real, and full-modulus enclosures
            # include the inverse-quantile tail beyond 48.
            bounds = [[(-572,-545),(547,574),(1671,1699)],
                      [(1703,1706)]*3,[(1205,1211)]*3][ids]
            for l,h,(a,b) in zip(lo,hi,bounds,strict=True):
                need(F(a,1000) < l-F(1,2**431) and h+F(1,2**431) < F(b,1000),
                     "moving Gaussian enclosure")


    def marked(w):
        B,D,r = w["B"],w["D"],w["r"]
        b2 = F(3,4)
        def det(A):
            return A[0][0]*A[1][1]-A[0][1]*A[1][0]
        def val(A,i,j):
            return tuple(i*x+j*y for x,y in zip(*A,strict=True))
        need(len(B)==len(D)==2 and all(len(p)==2 for p in B+D),"no added labels")
        need(r>0 and det(B)==r and det(B)*det(D)==1,"covolume and index")
        # Recover the integral columns in the original labelled basis, before scaling.
        pull = [(x-F(1,2)*y,y) for x,y in B]
        need(all(a.denominator==1 for col in pull for a in col)
             and det(pull)==1 and pull[0]==(1,0),"integral marked pullback")
        for i in (0,1):
            for j in (0,1):
                need(sum(x*y for x,y in zip(B[i],D[j]))==int(i==j),"marked dual")
        sh=sd=0
        for i in range(-4,5):
            for j in range(-4,5):
                x,y=val(B,i,j)
                a,b=val(D,i,j)
                u=(x*x+b2*y*y)/r
                v=r*(b2*a*a+b*b)
                need(u==i*i+i*j+j*j and v==i*i-i*j+j*j,"shell marks")
                sh+=int(u==1)
                sd+=int(v==1)
        need(sh==sd==6,"contact counts")
        # g(x)=amp*b*f(sqrt(scale*b)*x). g(0), hat g(0), scaled threshold.
        amp,scale=w["pack"]
        need(scale>0 and amp==1 and amp/scale==1,"packing scale")
        # Minimum squared length 1/b gives the extremal rank-two packing constant.
        need(w["packing_square"]*b2==1,"rank-two packing loss")
        c,d=w["weights"]
        need(c>=0 and d>=0,"Fourier sign")
        phase=(-1)**sum(x*y for x,y in zip(B[0],D[0]))
        for e,cost in zip((1,-1),w["costs"],strict=True):
            spectral=c*(1+e)**2+d*(1+e*phase)**2
            need(cost==spectral==2*(c+d)+2*e*(c+d*phase),"signed Fourier energy")

    def validate(w):
        marked(w)
        caps(w["duals"])
        boxes(w["orbits"],w["radii"])
        count,leaves=panels(w["duals"])
        need(count==2724 and leaves>=count,"complete boundary")
        return leaves

    clean = {
        "B":[[F(1),F(0)],[F(1,2),F(1)]],
        "D":[[F(1),-F(1,2)],[F(0),F(1)]],
        "r":F(1), "pack":[F(1),F(1)], "weights":[2,1], "costs":[8,4],
        "packing_square":F(4,3), "orbits":seeds, "radii":[432,282,457], "duals":dual
    }
    need(validate(clean) == 2731, "baseline positive leaves")
    changes = [
        ("dual_inverse_not_transpose", ("D",), [[1,0],[-F(1,2),1]]),
        ("proper_sublattice", ("B",0,0), 2),
        ("scaled_index_same_normalized_Gram", (), {
            "B":[[2*a for a in v] for v in clean["B"]],
            "D":[[a/2 for a in v] for v in clean["D"]], "r":F(4)}),
        ("false_rank_two_constant", ("packing_square",), F(1)),
        ("tight_frame_padding", ("B",), clean["B"]+[[1,-1]]),
        ("packing_area_factor", ("pack",1), 2),
        ("negative_dual_mode", ("weights",1), -1),
        ("absolute_for_signed_energy", ("costs",1), 8),
        ("frozen_first_block", ("radii",0), 0),
        ("underpriced_companion_motion", ("radii",2), 456),
        ("missing_last_orbit", ("orbits",1), seeds[1][:-1]),
        ("shift_first_quartet", ("orbits",0,0), seeds[0][0]+60000),
        ("incorrect_spline_price", ("duals",21,0,0), 2*dual[21][0][0]),
        ("false_gaussian_majorant", ("duals",0,0,0), dual[0][0][0]//2),
        ("drop_Poisson_tail_budget", ("duals",38), (dual[38][0],1,dual[38][2])),
        ("negative_Bernstein_weight", ("duals",21,2,12), -1),
        ("overweight_Bernstein_column", ("duals",38,2,36), Q+1),
        ("charge_center_twice", ("duals",38,2,38), Q),
        ("unpriced_far_power", ("duals",38,2,11), Q)
    ]
    rejected=[]
    for name,path,value in changes:
        trial=deepcopy(clean)
        dest=trial
        for key in path[:-1]:
            dest=dest[key]
        if path:
            dest[path[-1]]=value
        else:
            dest.update(value)
        try:
            validate(trial)
        except ValueError:
            rejected.append("D3_"+name)
        else:
            raise AssertionError("D3 accepted "+name)
    return rejected


def seat_d4():
    """Exact D4 controls. Huge SI exponents are compared symbolically in section D4."""
    from fractions import Fraction as Q
    from itertools import combinations, product
    from math import gcd, prod

    def require(ok, reason):
        if not ok:
            raise ValueError(reason)

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y, strict=True))

    def plus(x, y, m=1):
        return tuple(a+m*b for a, b in zip(x, y, strict=True))

    def det(A):
        if not A:
            return 1
        return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in A[1:]])
                   for j, x in enumerate(A[0]) if x)

    def index(B):
        return gcd(*(det([[row[i] for i in cols] for row in B])
                     for cols in combinations(range(4), len(B))))

    def valuation(q, p):
        q = abs(Q(q))
        require(q != 0, "vanishing evaluation")
        n, d = q.numerator, q.denominator
        v = 0
        while n % p == 0:
            v, n = v+1, n//p
        while d % p == 0:
            v, d = v-1, d//p
        return v

    # a+b*sqrt(2), sign and modulus comparisons without real approximation.
    def positive(x):
        a, b = x
        if a*b >= 0:
            return a+b > 0
        return (a > 0) == (a*a > 2*b*b)

    def greatest(L):
        z = L[0]
        for y in L[1:]:
            if positive(plus(y, z, -1)):
                z = y
        return z

    def absolute(x):
        return x if positive(x) else (-x[0], -x[1])

    def square(x):
        a, b = x
        return (a*a+2*b*b, 2*a*b)

    def norm(x):
        a, b = x
        return abs(a*a-2*b*b)

    def prefixes(X, signs):
        s = [(0, 0)]
        for x, e in zip(X, signs, strict=True):
            s.append(plus(s[-1], x, e))
        return s

    e1, e2, e3, e4 = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    v, w = (1, -1, 1, 0), (1, 1, 1, -1)
    f, g = plus(v, e1, 5), plus((2, -2, 2, 0), e1, 7)
    forms = [e1, plus(e2, e3, -1), (0, -1, -1, 1), e2, e4,
             plus(e1, e3), f, g, plus(g, f, 3)]
    base = dict(den=2, naive=[plus(w, v, -1), plus(w, v)],
                basis=[w, plus(v, w, 3)], quotient=3, gram=((4, 1), (1, 3)),
                delta=Q(3, 4), loss=Q(400, 179), minimum=3, naive_min=5,
                signs=[(1, -1, 1, -1)]*2, normal=v, diag=(0, 1, 2, 3),
                forms=forms, frames={0:(0, 1, 2, 3), 3:(3, 4, 5, 0),
                                    5:(3, 4, 5, 6), 7:(3, 4, 5, 7), 11:(3, 4, 5, 8)},
                finite2=2, scale=40)

    def verify(c, k):
        t = 3**k
        X = [(1, 0), (0, Q(t, 2)), (-1, Q(t, 2)), (0, t)]
        A = [tuple(c["den"]*a for a in col) for col in zip(*X)]
        require(all(x.denominator == 1 for r in A for x in r) and index([tuple(map(int, r)) for r in A]) > 0,
                "integral equations")
        B, N = c["basis"], c["naive"]
        require(index(B) == 1 and index(N) == 2, "saturation")
        require(all(dot(r, a) == 0 for r in B+N for a in A), "integer kernel")
        q = c["quotient"]
        R = [B[0], plus(B[1], B[0], -q)]
        G = tuple(tuple(dot(x, y) for y in R) for x in R)
        require(G == c["gram"] and G[0][0] > 0 and det(G) > 0, "Euclidean Gram")
        a, b = G[0]
        d, eta = c["delta"], Q(11, 20)
        require(eta*eta < d <= 1 and 2*abs(b) <= a and d*a <= G[1][1], "LLL")
        require(c["loss"] == (d-eta*eta)**(1-len(B)), "squared norm guarantee")
        for rows, key in [(N, "naive_min"), (R, "minimum")]:
            # Q(x,y) >= m*(x^2+y^2). A vector shorter than either axis
            # then lies inside the tested box, including equality.
            M = min(dot(r, r) for r in rows)
            m = M-abs(dot(*rows))
            require(m > 0 and 9*m > M, "enumeration bound")
            lengths = [dot(u, u) for i, j in product(range(-2, 3), repeat=2)
                       if i or j for u in [plus(tuple(i*z for z in rows[0]), rows[1], j)]]
            require(min(lengths) == c[key], key)
        require(a > c["minimum"] and a <= c["loss"]*c["minimum"], "approximation")
        s, other = c["signs"]
        require(s == other and len(s) == 4 and set(s) <= {-1, 1}, "one signing")
        traces, local = {}, [[], []]
        for sig in product((-1, 1), repeat=4):
            walk = prefixes(X, sig)
            traces[sig] = max(2*square(p)[0] for p in walk)
            for j, u in enumerate((1, -1)):
                local[j].append(greatest([absolute((x, u*y)) for x, y in walk]))
        require(traces[s] == min(traces.values()) == max(2*square(p)[0] for p in X),
                "joint prefix cost")
        require(all((-2, t) in costs and all(not positive(plus((-2, t), z, -1))
                                            for z in costs) for costs in local), "local optima")
        h = c["normal"]
        require(h == s[:3]+(0,) and prefixes(X, s)[3] == (0, 0), "collision pullback")
        # Coordinates of x' = diag(a^j)x on 1,a,a^2,a^3 with a^4=2.
        J = c["diag"]
        cols = []
        for j, (u, z) in zip(J, X, strict=True):
            b = [0]*4
            for i, val in [(j, u), (j+2, z)]:
                b[i % 4] += 2**(i//4)*val
            cols.append(b)
        require(det(cols) != 0, "quartic rational rank")
        L, frames = c["forms"], c["frames"]
        require(set(frames) == {0, 3, 5, 7, 11}, "all tested places")
        require(max(abs(x) for r in L for x in r) <= 27 and max(J) <= 3 and min(J) >= 0,
                "row height after pullback")
        values = [tuple(dot(r, col) for col in zip(*X)) for r in L]
        lines = []
        for p, I in frames.items():
            require(det([L[i] for i in I]) != 0, "independent frame")
            if p > 3:
                vals = [valuation(norm(values[i]), p) for i in I]
                require(sorted(vals) == [0, 0, 0, 2], "strict first line")
                lines.append(L[I[vals.index(2)]])
        require(index(lines) == 0 and all(index(pair) for pair in combinations(lines, 2)),
                "three distinct coplanar lines")
        # Same frame at every place over p. Product of finite evaluations
        # equals the p-part of the inverse absolute field norm.
        for degree, exps in [(2, (0,)*4), (4, J)]:
            half = degree//2
            norms = [norm(x)**half * 2**j for x, j in zip(X, exps)]
            at2 = Q(2)**(-min(valuation(z, 2) for z in norms))
            require(at2 == c["finite2"], "dyadic denominator")
            for u in (-1, 1):
                sq = []
                for (a0, b0), j in zip(X, exps):
                    U, V = square((a0, u*b0))
                    for _ in range(j):
                        U, V = 2*V, U
                    sq.append((U, V))
                require(greatest(sq) == sq[-1], "archimedean maximum")
            height_product = norms[-1]*at2
            require(height_product == (4*t*t if degree == 2 else 64*t**4), "height")
            lhs = Q(prod(norm(values[i])**half for i in frames[0]), norms[-1]**4)
            for p in frames:
                if p:
                    lhs *= Q(p)**(-half*sum(valuation(norm(values[i]), p) for i in frames[p]))
            inv = 32*t**12 if degree == 2 else 2**22*t**24
            require(lhs == Q(1, inv*385**degree) <= Q(1, height_product**5), "positive LHS")
        require(3**c["scale"] > 3*54*2**11*prod(p for p in frames if p)**4,
                "strict logarithmic margin")

    for k in (2, 3, 4, 40):
        verify(base, k)
    verify(dict(base, signs=[(-1, 1, -1, 1)]*2, normal=tuple(-i for i in v),
                basis=[w, plus(v, w, -4)], quotient=-4), 2)
    changes = [
        ("uncleared rational row", dict(den=1)),
        ("index two kernel", dict(basis=base["naive"])),
        ("dependent input", dict(basis=[w, w])),
        ("outside relation lattice", dict(basis=[w, e1])),
        ("wrong size reduction", dict(quotient=2)),
        ("indefinite Gram", dict(gram=((4, 4), (4, 3)))),
        ("strict Lovasz failure", dict(delta=Q(4, 5))),
        ("wrong eta threshold", dict(delta=Q(121, 400))),
        ("borrowed native loss", dict(loss=Q(2))),
        ("approximate as exact", dict(minimum=4)),
        ("ignored index penalty", dict(naive_min=3)),
        ("placewise signing", dict(signs=[(1, 1, -1, -1), (1, 1, -1, 1)])),
        ("oversized signed prefix", dict(signs=[(1,)*4]*2)),
        ("wrong interval", dict(normal=w)),
        ("unweighted quartic", dict(diag=(0,)*4)),
        ("repeated frame", dict(frames={**base["frames"], 0:(0, 1, 2, 2)})),
        ("missing prime", dict(frames={p:I for p,I in base["frames"].items() if p != 7})),
        ("coincident first lines", dict(forms=forms[:6]+[
            tuple(p*x for x in e1) for p in (5, 7)]+forms[8:])),
        ("dropped dyadic height", dict(finite2=1)),
        ("insufficient uniform margin", dict(scale=35)),
    ]
    rejected = []
    for name, edit in changes:
        try:
            verify(dict(base, **edit), 2)
        except ValueError:
            rejected.append(name)
        else:
            raise AssertionError(name)
    return rejected


def seat_d5():
    from copy import deepcopy
    from math import comb, factorial, gcd, isqrt, lcm, prod

    def need(ok):
        if not ok:
            raise ValueError("D5 certificate fails")

    def factors(n):
        primes = []
        for p in range(2, isqrt(n) + 1):
            if n % p == 0:
                primes.append(p)
                while n % p == 0:
                    n //= p
        return primes + ([n] if n > 1 else [])

    def xy(n, mod=0):
        x, y, b, c = 1, 0, 2, 1
        while n:
            if n & 1:
                x, y = x*b - y*c, x*c + y*b
            b, c = b*b - c*c, 2*b*c
            if mod:
                x, y, b, c = x % mod, y % mod, b % mod, c % mod
            n //= 2
        return x, y

    def h(p):
        return next(j for j in range(1, p+2) if xy(j, p)[1] == 0)

    def closure(a):
        todo, seen = set(factors(a)), {}
        while todo:
            q = todo.pop()
            if q in seen:
                continue
            if q == 5:
                return None
            seen[q] = h(q)
            todo.update(factors(seen[q]))
        return seen

    def lift(a, primes, e):
        n, step = 0, 1
        for p in primes:
            if p == 5:
                x, y = xy(e, p**e)
                target = -x * pow(a*y, -1, p**e)
            else:
                need(p == 2 or step % h(p) == 0)
                target = 0 if n % h(p) == 0 else None
            for _ in range(e):
                if target is None:
                    x, y = xy(n, p**e)
                    offset = -x * pow(a*y, -1, p**e) - n
                else:
                    offset = target - n
                scale = gcd(step, p**e)
                need(offset % scale == 0)
                digit = (offset // scale) * pow(step // scale, -1, p) % p
                n += step * digit
                step *= p
        return n + step, step

    def rec(c, init, count):
        window = (list(init) + [0]*len(c))[:len(c)]
        result = []
        for _ in range(count):
            result.append(window[0] if window else 0)
            if window:
                window = window[1:] + [sum(x*y for x, y in zip(c, reversed(window)))]
        return result

    def vp(z, p):
        v = 0
        while z and z % p == 0:
            z //= p
            v += 1
        need(z != 0)
        return v

    def check_count(c):
        # (-1)^n(n-26)(n-364) after aligning the origin, d=3.
        p, L = c["prime"], c["spacing"]
        need(p > 3 and factors(p) == [p] and (1 + 2*factorial(3)) % p == 0)
        # The repeated root is -1. Test scalar, first and second differences.
        need(L > 0 and L % 2 == 0 and L % p == 0)
        need(all(i % 2 or i % p for i in range(1, L)))
        coeff = c["newton"]
        need(len(coeff) == 3)
        for j in range(5):
            k = L*j
            need(sum(comb(j, t)*b for t, b in enumerate(coeff))
                 == (-1)**k * (k-26)*(k-364))
        v = min(vp(z, p) for z in coeff)
        need(v == c["valuation"])
        roots = c["roots"]
        need(len(roots) == len(set(roots)) == 2 and roots[0] % p == roots[1] % p)
        need(all(j >= 0 and sum(comb(j, t)*b for t, b in enumerate(coeff)) == 0
                 for j in roots))
        for j in range(3, 2*p+3):
            need(j-3+1 > vp(factorial(j), p))
        # d=2, roots 1 and 2, p=3, L=2. Here the higher terms do not vanish.
        need((1 + 2*factorial(2)*2) % 3 == 0)
        for j in range(2, 20):
            delta = sum((-1)**(j-t)*comb(j, t)*(4**t-4) for t in range(j+1))
            need(delta == 3**j and vp(delta, 3)-1-vp(factorial(j), 3) >= 1)

    def check(w):
        a = w["a"]
        # Recover the characteristic polynomial from its factors, low first.
        poly = [1]
        for f in ([-5, 1], [25, -6, 1])*2:
            out = [0]*(len(poly)+len(f)-1)
            for j, s in enumerate(poly):
                for k, t in enumerate(f):
                    out[j+k] += s*t
            poly = out
        need(poly[-1] == 1 and [-b for b in poly[:-1]] == w["lag"])
        seq = rec(w["lag"][::-1], w["init"], 36)
        need(len(w["init"]) == 6 and a > 0)
        need(max(map(abs, w["lag"] + w["init"])) == w["height"])
        for n, value in enumerate(seq, 1):
            x, y = xy(n)
            need(gcd(x, y) == 1 and x*x+y*y == 5**n and y != 0)
            need(value == 2*y*(a*n*y+x) != 0)
        # Raw first negative at a=1. m is zero-based, n=m+1.
        x, y = 1, 0
        for m in range(w["first"]+1):
            x, y = 2*x-y, x+2*y
            t = 2*y*((m+1)*y+x)
            need(t > 0 if m < w["first"] else t < 0)
        need(w["first"] >= 0)

        need(closure(a) == w["orders"] and 5 not in w["orders"])
        need(closure(19) is None and closure(227) is None)
        need(h(19) == 10 and h(227) == 228)
        need(all(xy(j, 5)[0] * xy(j, 5)[1] % 5 for j in range(1, 21)))
        need(all(2*j % h(19) or j % 5 == 0 for j in range(1, 21)))
        primes, e = w["primes"], w["depth"]
        need(5 in primes and 19 in primes and len(primes) >= 14 and e >= 6)
        need(primes == sorted(set(primes)) and all(factors(p) == [p] for p in primes))
        n, step = w["joint"]
        modulus = prod(p**e for p in primes)
        need(n >= e and step > 0 and step % modulus == 0)
        for j in range(3):
            k = n + j*step
            x, y = xy(k, modulus)
            need(2*y*(a*k*y+x) % modulus == 0)
        # FM-22 and the zero-length, padded and truncated list conventions.
        s = rec([0, 1, 0], [0, 0, 1], 16)
        need(w["prefix"] == [i for i in range(3) if s[i] == 0])
        need(w["full"] == [r for r in range(2) if not any(s[3+r:9+r:2])])
        need(rec([], [9], 4) == w["empty"])
        need(rec([2, 0], [1], 4) == w["pad"])
        need(rec([2, 0], [17, 1, 99], 4) == w["truncate"])
        # FM-11. Reconstruct the complete zero offsets from the polynomial.
        offsets = {}
        for p in [3, 5, 11, 29]:
            need(len({pow(2, i, p) for i in range(p-1)}) == p-1)
            offsets[p] = [i for i in range(p-1) if (2**i+1)*(4**i-2) % p == 0]
            need(offsets[p] == [(p-1)//2])
        need(w["offsets"] == offsets)
        for pair, possible in w["crt"].items():
            p, q = pair
            ok = any(i % (p-1) in offsets[p] and i % (q-1) in offsets[q]
                     for i in range(lcm(p-1, q-1)))
            need(ok == possible)
        for p in (5, 29):
            need(len({pow(3, i, p) for i in range(p-1)}) == p-1)
            ratio = 2*pow(3, -1, p) % p
            need(pow(ratio, (p-1)//2, p) == 1)
            need(w["ratio"][p] == next(i for i in range(1, p) if pow(ratio, i, p) == 1))
        m = w["repeat"]
        need(m >= 0 and (2*m+1)*(3*m+1) % (32*27*11) == 0)
        check_count(w["count"])

    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 191]
    witness = dict(a=208572, lag=[-15625, 13750, -5775, 1460, -231, 22],
                   init=[417148, 13348632, 151423316, 961099440, 3506092204, 4845534408],
                   height=4845534408, first=2689, orders={2:2, 3:4, 7:8, 13:12, 191:32},
                   primes=primes, depth=6, joint=lift(208572, primes, 6),
                   prefix=[0, 1], full=[0], empty=[0]*4, pad=[1, 0, 0, 0],
                   truncate=[17, 1, 2, 4], offsets={3:[1], 5:[2], 11:[5], 29:[14]},
                   crt={(3, 5):False, (3, 11):True, (5, 29):True}, ratio={5:2, 29:7},
                   repeat=next(m for m in range(32*27*11) if (3*m+1)%32 == (2*m+1)%297 == 0),
                   count=dict(prime=13, spacing=26, newton=[9464, -9464, 1352],
                              valuation=2, roots=[1, 14]))
    check(witness)
    rejected = []
    for name, path, update in [
            ("reverse_lags", ("lag",), lambda v: v[::-1]),
            ("wrong_phase", ("init", 0), lambda v: v-8),
            ("understate_height", ("height",), lambda v: v-1),
            ("raw_shift", ("first",), lambda v: v+1),
            ("bad_projective_order", ("orders", 191), lambda v: v//2),
            ("wrong_five_adic_digit", ("joint",), lambda v: (v[0]+1, v[1])),
            ("omit_joint_power", ("joint",), lambda v: (v[0], v[1]//5)),
            ("drop_singular_zero", ("prefix",), lambda v: v[1:]),
            ("wrong_progression", ("full",), lambda v: [1]),
            ("order_zero_head", ("empty", 0), lambda v: 9),
            ("unpaid_padding", ("pad", 1), lambda v: 1),
            ("consume_extra_init", ("truncate", 2), lambda v: 99),
            ("primitive_implies_exclusion", ("offsets", 5), lambda v: []),
            ("same_dyadic_type", ("crt", (5, 29)), lambda v: False),
            ("mixed_dyadic_type", ("crt", (3, 5)), lambda v: True),
            ("quotient_primitive", ("ratio", 29), lambda v: 28),
            ("break_repeated_crt", ("repeat",), lambda v: v+1),
            ("dyadic_lift", ("count", "prime"), lambda v: 2),
            ("premature_return", ("count", "spacing"), lambda v: v//2),
            ("incorrect_newton", ("count", "newton", 2), lambda v: v+1),
            ("lost_valuation", ("count", "valuation"), lambda v: v-1),
            ("coalesced_indices", ("count", "roots", 1), lambda v: 1)]:
        t = deepcopy(witness)
        node = t
        for key in path[:-1]:
            node = node[key]
        node[path[-1]] = update(node[path[-1]])
        try:
            check(t)
        except ValueError:
            rejected.append("D5_" + name)
        else:
            raise AssertionError("undetected D5 mutation " + name)
    return rejected


def seat_d6():
    from copy import deepcopy
    from fractions import Fraction as F
    from math import gcd, isqrt
    from itertools import product

    def require(test):
        if not test:
            raise ValueError("D6 witness")

    # a + b*phi in Z[phi]. The second embedding sends phi to 1-phi.
    zero, one, phi = (0, 0), (1, 0), (0, 1)

    def sigma(x):
        a, b = x
        return a + b, -b

    def mul(x, y):
        (a, b), (c, d) = x, y
        return a*c+b*d, a*d+b*c+b*d

    def minus(x, y):
        return x[0]-y[0], x[1]-y[1]

    def power(x, k):
        out = one
        for _ in range(k):
            out = mul(out, x)
        return out

    def norm(x):
        return mul(x, sigma(x))[0]

    def det(x, y):
        return minus(mul(x[0], y[1]), mul(x[1], y[0]))

    def v(n, p):
        require(p > 1 and n != 0)
        t = 0
        while n % p == 0:
            n //= p
            t += 1
        return t

    def verify_grid(w):
        # (b,a)=(phi,2), character a^q b^{-p}. Use exact unit inverses.
        Q, p, q = w["Q"], w["p"], w["q"]
        require(Q >= 2 and p > 0 and q > Q and gcd(p,q) == 1)
        basis = w["basis"]
        require(len(basis) == 2 and basis[0] == phi and basis[1] == sigma(basis[0]))
        require(norm(phi) == -1 and mul(phi,phi) == (1,1))
        # Exponents of 2 in a, and of |phi| in |b|, for the two generators.
        coords = []
        for b in basis:
            require(b in (phi,sigma(phi)))
            coords.append((1, 1 if b == phi else -1))
        rank = 1 + int(coords[0][1] != coords[1][1])
        require(w["rank"] == rank and w["form"] == 1+rank)
        chars, points, labels = set(), set(), [set(),set()]
        for i,j,b,a,left,right in w["grid"]:
            require(0 <= i < Q and 0 <= j < Q and (i,j) not in points)
            points.add((i,j))
            require(norm(b) in (-1,1) and a == 2**(i+j))
            # A label k means Delta=x-xi*y=k*(2 log 2-i*pi*xi).
            # The full lift has y=(i+j-2k)log(phi)+k*pi*i.
            for h,(t,k) in enumerate(((b,left),(sigma(b),right))):
                require(0 <= k <= i+j)
                require(t == mul(power(phi,i+j-k),power(sigma(phi),k)))
                labels[h].add(k)
            inv = mul(sigma(b),(norm(b),0))
            require(mul(b,inv)==one)
            chars.add(mul((a**q,0),power(inv,p)))
        require(len(points) == len(chars) == Q**rank)
        require(len(labels[0])*len(labels[1]) >= len(points))
        z,t = w["supply"]
        require(Q**z == len(points) and max(map(len,labels)) <= Q**t)
        require(z-t == 1 and t >= (rank-1)*(z-t))
        require(w["B"] == 1+F(t+2,z-t) and w["B"] == rank+2)

    def verify_arithmetic(w):
        a,b,c = w["poly"]
        x,y,u = w["x"],w["y"],w["u"]
        D = b*b-4*a*c
        require(a != 0 and D > 0 and isqrt(D)**2 != D)
        require(x != 0 and y > 0 and gcd(x,y) == 1 and u > 0)
        require(a*x*x+b*x*y+c*y*y != 0)
        C = abs(a)+abs(b)+abs(c)
        # Direct sufficient bound tested on the example, below the archive cutoff.
        require(y > (2*C)**(2*u))
        S = w["S"]
        require(len(S) == len(set(S)))
        P = F(1)
        for p in S:
            require(p >= 2 and all(p%d for d in range(2,isqrt(p)+1)))
            P /= p**v(abs(x*y),p)
        require(P == w["P"] and P**(2*u)*y >= 1)
        # K=Q(sqrt(5)), primitive rational x:y. Two real places and 2 inert.
        rows, frames = w["rows"], w["frames"]
        require(len(frames) == 3)
        cost, finite = F(0), F(1)
        for place,(i,j) in enumerate(frames):
            require(0 <= i < len(rows) and 0 <= j < len(rows))
            require(det(rows[i],rows[j]) != zero)
            degrees = []
            for l in (rows[i],rows[j]):
                deg = 1 if det(l,tuple(map(sigma,l))) == zero else 2
                degrees.append(deg)
                value = mul(l[0],(x,0))
                val = minus(value,mul(l[1],(-y,0)))
                require(val != zero)
                if place == 2:
                    finite /= 2**v(abs(norm(val)),2)
            if place < 2:
                cost += F(max(degrees),2)
            elif w["charge_2"]:
                # Valid here for rational projective rows, with local degree 1.
                require(degrees == [1,1])
                cost += 1
        require(cost == w["cost"] and cost <= 2+F(1,4*u))
        require(finite == w["finite"])
        residual = F(1) if w["charge_2"] else finite
        require(residual**u * max(abs(x),y) >= 1)

    def verify_phase(w):
        R,a,b = w["phase"]
        require(R > 0 and a*b != 0 and a*a+b*b == R*R)
        require((2*a)%R != 0)
        coeff = w["coeff"]
        require(coeff == [R**3,-R*R-2*a*R,R+2*a])
        require(len(w["signals"]) >= 2)
        answers = set()
        for (A,B,C),initial,answer in w["signals"]:
            h,k = 1,0
            seq = []
            for n in range(13):
                seq.append(A*R**n+B*h+C*k)
                h,k = a*h-b*k,b*h+a*k
            require(initial == seq[:3])
            require(all(seq[n+3] == sum(c*seq[n+j] for j,c in enumerate(coeff))
                        for n in range(10)))
            require(answer == (A >= 0 and A*A >= B*B+C*C))
            if not answer:
                require(min(seq) < 0)  # extra finite witness for the chosen control
            answers.add(answer)
        require(answers == {False,True})

    def verify(w):
        verify_grid(w)
        verify_arithmetic(w)
        verify_phase(w)

    def sample(Q):
        grid = [[i,j,mul(power(phi,i),power(sigma(phi),j)),2**(i+j),j,i]
                for i,j in product(range(Q),repeat=2)]
        return dict(Q=Q,p=3,q=2*3*Q+1,basis=[phi,sigma(phi)],rank=2,form=3,
                    supply=[2,1],B=4,grid=grid,poly=[1,-1,-1],x=196418,y=121393,u=2,
                    S=[2,3,7],P=F(1,2),rows=[(one,zero),(zero,one),
                    (one,(0,-1)),(one,(-1,1))],frames=[[2,1],[3,0],[0,1]],
                    charge_2=False,cost=F(2),finite=F(1,4),phase=[5,3,4],
                    coeff=[125,-55,11],signals=[[[5,3,4],[8,50,200],True],
                    [[4,3,4],[7,45,175],False]])

    verify(sample(3))
    good = sample(5)
    verify(good)
    changes = [
        ("duplicated_conjugate", {("basis",1):phi}),
        ("rank_ignores_unit", {("rank",):1,("form",):2}),
        ("wrong_log_exponent", {("form",):4}),
        ("missing_center", {("grid",):good["grid"][:-1]}),
        ("conjugate_sign_erased", {("grid",1,2):(-1,1)}),
        ("swapped_embedding_label", {("grid",1,5):1}),
        ("character_loses_2_power", {("grid",8,3):2}),
        ("single_label_all_centers", {("supply",1):0}),
        ("period_bound_as_supply_bound", {("B",):2}),
        ("reducible_quadratic", {("poly",):[1,0,-1]}),
        ("unreduced_ridout", {("x",):2*good["x"],("y",):2*good["y"]}),
        ("composite_place", {("S",):[2,3,7,25]}),
        ("omitted_valuation", {("P",):F(1)}),
        ("selected_loss_exhausts_slack", {("S",):[2,3,7,17],("P",):F(1,34)}),
        ("singular_infinite_frame", {("frames",0):[2,2]}),
        ("charge_exceeds_dimension", {("charge_2",):True,("cost",):F(3)}),
        ("missing_local_multiplicity", {("finite",):F(1,2)}),
        ("residual_dyadic_loss", {("rows",0):((2**15,0),zero),("finite",):F(1,2**32)}),
        ("off_unit_circle", {("phase",2):5}),
        ("backward_coefficients", {("coeff",):list(reversed(good["coeff"]))}),
        ("phase_boundary_strict", {("signals",0,2):False}),
        ("discard_imaginary_term", {("signals",1,2):True}),
        ("wrong_initial_phase", {("signals",0,1,1):18}),
    ]
    rejected = []
    for name,edits in changes:
        trial = deepcopy(good)
        for path,value in edits.items():
            part = trial
            for key in path[:-1]:
                part = part[key]
            part[path[-1]] = value
        try:
            verify(trial)
        except ValueError:
            rejected.append("D6_"+name)
        else:
            raise AssertionError(name)
    return rejected



def integration():
    """Check the extra arithmetic lemmas, independent of the six seat counts."""
    from fractions import Fraction as F
    from itertools import combinations, product
    from collections import defaultdict

    def ordp(n, p):
        check(n != 0, "valuation at zero")
        n, e = abs(n), 0
        while n % p == 0:
            n //= p
            e += 1
        return e

    def minors(k, cols, nodes):
        g = 0
        for js in combinations(nodes, cols):
            g = math.gcd(g, math.prod(js)**k * math.prod(y-x for x, y in combinations(js, 2)))
        return g

    def units_bound(p, d):
        u, t = 0, p - 1
        while t <= d:
            u += d // t
            t *= p
        return u

    def price(k, d, nodes):
        det = minors(k, d+1, nodes)
        div = minors(k+1, d, nodes)
        check(det and det % div == 0, "lattice index quotient")
        return det // div

    def bini(k, d, claimed, primes):
        nodes = range(1, k+d+1)
        cost = price(k, d, nodes)
        check(cost == claimed, "wrong minimum")
        check(price(k, d, range(-1, k+d+3)) == cost, "extra nodes")
        check(math.factorial(k+d) % cost == 0, "factorial ceiling")
        for p in primes:
            e, lo, hi = ordp(cost, p), min(k, d//p), units_bound(p, d)
            check(lo <= e <= hi and (k < hi or e == hi), "local price")
            if lo:
                for x, y in product(range(-p, p+1), repeat=2):
                    z = x**k * y**(d-(p-1)*lo) * (x**(p-1)-y**(p-1))**lo
                    check(z % p**lo == 0, "homogeneous obstruction")
            # Lagrange interpolation at the first d+1 positive p-units.
            us = [x for x in range(1, 2*d+3) if x % p][:d+1]
            w = [math.prod(F(-y, x-y) for y in us if x != y) / x**k for x in us]
            check(max(ordp(c.denominator, p) for c in w) <= hi, "unit interpolation")
            for t in range(d+1):
                check(sum(c*x**(k+t) for c,x in zip(w,us)) == int(t == 0), "moments")

    grid = {}
    for k in range(1, 7):
        for d in range(1, 7):
            grid[k,d] = price(k, d, range(1, k+d+1))
            bini(k, d, grid[k,d], (2, 3, 5, 7, 11, 13))
    # Verify the exact diagonal prices separately against the stated numbers.
    diagonal = [grid[k,k] for k in range(1, 7)]
    check(diagonal == [2, 12, 24, 720, 2880, 362880], "Bini diagonal")

    # A valuation tree on rationals. Baseline is the integral group at each node.
    X = [F(1, j) for j in (1, 2, 3, 5, 6, 12)]
    def convolution(a, b):
        c = defaultdict(int)
        for x, u in a.items():
            for y, v in b.items():
                c[x+y] += u*v
        return c

    def energy(a, h):
        c = {0: 1}
        for _ in range(h):
            c = convolution(c, a)
        return sum(t*t for t in c.values())

    def shell(xs, h, charges, capacity, test_all=False):
        vectors = [tuple(ordp(x.denominator, p) for p in (2,3,5)) for x in xs]
        check(len(xs) == len(set(vectors)), "singleton leaves")
        check(charges == [(2*h-1)**sum(v > 0 for v in u) for u in vectors], "shell charges")
        check(capacity == sum(F(1,c) for c in charges), "shell capacity")
        weights = {x:F(1,c) for x,c in zip(xs,charges)}
        check(energy(weights, h) <= capacity**h, "weighted moment")
        B = {F(j,6):1 for j in range(7)}
        check(len(convolution(weights,B))**h >= capacity**h*len(B)**(h-1), "asymmetric branch")
        if test_all:
            for z in product((-1,0,1), repeat=len(xs)):
                check(energy(dict(zip(xs,z)), h) <= sum(c*t*t for c,t in zip(charges,z))**h,
                      "signed moment")
    for h in (2,3,4):
        t = 2*h-1
        shell(X, h, [1,t,t,t,t*t,t*t], 1+F(3,t)+F(2,t*t), True)

    # Diagnostic controls in addition to the required seat mutations.
    rejected = []
    def reject(name, reason, fn, *args):
        try:
            fn(*args)
        except ValueError as ex:
            check(str(ex) == reason, name + " wrong rejection")
            rejected.append(name)
        else:
            raise ValueError("survived " + name)
    reject("raw sample free", "wrong minimum", bini, 3, 3, 1, (2,3,5))
    reject("raw sample factorial exact", "wrong minimum", bini, 3, 3, 720, (2,3,5))
    reject("same denominator", "singleton leaves", shell, X+[F(5,6)], 2, [1]*7, 7)
    reject("unpaid shell", "shell charges", shell, X, 2, [1,3,3,3,3,9], F(20,9))
    reject("sum of charges", "shell capacity", shell, X, 2, [1,3,3,3,9,9], 28)

    # Non-self-dual test: keep signed ordinates, including the central atom.
    def cmul(u, v):
        a,b = u
        x,y = v
        return (a*x-b*y, a*y+b*x)

    def cpow(u, k):
        v = (1, 0)
        for _ in range(k):
            v = cmul(u, v)
        return v

    def artin(orders, claim, reverse=False, real_only=False):
        def lin(terms):
            terms = list(terms)
            return tuple(sum(col) for col in zip(*terms))
        def times(a, v):
            return tuple(a*x for x in v)
        T = {g:(F(1,1+g*g), F(g,1+g*g)) for g in orders}
        z = {g:(2*x-1, 2*y) for g,(x,y) in T.items()}
        M = [lin(times(m*T[g][0], cpow(z[g],k)) for g,m in orders.items()) for k in range(4)]
        for k in range(1,4):
            # Compare logarithmic derivatives with the Fourier moments.
            J = [lin(times(m,cpow(T[g],j+2)) for g,m in orders.items()) for j in range(k)]
            check(M[k] == lin(times(math.comb(k-1,j)*2**j*(-1)**(k-1-j), J[j])
                              for j in range(k)), "Cayley jet")
        for n in (2,4):
            cells = []
            for j in range(n):
                cell = M[0][0]
                for k in range(1,n):
                    phase = cpow((0,1 if reverse else -1), j*k*(4//n))
                    data = (M[k][0], 0) if real_only else M[k]
                    cell += 2*F(n-k,n)*cmul(data,phase)[0]
                cells.append(cell/n)
            check(cells == claim[n], "phase grid")
            check(sum(cells) == M[0][0], "total mass")
    mixture = {0:1, 1:-1, -1:2}
    claim = {2:[F(5,4), F(1,4)], 4:[1, F(-1,2), 0, 1]}
    artin(mixture, claim)
    reject("inverse phase", "phase grid", artin, mixture, claim, True)
    reject("erase imaginary moments", "phase grid", artin, mixture, claim, False, True)
    reject("unsigned pole", "phase grid", artin, {0:1,1:1,-1:2}, claim)
    reject("drop center", "phase grid", artin, {1:-1,-1:2}, claim)
    return rejected



def replay(checkpoint):
    check(__debug__, "run without -O so all mathematical assertions are enabled")
    if checkpoint:
        checkpoint.mkdir(exist_ok=True, parents=True)
    results = {}
    jobs = [seat_d1, seat_d2, seat_d3, seat_d4, seat_d5, seat_d6, integration]
    for i, task in enumerate(jobs):
        name = "D" + str(i + 1) if i < 6 else "integration"
        mutations = None
        if checkpoint:
            log = checkpoint / (CODE + "-" + name + ".jsonl")
            if log.exists():
                for line in log.read_bytes().splitlines():
                    try:
                        record, digest = json.loads(line)
                        if sha(encode(record)) == digest and record[:2] == [CODE, name]:
                            mutations = record[2]
                    except (ValueError, IndexError, TypeError, UnicodeError):
                        continue
        if mutations is None:
            mutations = task()
            mode = "computed"
        else:
            mode = "resumed"
        check(isinstance(mutations, list) and all(isinstance(v, str) and v for v in mutations)
              and len(set(mutations)) == len(mutations) >= (9 if i < 6 else 9), name)
        if checkpoint and mode == "computed":
            record = [CODE, name, mutations]
            with log.open("ab") as f:
                f.write(b"\n" + encode([record, sha(encode(record))]) + b"\n")
                f.flush()
                os.fsync(f.fileno())
        results[name] = mutations
        print(name, mode, len(mutations), encode(mutations).decode(), flush=True)
    counts = list(map(len, results.values()))
    check(sum(counts[:6]) >= 48, "six-seat mutation floor")
    print("PASS", counts[:6], sum(counts[:6]), "plus", counts[-1], "total", sum(counts),
          "results_sha256", sha(encode(results)), "checker_sha256", CODE)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("repo", "openai", "intake", "checkpoint"):
        parser.add_argument("--" + key, type=Path)
    parser.add_argument("--seals", type=Path, nargs=2, metavar=("REPORT", "INBOX"))
    args = parser.parse_args()
    locks(args.repo, args.openai, args.intake)
    if args.seals:
        seals(*args.seals)
    replay(args.checkpoint)
