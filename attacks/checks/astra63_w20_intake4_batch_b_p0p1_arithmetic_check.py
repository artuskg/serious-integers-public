#!/usr/bin/env python3
"""Wave 20 Batch B. Standalone finite controls, no Lean, standard library.

--root DIR --openai DIR --archive FILE --checkpoint DIR [--resume]
replays the full source-bound runs on the worker. No options runs mathematics
only. --project ROOT [--seals REPORT INBOX] is a lightweight record check.
All mutations pass through the same predicate as a known good input.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
from itertools import product
from functools import lru_cache
from math import comb, gcd, isqrt, prod, lcm, factorial as fac
from decimal import Decimal, localcontext
from fractions import Fraction as Q

ARCHIVE = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
NOTES = {
    'external_math_drops_ingestion_queue.md': 'deabcbc1169b028df9f946e654597fde078edaff8c8850c0e13605f5cc215e5f',
    'astra63_w20_intake2_oai_backcatalog_f3_f15_f16_f20_f182_f153.md':
        'a3b79dedca673cd78ce87e2c4eaa63e7c6e87abfa4ecd01561822ab67a4f3022',
    'astra63_w20_lane4_r9_adelic_a1_and_abc_tower3.md':
        'c8b24337b2cd1d5560562067512690c54f7d06473f720e4e8df6cd66d0f9f701',
    'astra63_w20_lane4_r2_exceptional_b_r8_depth4_and_48342cf_audit.md':
        '918c11cc4aefbdec92b27dd1ed2e91afc22f9e6d171ab24304e5a1b3b93cfaec',
}
REPOS = {
    "G05": ["google-deepmind/superhuman", "40c1a885f5c9a8fee7fd857fce1d661ceb8210d9"],
    "G06": ["google-deepmind/formal-papers-2026", "704d409a167f1834d9c4b31e8c03bba27373ed83"],
    "G07": ["google-deepmind/formal-papers-2025", "c35046c6f54f42487dcdc813a46d326f771723eb"],
    "PL": ["google-deepmind/formal-papers", "6fbdced1be1cb1154052f19f5ca64052e32dc819"],
    "AD05": ["TauCetiProject/TauCeti", "3bed7e37f3c504a99e8c07e9f309540812a7aa90"],
    "AD06": ["lana-agents/iut", "d9465c111ec4073709f67e9fccec7e3eb374a816"],
    "AD07": ["lana-agents/heights", "721496ca4c158e511d25d8ccf6bfe8503eda73c1"],
    "AD08": ["lana-agents/elliptic-curves", "bebec3fc9f2602e81c83e5236789572a541c85fb"],
    "AD09": ["anthropics/fermats-last-theorem", "6e837e75355538c7f80bab5b956861e86c4eacc2"],
    "AD10": ["anthropics/formal-math", "6bb031d7ecd6f25331359cd20e5d4333f389da9b"],
    "AD12": ["AlexKontorovich/PrimeNumberTheoremAnd", "c39a751132c88b6e8080b74c74023fd95b3d8be0"],
    "AD13": ["leanprover/hex-lll-theory", "761108380d7bdae23181785d52703b4883388da1"],
    "AD14": ["CBirkbeck/AINTLIB", "160e446617a2168c34c95bbe7a76c4105b392434"],
    "OAI": ["openai/math", "0a7d702ba75db81ba09de7600adeefcd637588c1"],
    "TC": ["TauCetiProject/TauCeti", "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"],
}
PATHS = {
    "G05": ["cohen_lenstra"],
    "G06": ["arxiv/2610.16010", "arxiv/2610.26737"],
    "G07": ["arxiv/2505.13991"],
    "PL": [
        "PaperLib/Algebra/LinearRecurrence/SkolemMahlerLech.lean",
        "PaperLib/NumberTheory/DiophantineApproximation/Matveev.lean",
        "PaperLib/NumberTheory/DiophantineApproximation/EssUnitProof.lean",
        "PaperLib/NumberTheory/DiophantineApproximation/EssAbsSubspace.lean",
        "PaperLib/AlgebraicGeometry/EllipticCurve/SemistableSzpiro.lean",
        "lake-manifest.json",
    ],
    "AD05": ["TauCeti/NumberTheory/NumberField/DedekindZeta.lean", "TauCeti/NumberTheory/NumberField/WorkedExamples/Sqrt5/DedekindZeta.lean"],
    "AD06": [
        "Iut/Tripod/ClassicalAbcGenuineCanLift.lean",
        "Iut/Abc/Classical.lean",
        "README.md",
        "Iut/Cor312/Statement.lean",
        "Iut/Tripod/Basic.lean",
        "Iut/Concrete/ThetaRegion.lean",
        "Iut/Tripod/ClassicalAbc.lean",
    ],
    "AD07": [
        "Heights/IdealFactorization.lean",
        "Heights/Certificates.lean",
        "Heights/SilvermanHeight.lean",
    ],
    "AD08": [
        "EllipticCurves/Reduction/NeronOggShafarevich.lean",
        "EllipticCurves/Reduction/ReductionInjectivity.lean",
        "EllipticCurves/Reduction/ReductionHom.lean",
    ],
    "AD09": [
        "Definitions/Def_FLTPrelim_FreyPackage.lean",
        "Theorems/Thm_fermat_last_theorem.lean",
        "Theorems/Thm_FreyPackage_no_frey_package.lean",
        "Theorems/Thm_FreyPackage_frey_isSemistableModel.lean",
        "P2M/Sol/S_FreyPackage_frey_isSemistableModel.lean",
        "Theorems/Thm_ValuationSubring_mem_inertiaSubgroup_map_subtype_iff.lean",
        "Theorems/Thm_WeierstrassCurve_card_le_three_of_forall_heq_vcInvFun.lean",
        "Theorems/Thm_WeierstrassCurve_exists_inertia_equivariant_reduction_of_variableChange_eq_map.lean",
        "Theorems/Thm_WeierstrassCurve_exists_torsion_not_inZeroComponentAt_of_multiplicativeReduction.lean",
        "Theorems/Thm_WeierstrassCurve_smul_smul_sub_eq_of_mem_inertiaSubgroupIn_of_multiplicativeReduction.lean",
    ],
    "AD10": ["zeta23/Solution.lean", "zeta23/Zeta23/LinAlg/RankTrace.lean"],
    "AD12": ["PrimeNumberTheoremAnd/RectangleArgumentPrinciple.lean"],
    "AD13": ["HexLLLMathlib/ShortVector.lean"],
    "AD14": ["projects/HasseWeil/HasseWeil/HasseBound.lean"],
    "OAI": [
        "preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf",
        "preprints/Equidistribution-of-Prime-Degree-Torus-Packets-with-Arbitrary-Local-Type-September-24-2026/paper.pdf",
        "preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/quartic-torus-packets.pdf",
        "preprints/Equidistribution-of-Primitive-Sextic-Torus-Packets-October-5-2026/primitive-sextic-torus-packets.pdf",
        "preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/manuscript.pdf",
        "preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf",
        "lean/docs/012.md",
        "lean/docs/015.md",
        "lean/docs/020.md",
        "lean/docs/021.md",
        "lean/ComparatorChallenges/JointDickman.lean",
        "lean/ComparatorChallenges/JointDickman.json",
        "lean/ComparatorChallenges/PowerFreeValues.lean",
        "lean/ComparatorChallenges/PowerFreeValues.json",
        "lean/ComparatorChallenges/JacobsthalImproved.lean",
        "lean/ComparatorChallenges/JacobsthalImproved.json",
        "lean/OAI/NumberTheory/DukePrimeDegree/MainUnconditional.lean",
        "lean/OAI/NumberTheory/JointDickman/UnconditionalMain.lean",
        "lean/OAI/NumberTheory/JointDickman/PaperMain.lean",
        "lean/OAI/NumberTheory/Jacobsthal/Conclusions/IteratedLogBound.lean",
        "lean/OAI/NumberTheory/PowerFree/Main.lean",
        "preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/03-affine-counting.tex",
        "preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/09-curves.tex",
        "preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/build/manuscript/packets.tex",
        "preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/build/manuscript/exterior.tex",
        "preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/build/manuscript/additive.tex",
        "lean/OAI/NumberTheory/PowerFree/Sieve.lean",
        "lean/OAI/NumberTheory/PowerFree/HighDegree.lean",
    ],
    "TC": ["TauCeti/AlgebraicGeometry/EllipticCurve/TateAlgorithm"],
}
# Digest of concatenated SHA-256, two spaces, path, LF in git ls-tree -r order.
TREES = {
    "G05": [6, "3a1df64e6e2c9d2137aa0c39534ab9dbd555e6fd4d113e251b0b8994072973a9"],
    "G06": [38, "944a67986e496d5d5551cce207e0784cf158ea7ed0c72c0106fa7fa96d3a0c95"],
    "G07": [9, "88cb1493b7736e14ef034e1d96658a5217e9884d2d8ab64647a7f180ba298366"],
    "PL": [6, "e9b6358084aa535f0588e98204d99eb04322493cd91ecdc4d0d51298316cce84"],
    "AD05": [2, "1a4dedb26b198ee4ea4eef4bbdb388d59439f4e1437eeac17c5e4a3a1751fc61"],
    "AD06": [7, "b89d160fcf3ac2889fed6fb461709227a19308376210e0f60adb082627a0a0f3"],
    "AD07": [3, "90a97e0dc0dfecbe1e173eead1e067a41f5937beb398077e58d5664ef0367f73"],
    "AD08": [3, "28407438ae4918e8950451b47a4b0f63c0de82c54b26251e429299c25b1f5ffc"],
    "AD09": [10, "cd0521c589127b3eea737dfe54b0a2f1987aeca197aefe950f76cf9d5440e722"],
    "AD10": [2, "26ad75f2be1a2fdb22ab464e34b5543c32a2989f272b7ada50872589726ff383"],
    "AD12": [1, "4c333eaa815f73085f8ca4b409a8c0b6e06c6bc173697da6ec619a65b4d9aa89"],
    "AD13": [1, "b9f055e9fd4086fb13e158f8090bc0ddab58324ea30ac19fed4985c7d552f34c"],
    "AD14": [1, "da0d43d549a5a4958dd63b55f90396a6445dd9019e2c597dfe28a4a6a7f4b27a"],
    "OAI": [28, "e9bab88982952fbae1e3cf065112e40200029d5a3af251e9c5f7ad892357b207"],
    "TC": [15, "181fcc687c76adde5d215c034d7f9a61b34096d0e687f3477f75f3bb526364b0"],
}
DOCUMENTS = {
    "2101.00635v4.pdf": "54c949c1869db7d24d3189d54d9136c95b4578544a74cd0101fa88d9c28d06c3",
    "2101.00635v4.src": "5782161b9ec79ea9f05f73f6d139fc605f086c4ad285bdfa74de361e20648471",
    "2505.13991v1.pdf": "c68b567eacecfc2417613e918ec78d1d58bcfa986f7bff22d2b4aca64d87c118",
    "2608.13637v2.pdf": "6de3b156342e7b4a802c34f8ef40432567e9dabe006938da04233f19fc4ef444",
    "2610.16010v2.pdf": "3a5dee98e2c81e2edc46c49173e4f16fee8728fd93310eed8f29bbd34a8233ae",
    "2610.26737v2.pdf": "7d32e451204076c8d76a62ac18c269c82c2ffaade9454491355ad00f211e4336",
    "2611.30820v1.pdf": "9c3c974853f640fd0340eaca32af3452e613f764f9dc6c29fb697d33e322c580",
    "2611.30820v1.src": "dd44d584be74e1fe48b365f9a3b8e22f01b59eccc3cce67be3e495769712e31e",
    "2611.39117v1.pdf": "b12001761ac163183de0bd2cee88d513f1be2c6749ea561dd8e774b6cbd884f5",
    "2611.39117v1.src": "12132649945b2e127ae73d2346377fc5dbbee38eb477d65e29cf5072938eb7d2",
    "G05:cohen_lenstra/average_5_torsion.pdf": "766b23298f7ff32fe18f603384f8cd30033207bc286e1d7cbdb53d11e0f312b3",
    "G05:cohen_lenstra/cohen_lenstra_3_torsion_second_moment.tar.gz": "84e672e2158123f4f4e2695c616b0620e03ce07b8e44a54619a42357a5aaf315",
    "G05:cohen_lenstra/cohen_lenstra_5_torsion.tar.gz": "196f7f85a9b1f14df5cba214877a454edf187d3d9100b1d0b3f3517f47ecc99f",
    "G05:cohen_lenstra/second_moment_3_torsion.pdf": "00d9bf0014513479d8c938495f937d2e114adffd74a9cc6f0fc4cb847b8c642c",
    "OAI:preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf": "f80267eebc82a9b8905057b45b35ef8734485b2b0b7b809a3051c06240cf0b1e",
    "OAI:preprints/Equidistribution-of-Prime-Degree-Torus-Packets-with-Arbitrary-Local-Type-September-24-2026/paper.pdf": "7e6a0188abd45ae4520d4592c773d264e029751e3ef6fb2623388aee8b0f56c0",
    "OAI:preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/quartic-torus-packets.pdf": "95c2a937da74097afe5d155a412fa89a2c4560a8231f10c4230244a8c6bed0f5",
    "OAI:preprints/Equidistribution-of-Primitive-Sextic-Torus-Packets-October-5-2026/primitive-sextic-torus-packets.pdf": "3d96820596471fc3099f9d73a92d1bce10b991416925374a9d57b36597e41828",
    "OAI:preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/manuscript.pdf": "c0320233615387079f999f6d955807230607689d7df0e6988893b2a947c06ba1",
    "OAI:preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf": "e66b4e8a1fe197d3bb2c195548cd3bdd3fba8595db1356e571205a6baab43cb3",
}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def encode(x):
    return (json.dumps(x, sort_keys=True, separators=(',', ':'))+'\n').encode()


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def archive(path, project=None):
    need(sha(path.read_bytes()) == ARCHIVE, 'archive')
    with tarfile.open(path) as tf:
        names = set()
        for m in tf:
            if m.isdir():
                continue
            need(m.isfile() and re.fullmatch(r'statements_only/\w+\.lean', m.name), 'member')
            need(m.name not in names, 'duplicate')
            names.add(m.name)
            if project:
                need((project/'statements_only'/m.name).read_bytes() == tf.extractfile(m).read(), m.name)
    need(len(names) == 41, 'member count')


def sources(root, openai):
    docs = {}
    for name in DOCUMENTS:
        if ':' in name:
            continue
        data = (root/name).read_bytes()
        docs[name] = sha(data)
        if name.endswith('.pdf'):
            need(data.startswith(b'%PDF') and data == (root/'core'/'confirm'/name).read_bytes(), name)
        else:
            with tarfile.open(root/name) as tf:
                members = {m.name for m in tf if m.isfile()}
                if name.startswith('2101'):
                    need({'sixops.tex', 'examples-applications.tex'} <= members, 'QST')
                else:
                    count = sum(m.endswith('.lean') for m in members)
                    need(count == (41 if '39117' in name else 1851), 'AD11')
    files = 0
    for k, (_, pin) in REPOS.items():
        path = openai if k == 'OAI' else root/(k+'.git')

        def git(*args):
            return subprocess.check_output(['git', '--no-replace-objects', '-C', str(path), *args],
                                           env=dict(os.environ, GIT_NO_LAZY_FETCH='1'))

        def object_bytes(typ, oid):
            body = git('cat-file', typ, oid)
            wrapped = f'{typ} {len(body)}\0'.encode()+body
            need(hashlib.sha1(wrapped).hexdigest() == oid, (k, typ, oid))
            return body

        need(git('rev-parse', 'HEAD').decode().strip() == pin, k+' HEAD')
        commit = object_bytes('commit', pin)
        tree = commit.splitlines()[0].split()[1].decode()
        checked = set()
        manifest = bytearray()
        for line in git('ls-tree', '-r', pin, '--', *PATHS[k]).decode().splitlines():
            meta, name = line.split('\t', 1)
            mode, typ, blob = meta.split()
            need(typ == 'blob' and mode in ('100644', '100755'), name)
            parts = name.split('/')
            for i in range(len(parts)):
                sub = '/'.join(parts[:i])
                if sub not in checked:
                    oid = git('rev-parse', pin+':'+sub).decode().strip() if i else tree
                    object_bytes('tree', oid)
                    checked.add(sub)
            raw = object_bytes('blob', blob)
            h = sha(raw)
            manifest.extend((h+'  '+name+'\n').encode())
            if name.endswith(('.pdf', '.tar.gz')):
                docs[k+':'+name] = h
            if k == 'G05' and name == 'cohen_lenstra/README.md':
                for key, pin_digest in DOCUMENTS.items():
                    if key.startswith('G05:') and key.endswith('tar.gz'):
                        need(pin_digest.encode() in raw, 'tarball checksum '+key)
            if k == 'OAI':
                if (path/name).exists():
                    need(raw == (path/name).read_bytes(), name+' working copy')
                else:
                    need(git('ls-files', '-t', '--', name).decode().strip() == 'S '+name,
                         name+' missing outside sparse selection')
            if k == 'PL' and name == 'lake-manifest.json':
                need([p['rev'] for p in json.loads(raw)['packages'] if p['name'] == 'TauCeti'] ==
                     [REPOS['TC'][1]], 'G11 dependency')
        found = [manifest.count(b'\n'), sha(manifest)]
        need(found == TREES[k], (k, found))
        files += found[0]
    need(docs == DOCUMENTS, 'PDF and package digests')
    return [len(REPOS), files, len(docs), sha(encode([TREES, docs]))]


def seals(report, inbox):
    script = Path(__file__)
    paths = dict(report=report, verifier=script, inbox=inbox)
    literal = {k: sha(p.read_bytes()) for k, p in paths.items()}
    normal = {}
    claims = []
    slots = re.compile(rb'^    (report|verifier|inbox): "([^"\n]+) ([a-f0-9]{64})"$', re.M)
    for key in ('report', 'inbox'):
        raw = paths[key].read_bytes()
        found = slots.findall(raw)
        need(len(found) == 3 and len({row[0] for row in found}) == 3, 'seal slots')
        for label, path, _ in found:
            need(Path(path.decode()).resolve() == paths[label.decode()].resolve(), 'slot path')
        claims.append({label.decode(): digest.decode() for label, _, digest in found})
        zeroed = slots.sub(lambda m: m[0] if m[1] == b'verifier' else m[0][:-65]+b'0'*64+b'"', raw)
        normal[key] = sha(zeroed)
    normal['verifier'] = literal['verifier']
    need(claims == [normal, normal], 'canonical digest mismatch')
    print(encode(dict(literal=literal, canonical=normal)).decode().strip())


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def valuation(x, p):
    need(x != 0 and p >= 2, 'finite valuation')
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def b1(test):
    # Independent discrete tail controls on all triples of ranks from 0 to 4.
    sizes = 0
    for l, m in [(3, 2), (5, 1)]:
        for ranks in product(range(5), repeat=3):
            vals = [l**r for r in ranks]
            for threshold in range(2, 2*l**3+1):
                u = next(l**i for i in range(6) if l**i >= threshold)
                count = sum(x >= threshold for x in vals)
                need(count*(u**m-1) <= sum(x**m-1 for x in vals), 'identity-subtracted tail')
                sizes += 1
    # All signed starts and shifts over one full product, using the cyclic unit gaps.
    ps = (2, 3, 5, 7)
    n = prod(ps)
    units = [i for i in range(n) if gcd(i, n) == 1]
    gap = max(v-u for u, v in zip(units, units[1:]+[n+units[0]]))
    for residues in product(*(range(p) for p in ps)):
        t = sum(a*(n//p)*pow(n//p, -1, p) for p, a in zip(ps, residues)) % n
        for s in range(-n, 0):
            need((gcd(s-t, n) == 1) == all(s % p != a for p, a in zip(ps, residues)),
                 'single-class translation')
    need(gap == 10 and all(gcd(i, n) > 1 for i in range(2, 11)), 'Jacobsthal witness')
    # CRT for a nontrivial pencil, with one slope zero and a unit constant.
    pencil = [(2, 1, 1), (3, 0, 2), (5, 3, 1), (7, 5, 2)]
    good = lambda t: all((u*t+v) % p for p, u, v in pencil)
    residues = {p: -v*pow(u, -1, p) % p for p, u, v in pencil if u % p}
    t = next(i for i in range(n) if all(i % p == a for p, a in residues.items()))
    need(all(good(x) == (gcd(x-t, prod(residues)) == 1) for x in range(-n, n)), 'pencil')
    test('second moment tail', 2, 3, lambda m: 9**m <= 9**2)
    test('first moment tail', 1, 2, lambda m: 25**m <= 25)
    test('order-five lines', 6, 24, lambda s: 4*s == 5**2-1)
    test('C5 endpoint', 4, 3, lambda m: Q(1, m) <= Q(1, 3+1))
    test('C6 quantifier', 5, 4, lambda g: 2 <= g and 5 <= g)
    test('signed CRT direction', -1, 1, lambda s: all(good(x) == (gcd(x+s*t, prod(residues)) == 1)
                                                         for x in range(n)))
    test('shorter length', gap, gap-1, lambda length: any(gcd(2+i, n) == 1 for i in range(length)))
    test('two exclusions at 2', (0,), (0, 1), lambda r: any(x not in r for x in range(2)))
    test('pencil unit', 2, 0, lambda v: any((3*t+v) % 3 for t in range(3)))
    test('shell loss', Q(2, 3), Q(1, 2), lambda b: 49**b.denominator <= 343**b.numerator)
    # The reflection stabilizer is self-normalizing. Compute the actual permutation indices.
    actions = []
    for ds in [(3,), (5,), (9,), (3, 3)]:
        group = list(product(*(range(d) for d in ds)))
        indices = set()
        for v, sign in product(group, (1, -1)):
            perm = {x: tuple((a+sign*b) % d for a, b, d in zip(v, x, ds)) for x in group}
            unseen, cycles = set(group), 0
            while unseen:
                cycles += 1
                x = min(unseen)
                while x in unseen:
                    unseen.remove(x)
                    x = perm[x]
            indices.add(len(group)-cycles)
        need(min(indices-{0}) == (len(group)-1)//2, 'reflection index')
        actions.append(sorted(indices))
    for i in range(12):
        h = 3**i
        u = Q(9*(h-1)*(h-3), 48)
        need(u.denominator == 1 and h*h <= 9+8*u, 'nonic reversal')
    test('embedding multiplicity', 9, 1, lambda k: k*(9-1)*(9-3) == 48*9)
    test('tame translation', 6, 4, lambda m: m == 9-9//3)
    test('unramified quintics', 5, 1, lambda a: a*(5-1)//4 == 5)
    return dict(indices=actions, rank_tail_cases=sizes, modulus=n, translations=n*n, interval=gap)


# B2. Use exact rational arithmetic with outward bounds for all real evaluations.
@lru_cache(None)
def logq(x):
    x = Q(x)
    need(0 < x and x.numerator.bit_length() + x.denominator.bit_length() < 50000, 'log range')
    with localcontext() as c:
        c.prec = 85
        # Decimal.ln on each exact positive integer rounds correctly to nearest.
        return Q(Decimal(x.numerator).ln()) - Q(Decimal(x.denominator).ln())


@lru_cache(None)
def gamma3(x):
    # Return log Gamma minus log(sqrt(2*pi)), psi, psi'. Binet with 15 terms.
    z = x + 64
    u = (z-Q(1, 2))*logq(z)-z
    v, w = logq(z)-1/(2*z), 1/z+1/(2*z*z)
    bern = [Q(1)]
    for i in range(1, 33):
        bern.append(-sum(comb(i+1, j)*b for j, b in enumerate(bern))/(i+1))
    for i in range(2, 33, 2):
        term = bern[i]/(i*(i-1)*z**(i-1))
        terms = term, -(i-1)*term/z, i*(i-1)*term/z**2
        if i == 32:
            need(max(map(abs, terms)) < Q(1, 10**46), 'Binet remainder')
            break
        u, v, w = (a+b for a, b in zip((u, v, w), terms))
    for j in range(64):
        u -= logq(x+j)
        v -= 1/(x+j)
        w += 1/(x+j)**2
    return u, v, w


def weights():
    a, b, c, h, eta = (Q(x, 100000) for x in (100001, 100614, 100205, 70, 99769))
    d = b-a

    def delta(m, t):
        u, v, _ = gamma3((a+t)/m)
        return gamma3((b+t)/m)[0]-u-d/m*v-(d/m)**2/2*gamma3((c+t)/m)[2]

    def polar(t):
        return sum(logq((b+i+t)/(a+i+t))-d/(a+i+t)+d*d/2/(c+i+t)**2
                   for i in (-1, 0))

    def atom(beta, y, t):
        r, s, u = a+t-beta, b+t-beta, c+t-beta
        return logq((s*s+y)/(r*r+y))-2*d*r/(r*r+y)+d*d*(u*u-y)/(u*u+y)**2

    def omega(beta, gamma):
        return sum(atom(x, gamma**2, 0)-eta*atom(x, gamma**2, h) for x in (beta, 1-beta))

    real, cm = (delta(m, 0)-eta*delta(m, h) for m in (2, 1))
    return real, cm, polar(0)-eta*polar(h), omega


# B2. Exact Descartes certificates and minorant from the seat's finite scripts.
# The moving measure itself and the 39 observations remain hypotheses.
R11_DIGEST = 'b2e77ae942f8ff8390e75d615e2edc9da2dff0abe2b95a5e6488dc53ba3f8afa'
R11 = b"""        "[48.3541494839071895295740498562848477132213736345082872130911 +/- 1.44e-14]",
        "[20.6372124503319220200303512339794605153950484762450837163510 +/- 1.67e-14]",
        "[-1.48452015064573113058636460056976601400195676612619012883011 +/- 1.78e-14]",
        "[-1.88045915692171937638514495981503557958994371308852437213978 +/- 2.13e-14]",
        "[-0.685141811039784118574511259280848429548868297675000780808943 +/- 2.82e-14]",
        "[0.179903115496202622869982237606393583531666816603115469194609 +/- 3.63e-14]",
        "[-0.620591575434523714962784452648711490076869534296137682030707 +/- 5.34e-14]",
        "[-1.37851942421103243372691460809776927833876735375505013005148 +/- 1.05e-13]",
        "[0.566008829418659715508606264502589670388107723049507654246889 +/- 2.27e-13]",
        "[5.28345964336916228395852134472712615425177207297122594743695 +/- 2.75e-13]",
        "[7.18370031415260640037051663330865105367656629432339129492954 +/- 3.01e-13]",
        "[3.36004924936080853165275352264765260663843678249988051128030 +/- 3.25e-13]",
        "[0.843409359028904965209465458963307885384854014417439245424528 +/- 5.49e-13]",
        "[0.597875271283473070500407599250824920725992587155697583579095 +/- 1.01e-12]",
        "[-2.63138988443575307141767883020444524508523628259619036834634 +/- 1.48e-12]",
        "[-6.15376610490839704985296342080622267557072308590018568892068 +/- 2.11e-12]",
        "[-3.04801230254178723646265576625283074749676415633124918613088 +/- 3.17e-12]",
        "[1.83769668510946764908904635122705781711052131776739119054409 +/- 4.90e-12]",
        "[1.87557591004385653941513351363419558615674858248266735610221 +/- 7.87e-12]",
        "[-4.94746934040356959364535981240026436024056177468945237555146 +/- 1.29e-11]",
        "[-7.16630456045227299891574726376338380194812092378763289172113 +/- 2.05e-11]",
        "[-3.99683428991926450033527106994091732818179258153206529360105 +/- 3.19e-11]",
        "[-1.42354039706354058777410678963753508408539915242066932735317 +/- 4.96e-11]",
        "[0.227644123650854567265028864288704519123049202635485127809448 +/- 7.76e-11]",
        "[3.66809347315120104494810923009002671270454708527031757677695 +/- 1.23e-10]",
        "[3.69174570719012870146980303115202287565540277618535851242476 +/- 1.96e-10]",
        "[2.43028273409389048101959647399002446258247314369459388207820 +/- 3.15e-10]",
        "[4.98286375492154971326728417121403308679180212681091210452696 +/- 5.04e-10]",
        "[8.21022472986849700932199722262693649994790902849042371372864 +/- 8.07e-10]",
        "[2.43575501343552876559573381535707493776557505087492447548711 +/- 1.29e-9]",
        "[-2.08214672514074007904317877726064129033060603616035151440361 +/- 2.06e-9]",
        "[-1.47178073290343471468218872801610533135290697369604502536872 +/- 3.28e-9]",
        "[-4.68850103655081362601967635160426547124936667761430909395549 +/- 5.24e-9]",
        "[-2.09760619395345666970406503496971758106198573781099142933285 +/- 8.38e-9]",
        "[1.13126477286589883297275858005139433575304752142354543457488 +/- 1.35e-8]",
        "[-2.16096049306356249766073040284718514723112158961960783580346 +/- 2.15e-8]",
        "[-1.65542539584924305074541182504105463579276652916971476931842 +/- 3.45e-8]",
        "[2.88616853361163590986785192514815221469701459828953442783262 +/- 5.53e-8]",
        "[-0.778194262125176740842033616069652145259193153690704040053021 +/- 8.89e-8]",
"""


def spectral(test, real, cm, O, base_omega):
    s, t, u, h, e = (Q(j, 100000) for j in (100001, 100614, 100205, 70, 99769))
    d, theta, log = t-s, (u-s)/(t-s), logq
    precision = 10**80

    def omega(x, y):
        return base_omega(Q(1, 2)+x, y)

    def rnd(x):
        return Q((x*precision)//1, precision)

    A = s-Q(1, 2)
    # Polynomial arithmetic, increasing degree

    def add(*args):
        a=[0]*max(map(len,args))
        for p in args:
            for j,v in enumerate(p): a[j]+=v
        while len(a)>1 and a[-1]==0: a.pop()
        return a

    def scale(r,p):return [r*q for q in p]

    def mul(*args):
        a=[1]
        for p in args:
            b=[0]*(len(a)+len(p)-1)
            for j,v in enumerate(p):
                if v:
                    for k,w in enumerate(a):
                        if w:b[k+j]+=v*w
            a=b
        return a

    def der(a):return [j*a[j] for j in range(1,len(a))] or [0]

    def val(p,x):
        a=0
        for z in reversed(p):a=a*x+z
        return a

    def primitive(p):
        B=lcm(*(x.denominator for x in p))
        a=[int(x*B) for x in p]
        g=gcd(*a)
        return [x//g for x in a]

    def ratdiff(horizontal,fix):
        # partial x or partial Y=y^2 as an unreduced rational function
        num,den=[0],[1]
        for sign in [-1,1]:
            for shift,weight in [(0,1),(h,-e)]:
                ar=[A+shift,sign] if horizontal else [A+shift+sign*fix]
                b=add(ar,[d])
                c=add(ar,[u-s])
                Y=[fix**2] if horizontal else [0,1]
                aa,bb,cc=[add(mul(p,p),Y) for p in (ar,b,c)]
                v=add(mul(c,c),scale(-1,Y))
                for n,m in [(der(bb),bb),
                            (add(scale(-1,mul(der(aa),aa)),scale(-2*d,mul(der(ar),aa)),scale(2*d,mul(ar,der(aa)))),mul(aa,aa)),
                            (add(scale(d*d,mul(der(v),cc)),scale(-2*d*d,mul(v,der(cc)))),mul(cc,cc,cc))]:
                    num=add(mul(num,m),scale(weight,mul(n,den)))
                    den=mul(den,m)
        if horizontal:
            assert num[0]==0
            num=num[1:]
        return num,den

    def variations(p,a,b):
        # coefficients of p((a+bt)/(1+t)) * (1+t)^degree, b=None for p(a+t)
        # shift first, then homogenize, positive rescaling
        n=len(p)-1
        a=Q(a)
        an=a.numerator
        ad=a.denominator
        z=[sum(p[k]*comb(k,j)*an**(k-j)*ad**(n-k) for k in range(j,n+1)) for j in range(n+1)]
        if b is not None:
            w=(b-a)*ad
            w=Q(w)
            r=[z[k]*w.numerator**k*w.denominator**(n-k) for k in range(n+1)]
            z=[sum(r[k]*comb(n-k,j-k) for k in range(j+1)) for j in range(n+1)]
        signs=[v>0 for v in z if v]
        return sum(x!=y for x,y in zip(signs,signs[1:]))

    def none(p,a,b,k=0):
        if variations(p,a,b)==0:return
        assert k<22
        m=(a+b)/2 if b is not None else 2*a+1
        assert val(p,m)
        none(p,a,m,k+1)
        none(p,m,b,k+1)

    def roots(p,lo,hi,brackets):
        p=primitive(p)
        a=Q(lo)
        for l,r in brackets:
            assert a<l<r and val(p,l)*val(p,r)<0 and variations(p,l,r)==1
            none(p,a,l)
            a=r
        none(p,a,hi)
        assert val(p,lo) and (hi is None or val(p,hi))
        return p

    def br(y):return Q(y),Q(y)+Q(1,10**len(y.split('.')[1]))

    def inside(z,l,r):
        assert Q(l)+Q(1,10**63)<z<Q(r)-Q(1,10**63), (z,l,r)

    def cert():
        V=br('.0002209146039989244793866690741399275'),br('.0037001854519786131336728244761569415'),br('.7219367876786728885910115248688043796'),br('1.2622143807977263713435680857132246158')
        L=br('.2736051465642858907387790077815526442'),br('.7727571691793910412605622184953983144')
        for x,brs in [(Q(1,2),V),(0,L)]:
            p=roots(ratdiff(False,x)[0],0,None,[(l*l,r*r) for l,r in brs])
            assert val(p,0)>0
            # |partial_y| < 10^12 throughout the strip, error after bracketing < 10^-24
            vals=[omega(x,l) for l,r in brs]
            if x:
                inside(vals[0],'19.193564198942800746','19.193564198942800749')
                for y in vals[1:]: assert y<Q(-9,10**16)
            else:
                inside(vals[0],'1.76627804518e-11','1.76627804519e-11')
                inside(vals[1],'-1.930e-12','-1.929e-12')
        a,b=br('.00006863083446896912274671645204567589')
        c,d1=br('.57993610349337703911557504514395298467')
        for x,ab,sgn in [(Q(1,2),(a,b),1),(Q(1,2),br('.00282676376530421384567472021344469333'),-1),(0,br('.14639515794336158262445022042854526096'),1),(0,(c,d1),-1)]:
            assert sgn*omega(x,ab[0])<-Q(1,10**62) and sgn*omega(x,ab[1])>Q(1,10**62)
        n,m=ratdiff(True,a)
        assert val(roots(n,0,Q(1,2),[(Q('.4999'),Q('.49995'))]),0)<0
        assert max(omega(0,a),omega(Q('.49999'),a))<Q(-3,10**11)
        p=primitive(add(n,scale(-10,m)))
        assert val(p,Q('.49999'))>0 and val(p,Q('.5'))>0
        none(p,Q('.49999'),Q('.5'))
        # Thus derivative x/x >10 past .49999, and dxy <1e18; unaffected on [a,b].
        n,m=ratdiff(True,c)
        assert val(roots(n,0,Q(1,2),[(Q('.34'),Q('.35'))]),0)<0
        assert max(omega(Q('.25'),c),omega(Q('.5'),c))<Q(-1,10**14)
        p=primitive(add(n,scale(Q(1,10**18),m)))
        assert val(p,0)<0 and val(p,Q('.25'))<0
        none(p,0,Q('.25'))
        # Thus derivative x/x < -1e-18 through .25. |dxxy| <400 on [c,d1].
        for y,maximum,critical in [(Q('.318'),'2.348e-11','.1680090419362229614064260'),(Q('.345'),'1.651e-11','.1291040234206315214644648')]:
            l,r=br(critical)
            p=roots(ratdiff(True,y)[0],0,Q('.5'),[(l,r),(Q('.4'),Q('.45'))])
            assert val(p,0)>0
            assert max(omega(l,y)+500*(r-l),omega(Q('.5'),y))<Q(maximum)-Q(1,10**60)
    a=s-1
    # For 0<=x<=17: Taylor remainder <=17^161/161!, Horner floor error <=e^17/precision
    assert Q(17**161,fac(161))+Q(3**17,precision)<Q(1,10**59)

    def E(x):
        assert 0<=x<=17
        y=Q(1)
        for i in range(160,0,-1): y=1-rnd(x*y/i)
        return y

    def B(t):
        x=d*t
        return E(a*t)*(1-e*E(h*t))*(1-(1-E(x))/x-x*E(theta*x)/2)

    def Xi(q):
        t=log(Q(q))
        def y(m):
            v=E(m*t)/q
            w=E((m+d)*t)/q
            z=E((m+theta*d)*t)/q
            return d*t*v/(1-v)+log((1-v)/(1-w))-(d*t)**2*z/(2*(1-z)**2)
        return y(a)-e*y(a+h)

    def signs():
        # r(x)=1-(1-exp(-x))/x-x exp(-theta x)/2; Jensen ensures r' >= 0 past x0
        x0=4*(Q(1,3)-theta)/theta**2
        assert Q('.0197')>x0 and d*log(Q(25))>Q('.0197')+Q(1,10**50)
        assert B(Q('.0197')/d)>Q(1,10**13)
        small=[Xi(q) for q in range(2,25)]
        assert min(small)>Q('4.64e-14')
        b=2*(Xi(1024)-Xi(32))
        bad=4*(Xi(41959**2)-Xi(41959))
        assert Q('7.5573e-14')<b<Q('7.5574e-14')
        assert Q('-1.5900e-13')<bad<Q('-1.5899e-13')

    def integ(T):
        # Integral g(t)r(d t), r(x)=1-int_0^1 exp(-vx)dv - x exp(-theta x)/2.
        ans=Q(0)
        for c,k in ((a,1),(a+h,-e)):
            assert (c+d)*T<17
            for j in range(161):
                avg=((c+d)**(j+1)-c**(j+1))/(d*(j+1))
                ans+=k*(-1)**j*Q(T**(j+1),fac(j))*((c**j-avg)/(j+1)-d*T*(c+theta*d)**j/(2*(j+2)))
        assert 20*T*Q(17**161,fac(161))<Q(1,10**45)
        return ans

    def obstruction():
        T=2480
        assert e*(a+h)*E(h*T)>a+Q('0.00001')
        assert Q('.71229')<B(T)<Q('.71230')
        # M(t)=sum_{p<=exp t} log p/p. For t>=4, -2.4<M(t)-t<2.
        # M via log(N!), psi(N)<4log(2)N and sum_{m>=2}log m/(m(m-1))<1.4.
        assert 4*log(Q(2))+Q(5,54)<3
        assert log(Q(2))+sum(Q(1,i*i) for i in range(2,11))+Q(1,10)<Q('1.4')
        assert (1-e+4*h)*2*d<Q('.000064')
        J=integ(T)
        assert Q('808.11461')<J<Q('808.11462')
        total=120*d*(Q('808.115')+Q('4.4')*Q('.72')+Q('1.4')+Q('.001'))
        assert total<Q('597.82') and total+O+120*Q('3.29e-14')<Q('-.41')
        # Full signed trace series, coefficient cutoff M=2^5,200,000.
        bound=10*d*3*s/a/2**52
        assert bound<Q('4.084e-12')

    def control():
        r=Q(isqrt(5*precision**2),precision)
        rho=2*log((1+r)/2)/r
        assert Q('.43040894')<rho<Q('.43040895')
        # L'(1) upper by convexity of log(n)/n for n>=6, grouping 5 at a time
        U=sum(-[0,1,-1,-1,1][n%5]*log(Q(n))/n for n in range(1,101))
        assert U<Q('.356385')
        # 3.14159 < pi (Machin formula, alternating rational truncations)
        def atan(q,N):return sum(Q((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(N))
        assert 16*atan(5,10)-4*atan(239,5)>Q('3.14159')
        z=1+log(Q(5))/2-log(Q('12.56636'))+Q('.356385')/Q('.43040894')
        assert z<Q('.101711')<1/(Q('.25')+Q('3.09')**2)

    def certify():
        z=Q('.25'); l=Q('.331');r=Q('.345')
        p=roots(ratdiff(True,l)[0],0,Q('.5'),[(Q('.15'),Q('.16')),(Q('.4'),Q('.43'))])
        assert val(p,0)>0
        p=roots(ratdiff(False,z)[0],0,None,[(Q('.14')**2,Q('.15')**2),(Q('.42')**2,Q('.43')**2)])
        assert val(p,0)>0
        for x,y in [(z,l),(Q('.35'),l),(z,r),(Q('.5'),l),(Q('.5'),r)]:
            assert 10**11*omega(x,y)<(Q('.046') if (x,y)==(z,l) else Q(0))-Q(1,10**32)
        C=10**11*omega(0,0)/4
        capA=Q('3.924207');capB=Q('3.940155')
        g5=5*C+(Q('1.651')*capA+Q('.046')*capB)/4

        assert g5 < Q('-2.38785')
        odd = 10**12*(cm-real)
        err = Q('0.4084')
        assert g5-odd+err<Q('-1.94') and Q('-.83')-odd-err>Q('-1.21')
        test('moving budget', 5, 3, lambda j: j*C+(Q('1.651')*capA+Q('.046')*capB)/4 < Q('-2.38785'))
        test('prime cutoff bits', 52, 5, lambda j: 30*d*s/a/2**j < Q('4.084e-12'))
        test('positive side cutoff', Q('.57993'), Q('.57994'), lambda y: omega(0,y)>Q('1e-18'))
        test('negative side maximum', 0, 1, lambda j: omega(Q(j,2), Q('.34'))>Q('1e-18'))
    V=[-7967,12310,40696,65384,69889,55732,21566,-26504,-84811,-146964,-209186,-266957,-318107,-360343,-393187,-416079,-429710,-434557,-431887,-422628,-408171,-389502,-367873,-344114,-319218,-293786,-268526,-243808,-220092,-197553,-176456,-156833,-138809,-122320,-107402,-93934,-81900,-71155,-111654]
    V[-1]+=30000
    V=[w*121-200000*(1 if j==0 else 2)*max(11-j,0) for j,w in enumerate(V)]
    den=10**7*121
    D=sum(abs(w) for w in V)
    assert D<den
    W=Q(1,40)

    def obs():
        data=R11
        assert sha(data)==R11_DIGEST
        M=[tuple(map(Q,t.split('[')[1].split(']')[0].split(' +/- '))) for t in data.decode().splitlines()]
        assert len(M)==len(V)==39
        B=sum(w*m-abs(w)*err for w,(m,err) in zip(V,M))/den
        assert B>Q('-.005')

    def major(r,a):
        # normalized weight = -10^11 Re W(s0 - 1/2 + iy).
        # For k>=11 dominate |1/k-(k-1)theta^(k-2)/2| by k, shift bracket by 2
        # ratio <= (12/11)^3 * d/a < 1/50
        assert r in (0,2) and a>=Q(1,2) and Q(12,11)**3*d/a<Q(1,50)
        m=0
        for k in range(3,11):
            c=abs(Q(1,k)-Q(k-1,2)*theta**(k-2))
            m+=c*(d/a)**k*prod(range(k,k+r))/a**r*(1-e+e*(k+r)*h/a)
        return 10**11*(m+Q(50,49)*22*(d/a)**11*prod(range(11,11+r))/a**r)

    def controls():
        assert major(2,Q(1,2))<220
        assert 2*W/Q('1.5')**3+220+21**2<700
        # for y>=12 these bounds decay as y^-3 or faster
        assert major(0,Q(12))+Q(4,12)**8 < W*Q('1.5')/(Q('2.25')+144)
        assert 3**62*10**50<fac(63)

    def verify():
        # Exact integer Taylor flooring at scale 10^45. Uniform absolute error below 1e-16.
        # Horner index j=30 down to 0, contraction <=9/20 except final factor <=1.5.
        S=10**45
        N=1024
        den2=(4*N)**2
        assert 700*10000<8*N*N
        for i in range(12*N+1):
            a=i*i
            b=S
            for j in range(30,0,-1):
                b=S-a*b//(den2*2*j*(2*j+1))
            C=S-2*a*b*b//(den2*S)
            U,T=S,C
            total=V[0]*U
            for w in V[1:]:
                total+=w*T
                U,T=T,2*C*T//S-U
            poly=Q(total*b**8,S**9*den)
            y=Q(i,N)
            q=10**11*omega(0,y)/4 + W*Q('1.5')/(Q('2.25')+y*y)-poly
            assert q>Q(11,100000), (i,q)

    cert()
    signs()
    obstruction()
    control()
    certify()
    obs()
    controls()
    verify()
    test('spline mesh', 1024, 512, lambda n: 700*10000<8*n*n)
    test('tail allowance', W, Q(0), lambda w: major(0,Q(12))+Q(4,12)**8 < w*Q('1.5')/(Q('2.25')+144))
    test('prefix degree', 120, 121, lambda n: n*d*Q('812.684')+O+n*real < Q('-.41'))
    test('quadratic low zero', Q('3.09'), Q('3.10'), lambda y: Q('.101711')<1/(Q('.25')+y*y))


def b2(test):
    r, c, o, omega = weights()
    err = Q(1, 10**43)
    need(0 < err < min(r, c/2) and o < -err, 'strict archimedean signs')
    starts = []
    for d in r, c, min(r, c/2):
        n = (-o)//d+1
        need(o+(n-1)*d < -n*err and o+n*d > (n+1)*err, 'certified integer crossing')
        starts.append(n)
    half, T = Q(1, 2), Q(29, 50)
    vals = [omega(x, y) for x, y in [(half, 0), (half, T), (Q(3, 4), Q(1, 10)),
                                    (Q(51, 100), Q(1, 10)), (Q(9, 10), T)]]
    need(all(abs(v) > err for v in vals), 'weight margins')
    need(omega(Q(1, 4), -Q(1, 10)) == vals[2], 'zero reflection')
    test('residue numerator', 2, 4, lambda m: m*2 == 2**2*1)  # roots of unity and h
    test('unit norm', -1, 1, lambda n: n == 0**2+0*1-1**2)
    test('discriminant', 5, 20, lambda z: z == 1**2-4*(-1))
    test('threshold strictness', starts[2], starts[2]-1,
         lambda n: n*min(r, c/2)+o > (n+1)*err)
    test('complex degree', 2, 1, lambda k: o+(2*starts[1]-2)*c/k < 0 < o+2*starts[1]*c/k)
    test('small-degree obstruction', 60, starts[2]+10,
         lambda n: o+n*max(r, c/2) < -(n+1)*err)
    test('symmetry multiplicities', (4, 2, 2, 1), (4, 4, 2, 1),
         lambda v: all(x*w == 1 for x, w in zip(v, (Q(1, 4), Q(1, 2), Q(1, 2), 1))))
    test('interior vs cutoff', Q(1, 10), T, lambda h: omega(Q(3, 4), h) > err)
    test('tail sign', -1, 1, lambda s: s*vals[1] > err)
    test('off-axis positive contribution', Q(3, 4), Q(51, 100),
         lambda x: x > half and omega(x, Q(1, 10)) > err)
    spectral(test, r, c, o, omega)
    return dict(first=starts, nodes=12289, moments=39, omega_signs=[int(v > 0)*2-1 for v in vals],
                scaled_1e30=[v*10**30//1 for v in (r, c, o)])


def b3(test):
    limit = 10000
    rad, lp = [1]*(limit+1), [1]*(limit+1)
    for p in range(2, limit+1):
        if lp[p] == 1:
            for j in range(p, limit+1, p):
                rad[j] *= p
                lp[j] = p
    # All ordered primitive triples, capped by c. Check the failure-set inclusion
    # with small test multipliers by exact powering, never constructing an SI tower.
    counts = [0]*5
    for c in range(2, 301):
        for a in range(1, c):
            b = c-a
            if gcd(a, b) > 1:
                continue
            r = rad[a]*rad[b]*rad[c]
            need(r == prod(p for p in range(2, c+1) if lp[p] == p and a*b*c % p == 0),
                 'pairwise support')
            for n in range(len(counts)):
                if r**(n+2) < c**(n+1):
                    counts[n] += 1
                if c**(n+1) > 2**(n+1)*r**(n+2):
                    need(r**(n+2) < c**(n+1), 'small multiplier implication')
    joint = [n for n in range(2, limit) if max(lp[n], lp[n+1])**2 <= n]
    large = [n for n in range(2, limit) if min(lp[n], lp[n+1])**2 > n]
    need(all(rad[n]*rad[n+1] >= n+1 for n in large), 'two large primes')
    need(8 not in joint and lp[9]**2 == 9, 'closed boundary')
    test('reciprocal exponent', Q(3, 4), Q(2, 3), lambda r: r*Q(4, 3) == 1)
    test('strict failure', 2, 1, lambda scale: (2*scale)**2 > 2**2)
    test('squarefree support', 6, 72, lambda r: r == rad[8]*rad[9])
    test('ordered cutoff', 9, 8, lambda cap: 1+8 <= cap)
    test('coprimality', (8, 1), (8, 2), lambda ab: rad[sum(ab)]*prod(rad[x] for x in ab) ==
         prod(p for p in range(2, sum(ab)+1) if lp[p] == p and prod(ab)*sum(ab) % p == 0))
    test('common n threshold', 8, 9, lambda t: (lp[9]**2 <= t) == (lp[9]**2 <= 8))
    test('joint tail product', 1, 2, lambda k: k*lp[8]*lp[9] <= rad[8]*rad[9])
    test('count exponent', Q(1, 2), Q(2, 3), lambda e: 3*e == 2*Q(3, 4))
    test('BLT crossover', 98, 99, lambda n: Q(2*(n+1), 3*(n+2)) == Q(33, 50))
    test('tower budget direction', 7, 9, lambda K: all(K*r**2 <= 8*r**2 for r in (2, 6, 30)))
    x, y, D = inv((0, 0, 0, 648, 5184))[4:]
    G = gcd(x**3, y*y)
    need((x**3//G, y**2//G, 1728*D//G) == (-3, 2, -5), 'sharp signed triple')
    need(all((a*a+4*b)**2 % 16 != 8 for a, b in product(range(0, 16, 2), range(16))),
         'no 2-contraction')
    for m in range(80):
        q = 6+Q(1, m+1)
        need(Q(5, 6)+1/q == Q(36*m+41, 36*m+42), 'field loss')
    rows = 0
    for e2, e3 in [(0, 0)]+[(i, 0) for i in range(1, 8)]+[(0, i) for i in range(1, 8)]:
        for a, b in product(range(50), repeat=2):
            if a >= 4+4*e2+e3 and b >= 6+5*e2+3*e3:
                continue
            g = min(3*a, 2*b)
            t = g-6*e2-3*e3
            for d in ({t} if 3*a != 2*b else {t, max(0, t+1), max(1, t+2)}):
                if d < 0:
                    continue
                chi = int(not (3*a == 2*b == d+6*e2+3*e3))
                f = int(d > 0)*(1+int(a > 0))
                need(g+chi <= a+b+f+2*e2+e3, 'local budget')
                rows += 1
    test('sharp cost', 12, 11, lambda k: G*30 <= k*abs(x*y)*180)
    test('field index', 40, 39, lambda i: Q(5, 6)+Q(1, 7) == Q(i+1, i+2))
    return dict(local_rows=rows, through_300=counts, both_small=len(joint), both_large=len(large))


def inv(w):
    a, b, c, d, e = w
    u, v, s = a*a+4*b, a*c+2*d, c*c+4*e
    z = (u*s-v*v)//4
    c4, c6 = u*u-24*v, -u**3+36*u*v-216*s
    disc = -u*u*z-8*v**3-27*s*s+9*u*v*s
    need(c4**3-c6**2 == 1728*disc, 'Weierstrass syzygy')
    return u, v, s, z, c4, c6, disc


def star_floor(n, dyadic, nonminimal=False):
    # Lower bounds from SI HasStarOrders, including valuations of 2, 4, 8.
    a, b, c, d, e = (1, 1, (n+4)//2, (n+5)//2, n+3)
    t = int(dyadic)
    u = max(min(2*a, 2*t+b), 3 if nonminimal and dyadic else 0)
    v, s = min(a+c, t+d), min(2*c, 2*t+e)
    z = min(2*a+e, 2*t+b+e, a+c+d, b+2*c, 2*d)
    return min(2*u+z, 3*t+3*v, 2*s, u+v+s)


def b4(test):
    w, e = (0, 0, 1, -1, 0), (0, 0, 0, -1, 0)
    u, v, s, z, c4, c6, D = inv(w)
    need((D, c4, c6) == (37, 48, -216) and 13*D-10*c4 == 1, '37a1')
    need(inv(e)[4:] == (48, 0, 64), 'additive model')
    shift = (0, 3, 0, 2, 0)
    need(inv(shift)[4:] == inv(e)[4:], 'translate x by one')
    def iii(m):
        a, b, c, d, f = m
        b2, _, _, b8, *_ = inv(m)
        return not any(t % 2 for t in (c, d, f, b2)) and f % 4 == 0 and b8 % 8 != 0
    need(iii(shift) and not iii(e), 'III requires a witness')
    for n in range(1, 1001):
        need(star_floor(n, False) >= n+6, 'odd place star')
        need(star_floor(n, True) > 6, 'dyadic minimal')
        need(max(18, star_floor(n, True, True)) >= n+9, 'dyadic nonminimal')
    iv = 0
    for a, b, c, d, f in product(range(0, 8, 2), range(8), range(0, 8, 2),
                                  range(0, 8, 2), range(0, 8, 4)):
        _, _, s, z, _, _, disc = inv((a, b, c, d, f))
        if z % 8 == 0 and s % 8:
            iv += 1
            need(disc % 32 == 16, 'IV forces v2=4')
    need(iv > 0, 'nonempty IV sample')
    test('37 discriminant sign', 37, -37, lambda x: x == inv(w)[-1])
    test('nonempty III', shift, e, iii)
    test('component count', 2, 3, lambda m: m+5 == valuation(64, 2)+1)
    test('Ogg minimum dyadic', 5, 2, lambda f: f+2 == valuation(64, 2)+1)
    test('tame vs Ogg', 2, 5, lambda f: f == (1 if inv(e)[4] % 2 else 2))
    test('wild radical', 32, 2, lambda N: N == 2**(valuation(64, 2)+1-2))
    test('j denominator', 1, 64, lambda n: n == Q(48**3, 64).denominator)
    test('model step', 18, 12, lambda x: x > 6 and (x-6) % 12 == 0)
    test('I1', 1, 0, lambda f: f+1 == valuation(D, 37)+1)
    test('star index parity', 3, 4, lambda k: k == (1+5)//2)
    witnesses = [0, 0]
    for L, r, s, t in product(range(8), repeat=4):
        a = -L**4
        m = (2*s, 3*r-s*s, 2*t, a+3*r*r-2*s*t, r**3+a*r-t*t)
        need(iii(m) == (L % 2 == r % 2 == 1 and t % 2 == 0), 'dyadic translation')
        if iii(m):
            witnesses[0] += 1
        if L % 2 and r % 2 and t % 2 == 0:
            need((r**3-a*r-t*t) % 4 == 2, 'positive twist II')
            witnesses[1] += 1
    test('wild twist', 6, 5, lambda f: f+1 == 1+valuation(inv((0, 3, 0, 4, 2))[-1], 2))
    test('nonsplit tangent', 15, 16, lambda x: pow(x, 18, 37) == 36)
    test('residual ideal', 64, 1, lambda n: Q(48**3, 64).denominator*n == 64)
    return dict(witnesses=witnesses, ogg=[1, 5], tame=[1, 2], iv_residues=iv, star_indices=1000)


def points(w, p):
    a, b, c, d, e = w
    return [(x, y) for x in range(p) for y in range(p)
            if (y*y+a*x*y+c*y-x**3-b*x*x-d*x-e) % p == 0]


def b5(test):
    # A=3, B=-8. Keep the factor of 16 from the FLT source explicit.
    A, B = 3, -8
    raw = (0, B-A, 0, -A*B, 0)
    c4, c6, D = inv(raw)[4:]
    need(D == 16*(A*B*(A+B))**2 and c4 == 16*(A*A+A*B+B*B), 'Frey invariants')
    need(all(c4 % p and D % p == 0 for p in (3, 5)), 'multiplicative away from two')
    need(valuation(D, 2) == 10 and c4 % 2 == 0, 'additive at two')
    for a in range(-29, 32, 4):
        for b in (-48, -32, -16, 16, 32, 48):
            if a % 4 == 3 and gcd(a, b) == 1:
                w = (1, (b-a-1)//4, 0, -a*b//16, 0)
                need(inv(w)[-1]*256 == (a*b*(a+b))**2 and gcd(inv(w)[4], inv(w)[-1]) == 1,
                     'semistable family')
    good = (0, 0, 1, -1, 0)
    def factor(w, p):
        need(inv(w)[-1] % p, 'bad fibre')
        a = p-len(points(w, p))
        need(a*a <= 4*p, 'Hasse')
        return (1, -a, p)
    poly = factor(good, 2)
    need(poly == (1, 2, 2), '37a1 mod 2')
    for p in range(2, 101):
        if prime(p) and p != 37:
            factor(good, p)
    allowed = lambda v: v in [(1,), (1, 1), (1, -1)] or (
        len(v) == 3 and v[0] == 1 and v[2] == 2 and v[1]**2 <= 8)
    test('composite torsion at 5', 12, 10, lambda n: gcd(n, 5) == 1)
    test('torsion decomposition', (4, 3), (2, 3),
         lambda ab: gcd(*ab) == 1 and all(any((i*(12//ab[0])+j*(12//ab[1])-t) % 12 == 0
                                              for i, j in product(range(12), repeat=2))
                                          for t in range(12)))
    test('Fermat specialization', 1, 5, lambda k: 3**k+5**k == 8**k)
    test('scaled Frey integrality', -16, -8, lambda b: (b-A-1) % 4 == 0 and A*b % 16 == 0)
    test('multiplicative criterion', 3, 2, lambda p: D % p == 0 and c4 % p != 0)
    test('smooth reduction', good, (0, 0, 0, -1, 0), lambda w: inv(w)[-1] % 2 == 1)
    test('point at infinity', 5, 4, lambda n: n == 1+len(points(good, 2)))
    test('nodal determinant', poly, (1, 1, -2), allowed)
    test('linear factor', (1, -1), (1, 2), allowed)
    test('trace sign', poly, (1, -2, 2), lambda f: f[1] == len(points(good, 2))-2)
    plus = (2, 10, 0, 24, 0)
    minus = (2, 12, 0, 40, 0)
    need(inv(plus)[4:] == (784, -9152, 230400) and inv(minus)[4:] == inv(raw)[4:], 'twists')
    need(valuation(24**2, 2) == 6 and valuation(40, 2) == 3, 'star tests')
    need(valuation(inv(plus)[-1], 2) == 10, 'dyadic order')
    root = lambda p: any((3*x**4+8*x**3-90*x*x-225) % p == 0 for x in range(p))
    test('3-division obstruction', 13, 5, lambda p: not root(p))
    test('Frey twist Ogg', 4, 3, lambda f: f+2+5 == 1+valuation(inv(plus)[-1], 2))
    test('twist conductor', 120, 240, lambda N: N == 3*5*2**(10+1-8))
    test('primitive transvection', 2, 3, lambda t: len({j*t % 9 for j in range(9)}) == 9)
    E = (1, 0, 0, 0, 1)
    need(inv(E)[-1] == -433 and prime(433), 'marks')
    # F4 represented in the basis 1,w with w^2=w+1.
    def mul(a, b):
        return ((b & 1)*a) ^ ((b >> 1)*(0, 2, 3, 1)[a])
    N = 1+len(points(E, 2))
    N2 = 1+sum((mul(y, y) ^ mul(x, y)) == (mul(x, mul(x, x)) ^ 1)
                for x, y in product(range(4), repeat=2))
    need((N, N2) == (4, 8) and N2 == 6*N-N*N, 'second count')
    test('same-trace decoy', 2, -2, lambda d: 5-(3-N)**2+2*d == N2)
    test('collision at two', 866, 433, lambda n: n == 433*prod(p for p in (2, 3, 5) if Q(-1, 4).denominator % p == 0))
    return dict(frey=[c4, c6, D], F2=poly, sampled_good=24)


def legendre(n, p):
    a = pow(n, (p-1)//2, p)
    return a-p if a > 1 else a


def b6(test):
    f = lambda r: r**16+16
    need(valuation(f(43), 17) == 2, 'local square')
    need(prime(463297) and valuation(f(67121), 463297) == 2 and
         463297**128 > f(67121)**9, 'OA-05')
    for p in range(3, 150):
        if not prime(p):
            continue
        roots = [r for r in range(p) if f(r) % p == 0]
        need(len(roots) <= 16 and (not roots or p % 8 == 1), 'odd root count')
        for i in range(1, 15):
            new = []
            for r in roots:
                digit = -(f(r)//p**i)*pow(16*r**15, -1, p) % p
                lifted = r+digit*p**i
                need(f(lifted) % p**(i+1) == 0, 'lift')
                need(valuation(f(r+((digit+1) % p)*p**i), p) == i, 'exact order')
                new.append(lifted)
            roots = new
    for k in range(1, 121):
        loss = 7*k-8+gcd(8, k)
        need(8*(k//2) <= loss <= min(14*(k//2), 8*(k-1)), 'loss numerator')
    # Pure-power examples. Recover the two coordinates from the square quotient.
    simple = lambda h, t: t**3-h
    nested = lambda h, t: (h+t**3)**3+t
    pairs = 0
    for x, y in product(range(-20, 21), repeat=2):
        h, t = y**3-x*x, y
        need(simple(h, t) == x*x, 'cubic cover')
        t = x*x-y**3
        h = y-t**3
        need(nested(h, t) == x*x and h+t**3 == y, 'nested cover')
        pairs += 1
    primes = (5, 7, 11, 13, 17, 19, 23, 29, 31)
    # Complete character mean, fibre counts and shifted autocorrelation with no floats.
    for P in simple, nested:
        for p in primes:
            a = [[legendre(P(h, t), p) for t in range(p)] for h in range(p)]
            need(sum(map(sum, a)) == 0, 'complete mean')
            need(sum(v == 0 for row in a for v in row) == p, 'branch line')
            K = list(map(sum, a))
            ac = [sum(K[i]*K[(i+j) % p] for i in range(p)) for j in range(p)]
            need(sum(ac) == 0 and ac[0] == sum(k*k for k in K), 'correlation identity')
            need(sum(1+v for row in a for v in row) == p*p, 'cover size')
    # Square sieve grouping, retaining the shared-prime diagonal with both signs.
    aa, bb = [3, 5, 7], [11, 13, 17]
    for n in range(-2000, 2001):
        s, t = ([legendre(n, p) for p in group] for group in (aa, bb))
        u, v = sum(s)**2, sum(t)**2
        i, j = sum(x*x for x in s), sum(x*x for x in t)
        need(u*v == (u-i)*(v-j)+i*v+j*u-i*j, 'shared diagonal identity')
        need(u*v <= (u-i)*(v-j)+len(aa)*v+len(bb)*u, 'positive majorant')
    # Exponents in units of 1/1000, including the Cauchy square root.
    a, b, J = 200, 305, 80
    need(2*a+J < 500 and J < b and b <= 500-J and 2*(a+b) > 1000, 'shift window')
    need((1500-a-b, a+b+500-J//2) == (995, 965), 'square sieve exponents')
    test('degree sixteen', 14, 2, lambda k: k+2 == 16)
    test('dyadic local order', 4, 16, lambda k: all(valuation(f(i), 2) == k for i in range(2, 80, 2)))
    test('Hensel roots', 16, 1, lambda count: count == sum(f(i) % 289 == 0 for i in range(289)))
    test('exceptional power', 2, 1, lambda k: k == valuation(f(43), 17))
    test('weighted loss', 8, 7, lambda n: n == 7*2-8+gcd(8, 2))
    test('quadratic obstruction', 2, 1, lambda n: all(n*3**(2*j) == (3**j)**2+(3**j)**2
                                                    for j in range(1, 9)))
    test('nested contact', -10, -9, lambda m: 2*6+m == 2 and gcd(9, gcd(6, m)) == 1)
    test('contact sum', -15, -14, lambda m: m+6*6-2*10 == 1)
    test('coordinate inverse', 1, -1, lambda sign: all((h+t**3)**3+sign*t == nested(h, t)
                                                        for h, t in product(range(4), repeat=2)))
    test('square character bias', simple, lambda h, t: (t**3-h)**2,
         lambda P: sum(legendre(P(h, t), 11) for h, t in product(range(11), repeat=2)) == 0)
    test('prime budget', b, 295, lambda v: 1500-a-v < 1000)
    test('shift support', J, 110, lambda k: 2*a+k < 500)
    test('disjoint saving', J, 0, lambda k: a+b+500-Q(k, 2) < 1000)
    # Stronger two-size square sieve. Units here are powers of H, with X=H^2.
    for u, v, target in [(Q(10, 19), Q(10, 19), Q(37, 19)), (Q(5, 7), Q(5, 14), Q(27, 14))]:
        need(0 < 1-u < v <= u < 1 and 2*(u+v)>2, 'CRT length')
        diag = 3-u-v
        full = u+v+(1+max(u, u/2+v))/2
        need(full == diag == target and max(1+u-v, 1+v-u) <= diag, 'balanced powers')
    test('two-size diagonal', Q(5,14), Q(1,4), lambda v: 3-Q(5,7)-v < 2)
    test('Cauchy exceptional shifts', Q(5,7), Q(4,7), lambda u: 1-u < Q(5,14))
    test('unequal modulus split', Q(5,7), Q(5,14), lambda u: u == u/2+Q(5,14))
    test('degree thirteen margin', 13, 12, lambda k: (16-Q(99,100)*k)/k < Q(491,1000)**2)
    test('missing local power test', 17, 97, lambda p: p%16==1 and pow(-16,(p-1)//16,p)==1)
    test('same-prime exclusion', 32, 31, lambda m: m == sum(f(r)*(r**8+4)*(r**8-4)%257==0
                                                             for r in range(257)))
    test('exact depth 13', 13, 14, lambda j: valuation(f(4331216854571439), 17) == j)
    # Matching twist cancels the entire shift for v-u^2 at p=31.
    test('linear cover exception', -2, -1, lambda k: all(
        ((u+j)**2-u**2+k*u*j-j*j)%31==0 for u,j in product(range(31), repeat=2)))
    return dict(balanced=['37/19', '27/14'], integer_pairs=pairs, character_tables=2*len(primes), sieve_diagonals=4001,
                exponents=[995, 965])


SUITE_SHA = {
    'b1': '94483b842509d5f25ce0e45d0b36eaf55b6fe43aa9b068b2159f0487899bb151',
    'b2': 'd8594e38c2f88049fff41bb3c3333e58b6d1ea4d2e339cb2081781db2d0b0c99',
    'b3': '47c4c63f50de2f5d53dd2ecf0e93fec37fb47a0a7124f872ad7773f175528265',
    'b4': '868c7287a5811af1b2e1bb19e5d4c2f189509f87f944fb30e3a6c8914e37261e',
    'b5': '6db2f421913d2b5a2c1987391a99553c1c8fceffcda03b5bf1eab2c9c5eefc79',
    'b6': '1fa005d76a1d2175ebd9a72ddace79583dafb5720ea1797ccdf55e0293d2df22',
}


def execute(suite):
    rejected = []

    def test(name, good, bad, predicate):
        need(good != bad and name not in rejected, name+' control')
        need(predicate(good) is True, name+' baseline')
        need(predicate(bad) is False, name+' survived')
        rejected.append(name)

    stats = suite(test)
    need(len(rejected) >= 8, 'seat coverage')
    return dict(seat=suite.__name__, stats=stats, rejected=rejected)


def main():
    need(__debug__, 'run without -O')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root', type=Path)
    p.add_argument('--openai', type=Path)
    p.add_argument('--archive', type=Path)
    p.add_argument('--checkpoint', type=Path)
    p.add_argument('--resume', action='store_true')
    p.add_argument('--project', type=Path)
    p.add_argument('--seals', type=Path, nargs=2)
    args = p.parse_args()
    if args.project or args.seals:
        need(not any([args.root, args.openai, args.archive, args.checkpoint, args.resume]), 'separate modes')
        if args.project:
            archive(args.project/'attacks/wave-15r/statements_only.tar', args.project)
            for note, pin in NOTES.items():
                need(sha((args.project/'attacks/wave-20'/note).read_bytes()) == pin, note)
            r11 = args.project/'attacks/checks/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit_check.py'
            need(b''.join(r11.read_bytes().splitlines(True)[507:546]) == R11, 'R11 observations')
            print('Project OK. 41 members, 4 research inputs and 39 R11 balls.')
        if args.seals:
            seals(*args.seals)
        return
    full = (args.root, args.openai, args.archive)
    need(all(full) or not any(full), 'supply all three source paths')
    inputs = 'finite controls only'
    if all(full):
        archive(args.archive)
        inputs = [ARCHIVE, sources(args.root, args.openai)]
    script = sha(Path(__file__).read_bytes())
    identity = sha(encode([script, inputs]))
    checkpoint = args.checkpoint
    if args.resume:
        need(checkpoint and checkpoint.is_dir() and
             (checkpoint/'identity').read_text() == identity, 'invalid resume identity')
    elif checkpoint:
        checkpoint.mkdir(exist_ok=False)
        with (checkpoint/'identity').open('x') as out:
            out.write(identity)
    results = []
    for suite in (b1, b2, b3, b4, b5, b6):
        name = suite.__name__
        path = checkpoint/(name+'.json') if checkpoint else None
        if path and path.is_file():
            need(args.resume, 'existing receipt')
            buf = path.read_bytes()
        else:
            buf = encode(execute(suite))
            if path:
                need(sha(buf) == SUITE_SHA[name], 'changed calculation '+name)
                # Atomic visibility, distinct private staging names after an interruption.
                stage = checkpoint/(name+'.partial-'+os.urandom(8).hex())
                with stage.open('xb') as out:
                    out.write(buf)
                    out.flush()
                    os.fsync(out.fileno())
                stage.rename(path)
        need(sha(buf) == SUITE_SHA[name], 'changed receipt '+name)
        result = json.loads(buf)
        results.append(result)
        print(buf.decode().strip())
    rejected = [m for result in results for m in result['rejected']]
    need(len(set(rejected)) == len(rejected) >= 48, 'coverage')
    print(encode(dict(inputs=inputs, code=script, result=sha(encode(results)),
                      rejected=len(rejected), survived=0)).decode().strip())


if __name__ == '__main__':
    main()
