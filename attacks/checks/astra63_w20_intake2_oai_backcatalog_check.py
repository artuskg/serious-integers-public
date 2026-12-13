#!/usr/bin/env python3
"""Wave 20 intake 2. Python >=3.10, stdlib and git. No Lean or remote code execution.

From a run directory with statements_only.tar and a bare math.git containing PIN:
  python3 -B astra63_w20_intake2_oai_backcatalog_check.py --state checks
Repeat to resume. Add --fresh for recomputation. --fetch permits a shallow public
fetch into a new bare repo if absent. --project PATH additionally checks the
local Git pin, six notes and all 41 working files. --project-only skips OAI and
math, for local archive validation without a second copy of the public repo.
Use --project . --project-only --records REPORT INBOX to check the dual seals.
"""

import argparse
import hashlib
import itertools as it
import json
import math
import re
import subprocess
import tarfile
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
BASE = "b3ee1a5dca0e0d38dbe7b5efe60a4c5149b4b740"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
URL = "https://github.com/openai/math.git"

PUBLIC = """
58e09dac4c63019a15aba4f35911d8e3875759a4 lean/ComparatorChallenges/PadicSchanuel.json
83c1f4317e8787d50dc5ac2755a621f4cf586df2 lean/ComparatorChallenges/PadicSchanuel.lean
0c3edf6381eecb8e202cdb7a0abf10a405638f22 lean/OAI/Combinatorics/SquareDifference/TupleReflection.lean
9ac251e5ba5dd55f567cdf5bc0dd89893732d048 lean/OAI/Combinatorics/SquareDifference/WordReflection.lean
4fb158e2dc0d50f71a313ca1c6bdc56923c9d201 lean/OAI/NumberTheory/DirichletL/Hecke/Nonvanishing.lean
0045fa5469e9f9f6d27057a2339f631ce3b54971 lean/OAI/NumberTheory/PowerFree/AffineCounting.lean
35a4e8bd95f35508262519e68a4f44c85e9b24c8 lean/OAI/NumberTheory/PowerFree/HighDegree.lean
0d0caec19cdf8a89c8f1bb4b7642a3e4864316c6 lean/OAI/NumberTheory/PowerFree/MediumDegree.lean
7c5e8e87027e5afc9c7b955f0a73176381aa09d2 lean/OAI/NumberTheory/PowerFree/Model.lean
28748556c3c673cf39602d5bea9fc7927a055a31 lean/OAI/NumberTheory/PowerFree/RationalCoordinates.lean
0da4c24c1e246ff8a9a7a5e410c1f04c6c9a56e0 lean/OAI/NumberTheory/PowerFree/Sieve.lean
637bc9ee96ab5d3fed848f9f77835fd3c93f9913 lean/OAI/NumberTheory/PowerFree/WeightedHypersurfaces.lean
b0f1a858810cae1f714c7782006099cdb35d6625 lean/OAI/NumberTheory/SiegelZeros/Characters/CharacterGlobalGreedyDeterminantMasterBounds.lean
713bc6148db5738df0271f6b88b22b09069b9054 lean/OAI/NumberTheory/SiegelZeros/Characters/UnconditionalPrimeBias.lean
1e0167a3259e3c9eac76cb96ac23d3cce00a8705 lean/OAI/NumberTheory/SiegelZeros/Estimates/GeometricBoundary.lean
e4c66c85f4f6b953b09b2cf59d55964435d9e1f4 lean/OAI/NumberTheory/SiegelZeros/Intersection/IsolatedBezoutFromRegularSelection.lean
0eb0d8c8c97f41330d2604b7def5d02461d60a94 lean/OAI/NumberTheory/SiegelZeros/Structure/InvariantJetLinearMap.lean
3c57b2038796ca17745ead39eccb4b7cecf1f5c9 lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Consequences/Reduction.lean
3b5b8dc6e19d32e34b789206cf07b14bcd618c64 lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Proof.lean
bcfa2a050bdd5e39c9b91141dffe1d06763f95d6 lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Trial.lean
6d3cdf6ea8db0d320de015cd135993e3a9a322d3 lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean
f5c9294c6447ba3dd0477007704c039c73aec71e preprints/Algebraicity-of-Kuga-Satake-Correspondences-for-K3-Surfaces-October-3-2026/README.md
859f16285b1c270cfcc31336842044c48bd7ded5 preprints/Arithmetic-classification-and-non-Pisot-singularity-for-Bernoulli-convolutions-October-3-2026/build/nonpisot.tex
4d6f0dfdb3a5df85f321eff98fdecd230e4b748b preprints/Elliptic-Squares-and-Zilber-Pink-for-Curves-in-A2-September-24-2026/build/sections/01-introduction.tex
91d01e96d3349bb0fcbb5646a2ee27227c0d834d preprints/Elliptic-Squares-and-Zilber-Pink-for-Curves-in-A2-September-24-2026/build/sections/05-heights.tex
c9eceb9fdd6d87f06f7fe62d3c81c1e93e9dd33a preprints/Equidistribution-of-Primitive-Sextic-Torus-Packets-October-5-2026/build/sections/entropy.tex
6da99c9bd0248ff472af2d99ad53cd7e671bbefd preprints/Quaternionic-Division-Points-on-Curves-in-the-Siegel-Threefold-September-24-2026/build/sections/04-height.tex
859e9bb0c6b7f9b98adfe15a0664b0ab418246df preprints/Quaternionic-Division-Points-on-Curves-in-the-Siegel-Threefold-September-24-2026/build/sections/05-counting.tex
8e82febca1101d19b6076953d5d1215c7d65b23b preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/03-affine-counting.tex
ee6c54ceed3b4bb7aedef1319081164e37de0832 preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/09-curves.tex
3ccadd6ac8cb3d9a835ff138f96d1134a502373a preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/02-sequences.tex
36cad9444b0ed20f62faf5f34c6422a9c93c53d4 preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/04-high.tex
9796371b91537a2097e3ccd8d0c39dfffedec7bd preprints/The-E-times-CM-Component-of-Zilber-Pink-for-Curves-in-A2-September-24-2026/build/paper.tex
aff3fd1bd22cec020fe20724e7f83ce46ab4d414 preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex
7d0be5e083c7dd0cb8fa330498cb40c9ce059e27 preprints/The-rational-Hodge-conjecture-for-products-of-K3-surfaces-October-4-2026/README.md
dcb25ec1644b6a15b90b86a5b710cb14395d119f lean/OAI/NumberTheory/Transcendence/PadicLogarithms/LocalLaw.lean
e8bb2694a12b67458f60f2f4fe7b039e113f2893 CONTENTS.md
625716cdfab87067c28ef592cdc9d23507ffe108 history.md
cf794e93da2e1a494434153f5b91f2990fe9fd60 lean/docs/003.md
41cb082d16a4e16fada3cca0229ef8b0fa2d467f lean/docs/015.md
a7375a7bfb57399b2ae594429ab921269f1f2405 lean/docs/020.md
e3d9dc0b863a9a8fecc849f77dcbbe2d194c94ed lean/docs/032.md
a45c46f701d1428a9006f9082fa583f7093af5db lean/docs/182.md
fda2e1a45472986b29b51ec52db4eb5a02de941c lean/docs/382.md
e7d1caf6c579dc9afbf0d2b01f79e5cd2511b028 lean/ComparatorChallenges/QuasiRiemannHypothesis.lean
acf552468fc23c1a27d685d33983c58c50040542 lean/ComparatorChallenges/QuasiRiemannHypothesis.json
baa55bebc509e8aed472a293e884de5ae2884508 lean/ComparatorChallenges/DirichletSevenEighths.lean
a946bfcf544ad212fbd46056dbff913c2d75247c lean/ComparatorChallenges/DirichletSevenEighths.json
dbeb6414a5ddd497a321490a812a6987311fa101 lean/ComparatorChallenges/HeckeSevenEighths.lean
139442c594171660b9e4ce80ab01aa978bb32c51 lean/ComparatorChallenges/HeckeSevenEighths.json
8bab3f83ef57af55c5826318b6c92df84117395f lean/ComparatorChallenges/SiegelZeros.lean
25989d64aa0ee538fed5921864ddfad283e61e27 lean/ComparatorChallenges/SiegelZeros.json
47ad89df9fa87c19d5f4fad08d0361336a3a30ab lean/ComparatorChallenges/DukePrimeDegree.lean
24db0a827048331ce887b355ed04875c9810ea59 lean/ComparatorChallenges/DukePrimeDegree.json
515e91fe8f60e8b63c74de87a313b34b12054061 lean/ComparatorChallenges/PowerFreeValues.lean
84b9f8c3fc3318671f528228d592038f77484e90 lean/ComparatorChallenges/PowerFreeValues.json
6c2ec26a1bd4115e08ca18aaca7a55052b0e7731 lean/ComparatorChallenges/SquareDifference.lean
7c49da84f0272854106666839e78c79a8432326e lean/ComparatorChallenges/SquareDifference.json
45ad35ba59534e569da0f7d849c5920b6d179bfb lean/ComparatorChallenges/PadicLogarithms.lean
9cbd2fad779c597b79ba3ac635a945d4e45eee33 lean/ComparatorChallenges/PadicLogarithms.json
93dcb597c15b04d44730834a5e71dfcc2567e4ee lean/OAI/NumberTheory/DukePrimeDegree/MainUnconditional.lean
46c67f4000906b1391a471d6e6396ac0da3c16a5 lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean
e7c20910424837fb954796e1216f5aa453bbd5da lean/OAI/NumberTheory/DirichletL/Detector/FinalAssemblyUnconditional.lean
8d91d7cbf0de605e993f12f0904ec94dbc1817ac lean/OAI/NumberTheory/SiegelZeros/Main.lean
a67f6a3f7a13d07325742706d3c7ecd35d188a87 lean/OAI/NumberTheory/SiegelZeros/Characters/DirichletRealZeroBound.lean
71c312c7a41036a6b28c2c7f06ab0d80de4ed762 lean/OAI/NumberTheory/SiegelZeros/Characters/DirichletRealZeroBoundProof.lean
9ed5a07a40ab668baa9b537d46fae0421dc47435 lean/OAI/NumberTheory/SiegelZeros/Conclusions/Theorem.lean
bc1c49686b6e28e37199af6d1d20929de3fc65e5 lean/OAI/NumberTheory/SiegelZeros/Intersection/BezoutBoundary.lean
c1b737e92f342646303a39c78301b6347775c49c lean/OAI/NumberTheory/SiegelZeros/EntireFunctions/RealZeroUniformMasterBound.lean
4f47d76e0cd0031883e447747c088b7fd945c6d8 lean/OAI/NumberTheory/PowerFree/Main.lean
4c0b3be44886149af06e70cc816609e243303882 lean/OAI/NumberTheory/PowerFree/AdaptiveFibres.lean
19c3ca5aef2af62ca1cb4bbe2878e0660ca1f85d lean/OAI/NumberTheory/PowerFree/AdaptiveRanks.lean
ed487b87ea4704b8c07ac5477d4562f19ab62ded lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean
ed31a3e61d188a477cbb109dc29b19a2bc18ec45 lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
8ba2a9f372eddbb77ad1b8abb1d777682c35b613 lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Consequences/Measure.lean
611d3d23bb16ab3b18471696b4bf615064b8d44c lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Spec/Main.lean
0a201cdd58d5cd708528eccc7d0093bbd9483505 lean/OAI/Combinatorics/SquareDifference/Main.lean
2b9af98d05f97ff60baa79bba97a938e33ee9af2 preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/build/manuscript/introduction.tex
9de8933716a8f7a7a0abea76cf225c16a55ab048 preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/build/manuscript/exterior.tex
79e7610264678c8ad17eb26dadafbf47459737fe preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/build/manuscript/ordinary.tex
247d4d39e256f03957613cee4e9da1a5aee00229 preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/build/manuscript/local-fourier.tex
db026e4b7fdf540e286b2ddda5454fb08d3673dd preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/build/manuscript/additive.tex
3288df2cad4ff93057b2e1b337ce7f81105c3258 preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/build/manuscript/packets.tex
87c4075f1f14483107c65404242074be926e272c preprints/Equidistribution-of-Primitive-Quartic-Torus-Packets-for-Arbitrary-Orders-October-5-2026/build/manuscript/sieve.tex
4ce645cfd3968647e45d4f92a6668974e24f7272 preprints/Equidistribution-of-Primitive-Sextic-Torus-Packets-October-5-2026/build/sections/introduction.tex
614bf395966f0e512f35304697fe32d149492ab8 preprints/Equidistribution-of-Primitive-Sextic-Torus-Packets-October-5-2026/build/sections/arithmetic.tex
7e41c77c252348369ca0fb99cbe389271ba6ce86 preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026/build/paper.tex
268c4e3206d460c617d3d2129742a72b831b3def preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/build/paper.tex
2000faddbbebac5de0ecfe0b962534ea61a852d5 preprints/The-Quasi-Riemann-Hypothesis-October-5-2026/build/paper2.tex
06037a483b2fe54b413754b2eac5205b47f1b6f5 preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/01-introduction.tex
5ac574c6f920c008791b89270d75ee30e1e737aa preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/03-tangent.tex
cbdf68d0c5931406b73d5875d1e2e97238acaf82 preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/05-minimal.tex
5e3f826e8aa5b5886b2c3ff180cafc51df16b915 preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/06-arithmetic.tex
d7fef405908ed3504bf90972157b0964c96fd7dd preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/07-index.tex
35a3d396b066bc0fbcf48328d343035c822ae42f preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/08-cut.tex
75780d215026d019c06f7f87c7620fbdf9602470 preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/09-finiteness.tex
7210b3d3b48e568080468c51be4634fc33e785ea preprints/Elliptic-Squares-and-Zilber-Pink-for-Curves-in-A2-September-24-2026/README.md
5a5548e23c2511be253f74c97a435ae56c98be91 preprints/The-E-times-CM-Component-of-Zilber-Pink-for-Curves-in-A2-September-24-2026/README.md
0e717d622939b3c6a5952ddf74cd3f656c50797b preprints/Quaternionic-Division-Points-on-Curves-in-the-Siegel-Threefold-September-24-2026/README.md
342efd84d3e2172d78b8bce570a6760761af522c preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/01-introduction.tex
3ec872c9ef77c8a0176cae1b49ecab2f89b36959 preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/05-determinant-cuts.tex
18678fd05ba44deaa36c8019dc3965f8186fad08 preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/06-lattice-boxes.tex
a7a5790952ab031fa7539d8fd4ec3feea3e8fcaa preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/10-parameters.tex
7d76f0fc6c68229befd773bb5effdb9ca5791488 preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/12-certificate.tex
84b0c227d9054a710de57ec9785b08d0206dbd61 preprints/A-Power-Saving-for-Polynomial-Differences-at-Prime-Arguments-October-5-2026/build/sections/introduction.tex
6ae68dd41fe61a6b09f91a6cf7f714f2d7e365a4 preprints/A-Power-Saving-for-Polynomial-Differences-at-Prime-Arguments-October-5-2026/build/sections/tuples.tex
d02bcfce79d7074f8adc9c5bca65f128aeb7a90e preprints/A-Power-Saving-for-Polynomial-Differences-at-Prime-Arguments-October-5-2026/build/sections/lifts.tex
b6de6d345cf0043159c9ba3581159d1218f26af6 preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex
8630d0578a57a2e2a3900e5ed6d4aa45221caa10 preprints/Arithmetic-classification-and-non-Pisot-singularity-for-Bernoulli-convolutions-October-3-2026/build/certificate.tex
8663aeacac2d9eadf2d0fe74f0bf125e27f50a68 preprints/Arithmetic-classification-and-non-Pisot-singularity-for-Bernoulli-convolutions-October-3-2026/verification/verify_degree31.py
b008f01e02d141030153610398c37b7b5a31c261 preprints/Algebraicity-of-Weil-classes-on-split-abelian-eightfolds-September-18-2026/README.md
77ef6a3741f2257db7fe853f96a9af7f0f654f9d preprints/Algebraicity-of-Weil-classes-on-split-abelian-eightfolds-September-18-2026/paper.pdf
""".strip()

NOTES = """
886ec06f85fbca5a9f75f32bc06c5cc2ce7b51ea attacks/wave-20/carbon_w20_ultrab_seat2_symq_duality_and_oai_backcatalog.md
5ac9f831b45051afeada0cb2d17c982985eb1d59 attacks/wave-20/astra63_w20_41file_archive_closure_map_and_standalone.md
6278c8afcc1fce50c7dd9b5287faa6355a72fee5 attacks/wave-20/astra63_w20_lane4_r4_audit_carbon_r2_and_varying_cm_lang_silverman.md
21f1cc772203292ea0c92c42da6bd9aab89ba6aa attacks/wave-20/astra63_w20_r11_primitive_gauss_41959_g5_and_carbon_seat2_audit.md
fc3d96649424749de8df398cc3f63e78bfa23af6 attacks/wave-20/astra63_w20_r12_online_artin_erh_and_green_tube.md
2a67ad7c5eb03bbe1351ab32dfaad441449dec0d attacks/wave-20/ACTIVE_ERRATA.md
""".strip()


def require(ok, what):
    if not ok:
        raise ValueError(what)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def oid(kind, data):
    return hashlib.sha1(f"{kind} {len(data)}\0".encode() + data).hexdigest()


def manifest(text):
    return {path: h for h, path in (line.split(" ", 1) for line in text.splitlines())}


def objects(repo, commit, pins):
    # Read the raw commit, all intervening trees, and the actual leaf bytes.
    parents = {str(d) for path in pins for d in Path(path).parents if str(d) != "."}
    keys = [None, ""] + sorted(parents) + list(pins)
    requests = [commit if p is None else commit + ":" + p for p in keys]
    raw = subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), "cat-file", "--batch"],
        input=("\n".join(requests) + "\n").encode())
    pos, expected, blobs = 0, {None: commit}, {}
    for p in keys:
        end = raw.index(b"\n", pos)
        name, kind, size = raw[pos:end].decode().split()
        pos = end + 1
        data = raw[pos:pos + int(size)]
        pos += len(data) + 1
        require(name == expected[p] == oid(kind, data), f"Git hash or ancestry {p}")
        if p is None:
            require(kind == "commit" and data.startswith(b"tree "), "commit header")
            expected[""] = data.splitlines()[0].split()[1].decode()
        elif p in pins:
            require(kind == "blob" and name == pins[p], f"blob pin {p}")
            blobs[p] = data
        else:
            require(kind == "tree", f"parent {p}")
            i = 0
            while i < len(data):
                end = data.index(b"\0", i)
                _, leaf = data[i:end].split(b" ", 1)
                path = (p + "/" if p else "") + leaf.decode(errors="surrogateescape")
                expected[path] = data[end+1:end+21].hex()
                i = end + 21
            require(i == len(data), "tree length")
    require(pos == len(raw), "batch framing")
    print(f"Git {commit} tree {expected['']} blobs={len(blobs)} parents={len(parents)+1}")
    return blobs


def archive(path, project):
    require(sha(path.read_bytes()) == TAR and path.stat().st_size == 346624, "TAR")
    files = {}
    with tarfile.open(path, "r:") as ar:
        for entry in ar:
            if entry.isdir() and entry.name == "statements_only":
                continue
            n = entry.name
            require(entry.isfile() and re.fullmatch(r"statements_only/\w+\.lean", n)
                    and n not in files, f"member {n}")
            files[n] = ar.extractfile(entry).read()
    require(len(files) == 41 and sum(map(len, files.values())) == 314896, "archive size")
    ids = {k: oid("blob", v) for k, v in files.items()}
    raw = b"".join(b"100644 " + Path(k).name.encode() + b"\0" + bytes.fromhex(ids[k])
                   for k in sorted(files))
    require(oid("tree", raw) == TREE, "archive tree")
    if project:
        pref = "statements_only/"
        pins = {pref + k: h for k, h in ids.items()}
        obj = objects(project, BASE, {**pins, **manifest(NOTES)})
        for k, body in files.items():
            require(body == obj[pref+k] == (project / pref / k).read_bytes(), f"checkout {k}")
        tree = subprocess.check_output(["git", "--no-replace-objects", "-C", str(project),
                                        "rev-parse", BASE + ":statements_only/statements_only"])
        require(tree.decode().strip() == TREE, "project tree")
    print(f"TAR {TAR} 41 members tree={TREE} project={bool(project)}")


def public(repo, fetch):
    if fetch:
        if not repo.exists():
            subprocess.run(["git", "init", "--bare", str(repo)], check=True)
        cmd = ["git", "-C", str(repo)]
        require(subprocess.check_output(cmd + ["rev-parse", "--is-bare-repository"]).strip()
                == b"true", "use bare repo")
        exists = subprocess.run(cmd + ["cat-file", "-e", PIN], stderr=subprocess.DEVNULL)
        if exists.returncode:
            subprocess.run(cmd + ["fetch", "--depth=1", "--no-tags", URL, PIN], check=True)
    # Pin every file under both F3 solution trees by walking from PIN as well
    # as rehashing explicit independent blob pins for the selected sources.
    roots = ("lean/OAI/NumberTheory/DirichletL", "lean/OAI/NumberTheory/SiegelZeros")
    raw = subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo),
                                   "ls-tree", "-r", PIN, "--", *roots])
    f3 = {}
    for line in raw.decode().splitlines():
        info, path = line.split("\t")
        mode, kind, h = info.split()
        require(kind == "blob" and path.endswith(".lean"), path)
        f3[path] = h
    selected = manifest(PUBLIC)
    require(len(selected) == 112 and len(f3) == 3232, "manifest sizes")
    blobs = objects(repo, PIN, {**f3, **selected})
    graph = {}
    for path in f3:
        src = blobs[path].decode()
        require(not re.search(r"(?m)^\s*(?:sorry|axiom|admit|native_decide)\b", src),
                "review declaration " + path)
        require("2610.30476" not in src and "Guo" not in src, "review citation " + path)
        module = path[5:-5].replace("/", ".")
        graph[module] = re.findall(r"(?m)^[ \t]*(?:public +)?import +(OAI\.[\w.]+)", src)

    def reachable(root):
        todo, seen = ["OAI.NumberTheory." + root], set()
        while todo:
            key = todo.pop()
            if key not in seen:
                seen.add(key)
                todo.extend(graph[key])
        return seen
    D = reachable("DirichletL.Nonvanishing")
    H = reachable("DirichletL.Hecke.Nonvanishing")
    S = reachable("SiegelZeros.Main")
    print("F3 static OAI closures", len(D), len(H), len(S), "overlap", len((D | H) & S))
    require((len(D), len(H), len(S)) == (2924, 2925, 306) and not (D | H) & S, "F3 imports")
    for path, data in blobs.items():
        if path.endswith(".json"):
            cfg = json.loads(data)
            sol = "lean/" + cfg["solution_module"].replace(".", "/") + ".lean"
            challenge = blobs[path[:-5] + ".lean"]
            require(b"sorry" in challenge, "distinguish Comparator template")
            require(sol in blobs, sol)
            require(not re.search(rb"(?m)^\s*(?:sorry|axiom|admit)\b", blobs[sol]), sol)
    return blobs


def source(blobs, suffix):
    hit, = (v for k, v in blobs.items() if k.endswith(suffix))
    return hit.decode()


class Audit:
    """A mutant counts only when its own predicate passes on the positive control."""

    def __init__(self):
        self.n = 0
        self.kills = []

    def check(self, ok, label):
        require(ok, label)
        self.n += 1

    def mutate(self, name, predicate, control, mutant):
        self.check(predicate(control), "failed control " + name)
        require(not predicate(mutant), "surviving mutation " + name)
        require(name not in self.kills, "repeated mutation")
        self.kills.append(name)


def det(a):
    n = len(a)
    return sum((-1)**sum(i > j for i, j in it.combinations(p, 2))
               * math.prod(a[i][j] for i, j in enumerate(p))
               for p in it.permutations(range(n)))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def gram(cols):
    return [[dot(x, y) for x in cols] for y in cols]


def quartic(a, blobs):
    a.check("G_0\\le [R_F:C_F]\\le H G_0" in source(blobs, "manuscript/additive.tex"),
            "profile transcription")
    # Universal determinant identity in Z[x1,...,x4,y1,...,y4]. Monomials
    # are multisets of variable indices, so no interpolation is needed.
    pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]

    def expand(rows):
        c = Counter()
        for p in it.permutations(range(len(rows))):
            sign = (-1)**sum(i > j for i, j in it.combinations(p, 2))
            for product in it.product(*(rows[i][j] for i, j in enumerate(p))):
                c[tuple(sorted(sum(product, ())))] += sign
        return {k: v for k, v in c.items() if v}

    left = expand([[((),), pi, tuple((i+4, j+4) for i, j in pi)] for pi in pairs])
    right = expand([[((),), ((i,),), ((i+4,),), ((i, i+4),)] for i in range(4)])
    a.check(len(right) == 24, "resolvent monomials")
    a.mutate("resolvent orientation", lambda s: left == {k: s*v for k, v in right.items()}, -1, 1)
    # All symmetric maps Sym^2(F_2^3) -> F_2^3 obeying the basic pair
    # and square constraints, then enforce the condition on every pair.
    V = list(it.product(range(2), repeat=3))
    plus = lambda x, y: tuple(i ^ j for i, j in zip(x, y))
    e = [tuple(int(i == j) for j in range(3)) for i in range(3)]
    ix = list(it.combinations_with_replacement(range(3), 2))
    spans = [set((V[0], e[i], e[j], plus(e[i], e[j]))) for i, j in ix]
    good = []
    for m in it.product(*spans):
        def mul(x, y):
            u = V[0]
            for z, (i, j) in zip(m, ix):
                if (x[i]*y[j] + int(i != j)*x[j]*y[i]) % 2:
                    u = plus(u, z)
            return u
        if all(mul(x, y) in {V[0], x, y, plus(x, y)} for x in V for y in V):
            good.append(m)
    a.check(len(good) == 8, "all residue tensors at two")
    def scalar_shift(m, c):
        return all(z == tuple((c[i]*e[j][k] + c[j]*e[i][k]) % 2 for k in range(3))
                   for z, (i, j) in zip(m, ix))
    for m in good:
        a.check(sum(scalar_shift(m, c) for c in V) == 1, "content extraction")
    a.mutate("omit shift in characteristic two",
             lambda shifts: all(any(scalar_shift(m, c) for c in shifts) for m in good),
             V, [V[0]])
    # Split order C = Z_p + pR in R = Z_p^3. Each mask encodes a
    # product ideal with exponent 0 or 1 at each factor.
    for p in (2, 3, 5, 7):
        R = set(it.product(range(p), repeat=3))
        C = {(x,)*3 for x in range(p)}
        I = len(R)//len(C)
        for t in it.product(range(2), repeat=3):
            h = {x for x in R if all(not i or not j for i, j in zip(t, x))}
            H = len(R)//len(h)
            G = len(h)//len(C & h)
            J = len(C)//len(C & h)
            a.check(G <= I <= H*G and I*J == H*G and H == p**sum(t), "local index")
            a.check(J**3 >= H and I**3 <= H**2 * G**3, "integer image")
        a.check(I**3 == (p**3)**2, "sharp scalar order")
    a.mutate("replace 2/3 by 1/2", lambda num: 49**6 <= 343**num, 4, 3)
    f = lambda x: x**4-4*x*x+x+1
    r = lambda x: x**3+4*x*x-4*x-17
    a.check(all(f(x)*(-1)**i > 0 for i, x in enumerate((-3, -2, 0, 1, 2))) and
            all(f(x) and r(x) for x in (-17, -1, 1, 17)), "real primitive quartic")
    def resultant(g):
        d = len(g)-1
        gp = [(d-i)*v for i, v in enumerate(g[:-1])]
        rows = [[0]*i + part + [0]*(2*d-1-i-len(part)) for part, n in ((g,d-1),(gp,d))
                for i in range(n)]
        return det(rows)
    a.check(resultant([1, 0, -4, 1, 1]) == -resultant([1, 4, -4, -17]) == 19*103, "discriminants")
    for p, g in it.product((2, 3, 5, 7, 11, 13), range(9)):
        if p > 5 and g == 0:
            continue
        iota = int(p <= 5)
        N = g+4*iota
        a.check(N-iota >= (3 if p == 2 else 1) and N-2*iota >= g+(p == 2),
                "improved translation depth")
    a.mutate("dyadic square shortcut", lambda v: (1+2**v) % 8 in
             {j*j % 8 for j in range(8)}, 3, 2)
    # Explicit cyclic cubic and nonnormal cubic virtual square-class counts.
    polynomial = lambda x: x**3-x+1
    a.check(not any(polynomial(x) % 2 == 0 for x in range(2)) and
            [x for x in range(23) if polynomial(x) % 23 == 0] == [13, 20], "S3 types")
    a.mutate("count cyclic cubic as nonnormal", lambda c: 4*(2**2-1)//c == 4, 3, 1)
    a.mutate("drop shell intersection", lambda g: 9*3 == 27*g, 1, 27)
    a.mutate("force upper equality", lambda j: 9*j == 27, 3, 1)
    a.mutate("reverse lower index", lambda g: g <= 9, 9, 27)
    a.mutate("square-index discriminant", lambda e: 5*7**e == det([[49, 0], [0, 5]]), 2, 1)
    a.mutate("content step loses p cubed", lambda e: det([[7,0,0],[0,7,0],[0,0,7]]) == 7**e, 3, 2)
    a.mutate("forget cubic absolute norm", lambda e: all(p**(e*(g+1)) >=
             (p**(4*(g+1)))**3 for p, g in [(2, 0), (7, 1)]), 12, 4)
    a.mutate("undershoot profile exponent", lambda c: c >= 24 + 2*3, 30, 29)
    a.mutate("omit bad-prime correlation", lambda j: 5**j == 5, 1, 6)


def siegel(a, blobs):
    paper = source(blobs, "Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026/build/paper.tex")
    qr = source(blobs, "The-Quasi-Riemann-Hypothesis-September-30-2026/build/paper.tex")
    a.check(all("2610.30476" not in s and "Guo" not in s for s in (paper, qr)), "named citations")
    a.check("7 / 8 : ℝ" in source(blobs, "/DirichletL/Nonvanishing.lean"), "Dirichlet scope")
    H, h, N, U = 2**30, 2**10, 3**384, 3**512
    a.check(h**3 == H and U**3 == N**4 and N >= H and H <= 3**20, "minimal q")
    T = (32*h*h*U, 32*U//h, 32*U//h)
    a.check(math.prod(t-3*(N-1)+1 for t in T) > (4*N-3)**4, "rectangle with floors")
    a.check(32**3//8 > 4**4 and min(T) >= 32*N-1, "uniform rectangle")
    a.check(h*h*U >= 2*97**2 and h*h >= 24*4*97**2, "S1 >= 24 MU")
    ratio = Q(192*4*97**2, H)
    a.check(ratio < Q(1, 128), "S2/S1")
    upper = (1+Q(1, 128))*(384+Q(5, 2)) + 1
    a.check(768 < 24*U and upper < 391 and upper+Q(3, 24) < 392, "Hadamard and floor")
    split = 512-24-8-392
    a.check(split == 88 and 3**24 >= H, "split mass")
    # e <= sum_{j<=4} 1/j! + (1/5!)/(1-1/6)
    emax = sum(Q(1, math.factorial(j)) for j in range(5)) + Q(1, 120)*Q(6, 5)
    a.check(emax**2 < 8 and emax < 3, "elementary log margins")
    a.check(2*Q(split, 8) > 2+256**2*Q(1, 4096), "gap contradiction")
    a.check(Q(2*split, 512)-Q(20, 3**11) > Q(488, 1500), "L(1) bound")
    # Tighter cutoff q^256. log(3)>13/12 via atanh(1/2),
    # log(2)<7/10 by the fourth-order exponential partial sum.
    lo, log2_hi = Q(13, 12), Q(7, 10)
    a.check(sum(log2_hi**j/math.factorial(j) for j in range(5)) > 2, "log 2")
    a.check(ratio < Q(7, 1000) and h*h > 27*4*97**2 and
            3**256 > 384*256 and Q(4, 27) < Q(1, 6), "q^256 geometry")
    a.check((1+ratio)*(Q(385, 2)+3*log2_hi/lo)+Q(1, 6)/lo < 196
            and 27*lo > 8+30*log2_hi, "inert cap 196 and split floor 32")
    a.mutate("strengthen determinant gap", lambda c: 64/emax**2 > Q(3, 2)+16384*c,
             Q(1, 2304), Q(1, 2200))
    a.check(1-Q(1, 3)-Q(1, 5)+Q(1, 7) == Q(64, 105), "exceptional block")
    a.mutate("discard real conjugate", lambda signs: any(9+4*s*2 >= 4 for s in signs),
             (1, -1), (-1,))  # (2 +/- sqrt(5))^2 compared with 4
    a.mutate("allow even torsion separation", lambda l: (1*l) % 2 != 0, 3, 2)
    # Test the Frobenius switch in the four-dimensional quotient ring, both
    # signs, both auxiliary characters, including the exceptional field d=2.
    def power(d, b, p):
        x, z = (1, 2, 3, 4), (1, 0, 0, 0)
        for _ in range(p):
            out = [0]*4
            for i, j in it.product(range(4), repeat=2):
                out[i ^ j] += z[i]*x[j]*(d if i & j & 1 else 1)*(b if i & j & 2 else 1)
            z = tuple(t % p for t in out)
        return z
    seen = set()
    for d in (-7, -3, -1, 2, 3, 5, 13):
        b = 3 if d == 2 else 2
        for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
            if pow(d, (p-1)//2, p) != p-1:
                continue
            eps = 1 if pow(b, (p-1)//2, p) == 1 else -1
            seen.add((d > 0, eps))
            a.check(power(d, b, p) == tuple(t % p for t in (1, -2, 3*eps, -4*eps)),
                    "Frobenius")
    a.check(len(seen) == 4, "both parities and both auxiliary signs")
    a.mutate("reuse sqrt2 at d=2", lambda b: math.isqrt(2*b)**2 != 2*b, 3, 2)
    a.mutate("suppress tau", lambda s: power(2, 3, 5) == tuple(t % 5 for t in
             (1, -2, 3*s, -4*s)), -1, 1)
    a.mutate("allow tie in weight descent", lambda p: (2*p - p + H) < 2*p, H+1, H)
    a.mutate("shrink anisotropy", lambda w: 192*4*97**2*128 < w, H, H//2)
    a.mutate("undersize interpolation box", lambda t: t**3 > 4**4, 32, 6)
    a.mutate("overclaim logarithmic constant", lambda c: 2+256**2*c < 2*Q(split, 8),
             Q(1, 4096), Q(1, 2048))
    a.mutate("charge primes from q^100", lambda y: 512-y-8-392 >= split, 24, 100)
    a.mutate("claim boundary exclusion", lambda op: op(Q(7, 8)) is False,
             lambda x: x > Q(7, 8), lambda x: x >= Q(7, 8))
    a.mutate("infer 7/8 from 11/12", lambda x: x <= Q(7, 8), Q(7, 8), Q(9, 10))


def heights(a, blobs):
    a.check("consecutive differences" in source(blobs, "/06-arithmetic.tex"), "two maps")
    # A low tangent (1,t) in a two-dimensional output. The difference
    # derivative has columns -v(x),v(y). Normalize only after integrating.
    def masses(x, y):
        v, w = (1, x), (1, y)
        return det(gram([v+(0, 0), (0, 0)+w])), det(gram([(-1, -x), w]))
    for x, y in it.product(range(-3, 4), repeat=2):
        s, d = masses(x, y)
        a.check(s == (1+x*x)*(1+y*y) and d == (x-y)**2, "tangent Gram")
    samples = [masses(x, y) for x, y in it.product([0, 1], repeat=2)]
    z = tuple(map(sum, zip(*samples)))
    a.check(z == (9, 2), "separate denominators")
    a.mutate("reuse product volume", lambda d: sum(Q(m[1], d) for m in samples) == 1, z[1], z[0])
    a.mutate("positive difference density on diagonal", lambda x: x == masses(1, 1)[1], 0, 1)
    a.mutate("constant tangent gives positive global volume",
             lambda b: sum(masses(x, y)[1] for x, y in it.product(b, repeat=2)) > 0,
             (0, 1), (1, 1))
    a.mutate("miss squared scaling", lambda e: 3**e*2**(2*2*2)
             == (3**2*2**4)**2, 4, 2)
    # Orthogonal output lines scaled by an arbitrarily small epsilon:
    # product/difference masses normalize to 1/4 and 1/2 off-diagonal.
    for n in [2, 7, 101]:
        t = Q(1, n)
        a.check(det(gram([(t, 0), (0, t)])) == t**4, "unscaled degrees")
    # Gap certificate. lambda*gap >= L, eta=L/4, error <= R*t^2,
    # degree >= D. A simultaneous dense bound h_j <= e*M^2 costs e/t.
    L, D, R, u = Q(1, 9), Q(2), Q(5), 2
    eta = L/4
    t = (u+1)*eta*D/(2*R)
    a.mutate("drop quadratic variation cost",
             lambda s: (u+1)*s*eta*D - R*s*s > 0, t, 2*t)
    a.mutate("raise gap allowance", lambda e: 2*(eta+e/t) < L, t*L/8, t*L/4)
    a.mutate("erase archimedean weight", lambda lam: lam*Q(1, 9) >= L, Q(2, 2), Q(2, 4))
    # F16 Bezout cancellation with c=(1,2), epsilon=1/2
    def degree_cap(A, B):
        return Q(3*A*B**2, 1) / (Q(1, 12)**3*A*B**2)
    a.check(degree_cap(3, 1) == degree_cap(10000, 17) == 5184, "multidegrees cancel")
    a.mutate("lose conjugates", lambda q: q*100*50 <= degree_cap(6, 2), 1, 2)
    # A nonzero integral annihilator of positive integer n has after
    # stripping powers of X a nonzero constant divisible by n.
    a.mutate("degree controls coefficients", lambda cap: any(
        c and c % 37 == 0 for c in range(-cap, cap+1)), 37, 36)
    for g in range(2, 33):
        k = g-1
        a.check(4+16*k*k+4*k*(1+2**20*g**6) < 2**24*g**7, "local graph budget")
    for prime in (2, 3, 5, 17):
        for ram in range(1, 101):
            exponent = 1
            while (prime-1)*exponent <= ram:
                exponent *= prime
            a.check(exponent <= 2*ram, "formal reduction kernel")
    a.mutate("replace product by maximum in graph", lambda n: 3*5 <= n, 15, 5)
    a.mutate("omit multiplicity powers", lambda mu: 3*5**2 <= mu*24, 4, 1)
    for c in range(1, 6):
        for m in (1, 4, 17):
            # Length of R/(x_1^3,...,x_c^3)^m from the graded generators.
            dim = 3**c * math.comb(m+c-1, c)
            a.check(dim >= math.comb(3*m+c-1, c), "weighted length lower bound")


def powerfree(a, blobs):
    a.check("24809" in source(blobs, "/12-certificate.tex"), "quartic cell")
    C = math.comb
    def hilbert(d, A, B, k):
        return sum((-1)**i*C(d-2, i)*C(A-i*k+d-1, d-1)*C(B-i+d-1, d-1)
                   for i in range(d-1) if A >= i*k and B >= i)

    def poly(d, t, k):
        return tuple(sum(C(d-r, j-s)*C(d-2, j-1)*k**(j-1)*t**(j-s)
                         for j in range(1, d)) for r, s in ((0, 0), (1, 0), (1, 1)))
    for d in range(4, 9):
        for b in (1, 2, 5):
            h, ha, hb = poly(d, Q(b, 2), d-2)
            diff = sum((-1)**(d-i)*C(d, i)*hilbert(d, 2*(100+i), b*(100+i), d-2)
                       for i in range(d+1))
            a.check(diff == 2**d*h and ha + Q(b, 2)*hb == h, "Hilbert leading term")
    h, ha, hb = poly(4, Q(1, 2), 2)
    a.check((h, ha, hb) == (10, 5, 10), "first quartic cell")
    cost = Q(3001, 3000) + (2+Q(2, 10**6))/2
    w = Q(24809, 100000)
    a.mutate("wrong bicone step", lambda k: poly(4, Q(1, 2), k) == (10, 5, 10), 2, 3)
    a.mutate("round width downward", lambda x: x**3*h > (Q(5, 16)*cost)**4,
             w, w-Q(1, 100000))
    a.mutate("skip pure derivative factor", lambda v: w**2*min(v, hb) > (cost/3)**3, ha, ha-1)
    a.mutate("fixed square divisor", lambda c: any((c*(n**4+1)) % 4 for n in range(4)), 1, 4)
    # Identical cubic events in section P. The simultaneous sieve uses
    # g_p classes modulo p, not the probability of the union of events.
    for p in (5, 7, 11, 13, 17, 23, 29, 31, 37, 41):
        r = [{z for z in range(p) if (z**3-2*z-t) % p == 0} for t in (2, -2)]
        a.check({(-x) % p for x in r[0]} == r[1], "negation of roots")
    s3 = list(it.permutations(range(3)))
    delta = Q(sum(all(x != j for j, x in enumerate(p)) for p in s3), len(s3))
    a.mutate("collapse coincident events", lambda g: g*delta >= Q(1, 2), 2, 1)
    # Nonrational levels. For each prime, exhaust the image at precision
    # two and test whether the ENTIRE complement is predicted by t^2=8.
    def F(x, y):
        return x*x+(1-x*y)**2+2*(y*y+1)
    def missing(p, exponent):
        mod = p**exponent
        return set(range(mod)) - {F(x, y) % mod for x, y in it.product(range(mod), repeat=2)}
    for p in (7, 11, 13, 17, 19, 23, 29, 31, 41):
        loss = missing(p, 2)
        forced = {t for t in range(p*p) if (t*t-8) % p == 0 and (t*t-8) % (p*p)}
        # At a nonsplit node the putative central lift is absent too
        # if x^2 = t/2 - 2 has no solution in the residue field.
        extra = {t for t in range(p*p) if (t*t-8) % (p*p) == 0 and
                 not any((2*x*x+4-t) % p == 0 for x in range(p))}
        a.check(loss == (forced | extra if p % 8 == 7 else set()), "all local classes mod p^2")
        a.check(len(loss) == {7: 12, 23: 44, 31: 62}.get(p, 0), "local counts")
        if p == 31:
            a.mutate("central lifts always attained", lambda omitted: loss-forced == omitted,
                     {232, 729}, set())
    a.mutate("sieve only rational shifts", lambda g: len(missing(7, 2)) == 6*g, 2, 0)
    a.mutate("forbid the full residue class", lambda n: len(missing(7, 2)) == n, 12, 14)
    a.mutate("forget splitting of minus one", lambda p: len(missing(p, 2)) == 2*(p-1), 7, 17)
    a.mutate("exclude lifts of valuation two", lambda b: b in missing(7, 2), 1, 29)
    # y^2+x^6+x+1: comparison to a monic cubic square forces all
    # free coefficients to vanish, regardless of constant term.
    def square_possible(linear):
        b = Q(0, 2)
        c = -b*b/2
        d = -b*c
        return 2*c*d == linear
    a.mutate("invent reducible fibre", square_possible, 0, 1)
    # Surface slabs for equal integral weights t on x,y and weight 1
    # on the level. Omit multiples of x^d in a chart with nonzero x^d.
    for d, t in it.product(range(3, 9), range(1, 4)):
        def size(v):
            return sum(v-t*(i+j)+1 for i in range(d) for j in range(v//t-i+1))
        a.check(size(102*t)-2*size(101*t)+size(100*t) == d*t, "graph Hilbert term")
    a.mutate("accept height endpoint", lambda b: 4*b*b < 8*b, Q(3, 2), Q(2))


def folding(a, blobs):
    a.check("fold-cs" in source(blobs, "/lifts.tex"), "reflection proof")
    # On U_9 an exponent is written in C6 using generator 2. The final
    # digit subgroup has size 3. Test a genuine nonproduct law on 4,8 slots.
    m, p = 6, 3
    a.check({pow(2, i, 9) for i in range(m)} == {1, 2, 4, 5, 7, 8}, "cyclic model")
    A = [[Q(i == j)-Q((i-j) % 2 == 0, p) for j in range(m)] for i in range(m)]
    a.check(gram(A) == A and sum(A[0]) == 0, "projector is PSD")
    a.mutate("PSD implies entrywise nonnegative", lambda j: A[0][j] >= 0, 0, 2)
    a.mutate("off-diagonal sign", lambda t: 1-Q(1, p)+(p-1)*t == 0, -Q(1, p), Q(1, p))
    a.mutate("two independent principal digits", lambda n: pow(4, n, 27) == 1, 9, 3)
    a.mutate("Boolean noise on atom", lambda n: n**3 <= 7**4, 2, 17)
    def moment(length):
        c = Counter(map(sum, it.product(range(length), repeat=4)))
        return Q(dot(c.values(), c.values()), length**4)
    for length in [3, 7, 8, 32]:
        v = sum((-1)**j*math.comb(8, j)*math.comb(4*length+3-length*j, 7)
                for j in range(4))
        a.check(4*(length-1) < 1032 and Q(v, length**4) == moment(length), "no wrap")
    a.mutate("Rademacher ceiling", lambda b: moment(8) <= b, 248, 105)
    a.mutate("cyclic decimal at eight", lambda c: abs(moment(8)-c) < Q(1, 200),
             Q(24723, 100), Q(24543, 100))
    a.mutate("cyclic decimal at 32", lambda c: abs(moment(32)-c) < Q(1, 20),
             Q(157150, 10), Q(157078, 10))
    # Independent enumerations of the full tuple and a reflected Gram sum.
    def cube(d, f):
        return Q(sum(math.prod(f[(x+sum(s*t for s, t in zip(v, h))) % m]
                               for v in it.product(range(2), repeat=d))
                     for x, *h in it.product(range(m), repeat=d+1)), m**(d+1))
    def square(d, f):
        return Q(sum(sum(math.prod(f[(x+dot(v, h)) % m]
                                   for v in it.product(range(2), repeat=d-1))
                         for x in range(m))**2 for h in it.product(range(m), repeat=d-1)),
                 m**(d+1))
    f = [1, -2, 0, -1, 2, 1]
    flat = [t/A[0][0] for t in A[0]]
    for d, values in it.product([2, 3], [f, flat]):
        a.check(cube(d, values) == square(d, values) >= 0, "Haar folding")
    a.mutate("presume conditional mixing", lambda k: all((x+y-z) % m == k(x, y, z)
             for x, y, z in it.product(range(m), repeat=3)),
             lambda x, y, z: (x+y-z) % m, lambda x, y, z: 0)
    a.mutate("improve one-point R11 floor", lambda c: cube(2, flat)*4**3 >= c, 1, 2)
    # All-real signed order witnesses, no arithmetic realization assumed.
    def orders(v):
        b, x, y, z, w = v
        return (b, b+z, x+y, x+y+z, w, x+z+w, y+z+w), x+y+4*z+3*w
    for v, target in [((1, 1, 1, -1, 0), -2), ((3, 1, 1, -2, 1), -3)]:
        test, order = orders(v)
        a.check(min(test) >= 0 and order == target, "A5 negative order")
    # Class values in order 1,2,3,5a,5b of 3*1+(3a+3b)-2*4+5.
    char = [3+i-2*j+k for i, j, k in zip((6, -2, 0, 1, 1),
            (4, 0, 1, -1, -1), (5, 1, -1, 0, 0))]
    a.check(char == [6, 2, 0, 6, 6], "PSD class-function weight")
    a.mutate("PSD class weight implies regularity", lambda n: min(char) >= 0 and
             orders((3, 1, 1, -2, 1))[1] >= n, -3, 0)
    a.mutate("SC-20 absolute mass equals signed", lambda order:
             sum(abs(x) for x in order) == sum(order), [1, 1, 1], [1, -1, -1])
    a.check(det([[1, 5], [5, 1]]) == -24, "SC-20 translation kernel")
    b = -(Q(6, 5)+Q(5, 6))/2
    a.check(det([[1, b], [b, 1]]) == -Q(121, 3600), "41959 off-axis quartet")
    a.mutate("allow g=5 on line", lambda g: g % 2 and g <= Q(221392, 100000), 1, 5)
    # Four- and eight-slot density, all cuts descend to the same ratio matrix.
    K = [[1+p*int(i == j)-int((i-j) % 2 == 0) for j in range(m)] for i in range(m)]
    a.check(all(min(row) >= 0 and sum(row) == m for row in K), "proper marginals")
    a.check(all(K[i][j] == 1+p*gram(A)[i][j] for i, j in it.product(range(m), repeat=2)),
            "primitive Gram")
    a.mutate("drop constant mode", lambda h: min(h+p*t for t in A[0]) >= 0, 1, 0)
    for degree in (4, 8):
        # Full labelled sum via convolution on C6, independent Fourier-side
        # answer for the projected delta (all four primitive coefficients 1/6).
        z = [Q(i == 0) for i in range(m)]
        for i in range(degree):
            z = [sum(A[0][j] * z[(l-(-1)**i*j) % m] for j in range(m))/m for l in range(m)]
        a.check(dot(K[0], z) == Q(2, m**degree), "folded primitive moment")
    for n, goal in ((6, 43), (18, 1161)):
        a.check(n**3*(Q(16)+Q(1, 8))/81 == goal, "primitive extremizer")
    for k in (2, 4):
        a.check(sum(math.comb(k, i)**2 for i in range(k+1))**15 ==
                {2:470184984576, 4:4747561509943000000000000000}[k], "R11 amplifier")
    D = 3*5*7*11
    div = [d for d in range(1, D+1) if D % d == 0]
    a.check(len(div) == 16 and 4*D+2 == 4622, "depth")
    for prime in (17, 16*41959**2+1):
        a.check(all(prime % i for i in range(2, math.isqrt(prime)+1)), "selected prime")
        # Triangular Mobius exponents are bounded by 4*15. Every possible
        # first nonzero coefficient dies before the next power of p^2.
        for e, v in it.product(div, range(1, 61)):
            a.check(v < prime**2 and 2*e+(v % prime == 0) < 4621, "first term survives")
    a.mutate("ignore eighth-moment collision", lambda n: 4*15 < n*n, 17, 7)
    a5(a, orders)


def a5(a, orders):
    def even(x):
        return sum(i > j for i, j in it.combinations(x, 2)) % 2 == 0
    G = [x for x in it.permutations(range(5)) if even(x)]
    def cl(x, y):
        z = tuple(x.index(i) for i in y)
        fixed = sum(i == j for i, j in enumerate(z))
        if fixed:
            return {5: 0, 1: 1, 2: 2}[fixed]
        cycle = [0]
        for _ in range(4):
            cycle.append(z[cycle[-1]])
        return 3 if even(cycle) else 4
    kinds = {(x, y): cl(x, y) for x in G for y in G}
    a.check(Counter(kinds[G[0], x] for x in G) == dict(enumerate([1, 15, 20, 12, 12])),
            "class sizes")
    def coeff(rows):
        xs = [tuple(int(k)-1 for k in str(x)) for x in rows]
        out = [Q(0)]*5
        for vec in ((7, 5, -7, -5), (5, 7, -7, -5)):
            for i, j in it.product(range(4), repeat=2):
                out[kinds[xs[i], xs[j]]] += Q(vec[i]*vec[j], 8)
        return out
    q2 = coeff([12345, 13254, 24531, 25413])
    q3 = coeff([12345, 12453, 23514, 24531])
    a.check(q2 == [37, 35, 0, -36, -36] and q3 == [37, 0, 35, -36, -36], "four-point forms")
    weights = [(3*i+4*j)/420 for i, j in zip(q2, q3)]
    a.mutate("wrong degree-37 class sign", lambda c: weights ==
             [Q(i*j, 60) for i, j in zip([37, 1, 1, c, c], [1, 15, 20, 12, 12])], -3, 3)
    # Average each split pair of class values. Both functionals are symmetric.
    def char(v):
        m, x, y, z, w = v
        s = x+y
        return [m+3*s+4*z+5*w, m-s+w, m+z-w, m+Q(s, 2)-z, m+Q(s, 2)-z]
    for v in it.product((0, 1), repeat=5):
        test, r = orders(v)
        c = char(v)
        a.check(dot(weights, c) == r and 5*r+7*v[0] == 8*(test[-1]+test[-2])+3*c[1]+4*c[2],
                "order forms")
    v = (3, 2, 2, -2, 1)
    c = char(v)
    a.check(min(orders(v)[0]) == 1 and orders(v)[1] == -1 and c == [12, 0, 0, 7, 7],
            "three-point witness")
    counts = Counter()
    for x, y, z in it.combinations(G, 3):
        i, j, k = (c[kinds[u, v]] for u, v in ((x, y), (y, z), (z, x)))
        counts[12**3-12*(i*i+j*j+k*k)+2*i*j*k] += 1
    a.check(sum(counts.values()) == 34220 and set(counts) == {1728, 1140, 552, 650},
            "all A5 triples")
    a.mutate("three-point implies four-point", lambda b: min(counts) > 0 and
             dot(q2, c) == dot(q3, c) == b, -60, 0)
    sharp = (5, 3, 3, -4, 1)
    a.check(min(char(sharp)) == min(orders(sharp)[0]) == 0 and orders(sharp)[1] == -7,
            "7m/5 sharp")


def logs(a, blobs):
    s = source(blobs, "/Consequences/Measure.lean")
    a.check("⟨1,zero_lt_one,H₀" in s, "actual headline exponent")
    a.check("opposite source orientations" in source(blobs,
            "Algebraicity-of-Weil-classes-on-split-abelian-eightfolds-September-18-2026/README.md"),
            "withdrawal")
    # Parse only the displayed numbers in the pinned manuscript. Never
    # import or execute the accompanying external verification program.
    tex = source(blobs, "/build/certificate.tex")
    centers = [(int(x), int(y)) for x, y in re.findall(
        r"^(-?[0-9]{35,}) & ([0-9]+)", tex, re.M)]
    a.check(len(centers) == 16, "table length")
    all_z = centers + [(x, -y) for x, y in centers if y]
    E = 10**40
    c = [-1, 1, 0]*10 + [-2, 1]

    def horner(z, poly):
        x, y = z
        u, v, h = poly[-1], 0, 1
        for j in reversed(poly[:-1]):
            h *= E
            u, v = u*x-v*y+h*j, v*x+u*y
        return u, v, h

    def residual(z, poly):
        x, y, h = horner(z, poly)
        u, v, l = horner(z, [i*poly[i] for i in range(1, len(poly))])
        D = max(abs(u), abs(v))
        return D > l and 2*10**35*(abs(x)+abs(y))*l < h*D

    def separate(P):
        return len(P) == 31 and all(10000*((x-u)**2+(y-v)**2) > E**2
               for (x, y), (u, v) in it.combinations(P, 2))
    for z in all_z:
        a.check(dot(z, z) < 4*E**2 and residual(z, c), "Horner")
    for z in centers[1:]:
        if z == centers[5]:
            a.check(10002090*E**2 < 10**7*dot(z, z) < 10002093*E**2, "weak pair")
        else:
            a.check(10**8*dot(z, z) < (9939*E)**2, "contracting")
    a.check(183928*E < 10**5*centers[0][0] < 183929*E and centers[0][1] == 0, "real root")
    tail = sum(abs(t)*3**i for i, t in enumerate(c))
    a.check(tail == 1061131219257037 < 10**17, "Taylor remainder")
    B = Q(2001, 1000)
    d2 = sum(abs(c[j])*j*(j-1)*B**(j-2) for j in range(2, 32))
    a.check(d2 < 4*10**13 and 2*d2 < 10**35, "derivative at roots")
    a.check(Q(10002094, 10**7)*Q(994, 1000) < 1 and 3*B**2*2**28 < 2**32,
            "irreducibility and numerator norm")
    a.check(Q(18392, 10000) > Q(1001, 1000)*Q(9, 5) and 9**6 > 32*5**6, "spectral ratio")
    for logH in range(129):
        bound = 6*((1058+31*logH+4)//5)
        a.check((66+31*(32+logH))*6 <= 5*bound, "last-index cutoff")
    a.mutate("drop one block of six", lambda n: 5*n >= 6*1058, 1272, 1266)
    a.mutate("miss conjugates", separate, all_z, centers)
    a.mutate("overlapping disks", separate, all_z, all_z[:-1]+[all_z[0]])
    a.mutate("flip degree-30 sign", lambda t: residual(centers[0], c[:-2]+[t, 1]), -2, 2)
    a.mutate("inflate Taylor radius", lambda n: 2*tail < 10**n, 35, 10)
    # H >= 2^(2b+2) with b >= max(1, power-law exponent) pays b log2 H.
    for b in range(1, 129):
        a.check(b*(2*b+2) < 2**(2*b+2), "conditional cutoff")
    a.mutate("discard finite-type exponent", lambda n: 32*n <= 2**n, 66, 5)
    # log_p((1+p^m)^2)=2 log_p(1+p^m); and v_p(log_p(1+p^m))=m for odd p.
    a.mutate("dependent logarithm inputs", lambda n: n-2 != 0, 3, 2)
    a.mutate("uniform H0 for every input", lambda m: 2**8 >= 3**m, 5, 8)
    # 4^n-4^t has a zero near which p-adic smallness recurs at arbitrarily
    # large nonzeros. LTE gives v_3(4^(t+3^j)-4^t)=j+1.
    for j in range(1, 10):
        t = 4
        diff = pow(4, t+3**j, 3**(j+2)) - pow(4, t, 3**(j+2))
        a.check(diff % 3**(j+1) == 0 and diff % 3**(j+2) != 0, "LTE")
    a.mutate("p-adic proximity means equality", lambda j: 4**(4+j) == 4**4, 0, 81)
    a.mutate("reverse stabilization sign", lambda sign: all(-m+sign*m == -2*m != 0
             for m in (1, 2, 7, 31)), -1, 1)


def record_bytes(a):
    return (json.dumps([a.n, a.kills], separators=(",", ":")) + "\n").encode()


def seals(project, paths):
    # Both Markdown files use identical slots. Reset both variable
    # digests independently in each body, retaining the literal Python hash.
    names = ["report", "verifier", "inbox"]
    files = [paths[0].resolve(), Path(__file__).resolve(), paths[1].resolve()]
    rel = {k: str(p.relative_to(project.resolve())) for k, p in zip(names, files)}
    hashes = {"verifier": sha(files[1].read_bytes())}
    pattern = re.compile(rb'^    (report|verifier|inbox): "([^"\n]+) ([0-9a-f]{64})"$', re.M)
    slots = []
    for name, file in (("report", files[0]), ("inbox", files[2])):
        data = file.read_bytes()
        require(data.endswith(b"\n") and b"\r" not in data, "LF convention")
        matches = list(pattern.finditer(data))
        require([m[1].decode() for m in matches] == names, "slot order")
        for m in matches:
            slot = m[1].decode()
            require(m[2].decode() == rel[slot], "slot path " + slot)
            slots.append((slot, m[3].decode()))
            if slot != "verifier":
                data = data[:m.start(3)] + b"0"*64 + data[m.end(3):]
        hashes[name] = sha(data)
    require(all(hashes[slot] == h for slot, h in slots), "digest slot mismatch")
    print("dual seals", hashes)
    for file in files:
        print(sha(file.read_bytes()), file.name)


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--project", type=Path)
    arg.add_argument("--project-only", action="store_true")
    arg.add_argument("--records", type=Path, nargs=2, metavar=("REPORT", "INBOX"))
    arg.add_argument("--archive", type=Path)
    arg.add_argument("--git", type=Path, default=Path("math.git"))
    arg.add_argument("--state", type=Path)
    arg.add_argument("--fresh", action="store_true")
    arg.add_argument("--fetch", action="store_true")
    arg.add_argument("--verbose", action="store_true")
    opts = arg.parse_args()
    require(not opts.project_only or opts.project is not None, "supply --project")
    tar = (opts.project/"attacks/wave-15r/statements_only.tar" if opts.project else
           Path("statements_only.tar"))
    archive(opts.archive or tar, opts.project)
    if opts.records:
        require(opts.project is not None, "--records needs --project")
        seals(opts.project, opts.records)
    if opts.project_only:
        return
    blobs = public(opts.git, opts.fetch)
    body = sha(Path(__file__).read_bytes())
    print("verifier", body)
    if opts.state:
        opts.state.mkdir(parents=True, exist_ok=True)
    total, labels = 0, set()
    for task in (quartic, siegel, heights, powerfree, folding, logs):
        name, a = task.__name__, Audit()
        state = opts.state / (body + "." + name + ".json") if opts.state else None
        saved = state.read_bytes() if state and state.is_file() and not opts.fresh else None
        resumed = saved and sha(saved) == RECEIPTS.get(name)
        if resumed:
            a.n, a.kills = json.loads(saved)
        else:
            task(a, blobs)
        require(len(a.kills) >= 6 and len(set(a.kills)) == len(a.kills)
                and labels.isdisjoint(a.kills), name + " kill floor or duplicate")
        labels.update(a.kills)
        total += a.n
        data = record_bytes(a)
        receipt = sha(data)
        require(receipt == RECEIPTS[name], name + " result differs")
        if state and not resumed:
            state.write_bytes(data)
        print(name, "resumed" if resumed else "computed", a.n, len(a.kills), receipt, flush=True)
        if opts.verbose:
            print("  " + "\n  ".join(a.kills))
    require(len(labels) >= 36, "total kill floor")
    print(f"PASS 6/6 suites, {total} checks (including controls), {len(labels)} rejected mutations")


RECEIPTS = {
    "quartic": "faf34551e398ab762b4c1992e8de85c3925b242b61d3ab22f3556529ee2621c0",
    "siegel": "51b0fa31465f6b27ab02e025108e1fe8d63b0f6b18123df1af23cf2505d50db7",
    "heights": "de8af81854251f6ea8557907b17a3e2799f8af63c5c1ac50b176d278b2adf188",
    "powerfree": "ea5f4385ac0cbe716deec636156bf99a9244b7aa6ea26dbf2fb3308fabe12c3e",
    "folding": "4c00af528405dc7c4c86f6ce39240dfb62ccc8846fad53508dbffeb79e068c2c",
    "logs": "f816688a197ad99f89183bcaf7bb2f0b06f646e8c4b2e4fff217c46f48e4ef4a",
}

if __name__ == "__main__":
    main()
