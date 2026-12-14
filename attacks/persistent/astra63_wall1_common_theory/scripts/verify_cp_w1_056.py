"""Hash and inspect the pinned cost uses, then test the arithmetic independently.
Pass local directories rooted at Unbounded as optional arguments for offline replay.
The source checks are lexical and do not compile Lean.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
from sys import argv
from urllib.request import urlopen

BASE = ("https://raw.githubusercontent.com/openai/math/"
        "0a7d702ba75db81ba09de7600adeefcd637588c1/"
        "lean/OAI/NumberTheory/Vojta/Unbounded/")
HASHES = """
LinearForms/JointRadical 1ac2bb8ab14c5c3e52c2bbe1bb87bb6f4b3ec8dbc7a0fe9429e0c427c24afec0
Transfer/JacobianInequalities b817ab75d12d48c1ebf1e94ab92691c6099c93bba109b9f1d08e114dd9ed729f
Transfer/NegligibleFieldCost 320d1862391eb6bb3b03c7c88d6e4179f079790fe5d97bf08ce750df88537dc8
Switch/AsymptoticJointRadical 75cb0371f1644555671673fd280a37bafd14260850f0f73633d587aa7fcd7673
Switch/GenericParameter 6db18f556f713a49ea33f4f120ef9bb6a88f4d5d918b15a08dca1c8304efaf25
Switch/StateInterpolation 6b1dfa5a7dd6aaa8f44ea276187794ee09b60da2e9d7f2610aebbb573f0e96fa
Switch/SwitchPrinciple 680dd34b5bb853d6969f4de21be27a960654253a6beb0a235fb7821e20df8516
Switch/SeparatedJacobianBound dc1d87c6f1b02b3179ba51a11efcf57e5a3d1c9d4b6b2d6a999606f58c395af0
Switch/RationalCharts 9172b78a01e56902fc60fec4903d3b4218d4a39e63e0ca61fa7d94a28580f3bf
Switch/RationalJacobianBound a92adb74e6b306f5c004caec48c4bad36fe0b485dd88452ca44aaef13c5168cb
Transfer/ConjugateSequences 4e160d8092d71a66d11c2a6fb464cdfd071df9cf6bde1500bd5a5f2eb94d7052
Transfer/LimitingCount 49bd31a006a88124033d9aedecb1d3496cc2924952ef0af6cf5a80910851b5c4
Transfer/RelativeBound b6db0b06a9462fe02a8ca1664898570eed6b6c7614bd0951af59c5fb2a51fdf7
"""

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


def get_source(mod):
    name = mod + ".lean"
    for root in argv[1:]:
        path = Path(root)/name
        if path.is_file():
            return path.read_bytes()
    if len(argv) > 1:
        raise ValueError(name)
    with urlopen(BASE + name, timeout=25) as stream:
        return stream.read()


sources = {}
for pair in HASHES.strip().splitlines():
    mod, h = pair.split()
    s = get_source(mod)
    check(sha256(s).hexdigest() == h)
    kill(sha256(s.replace(b"module", b"moduleX", 1)).hexdigest() == h)
    sources[mod.split("/")[-1]] = s.decode("utf-8")


def uses(srcs, token):
    return {(name, i) for name, s in srcs.items()
            for i, line in enumerate(s.splitlines(), 1) if token in line}


def check_interface(srcs):
    return (uses(srcs, "hc.fieldLoss") == {("ConjugateSequences", 104),
                                            ("GenericParameter", 66)} and
            uses(srcs, "obtain ⟨u, hu, hc⟩ := hc") == {("AsymptoticJointRadical", 55)} and
            "r hl hc" in srcs["LimitingCount"] and
            "W.baseSeq.logJac ℓ r hH hc W.small" in srcs["RelativeBound"] and
            "exists_witness heval hdeg hH hc hsmall" in srcs["RelativeBound"] and
            "generatedJacobianBound (separatedJacobianBound hj s hc) (s.canSwitch hc)"
            in srcs["RationalJacobianBound"] and
            "∑ i, height (z i)" in srcs["JointRadical"] and
            "164 + r⁻¹" in srcs["NegligibleFieldCost"])


check(check_interface(sources))
for name, a in [("GenericParameter", "hc.fieldLoss"),
                ("ConjugateSequences", "hc.fieldLoss"),
                ("LimitingCount", "r hl hc"),
                ("RelativeBound", "W.baseSeq.logJac ℓ r hH hc W.small"),
                ("RelativeBound", "exists_witness heval hdeg hH hc hsmall"),
                ("AsymptoticJointRadical", "obtain ⟨u, hu, hc⟩ := hc")]:
    bad = dict(sources)
    bad[name] = bad[name].replace(a, "mutated")
    kill(check_interface(bad))
bad = dict(sources)
bad["StateInterpolation"] += "\n hc.fieldLoss\n"
kill(check_interface(bad))

# Diagonal majorization. Large off-diagonal constants force retention of a finite prefix.
for n in range(2, 24):
    C = lambda j, r: (1+j)**(r+1) if j <= r else (1+r)**(2*j+3)
    A = [max([1]+[C(j, r) for j in range(1, r+1)]) for r in range(1, n+1)]
    for j in range(1, n+1):
        B = max([1]+[C(j, r) for r in range(1, j)])
        check(all(C(j, r) <= B*A[r-1] for r in range(1, n+1)))
        if j >= 2:
            kill(all(C(j, r) <= A[r-1] for r in range(1, n+1)))
        for u in (1, 7, 31, 200):
            fees = [(1+r)**2+u**(n+1-r) for r in range(1, n+1)]
            check(min(C(j, r)*fees[r-1] for r in range(1, n+1))
                  <= B*min(x*y for x, y in zip(A, fees)))

# Exact finite-place calculation by orders. Each local contribution is a log-norm coefficient.
for n in range(1, 5):
    patterns = [(0, 0), (3, 0), (0, 5), (-7, -7), (-2, -2)]
    for a in product(patterns, repeat=n):
        T = max([0]+[-min(v) for v in a])
        lhs = T + sum(T+max(v) for v in a)
        rhs = (n+1)*T+sum(max(0, -v[0])+sum(v) for v in a)
        check(lhs == rhs)
        if any(sum(v) for v in a) and sum(sum(v) for v in a):
            kill(lhs == (n+1)*T+sum(max(0, -v[0]) for v in a))
for a in range(1, 20):
    for n in range(1, 10):
        eps = Q(1, n)
        eta = eps/(2*a)
        check(eta*a+eps/2 == eps)
        kill(eps*a+eps/2 <= eps)
for e, f, g in product(range(1, 9), repeat=3):
    d = e*f*g
    check(Q(e*f, d)*Q(1, e) == Q(f, d))
    check(Q(e*f, d)*Q(e-1, e) == Q(f*(e-1), d))
    if e > 1:
        kill(Q(e*f, d) == Q(f, d))
for p in (2, 3, 5, 7, 11):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
    kill(p % p != 0)
check(comb(32, 5) == 2**5*7*29*31)
kill(2*7*29*31 == 30)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
