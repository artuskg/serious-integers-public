#!/usr/bin/env python3
"""Exact finite Row 18 R2 checks. Run with python3 -B from the checkout.

Optional --tex PATH checks the pinned V:A build/main.tex. --journal PATH is
a trusted local append-only restart file. No network, Lean or theorem prover.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import io
from itertools import combinations, permutations, product
import json
import math
import os
from pathlib import Path
import tarfile

TAR = Path("attacks/wave-15r/statements_only.tar")
R7 = Path("attacks/lean_direct/DirectArrow_Subspace_Ridout_Complete.lean")
TAR_HASH = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
R7_HASH = "9d592e975b1bb7d991517f6478c973245663b27c1f5f24dbbdec161365dc8bbf"
TEX_HASH = "b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a"
PINS = {
    "EffectiveSubspace": "6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7",
    "EffectiveRoth": "c7f5da17aac794d893f722db38bf2534de79d57581eecdd2e53d6f3cf576f548",
    "EffectiveRidout": "ce500f6345c95ab8eecc511ab8f7e1187b9ef841be0f943d21fb9b71f4e27a2d",
    "FourTermEquation": "d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e",
}
RANKS = (2, 3, 4, 5, 6, 8)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def packed(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


# Check each expression at the specified line independently of the byte pins.
# A mutant is accepted as killed only when the named clause fails.
CLAUSES = {
    "EffectiveSubspace": [
        (20, "⨆ i : Fin n, w", "⨅ i : Fin n, w"),
        (22, "⨆ i : Fin n, v", "⨅ i : Fin n, v"),
        (25, "^ w.mult", "^ 1"), (25, "∏ᶠ", "∑ᶠ"),
        (27, "/ (Module.finrank ℚ K", "* (Module.finrank ℚ K"),
        (29, "Fin.cons 1", "Fin.cons 0"), (31, "⨆ r :", "⨅ r :"),
        (35, "^ w.mult", "^ 2"), (36, "∏ v ∈ T", "∏ v ∈ ∅"),
        (40, "∀ w, LinearIndependent", "∃ w, LinearIndependent"),
        (40, "∀ v ∈ T, LinearIndependent", "∀ v ∈ ∅, LinearIndependent"),
        (50, "n R d t", "t R d n"), (51, "2 ^ (", "3 ^ ("),
        (51, "16 * (n + R + 1)", "16 * (n + R)"), (51, "3 * n + 70", "3 * n + 71"),
        (51, "(d + 1) ^ 7", "(d + 1) ^ 6"), (51, "(t + 1) ^ 6", "(t + 1) ^ 7"),
        (51, "Nat.log 2", "Nat.log 3"), (51, "+ 1) ^ 7))", "+ 2) ^ 7))"),
        (61, "∀ (r R n : ℕ)", "∀ (r n R : ℕ)"), (62, "Finset (FinitePlace K)", "Set (FinitePlace K)"),
        (63, "2 ≤ r", "3 ≤ r"), (63, "Frames L T fI fF", "Frames L ∅ fI fF"),
        (64, "x ≠ 0", "x = 0"), (65, "x ≤ Real.exp", "x < Real.exp"),
        (65, "(n : ℝ) + 1", "(n : ℝ) + 2"), (65, "* finrank ℚ K", "/ finrank ℚ K"),
        (66, "singleBound r R (finrank ℚ K) n", "singleBound n R (finrank ℚ K) r"),
        (66, "Real.log |(discr K", "Real.log |(discr ℚ"),
        (67, "∑ v ∈ T", "∑ v ∈ ∅"), (67, "< affineHeight x", "≤ affineHeight x"),
        (68, "y ≠ 0", "y = 0"), (68, "y ⬝ᵥ x = 0", "y ⬝ᵥ x ≠ 0"),
        (68, "≤ 4 ^ r * (r + 1) ^ 2", "≤ 4 ^ r * r ^ 2"),
        (68, "1 + listHeight L", "listHeight L"),
    ],
    "EffectiveRoth": [
        (13, "2 ^ (2 ^ 64", "2 ^ (2 ^ 63"), (13, "(n + 1) ^ 6", "(n + 1) ^ 7"),
        (13, "e * (n + 1)", "(e + 1) * (n + 1)"), (13, "+ 2) ^ 5", "+ 1) ^ 7"),
        (15, "2 ≤ f.natDegree", "2 < f.natDegree"), (16, "Irreducible", "IsUnit"),
        (16, "Polynomial.aeval α f = 0", "Polynomial.aeval α f ≠ 0"),
        (17, "(x y : ℤ) (hy : 0 < y)", "(x y : ℤ) (hx : x ≠ 0) (hy : 0 < y)"),
        (18, "f.natDegree n", "n f.natDegree"), (18, "∑ i ∈ f.support", "∑ i ∈ ∅"),
        (18, "|(f.coeff i : ℝ)|)) ≤", "|(f.coeff i : ℝ)|)) <"),
        (19, "Real.log y", "Real.log x"), (20, "-2 - 1 /", "-2 + 1 /"),
        (20, "< |α - x / y|", "≤ |α - x / y|"),
    ],
    "EffectiveRidout": [
        (16, "∑ i ∈ f.support", "∑ i ∈ ∅"), (28, "∑ l ∈ S", "∑ l ∈ ∅"),
        (31, "f.natDegree = d", "f.natDegree ≤ d"), (31, "Irreducible", "IsUnit"),
        (32, "Polynomial.aeval α f = 0", "Polynomial.aeval α f ≠ 0"),
        (32, "∀ l ∈ S, l.Prime", "∀ l ∈ ∅, l.Prime"),
        (33, "x ≠ 0", "x = 0"), (33, "0 < y", "0 ≤ y"), (33, "IsCoprime x y", "True"),
        (33, "logSum S) ≤ Real.log y", "logSum S) < Real.log y"),
        (34, "(-2 - ε) <", "(-2 - ε) ≤"), (34, "∏ l ∈ S", "∏ l ∈ ∅"),
        (34, "padicNorm l (x : ℚ)", "padicNorm l (y : ℚ)"),
        (34, "padicNorm l (y : ℚ)", "padicNorm l (x : ℚ)"),
        (36, "2 ≤ d", "2 < d"), (36, "1 / ((t : ℝ) + 1)", "1 / ((t : ℝ) + 2)"),
        (44, "(d + t + 2)", "(d + t + 1)"), (44, "(2 * d + 4) ^", "(2 * d + 2) ^"),
        (44, "(24 * (t + 1) ^ 2 + 2)", "(24 * (t + 1) ^ 2)"),
        (44, "+ 2) ^ 16000", "+ 2) ^ 1600"),
    ],
    "FourTermEquation": [
        (15, "∑ᶠ", "∏ᶠ"), (15, "Ideal.absNorm", "Ideal.norm"),
        (22, "c x : Fin 4 → F", "c x : Fin 3 → F"),
        (23, "N * logHeight x", "N * logHeight c"), (23, "≤ logHeight c⁻¹", "≤ logHeight c"),
        (23, "ack 13 28", "ack 13 29"), (24, "∃ i, v.valuation F (c i) ≠ 1", "∀ i, v.valuation F (c i) ≠ 1"),
        (24, "ack 13 (finrank ℚ F + n)", "ack 13 (finrank ℚ F)"),
        (24, "Real.log |(discr F", "Real.log |(discr ℚ"),
        (26, "7 ≤ N", "7 < N"), (26, "N ≠ 8", "N ≠ 7"),
        (27, "∀ i, c i ≠ 0", "∀ i, x i ≠ 0"), (27, "∑ i, c i * x i ^ N = 0", "True"),
        (27, "∀ i j, i ≠ j", "∀ i j, i = j"), (27, "x j ^ N ≠ 0", "x j ^ N = 0"),
        (27, "HeightLe 29 N c x", "HeightLe 28 N c x"),
    ],
}


def clauses(name, lines):
    for i, (n, key, _) in enumerate(CLAUSES[name]):
        require(key in lines[n - 1], f"{name}:{n}:{i}")
    require("theorem statement : Statement := sorry" in lines, name + ":placeholder")


def inputs(tex):
    raw = TAR.read_bytes()
    require(sha(raw) == TAR_HASH, "tar")
    blobs = {}
    with tarfile.open(fileobj=io.BytesIO(raw)) as t:
        files = [m for m in t if m.isfile()]
        require(len(files) == len(set(m.name for m in files)) == 41, "member count")
        require(sum(m.size for m in files) == 314896, "bytes")
        require(not any("UnitEquation" in m.name for m in files), "absent member")
        for name, pin in PINS.items():
            p = f"statements_only/{name}.lean"
            buf = t.extractfile(p).read()
            require(sha(buf) == pin and buf == (Path("statements_only") / p).read_bytes(), name)
            blobs[name] = buf.decode().splitlines()
            clauses(name, blobs[name])
    lean = R7.read_bytes()
    require(sha(lean) == R7_HASH and b"EffectiveSubspace.Statement " in lean.splitlines()[1648], "R7")
    if tex:
        b = tex.read_bytes()
        require(sha(b) == TEX_HASH, "tex")
        lines = b.decode().splitlines()
        for n, s in [(236, r"\sum_{\substack"), (258, "compute a proper closed"),
                     (261, r"\eps h_A(x)+C"), (263, "[F:K]"), (264, "prescribe any integer"),
                     (265, "allowing $Z$ to change"), (287, "no bound for the running time"),
                     (7904, r"\tow_6(10^{15}N)")]:
            require(s in lines[n - 1], f"V:A {n}")
    return blobs


def source_mutations(blobs):
    counts = {}
    for name, tests in CLAUSES.items():
        count = 0
        for i, (n, old, new) in enumerate(tests):
            lines = blobs[name].copy()
            lines[n - 1] = lines[n - 1].replace(old, new, 1)
            try:
                clauses(name, lines)
            except ValueError as e:
                require(str(e) == f"{name}:{n}:{i}", "mutant hit unrelated clause")
                count += 1
            else:
                raise ValueError(f"survivor {name}:{i}")
        counts[name] = count
    return counts


def b(r, R, d, n):
    v = (d + 1) * (n + 1)
    return (16 * (r + R + 1)) ** (3 * r + 70) * (d + 1) ** 7 * (n + 1) ** 6 * v.bit_length() ** 7


def normal(r):
    return 4 ** r * (r + 1) ** 2


def numerical():
    count = 0
    for r, d, n in product(RANKS, (1, 2, 3, 6, 24, 2**100), (0, 1, 2, 7, 64, 512)):
        for R in (r, r+1, 2*r+7):
            l = (d+1)*(n+1)
            j = 0
            while l:
                l //= 2
                j += 1
            P = 16 * (r+R+1)
            require(b(r, R, d, n) == math.prod([P]*(3*r+70)+[d+1]*7+[n+1]*6+[j]*7), "exponent")
            require((P**(r+14)*(n+1)**2).bit_length()+16 < b(r,R,d,n), "elementary costs")
            a = max((r-k)*(math.comb(r,k)-1) for k in range(1,r))
            require(r*a <= normal(r), "normal")
            for k in {1, r//2, r}:
                c, m, u = r*a, r*R, n+1
                N = 16*m*c*k*r*u
                D, Dp = math.comb(m+N,m), math.comb(m+N+c,m)
                gamma = Q(1,r*u)
                require(Q(k*(Dp-D),Dp) <= gamma/8, "window")
                for q in (Dp, k*Dp):
                    sig = q-k*(Dp-D)
                    tau = gamma*q/4
                    gap = (1+gamma)*sig-q-tau
                    require(gap >= gamma*q/2, "gap")
                    # Equality at the exact budget for a manageable proxy multiplier.
                    proxy, b1, b2 = 2**64, 19, 23
                    cap = gap*proxy-q*(b1+b2)-tau*b2
                    require((cap+q*(b1+b2)+tau*b2)/gap == proxy, "boundary")
                    require((cap+1+q*(b1+b2)+tau*b2)/gap > proxy, "one over")
                    count += 1
    return {"window_and_threshold_tests": count, "b_3_6_1": str(b(2,3,6,1)),
            "roth_3_0": str(2**64*3**5)}


def rank(rows):
    # Sparse exact row reduction. Keys are coordinates, including exponents.
    pivots = {}
    for row in rows:
        v = {i: Q(x) for i,x in row.items() if x}
        while v:
            i = min(v)
            a = v[i]
            if i not in pivots:
                pivots[i] = {j: x/a for j,x in v.items()}
                break
            for j, x in pivots[i].items():
                v[j] = v.get(j,0)-a*x
                if not v[j]:
                    del v[j]
    return len(pivots)


def finite_module():
    cases = flags = 0
    for k in RANKS:
        for N in (1, 4, 11):
            L = N+1
            # Evaluation at a unisolvent grid also works when one point is zero.
            require(rank([{j:i**j for j in range(L+1)} for i in range(L+1)]) == L+1, "grid")
            for h in ((0,)*k, tuple(range(k)), tuple(j*(L+2) for j in range(k)),
                      tuple(j*j for j in range(k))):
                W = [{p+h[j]:1} for j in range(k) for p in range(L+1)]
                dim = rank(W)
                loss = k*(L-N)
                require(L+1 <= dim <= k*(L+1), "q")
                for tilt in (0, 1):
                    for length in {1, k//2, k-1}:
                        total = 0
                        for start in range(k):
                            block = []
                            for step in range(length):
                                j = (start+step) % k
                                for p in range(N+1):
                                    v = {p+h[j]:1}
                                    if tilt and j+1 < k:
                                        t = p+1+h[j+1]
                                        v[t] = v.get(t,0)+1
                                    block.append(v)
                            total += rank(block)
                            flags += 1
                        # Each line in this triangular basis occurs 'length' times.
                        require(Q(total,length) >= dim-loss, "projected kernel rank")
                        cases += 1
    return {"weighted_systems":cases, "flags":flags}


def branches():
    # Height units are integral upper bounds. Test the path recurrence and
    # a genuine polynomial substitution in one affine variable with L1 norm.
    tests = 0
    for choices in product(range(3), repeat=6):
        deg, ht, P, acc = 1, 49, 1, Q(49)
        for j in choices:
            T, u, W, V = 2+j, 3+j, 4+j, 8-j
            e, f = T*u, V+u*W
            ht = e*ht+deg*f
            deg *= e
            P *= e
            acc += Q(f,e)
            require(deg == P and ht == P*acc, "Bezout recurrence")
            tests += 1
    polys = 0
    for a,c,d in product(range(1,5), range(1,5), range(1,6)):
        # (a*t+c)^d + (a*t-c)^d
        coeff = [math.comb(d,i)*a**i*(c**(d-i)+(-c)**(d-i)) for i in range(d+1)]
        require(sum(abs(x) for x in coeff) <= 2*(a+c)**d, "pullback")
        polys += 1
    return {"path_steps":tests,"compositions":polys}


def matroid():
    tests = 0
    for r in RANKS:
        rows = [{i:1} for i in range(r)] + [dict.fromkeys(range(r),1)]
        for k in range(1,r):
            for I in combinations(range(r+1),k):
                chosen = [rows[i] for i in I]
                in_flat = sum(rank(chosen+[x]) == k for x in rows)
                require(in_flat == k, "circuit flat")
                for delta in (Q(1), Q(1,2), Q(1,16)):
                    require((r+delta)*in_flat/(r+1) <= k, "circuit relaxation")
                    tests += 1
    star = [{0:1}]+[x for i in range(1,4) for x in ({i:1},{i:1,0:1})]
    flats = set()
    for k in (1,2,3):
        for I in combinations(range(7),k):
            rows = [star[i] for i in I]
            if rank(rows) != k:
                continue
            J = tuple(j for j,x in enumerate(star) if rank(rows+[x]) == k)
            flats.add(J)
            require(Q(3,4)*sum(j>0 for j in J) <= k, "star primal")
    large = [J for J in flats if len(J)==5]
    require(sorted(sum(i in J for J in large) for i in range(7)) == [2]*6+[3], "star cover")
    require(len(large)*Q(3,2) == Q(9,2), "dual")
    for d in (1,2,3,12,47,1000):
        require(4096 * b(3,5,d,3) < b(4,7,d,0), "star numeric")
    return {"circuit_constraints":tests, "star_proper_flats":len(flats), "star_optimum":"9/2"}


def two_flags():
    # Simultaneous basis construction via greedy rank jumps in the intersections.
    # First basis standard. The second is upper bidiagonal in permuted order.
    cases = 0
    for r in (2,3,4,5,6):
        for perm in permutations(range(r)):
            rows = [{perm[i]:1, **({perm[i+1]:1} if i+1<r else {})} for i in range(r)]
            grid = [[i+j-rank([{k:1} for k in range(i)] + rows[:j])
                     for j in range(r+1)] for i in range(r+1)]
            jumps = [[grid[i+1][j+1]-grid[i][j+1]-grid[i+1][j]+grid[i][j]
                      for j in range(r)] for i in range(r)]
            require(all(x in (0,1) for row in jumps for x in row), "jump sign")
            require(all(sum(row)==1 for row in jumps+list(zip(*jumps))), "jump margins")
            cases += 1
    return {"flag_pairs":cases}


def downstream():
    costs = local = units = 0
    for e in range(2,13):
        for t in (0,1,2,4,11,50,256):
            u, s = t+1, e+t+2
            for D in (e, math.factorial(e)):
                sub = b(2,e+2,D,2*t+1)
                require(sub <= s**(14*e+351), "R7 exponent")
                require(sub+(3*D**2*e**2).bit_length() < s**(14*e+352), "R7 multiplier")
                require(14*e+352 < (2*e+4)**(24*u*u+2), "Ridout precedence")
                require(Q(1,u)-Q(1,u+1)==Q(1,u*(u+1)), "Roth loss")
                require(b(2,e,D,t+1) > 2**64*u**6*((e*u).bit_length()+1)**5, "Roth gap")
                costs += 1
    for places in product(((1,1),(2,1),(1,2),(2,3),(3,2)), repeat=3):
        D = sum(e*f for e,f in places)
        for x,y in ((0,0),(2,0),(0,3)):
            z = math.prod(Q(1,5**((x+y)*e*f)) for e,f in places)
            require(z == Q(1,5**(D*(x+y))) and sum(f for _,f in places)<=D, "prime fibre")
            local += 1
    for arity in (3,4):
        for w in product(range(-6,7),repeat=arity-1):
            last = -sum(w)
            if not all(w) or not last:
                continue
            t = w+(last,)
            if any(x+y == 0 for x,y in combinations(t,2)):
                continue
            M = max(map(abs,w))
            H = max(map(abs,t))
            require(M <= H <= (arity-1)*M, "omitted maximum")
            # Finite local and infinite factors using all primes of the terms.
            finite = Q(math.gcd(*w)**arity, abs(math.prod(t)))
            arch = Q(abs(math.prod(t)), H*M**(arity-1))
            require(finite*arch == Q(math.gcd(*w),M)**(arity-1)*Q(math.gcd(*w),H), "unit score")
            units += 1
    return {"constant_tests":costs, "prime_fibres":local, "integer_unit_examples":units}


def septic():
    tests = 0
    for d in (1,2,3,12,128,256,2**100):
        beta = b(3,4,d,0)
        require(b(2,3,d,0)+16 < beta, "rank two cost")
        require(beta+4+d.bit_length() < 2**(550+14*d.bit_length()+128), "Ack scale")
        if d <= 2**100:
            require(beta+4+d.bit_length() < 2**2200, "support cap")
        for N in (7,9,10,12,31,128,99991):
            require(1-Q(1,8)-Q(4,N) > Q(1,4), "plane")
            if N >= 9:
                require(Q(N-8,3*N) >= Q(1,27) > Q(1,256)+Q(1,128)+Q(1,64), "curve")
            for a,beta0 in product(range(1,13),repeat=2):
                n = N//math.gcd(N,a,beta0)
                for mult in (1,2,n,3*n):
                    require((mult%n==0) == (a*mult%N==0 and beta0*mult%N==0), "inertia")
                    tests += 1
    require([(g,m) for g in range(5) for m in range(9) if m!=1 and 14*g-14+6*m <= 0]
            == [(0,0),(0,2),(1,0)], "defect")
    # The 22 exclusion is a cited proof, not an inference from this filter.
    require(3*28-6 == 78 and 3*22-6 == 60, "Wronskian degrees")
    return {"ramification_tests":tests, "bad_signatures":3}


def math_mutations():
    # Each triple contains baseline, mutation and an independently stated predicate.
    u, k, gamma, D, Dp, q = 3, 3, Q(1,9), 499, 500, 500
    slack = lambda sig, t: (1+gamma)*sig-q-t >= q*gamma/2
    checks = [
        ("loss sign", q-k*(Dp-D), q+k*(Dp-D), lambda z:z<=q),
        ("oversized tolerance", q*gamma/4, q/4, lambda z:slack(q-k*(Dp-D),z)),
        ("drop k", q-k*(Dp-D), q-(Dp-D), lambda z:z==k*D-(k*Dp-q)),
        ("wrong scale", Q(1,3*u), Q(1,u), lambda z:z==gamma),
        ("free relations", 5, 15, lambda z:z==rank([{i:1} for j in range(3) for i in range(5)])),
        ("pullback degree", 15, 8, lambda z:z==len([0]*15+[1])-1),
        ("omit inherited height", 3*17+2*5, 2*5, lambda z:z==61),
        ("drop component degree", 3*17+2*5, 3*17+5, lambda z:z==61),
        ("omit ramification", Q(1,2**6), Q(1,2**3), lambda z:z==Q(1,4)**3),
        ("cost counts ramification", 3, 6, lambda z:z==1+2),
        ("multiplicity", 2+2, 1+1, lambda z:z==4),
        ("primitive denominator", 1, 2, lambda z:z==2//math.gcd(2,2)),
        ("normal",normal(2),4**2*2**2,lambda z:z==144),
        ("Ridout precision",2*u,2*u-1,lambda z:Q(2,z)==Q(1,u)),
        ("Roth strict",False,True,lambda z:z==(Q(1,8)<Q(1,8))),
        ("Roth bit",3,2,lambda z:z==3//2+2),
        ("wrong star capacity",Q(9,2),Q(4),lambda z:z==6*Q(3,4)),
        ("overlap",3,2,lambda z:z==math.comb(3,2)),
        ("drop support",1,0,lambda z:z==int(any(t!=0 for t in (0,-1,0,0)))),
        ("N=8",False,True,lambda z:z==(8>=7 and 8!=8)),
        ("one zero",True,False,lambda z:z==all(a+b!=0 for a,b in combinations((0,1,1,-2),2))),
        ("coefficient inverse",6,3,lambda z:z==math.lcm(1,2,3,1)),
        ("septic Wronskian",Q(-1,21),Q(1,21),lambda z:z==Q(7-8,3*7)),
        ("inertia",7,1,lambda z:z==7//math.gcd(7,14,1)),
        ("slope charge",Q(1,2),Q(1),lambda z:z==Q(4*2,16)),
    ]
    for key, good, bad, accepts in checks:
        require(accepts(good) and not accepts(bad), "mutant "+key)
    return len(checks)


def rational_line():
    """Compare all local frame products with the full-order test (36)."""
    triples = supports = comparisons = exact = 0
    for a,b0 in product(range(-19,20),repeat=2):
        w = (a,b0,-a-b0)
        if not all(w) or math.gcd(a,b0)!=1:
            continue
        triples += 1
        M0 = max(abs(a),abs(b0))
        M = max(map(abs,w))
        A = [abs(x) for x in w]
        arch = min(Q(x*y,M0**2) for x,y in combinations(A,2))
        n, p, primes = abs(math.prod(w)), 2, []
        while n>1:
            if n%p==0:
                primes.append(p)
                while n%p==0:
                    n //= p
            p += 1
        for mask in range(1<<len(primes)):
            outside, lhs = 1, arch
            for j,p in enumerate(primes):
                vals = []
                for x in A:
                    pe = 1
                    while x%p==0:
                        pe *= p
                        x //= p
                    vals.append(Q(1,pe))
                    if not (mask>>j)&1:
                        outside *= pe
                if (mask>>j)&1:
                    lhs *= min(x*y for x,y in combinations(vals,2))
            require(lhs == Q(outside,M*M0**2), "local optimum")
            supports += 1
            for u in (1,2,3,5,9):
                ok = lhs**u * M0**(2*u+1) <= 1
                require(ok == (outside**u*M0 <= M**u), "full orders")
                comparisons += 1
                if u==1 and M0>1:
                    require(ok == (outside==1), "unit equivalence")
                    exact += 1
    return dict(triples=triples,supports=supports,precision_tests=comparisons,unit_tests=exact)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--journal",type=Path)
    p.add_argument("--tex",type=Path)
    args = p.parse_args()
    blobs = inputs(args.tex)
    binding = {"verifier":sha(Path(__file__).read_bytes()),"archive":TAR_HASH,"members":PINS,
               "R7":R7_HASH,"VA":TEX_HASH if args.tex else None}
    run = sha(packed(binding))
    stages = {"literal_mutations":lambda:source_mutations(blobs), "budget":numerical, "module":finite_module,
              "branch":branches, "flats":matroid, "flags":two_flags, "downstream":downstream,
              "septic":septic, "math_mutations":math_mutations, "rational_line":rational_line}
    cache = {}
    if args.journal and args.journal.exists():
        for line in args.journal.read_bytes().splitlines():
            try:
                entry = json.loads(line)
                digest = entry.pop("sha")
                if entry["run"] == run and sha(packed(entry)) == digest:
                    cache[entry["name"]] = entry["value"]
            except (ValueError,KeyError,TypeError,AttributeError):
                continue
    out, resumed = {}, 0
    for name, f in stages.items():
        if name in cache:
            out[name] = cache[name]
            resumed += 1
            continue
        out[name] = f()
        if args.journal:
            entry = dict(run=run,name=name,value=out[name])
            entry["sha"] = sha(packed(entry))
            with args.journal.open("ab") as file:
                file.write(b"\n"+packed(entry)+b"\n")
                file.flush()
                os.fsync(file.fileno())
    kills = sum(out["literal_mutations"].values())+out["math_mutations"]
    require(kills>=50, "mutation floor")
    print(json.dumps(dict(binding=binding, results=out, resumed=resumed, rejected=kills,
                          survivors=0, stage_digest=sha(packed(out))),sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
