# W11-P04 · Carrying costs on 33 number fields with coupled twists

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin a1f8204efc9bc85090e2a433366e53f8a6cf302a.
TAR SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
Archive lines refer to statements_only.tar, extracted under statements_only/statements_only/.
Wiki v14 covers B01–B244. Gate-B audits #21 and #22 bring the module census to 72/72.
Wiki v14 evidence at wiki/pages/10-verified-building-blocks.md:1047–1057, 1071–1075 and 1360–1362.

Find the largest genuine saving from twist-dependent integral carriers on exact number-field
lattices. Measure separately the image rank, the primitive metric, the cost of imposing all
twists and the cost per lift in the analytic estimate. Search for a family that improves both
November comparisons.

## Fixed inputs

ExtendedRiemannHypothesis.lean:8–12 concerns the entire extension of (s−1)ζ_F(s) for all
number fields. The following November source is a separate corpus, pinned at
72fead102f663d5c7a407964a13dc0cf9d977207.
grh-compact/src/New/Endgame/ShortAndEnough.lean:128–132 defines Data.IndexLe on rows.

There exists e:ℕ→ℝ with Σ_{ℓ∈U}e(ℓ)≤δ for every finite U. For every prime ℓ, place ι and twist
θ with level prime to ℓ, there exists an integral matrix u carrying the θ-rows into the
specified lattice and |det u|ι≥exp(−e(ℓ)). The budget precedes θ. The matrix follows θ.

grh-compact/src/New/Data/AdmissibleData.lean:31–33 puts √x≤m≤2√x and m=2^(e+1). The
construction chooses a dyadic rank. Its B1 finite and B4 infinite estimates each price Cᵢm²≤x
log²(b_lev). The squared covolume is a Gram determinant. B164–B168 establish the quantifier
distinction and rank-r common loss cap r times a single loss.

In rank two the twists diag(1/p,1), diag(1,1/p) have optimal losses log p, log p and common
loss 2log p. B238 gives [L:L_c]=[K:K∩L_c][f(L):f(L_c)] with K=ker f. Compute all three factors
independently.

## Field and lattice design

Use K=ℚ(α), αᵈ=q, d∈{2,3,4}, q∈{5,7,11,13,17,19,23,29,31,37,41}. To verify distinctness of
the 33 fields, prove irreducibility and total ramification at q. The other fields of that degree
can ramify only at primes dividing d or their own radicand. State the integer basis used. ℤ[α]
may be nonmaximal. Compute or certify its relevant local index.

At ℓ=43,47 use exact factor rings and arithmetic Frobenius on residue components. Include ℓ=q
as a ramified control. Use the actual residue degree and ramification index in valuations.
Start with ranks 2,3,4 and denominators ℓ^m, m=1,2,3. Encode rows by integral multiplication
matrices.

Run independent coordinate twists, repeated rows, and translations whose images share a
nonzero kernel. For a coupled pair use a congruence λ(v)=0 modulo a prime above ℓ and its
Frobenius translate. Compute the translate on the residue module, prove it descends to the
stated rows, and identify coincident conditions. At higher precision justify the lift, or keep
this coupled family at precision one.

Compare two different local factors when available. Factor permutations require a specified
action. Keep archimedean embeddings together with their multiplicities. For complex embeddings
use the positive Minkowski metric. Express its determinant algebraically or by certified
intervals.

Use an exact rational trace form for positive totally real controls. Check every metric's
positivity. Label these as realizations of the carrier inequalities unless all cusp-form data
of Data.IndexLe are built.

## Calculations

Compute individual and common preimage lattices by modular kernels and Hermite/Smith form.
Report actual local indices, global norms, ranks, supported minors and saturations after every
twist. Track the conversion from v_𝔭(π)=1 to −log|π| with |ℓ|=1/ℓ. Show residue-degree weights
in the norm.

Compute the index ratio for common versus individual carriers. Test equality in the rank-r
cap. For f(u,v)=(0,q₀(u+v)) and q₀=ℓ^m, individual (a,b,c)=(q₀,q₀,1). The common carrier gives
(q₀²,q₀,q₀). Reproduce this before extending the sweep. Publish one row per field, including
failures, plus complete matrices for an extremal row.

Supply reproducible generators, invariant-factor output, and a unimodular basis-change
control.

```python
from fractions import Fraction as Q
from itertools import product
degrees = (2,3,4)
radicands = (5,7,11,13,17,19,23,29,31,37,41)
assert len(list(product(degrees,radicands))) == 33
def excess(s,m):
    return Q(1,m) + Q(m,s*s) - Q(2,s)
assert excess(2,5) == Q(9,20)
assert all(excess(s,m)==Q((m-s)**2,m*s*s) for s in range(1,9) for m in range(1,17))
```

## Compare the constants with R1

For the rational ψ-function set R(x)=−∫ₓ^∞(ψ(t)−t)dt/t². B225 uses limsup
√xR(x)≥κ₁=1/(1/4+γ₁²), γ₁ the first positive zeta-zero ordinate. If R(x)≤K(1/m+c(m)/x) for all
large x and all positive integers m and c(m)=Cm, then K√C≥κ₁/2. For κ<κ₁ the linear lower cost
is forced along an unbounded sequence of m.

Derive the inequality with m=ceil(2K√x/κ). Justify any rounding at the dyadic endpoint. A
measured lattice loss is not an analytic K or C. Give a formula connecting them or mark the
link OPEN. If you claim a new rank law, exhibit Cᵢm rᵢ in both B1 and B4 and prove the
original dimension coverage.

Report whether any observed improvement survives full carrying cost and the supported metric.
An exact family attaining the old bound under Frobenius coupling is a substantive alternative
outcome.

## Return contract

Pure-Mathematical Filter Rule. Reject a route only by a contradiction, counterexample
or proved obstruction with stated hypotheses. A timeout or missing library leaves it OPEN.
DO NOT write uncompiled Lean. Give mathematical proofs and executable Python/SymPy only.
Use PROVED / COMPUTED / REFUTED / OPEN for each conclusion. State hypotheses for PROVED,
the exact domain and replay for COMPUTED, a witness for REFUTED, and the first gap for OPEN.
Label unexecuted code as such. Include the input, checks and exact output of executed work.
