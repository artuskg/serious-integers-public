# W11-P07 · Finite-field exclusion of nonplanar rational sextics on the Fermat septic

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin a1f8204efc9bc85090e2a433366e53f8a6cf302a.
TAR SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
Archive lines refer to statements_only.tar, extracted under statements_only/statements_only/.
Wiki v14 covers B01–B244. Gate-B audits #21 and #22 bring the module census to 72/72.
Wiki v14 evidence at wiki/pages/10-verified-building-blocks.md:839–841 and 1436–1442.
Gate-B #22 checks the descent and reductions at attacks/wave-10/carbon_audit_astra_w10_x7_m72.md:59–74.

Decide whether X₇: X₀⁷+X₁⁷+X₂⁷+X₃⁷=0 contains a geometrically integral nonplanar rational
sextic defined over 𝔽₂₉ or 𝔽₇₁. Work over each prime field separately. A complete exclusion at
either one rules out every such characteristic-zero sextic. By B126, integral planar sextics
on X₇ in characteristic zero have genera 6, 8 or 10. Together the two results would exclude
all geometrically integral rational sextic images on X₇ over the algebraic closure of ℚ. Maps
of degree six onto a line survive.

## Cyclotomic descent and reduction

FourTermEquation.lean:22–37 gives the number-field OffLines height inequality, including the
pairwise noncancellation test. The geometric reduction below is a separate mathematical
result. B240–B244 and the independent mathematical audit in Gate-B #22 establish the following
descent and specialization.

All 147 Fermat lines are defined over K=ℚ(ζ₇) and span NS⊗ℚ in characteristic zero.
Every K-conjugate of C has its numerical class. Since C²=2pₐ−20<0, every such conjugate
equals C, so C descends to K. At each split prime 29, 71 and 113 its flat closure has a single
geometrically integral rational sextic of multiplicity one, the same arithmetic genus, and
normalization ℙ¹ over the prime field. It remains nonplanar: the preserved pₐ is at most four,
whereas every integral plane sextic has pₐ=10.

Mixed and pure-line special fibres were excluded in that argument. Use the implication in this
direction. An example modulo p alone would give no lift. The characteristic-zero stabilizer
need not survive unchanged.

## Equations on the normalization

Work with four homogeneous binary sextics fᵢ(u,v) over 𝔽ₚ with linearly independent
coefficient rows. They have 24 simple, mutually disjoint geometric roots, none rational. Their
possible Frobenius factor-degree partitions are 6, 4+2, 3+3, 2+2+2. The map is basepoint-free,
separable and birational onto C.

Verify the polynomial identity Σ fᵢ⁷=0 in degree 42. Pointwise evaluation is insufficient at
29. The counts (total points, off all Fermat lines) are (3129,0) and (9303,0) at 29 and 71.
Each rational parameter therefore has a paired cancellation. In the affine chart require
(tᵖ−t) | Π_{j=1}³(f₀⁷+fⱼ⁷). Homogeneously the divisor uᵖv−uvᵖ includes infinity.

The product has degree 126, leaving degree 96 or 54 after the full divisor. Keep
multiplicities at collisions. At each rational parameter Π fᵢ is a nonzero square after
trivializing O(24). As a control, its smooth double cover has genus 11 and point counts 60 or
144. These pass the Weil bound.

## Two exact eliminations

Try a meet-in-the-middle search on H=f₀⁷+f₁⁷=−(f₂⁷+f₃⁷). For a fixed coprime pair, factor H
into homogeneous irreducibles over 𝔽ₚ including its infinity factor. For a complementary pair
its seven fibre forms f₂+ζ f₃, ζ⁷=1, are coprime up to units and degree six. Enumerate
degree-six allocations, restore nonzero scalar factors and test whether they are the seven
members of one pencil at the prescribed cross-ratios. Verify every surviving identity.

Prove orbit coverage under common projective scaling, source
PGL₂, coordinate permutations, and valid seventh-root twists. Account for stabilizers in orbit
counts. Alternatively encode coefficients with cᵖ−c=0 and use saturation, certified row
reduction, or split by Frobenius factor partitions. Record sizes before and after each exact
filter.

A bounded subfamily with a proof of coverage of that subfamily is a valid intermediate output.

At an identified pair send its parameters to 0,∞ and scale the constant/leading ratio to one.
Such pairs exist on the immersed reductions with 1≤pₐ≤4. To exclude every sextic in the
prime field, account separately for pₐ=0 unless the other filters already rule it out.
Do this over a splitting extension if necessary. Branches, the node and a sixth root can
require extension. All fᵢ then lie in V=⟨1+t⁶,t,t²,t³,t⁴,t⁵⟩. Use both degree-57 Plücker
equations on all six pencils.

For reconstruction set F=Π fᵢ, Gᵢ=Π_{j≠i}fⱼ, Sᵢ=Σ_{j≠i}(Π_{k≠i,j}fₖ)fⱼ″. Set
Rᵢ=−7[Gᵢfᵢ‴−5Gᵢ′fᵢ″+(15Gᵢ″−28Sᵢ)fᵢ′]. For the pencil (f₀,f₁), polarize (R₁−R₀)/(−7) in the
other two coordinates. Collect coefficients of degrees 0 through 18. This gives a 19×21 matrix
linear in the pencil's Plücker coordinates. Its fixed symmetric kernel tensor corresponds to
us(u−s)⁴ with K₁₅=1. Delete column (1,5), take the alternating maximal cofactors of the
remaining 19×20 array and restore zero at (1,5) to form the symmetric Y.

Use det Y[I,I]=0 for I=(0,1,2),(0,1,4). Their degree is 3·19. Handle the rank-drop branch.
Check necessity in the actual characteristic. Always validate by Σ fᵢ⁷=0. In particular the
characteristic-zero differential converse has an extra issue at 29, where 42≥29.

## Point census control

```python
from itertools import product
def census(p):
    total = off = 0
    for i in range(4):
        for tail in product(range(p), repeat=3-i):
            x = (0,)*i + (1,) + tail
            a = [pow(v,7,p) for v in x]
            if sum(a)%p == 0:
                total += 1
                off += all((a[0]+a[j])%p for j in (1,2,3))
    return total, off
assert census(29) == (3129,0) and census(71) == (9303,0)
```

For a survivor give its four coefficient lists, degree and field of the normalization map, a
nonplanarity minor, Hilbert polynomial or degree certificate, and stabilizer if computed. For
nonexistence give a replayable complete orbit or unit-ideal certificate, including charts at
infinity.

If the computation stops, state the exact residual equations, uncovered strata and counts by
prime. Only a complete field exclusion triggers the characteristic-zero conclusion for this
nonplanar locus.

## Return contract

Pure-Mathematical Filter Rule. Reject a route only by a contradiction, counterexample
or proved obstruction with stated hypotheses. A timeout or missing library leaves it OPEN.
DO NOT write uncompiled Lean. Give mathematical proofs and executable Python/SymPy only.
Use PROVED / COMPUTED / REFUTED / OPEN for each conclusion. State hypotheses for PROVED,
the exact domain and replay for COMPUTED, a witness for REFUTED, and the first gap for OPEN.
Label unexecuted code as such. Include the input, checks and exact output of executed work.
