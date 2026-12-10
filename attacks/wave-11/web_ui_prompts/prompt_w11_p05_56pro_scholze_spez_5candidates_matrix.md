# W11-P05 · Five definitions of an arithmetic curve through five tests

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin a1f8204efc9bc85090e2a433366e53f8a6cf302a.
TAR SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
Archive lines refer to statements_only.tar, extracted under statements_only/statements_only/.
Wiki v14 covers B01–B244. Gate-B audits #21 and #22 bring the module census to 72/72.
Wiki v14 evidence at wiki/pages/10-verified-building-blocks.md:1013–1017, 1135–1137, 1394–1400 and 1410–1422.

Give five explicit models of Spec ℤ with absolute shtukas and compare their mathematical
outputs. Use one common set of tests. The decision is whether any definition transports
strictly positive, fully priced rank loss to a non-CM object while preserving exactly one
different.

## Freeze the definitions before scoring

1. Habiro/q-de Rham legs. Start with the completion of ℤ[q] by (1−q)…(1−qⁿ). Specify
specialization at roots of unity, the q-difference operator, leg and integral lattice.

2. Condensed/liquid/gaseous ℤ. Specify the actual analytic ring, category of modules, tensor
product, and class of allowable morphisms. If a completion is conjectural, define one
checkable version. Identify where a p-leg, archimedean norm and comparison map come from.

3. Big-Witt/Λ-rings with Arakelov metrics. Specify the commuting Adams operations, their lifts
mod p, a lattice with norms, and how the metric is transported by each leg.

4. Fargues–Fontaine multi-leg Banach–Colmez bundles. Choose the untilts, base, modifications
and a comparison across different residue characteristics. State what glues to one rational
object.

5. Adelic germs with IsDisc, integral forms and height-at-least-two Frobenius
correspondences.

Give the local rings, integral lattices, allowed correspondences, metric, and the actual
global section. For every row define its absolute shtuka as an object with specified
modification/isomorphism away from the legs. Give a nontrivial object and one morphism, and
identify the recovered ordinary integers.

An isomorphism class, numerator or norm must be independent of all auxiliary choices you
discard.

## Apply Tests A–E to each row

A. Rebuild an invariant of ℤ from the definition. Compute it after base change or
specialization. Specify the classical invariant, functor and commuting comparison. Merely
renaming Spec ℤ scores zero. For its proposed lift of size m, price the finite and infinite
contributions against November's m² costs at √x≤m≤2√x. Keep m and x fixed across all five rows.

B. Test the single different. In ℚ(√7), O=ℤ[√7], the trace Gram is diag(2,14). The trace dual
is (2√7)⁻¹O of index 28 over O, and v₇(28)=1. At t=s³ a top differential changes by one
Jacobian, while four ordinary derivative rows change by its sixth power.
BombieriLangHeights.lean:100–105 defines logJacobian and IsLogForm. Carry out both
calculations.

Use one trace pairing. Show where a candidate would incur a second different or a hidden
denominator.

C. Let M clear a minor, D be its forced integer divisor, V₀ the primitive covolume, H its
archimedean log bound before clearing and C the charged log carrying cost. A strict margin log
D+log V₀>H+C at proposed rank k can force every k-minor to vanish. B238–B239 give the
calibrator D=1105, cleared bound 294, actual rank two and supported margin zero on the [1+i]
graph of y²=x³−2x. Its kernel is an expected graph equation.

After quotienting expected equations, test a non-CM datum, for instance E:y²+y=x³−x²−10x−20.
Write the map, admissible sections, primitive lattice and all primes on the same determinant.
A strict inequality on a vanished exterior power needs a proof of an unexpected relation
downstairs.

D. Require simultaneous prime actions with priced width, signed ordinary traces on 11a1, and
an oriented 5A/5B invariant giving a global zero-order comparison for the totally real A₅
quintic. Use p=5,7 with a_p=1,−2 on 11a1, and orientation signs −,+ at those primes for the
quintic t⁵−t⁴−18t³−15t²+13t+3. Both five-cycle classes generate indistinguishable abstract
cyclic groups.

Test the induced global order using the identity in B214,
χ₃=Ind(C₅,λ)−Ind(A₄,1)−Ind(D₅,1)+2·1 for a suitable character λ of C₅.
For the separate genus-29 cover over 𝔽₁₁, the genuine factors are L₊, L₋ = 1±√5 T+11T² (B158).
With φ₊, φ₋ = (1±√5)/2 and Qᵢ=1−11ᵐφᵢT^(2m)+11^(2m)T^(4m), the pair L₊Q₊/Q₋, L₋Q₋/Q₊
agrees with the genuine series modulo 11ᵐ but has 4m poles per factor (B180, m≥1).
Identify the comparison giving a polynomial on each oriented summand and the map carrying the
number-field sign into a global order bound. Price simultaneous primes against Σ_{p≤X}(p−1).

E. Test the archive fingerprints. FueterPolyaConjecture.lean:54–81 gives
comparisonConstant(b,n,k) before diagonal restriction and derivativeConstant.
AbcInequalityRelative.lean:35–36 gives ((r+3)!)^160. SharpMordellConjecture.lean:47–50,
SharpMordellConjecture.lean:95–105 and SharpMordellConjecture.lean:753–764 supply the pole
window, mass, raw forms bound and nestedBound 24.

BogomolovMiyaokaYau.lean:182–187, BogomolovMiyaokaYau.lean:245–248 and
BogomolovMiyaokaYau.lean:280–288 specify the frame index, ρ, τ and κ. Recover the C¹ join of
3s and 2g−2−(g−1)²/(3s) at s=(g−1)/3 and account for the frame index. Score each fingerprint
by what the proposed definition derives. Quoting the formula is a baseline.

## Exact comparative controls

```python
import sympy as S
s = S.symbols("s", nonzero=True)
J = 3*s**2
Ds = lambda f: S.diff(f,s)/J
def row(f,n):
    for _ in range(n):
        f = Ds(f)
    return f
W = S.Matrix(4,4,lambda i,j: row(s**j,i))
assert S.simplify(W.det()*J**6) == 12
assert S.diag(2,14).det() == 28
assert S.Matrix([[3,1],[2,3]]).det() == 7
```

Extend these controls with one discriminating calculation per candidate. Reuse the same
benchmark numbers for comparisons. Reserve broad prime and lattice sweeps for their own
questions. Return a 5×5 table. Use scores 0 (undefined or counterexample), 1 (example), 2
(proved on a stated class), 3 (whole test proved). Attach a status and number, identity or
counterexample to every cell.

Do not sum scores to hide a failed B or C. Give one minimal pair of models the tests
distinguish. For the strongest surviving model give one exact inequality and the first missing
comparison morphism. A claimed obstruction to an entire candidate class must quantify over
every admissible realization.

## Return contract

Pure-Mathematical Filter Rule. Reject a route only by a contradiction, counterexample
or proved obstruction with stated hypotheses. A timeout or missing library leaves it OPEN.
DO NOT write uncompiled Lean. Give mathematical proofs and executable Python/SymPy only.
Use PROVED / COMPUTED / REFUTED / OPEN for each conclusion. State hypotheses for PROVED,
the exact domain and replay for COMPUTED, a witness for REFUTED, and the first gap for OPEN.
Label unexecuted code as such. Include the input, checks and exact output of executed work.
