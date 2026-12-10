# W12-L2 · The signed pairing clause under every integer shear

Use live Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`) and Mathlib v4.34.1 (`d13f23b723b8a846827a245b89c10fc7d3f11612`). Verify the 346,624-byte attachment `statements_only.tar` with SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` and 41 Lean members. The research pin is `0542c1887ec4a74b54991255230857f1ab32dc09`. Build the original `FueterPolyaConjecture.lean` unchanged (SHA-256 `6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92`). The answer imports only `Mathlib` and this archive module.

## Locked Gate-A v3 declarations

Deliver `Wave12_Signed_Pairing_Shear_Reduction.lean`. Retain the seed’s `shear` and the byte-exact definitions of its three target propositions. The completed module must pass these fresh-consumer checks.

    example : W12Signed.TargetCollision := W12Signed.collision_of_low_degree
    example : W12Signed.TargetShears := W12Signed.all_shears_of_bijOn
    example : W12Signed.TargetFile := W12Signed.statement_iff_shear_restricted

The literal endpoint at archive lines 15–27 uses rational coefficients and the rational-valued evaluator on all of ℤ × ℤ. The codomain set for `Set.BijOn` is exactly `Set.range (Int.cast : ℤ → ℚ)`. The equivalence at lines 267–280 preserves `PairingUnique`, `NotOntoNat` and the complete `RationalCase`, including the relative ordering of conjunctions and the strict cutoff under the equality-quantified constant. The sole replacement is the domain of the signed non-bijection test. A full-file equivalence to this restricted problem preserves the 31-generator count. The unrestricted high-degree case is open.

## Proof from the polynomial support

1. For any `f : MvPolynomial (Fin 2) ℚ`, clear one nonzero integer denominator for its finite coefficient support. The product of the positive denominators works even for empty support. At every signed integer pair, prove equality of the rational evaluation multiplied by this same denominator with the cast of the corresponding integral polynomial evaluation. Cancellation takes place in ℚ. The conclusion requires collisions even when some unscaled values have denominators.
2. If `f.degreeOf 0 ≤ 1`, split the finite monomials by their exponent of variable 0. Collect the exponent-one terms into `A : Polynomial ℤ` in variable 1 and the exponent-zero terms into `B`. Prove the identity used by `integer_collision_of_clearing` for every integer pair. The compiled row lemma suffices even when the slope on row zero vanishes. If it is nonzero, the second row has ordinate `A.eval 0` and polynomial congruence makes the needed abscissa an integer. Exchange the two variables and transfer distinct pairs back for `degreeOf 1 ≤ 1`. Handle constant and zero polynomials with the same quantifiers.
3. If `totalDegree ≤ 2`, a supported bidegree is one of (0,0), (1,0), (0,1), (2,0), (1,1), (0,2). Derive the six-coefficient expression from `f.support` and the bound on the sum of the exponents. The elementary quadratic collision below uses `(e,−d)` and its negative when the linear part has nonzero second coefficient, and coordinate axes in the remaining cases. Transfer the result through the common denominator. These two support decompositions close the first locked theorem.
4. The seed has the identity for evaluating `f(X+tY,Y)` on the signed lattice, the integral inverse of the shear, and the two assembly theorems. Use them to discharge the universally quantified second theorem and both directions of the third. The forward implication preserves all the other archive obligations. Conversely, if a candidate were a bijection, every shear would satisfy all three degree lower bounds, allowing its application to the restricted hypothesis.
5. Check `XY+Y²` at (3,1) and (0,2), both giving 4. For a strict improvement over testing the original axes, take `f=(X−Y)^3+Y`. Its two original variable degrees and total degree are all 3. Its shear at t=1 equals `X³+Y`, and the original distinct pairs (1,1) and (1,0) both give 1. Do not use a finite search to establish either universal theorem.

The degree hypothesis has a genuine counterexample when omitted. The integer map `j(x)=2x²+x` takes nonnegative values and is injective because `j(x)−j(y)=(x−y)(2(x+y)+1)`. Compose the ordinary quadrant pairing polynomial `(u+v)(u+v+1)/2+v` with `(j(x),j(y))`. Its disjoint triangular intervals prove injectivity. This degree-four rational polynomial has no signed-lattice collision, and its image misses the negative integers.

## Compiled starter

Source SHA-256 including its final LF is `c393095c4f11f481f9af5f23ab18d504a73e91d70a9ac45ca1c1c89537d65b4c`.

The fence proves the two integer collision constructions, cancellation for the actual archive evaluator under a cleared-coefficient identity, substitution by every integer shear, and the final logical assembly from the collision theorem. Construct the coefficient identities in the completed module.

```lean
import Mathlib
import FueterPolyaConjecture

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace W12Signed

open MvPolynomial
open FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues

def shear (t : ℤ) (f : BinaryPolynomial) : BinaryPolynomial :=
  aeval ![X (0 : Fin 2) + C (t : ℚ) * X 1, X 1] f

abbrev TargetCollision : Prop :=
  ∀ f : BinaryPolynomial, f.degreeOf 0 ≤ 1 ∨ f.degreeOf 1 ≤ 1 ∨ f.totalDegree ≤ 2 →
    ∃ p q : ℤ × ℤ, p ≠ q ∧ integerEvaluation f p = integerEvaluation f q

abbrev TargetShears : Prop :=
  ∀ f : BinaryPolynomial,
    Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ)) →
    ∀ t : ℤ, 2 ≤ (shear t f).degreeOf 0 ∧ 2 ≤ (shear t f).degreeOf 1 ∧
      3 ≤ (shear t f).totalDegree

abbrev TargetFile : Prop :=
  FueterPolyaConjecture.Statement ↔
    (PairingUnique ∧ NotOntoNat ∧
      ∀ f : BinaryPolynomial,
        (∀ t : ℤ, 2 ≤ (shear t f).degreeOf 0 ∧ 2 ≤ (shear t f).degreeOf 1 ∧
          3 ≤ (shear t f).totalDegree) →
        ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))) ∧
    FueterPolyaConjecture.RationalCase

theorem linear_row_collision (A B : Polynomial ℤ) :
    ∃ p q : ℤ × ℤ, p ≠ q ∧
      A.eval p.2 * p.1 + B.eval p.2 = A.eval q.2 * q.1 + B.eval q.2 := by
  by_cases h : A.eval 0 = 0
  · exact ⟨(0, 0), (1, 0), by decide, by simp [h]⟩
  · obtain ⟨z, hz⟩ := Polynomial.sub_dvd_eval_sub (A.eval 0) 0 B
    refine ⟨(z, 0), (0, A.eval 0), ?_, ?_⟩
    · intro e
      exact h (congrArg Prod.snd e).symm
    · simp only [sub_zero] at hz
      change A.eval 0 * z + B.eval 0 = A.eval (A.eval 0) * 0 + B.eval (A.eval 0)
      rw [mul_zero, zero_add]
      linarith

theorem integer_collision_of_clearing (f : BinaryPolynomial)
    (D : ℤ) (hD : D ≠ 0) (A B : Polynomial ℤ)
    (hh : ∀ p : ℤ × ℤ, (D : ℚ) * integerEvaluation f p =
      ((A.eval p.2 * p.1 + B.eval p.2 : ℤ) : ℚ)) :
    ∃ p q : ℤ × ℤ, p ≠ q ∧ integerEvaluation f p = integerEvaluation f q := by
  obtain ⟨p, q, hpq, h⟩ := linear_row_collision A B
  refine ⟨p, q, hpq, ?_⟩
  have heq : (D : ℚ) * integerEvaluation f p = (D : ℚ) * integerEvaluation f q := by
    rw [hh p, hh q, h]
  exact mul_left_cancel₀ (by exact_mod_cast hD : (D : ℚ) ≠ 0) heq

theorem quadratic_collision_cleared (a b c d e h : ℤ) :
    ∃ p q : ℤ × ℤ, p ≠ q ∧
      (fun v : ℤ × ℤ => a*v.1^2 + b*v.1*v.2 + c*v.2^2 + d*v.1 + e*v.2 + h) p =
      (fun v : ℤ × ℤ => a*v.1^2 + b*v.1*v.2 + c*v.2^2 + d*v.1 + e*v.2 + h) q := by
  by_cases he : e = 0
  · by_cases hd : d = 0
    · exact ⟨(1, 0), (-1, 0), by decide, by simp [hd]⟩
    · exact ⟨(0, 1), (0, -1), by decide, by simp [he]⟩
  · refine ⟨(e, -d), (-e, d), ?_, ?_⟩
    · intro eq
      have hx : e = -e := congrArg Prod.fst eq
      omega
    · dsimp
      ring

def shearPoint (t : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1 + t * p.2, p.2)
  invFun p := (p.1 - t * p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem integer_shear_eval (t : ℤ) (f : BinaryPolynomial) (v : ℤ × ℤ) :
    integerEvaluation (shear t f) v = integerEvaluation f (shearPoint t v) := by
  unfold integerEvaluation evaluation shear
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, eval_X, hp]
    congr 1
    fin_cases i <;> simp [shearPoint]

theorem shears_of_collision (collision : TargetCollision) : TargetShears := by
  intro f hf t
  have h : ¬ ((shear t f).degreeOf 0 ≤ 1 ∨ (shear t f).degreeOf 1 ≤ 1 ∨
      (shear t f).totalDegree ≤ 2) := by
    intro hd
    obtain ⟨p, q, hne, he⟩ := collision _ hd
    apply hne
    apply (shearPoint t).injective
    apply hf.injOn (Set.mem_univ _) (Set.mem_univ _)
    simpa only [integer_shear_eval] using he
  omega

theorem file_of_shears (allShears : TargetShears) : TargetFile := by
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    exact ⟨⟨h₁, h₂, fun f _ => h₃ f⟩, h₄⟩
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    exact ⟨⟨h₁, h₂, fun f hf => h₃ f (allShears f hf) hf⟩, h₄⟩

end W12Signed
```

## Return contract

### Strict Specification Integrity & Formal Verification Rules
1. **Direct Archive Imports ONLY:** Place the exact, byte-for-byte unmodified archived `statements_only/statements_only/*.lean` files into your Lake project and `import` them directly. Do NOT edit a single character of those files, and do NOT re-declare simplified or standalone copies of `Statement` or its definitions.
2. **Zero `sorryAx` & Zero Custom Axioms:** Never reference `Foo.statement` (which is a `sorry` placeholder). Take `h : Foo.Statement` as an explicit hypothesis so `#print axioms` on every exported theorem contains ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
3. **Mandatory Non-Vacuity & Falsifiability Witnesses (for any custom structure/predicate):** If you introduce any custom structure or predicate not already in `statements_only/`, you MUST prove two companion theorems in the same `.lean` file:
   - `exists_nontrivial_satisfier`: exhibits a concrete nontrivial instance satisfying all hypotheses.
   - `exists_counterexample_without_key_hyp`: exhibits a concrete bad instance (e.g., zero/trivial weight, pole-bearing Euler product, nonsmooth partner, non-Hecke ratio) refuting the predicate when the key hypothesis is dropped.
4. **Locked Interface Compliance (when a pre-dispatch `.lean` stub is supplied):** Import and satisfy the locked signature-only stub verbatim without weakening any hypothesis or conclusion.
5. **Individual Downloads ONLY & Zero External Connectors:** Output individual `.lean`, `.setup.json`, and `.md` files only (NO `.zip` bundles), and **NEVER** invoke any GitHub connector, external tool, PR, branch, or remote repository action.

Here the pre-dispatch lock is the literal type text inside the seed. The only output file requested is the completed Lean module delivered inline. Take exactly the hypotheses in the locked propositions.

Compile the completed source at the pinned versions, replay the emitted module by name with `leanchecker -v`, and check the locked types from a fresh importer against the specifications above. Preserve both implicit-argument settings and use positive heartbeat limits at most 800,000. Require zero errors and zero warnings. Include `#print axioms` for the exported results and verify every stored declaration uses only `propext`, `Classical.choice` and `Quot.sound`, with zero `sorryAx` and zero transitive dependencies on any archive lowercase `statement`. Use definitions from the unmodified imports. Exclude added axioms, proof placeholders, unsafe shortcuts or new hypotheses in the locked types.

Return the entire module in **one closed Markdown code fence tagged `lean`**, with no text outside it. Put the live compile/replay result in a short Lean comment, using module names only. If a locked theorem stays open, identify its exact missing implication in that comment and include only the results that actually compiled. A partial return receives credit only for those proved declarations.
