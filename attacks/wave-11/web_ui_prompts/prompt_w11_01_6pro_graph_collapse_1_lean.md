# W11-01 · Rational injectivity from the effective subspace theorem

Work in live Lean 4.34.1 with Mathlib v4.34.1 (`d13f23b7`). Prove the full cross-file implication

    theorem W11Power.subspace_to_power :
        EffectiveSubspace.Statement → FueterPolyaExplicit.Statement

The attachment is `statements_only.tar`. Verify SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` and the 41 Lean members. Build the two original modules, preserving every source byte. The only imports in the answer are `Mathlib`, `EffectiveSubspace` and `FueterPolyaExplicit`. All needed input beyond the TAR is below.

## Exact endpoints

Read `EffectiveSubspace.lean` lines 18–40, 50–51 and 61–75. Its order of natural arguments is `r R n`. The last is precision, so use **zero** there. Its vector height is projective despite the name `affineHeight`. Its conclusion gives one small normal for the particular input point. Its two comparison hypotheses use `≤` and strict `<` respectively. At degree one and precision zero the required exponent is `−(r+1)`.

Read `FueterPolyaExplicit.lean` lines 9–19. The endpoint is injectivity on **ordered rational pairs**, at every **odd** natural exponent at least the **sixfold iterate** of `x ↦ 2^x` starting at **421**. The coefficient of the second power is **3**. A bound valid only beyond a larger unspecified cutoff would miss inputs. The source hypothesis must be the only hypothesis of the final arrow.

## Quantitative proof to formalize

1. Use `integer_to_rational` below to clear all four denominators together. For a nonzero integral collision divide all four coordinates by their positive gcd. Write the primitive vector as `z=(a,b,c,d)`, `M=max |zᵢ|` and the terms as `u=(aⁿ,3bⁿ,−cⁿ,−3dⁿ)`. They sum to zero. Keep zero coordinates out of products of units. If only two or three terms survive, use step 3 directly with coefficients of magnitude at most 3. One surviving term is impossible. At `M=1`, odd powers preserve every coordinate.
2. For a zero sum of `r+1` **nonzero** integral terms, `r=2,3`, take `x` to be its first `r` terms. Use the coordinate rows followed by minus their sum. At each infinite and selected finite place omit an index where `|uᵢ|ᵥ` is largest. The augmented rows used by `formHeight` have entries in `{0,1,−1}` and start with 1, so their height and `listHeight` are zero. All selectors are frames. Take `T` to contain the rational primes dividing the nonzero coefficients or bases. Outside `T` every term is a unit. Write `H(x)` for the multiplicative projective height. The literal local factors multiply to `1/(H(u) H(x)^r) ≤ H(x)^(−r−1)` by the product formula on each term. Use `NumberField.prod_abs_eq_one`. For integral coordinates `H(z)=max |zᵢ|/gcd |zᵢ|`. The gcd of the first `r` terms equals the gcd of all terms since their sum is zero. The infinite norm loses at most the factor `r` on dropping the last term.
3. Prove the three-term lemma **with variable coefficients**. Let `A₁z₁ⁿ+A₂z₂ⁿ+A₃z₃ⁿ=0`, all six factors nonzero, `|Aᵢ|≤B=2^3000`. Renormalize this triple of bases by **its own** gcd and write `h=log max |zᵢ|`. Put `C=3000`, so `log B≤C`. The gcd of the three weighted powers divides `lcm(|A₁|,|A₂|,|A₃|)` because at each prime some primitive base is a unit. Thus `log H(x) ≥ n h−3C−log 2`, and `Σ_T log p ≤ 3C+3h`. Applying step 2 with `s=singleBound 2 3 1 0` gives `log H(x) ≤ max(144, s(1+3C+3h))`. Above the threshold, a nonzero perpendicular rational vector in dimension two is proportional to `(−x₂,x₁)` and has exactly the same projective height. This proves the bound on both sides of the threshold. If `h>0` then `h≥log 2>1/2`. The absorption lemma below contradicts this. Hence all three original absolute bases agree. In a two-term relation the reduced ratio satisfies `H(z₁/z₂)^n=H(−A₂/A₁)≤B`, with `H(q)=max(|num q|,den q)`. It too forces equal absolute bases.
4. With all four terms present and `M≥2` the weighted gcd divides 3. Consequently `log H(x)≥n log M−log 9`, while `Σ_T log p≤log 3+4 log M`. Apply step 2 with `r=3`. The strict size hypothesis holds throughout the target range. Primitive integral coordinates of the normal satisfy `|yᵢ|≤exp(1024)`. Append a zero to obtain a nonconstant coefficient vector `e=(y₁,y₂,y₃,0)`. For each distinct value `t` among its entries, subtract `t·Σuᵢ=0` from `Σeᵢuᵢ=0`. The complement of the `t`-class is a one-, two- or three-term relation with coefficients, including the original weights, bounded by `6 exp(1024)<B`. A singleton complement is impossible. A two- or three-element complement ties its absolute bases by step 3. For multiplicities `1+1+1+1` or `2+1+1` the complements overlap and tie all four. For `2+2` they tie the two pairs separately. Multiplicity `3+1` is impossible.
5. With at most two distinct nonzero magnitudes `U,V`, group the *original* terms by magnitude. The signed coefficient of each magnitude has absolute value at most 8. If both group coefficients are nonzero, the two-term argument forces `U=V`. If one vanishes, so does the other. Each group therefore has signed digit balance `s_a−s_c+3(s_b−s_d)=0` with `s_i∈{−1,0,1}` the signed indicator at that magnitude. This gives `s_a=s_c` and `s_b=s_d`, hence ordered equality, including all zero cases. A negative control is `(−6,−1)` and `(−3,−4)` at `n=3`, both giving `−219`.
6. Price the constants symbolically. Write `S=singleBound 3 4 1 0=2^(2^567)` and `s=2^(96^76·2^14)<S`. Indeed `96<128` and `7·76+14=546<567`. Both the three-term inequality `2(3C+145+s(1+3C))+3s<n` and the four-term strict threshold follow from `50000 S<n`. The latter holds already at `T₃(421)` since `50000<2^16` and `2^567+16<2^(2^421)`. Use monotonicity up to `T₆(421)`. Keep outer powers symbolic in the kernel.

## Compiled starter

The bytes inside this fence are a tested module. The place-product identity, the primitive height conversion, the variable-coefficient three-term result and their assembly are the substantive remaining work. An intermediate theorem worth preserving in the same file says under `EffectiveSubspace.Statement`, for every `n≥T₆(421)`, every three nonzero integral coefficients of absolute value at most `2^3000` and three nonzero integral bases with weighted power sum zero, the absolute bases are all equal. It must derive the height estimates from the source.

```lean
import Mathlib
import EffectiveSubspace
import FueterPolyaExplicit

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Power
open EffectiveSubspace.Arithmetic.Roth.Subspace
open NumberField Matrix
attribute [local irreducible] EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound

def rows₃ : Fin 4 → Fin 3 → ℚ :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![-1,-1,-1]]

def rows₂ : Fin 3 → Fin 2 → ℚ := ![![1,0], ![0,1], ![-1,-1]]

theorem omit_three (j : Fin 4) :
    (Matrix.of (fun i : Fin 3 => rows₃ (j.succAbove i))).det = 1 ∨
    (Matrix.of (fun i : Fin 3 => rows₃ (j.succAbove i))).det = -1 := by
  fin_cases j <;> norm_num [rows₃, Matrix.det_fin_three, Fin.succAbove, Matrix.of_apply]

theorem omit_two (j : Fin 3) :
    (Matrix.of (fun i : Fin 2 => rows₂ (j.succAbove i))).det = 1 ∨
    (Matrix.of (fun i : Fin 2 => rows₂ (j.succAbove i))).det = -1 := by
  fin_cases j <;> norm_num [rows₂, Matrix.det_fin_two, Fin.succAbove, Matrix.of_apply]


theorem frames₃ (T : Finset (FinitePlace ℚ)) (vI : InfinitePlace ℚ → Fin 4)
    (vF : FinitePlace ℚ → Fin 4) :
    Frames rows₃ T (fun w => (vI w).succAbove) (fun v => (vF v).succAbove) := by
  have hi (j : Fin 4) : LinearIndependent ℚ (fun i : Fin 3 => rows₃ (j.succAbove i)) := by
    apply Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of (fun i => rows₃ (j.succAbove i)))
    rcases omit_three j with h | h <;> rw [h] <;> norm_num
  exact ⟨fun w => hi (vI w), fun v _ => hi (vF v)⟩

theorem frames₂ (T : Finset (FinitePlace ℚ)) (vI : InfinitePlace ℚ → Fin 3)
    (vF : FinitePlace ℚ → Fin 3) :
    Frames rows₂ T (fun w => (vI w).succAbove) (fun v => (vF v).succAbove) := by
  have hi (j : Fin 3) : LinearIndependent ℚ (fun i : Fin 2 => rows₂ (j.succAbove i)) := by
    apply Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of (fun i => rows₂ (j.succAbove i)))
    rcases omit_two j with h | h <;> rw [h] <;> norm_num
  exact ⟨fun w => hi (vI w), fun v _ => hi (vF v)⟩

set_option exponentiation.threshold 768 in
theorem budget_exponents :
    (16 * (3 + 4 + 1)) ^ (3 * 3 + 70) *
        ((1 + 1)^7 * (0 + 1)^6 * (Nat.log 2 ((1+1)*(0+1))+1)^7) = (2 : ℕ)^567 ∧
    (16 * (2 + 3 + 1)) ^ (3 * 2 + 70) *
        ((1 + 1)^7 * (0 + 1)^6 * (Nat.log 2 ((1+1)*(0+1))+1)^7) = (96 : ℕ)^76 * 2^14 := by
  norm_num [Nat.log]

theorem small_normal (h : EffectiveSubspace.Statement)
    (L : Fin 4 → Fin 3 → ℚ) (T : Finset (FinitePlace ℚ))
    (fi : InfinitePlace ℚ → Fin 3 → Fin 4) (ff : FinitePlace ℚ → Fin 3 → Fin 4)
    (x : Fin 3 → ℚ) (hx : x ≠ 0) (hf : Frames L T fi ff) (hh : listHeight L = 0)
    (hb : leftHandSide L T fi ff x ≤ Real.exp (-4 * affineHeight x))
    (ht : (singleBound 3 4 1 0 : ℝ) *
      (1 + Real.log |(discr ℚ : ℝ)| + ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
        < affineHeight x) :
    ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 1024 := by
  obtain ⟨y, hy, ho, hbnd⟩ := h 3 4 0 ℚ L T fi ff (by decide) hf x hx
    (by
      calc
        _ ≤ _ := hb
        _ = _ := by
          congr 1
          norm_num [Module.finrank_self]) (by simpa only [Module.finrank_self, hh, add_zero] using ht)
  norm_num [hh] at hbnd
  exact ⟨y, hy, ho, hbnd⟩

theorem ternary_height_absorption {n s C h : ℝ}
    (hs : 1 ≤ s) (hc : 0 ≤ C) (hh : 1 / 2 ≤ h)
    (hbound : n * h ≤ 3*C + 145 + s*(1 + 3*C + 3*h))
    (hn : 2*(3*C + 145 + s*(1 + 3*C)) + 3*s < n) : False := by
  have hpos : 0 < h := by linarith
  have ha : 0 ≤ 3*C + 145 + s*(1 + 3*C) := by positivity
  nlinarith [mul_lt_mul_of_pos_right hn hpos,
    mul_nonneg ha (sub_nonneg.mpr hh)]

theorem digit_control {a b c d : ℤ}
    (ha : -1 ≤ a ∧ a ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
    (he : a + 3*b = c + 3*d) : a = c ∧ b = d := by omega

theorem integer_to_rational (n : ℕ)
    (h : Function.Injective (fun p : ℤ × ℤ => p.1 ^ n + 3 * p.2 ^ n)) :
    Function.Injective (fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change a^n + 3*b^n = c^n + 3*d^n at he
  let v : Fin 4 → ℚ := ![a,b,c,d]
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) v
  have hmul (i : Fin 4) : ∃ z : ℤ, (z : ℚ) = (m.1 : ℚ) * v i := by
    simpa [IsLocalization.IsInteger, zsmul_eq_mul] using hm i
  obtain ⟨A,hA⟩ := hmul 0
  obtain ⟨B,hB⟩ := hmul 1
  obtain ⟨C,hC⟩ := hmul 2
  obtain ⟨D,hD⟩ := hmul 3
  change (A : ℚ) = (m.1 : ℚ)*a at hA
  change (B : ℚ) = (m.1 : ℚ)*b at hB
  change (C : ℚ) = (m.1 : ℚ)*c at hC
  change (D : ℚ) = (m.1 : ℚ)*d at hD
  have he' : (A : ℚ)^n + 3*(B : ℚ)^n = (C : ℚ)^n + 3*(D : ℚ)^n := by
    rw [hA, hB, hC, hD, mul_pow, mul_pow, mul_pow, mul_pow]
    linear_combination (m.1 : ℚ)^n * he
  have hi : (A,B) = (C,D) := h (by exact_mod_cast he')
  have hnz : (m.1 : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero m
  apply Prod.ext
  · apply mul_left_cancel₀ hnz
    simpa only [← hA, ← hC] using congrArg (fun p : ℤ × ℤ => (p.1 : ℚ)) hi
  · apply mul_left_cancel₀ hnz
    simpa only [← hB, ← hD] using congrArg (fun p : ℤ × ℤ => (p.2 : ℚ)) hi

theorem archive_from_integers
    (h : ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n →
      Function.Injective (fun p : ℤ × ℤ => p.1 ^ n + 3 * p.2 ^ n)) :
    FueterPolyaExplicit.Statement := fun n hn ht => integer_to_rational n (h n hn ht)

end W11Power
#print axioms W11Power.omit_three
#print axioms W11Power.omit_two
#print axioms W11Power.budget_exponents
#print axioms W11Power.small_normal
#print axioms W11Power.ternary_height_absorption
#print axioms W11Power.digit_control
#print axioms W11Power.integer_to_rational
#print axioms W11Power.archive_from_integers
#print axioms W11Power.frames₃
#print axioms W11Power.frames₂
```

## Return

Compile the completed module with the installed `lean`. Replay the emitted module by name with `leanchecker -v`. Use positive heartbeat settings at most 1,600,000 and obtain zero errors and zero warnings. Print the axioms of every exported result. The transitive axiom set of each candidate declaration must be a subset of `{propext, Classical.choice, Quot.sound}`. Exclude admitted proofs, new axioms, unsafe code and the lowercase archive `statement` theorems, also transitively. Retain the live version, compile and replay evidence in a short Lean comment. Return exactly one closed Markdown fence tagged `lean` containing the complete source, with no surrounding text. If the full theorem is still open, label the precise remaining obligation in a comment and deliver only genuinely new, compiled results.
