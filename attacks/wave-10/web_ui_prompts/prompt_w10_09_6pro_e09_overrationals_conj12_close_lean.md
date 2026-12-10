# W10-09 · Rational ABC to the first two sharp Szpiro bounds

Prove `abcRationals_implies_overRationals_conj1_and_conj2 : Conj12Goal` on live Lean `4.34.1`. Export `oggValues_nonempty : OggGoal` as well. Both exact types and five reusable lemmas are in the seed below. The only conjectural input is the argument of type `AbcInequalityRationals.Statement`. The theorem must cover every nonsingular globally minimal integral equation, including both zero-invariant cases. W10-10 handles the Tamagawa bound separately.

## Input and acceptance

Verify the SHA-256 of the attached `statements_only.tar` **before extraction**. It must equal `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Check the 41 Lean members, treat them as read-only, and build their imports separately from the candidate. Your only project input is this TAR. Use the installed Lean `4.34.1` and Mathlib `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`). Read `AbcInequalityRationals.lean` lines 15–18 and 40–49, and `SzpiroConjectureSharp.lean` lines 39–41, 136–201, 211–212 and 241–247. Earlier campaign modules are unavailable. Every helper the proof uses must come from the imports or your single file.

Use the local `lean` executable directly. No `lake`, `elan`, `curl`, network, external repositories or repo connectors, dependency downloads, or `.zip`. Compile the exact final file with warnings promoted to errors. Require **0 errors, 0 warnings, 0 `sorry`**, no `admit`, custom axioms, native decision axioms, unsafe proof escapes, or disabled checks. All heartbeat settings must be positive, with `maxHeartbeats ≤ 1600000`. Audit the exported endpoint and every claimed lemma with `#print axioms`. Permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Neither archive `.statement` theorem nor any other archive placeholder may enter a proof. The two archive statements have their own immutable placeholder diagnostics. Count diagnostics for the candidate separately.

## 1. Construct an actual Ogg witness

Prove a local theorem for `U : WeierstrassCurve ℤ_[p]`, `U.Δ ≠ 0`, giving an integral `V` and a symbol `κ` with `IsModelOf V (U.baseChange ℚ_[p]) ∧ IsTateForm V κ`. Compose coordinate changes on the left as the algorithm advances. Write `π = p`, `k = ZMod p`, `d = U.Δ.valuation`. An order bound on any coefficient means divisibility by a power of `π`, including for a zero coefficient. Divide only by a power already known to divide, using a DVR witness. Residues can be lifted by casting `ZMod.val` back to the valuation ring. `PadicInt.ker_toZModPow` and `PadicInt.mem_span_pow_iff_le_valuation` connect residues, divisibility and the valuation of a **nonzero** discriminant.

1. A unit discriminant gives `I₀`. If `d > 0` and `π ∤ c₄`, take `I_d`. Otherwise `c₄ = Δ = 0` in `k`. Apply `cuspShift` below and lift its three parameters. The resulting equation has **all five coefficients in `π`**. This supplies the literal `HasCuspAtOrigin` and normalizes the tangent even at 2. At 2 and 3 the seed proves this by kernel reduction over the whole residue field. At larger primes it uses short form in the residue field.
2. In this translated chart, stop at II if `π² ∤ a₆`. Otherwise stop at III if `π³ ∤ b₈`, then at IV if `π³ ∤ b₆`. After all three failures, `b₈ ≡ −a₄² mod π³`, hence `π² ∣ a₄`. Apply `quadraticDouble` to `Y² + (a₃/π)Y − a₆/π²` in `k`. Its discriminant is the reduction of `b₆/π²`. For a lift `T` of the double root, the change `t = πT` gives orders `(1,1,2,2,3)`. Indeed `a₃′ = a₃ + 2t`, `a₆′ = a₆ − a₃t − t²`, `a₄′ = a₄ − a₁t`. These formulas require no division by 2 in `k`.
3. Let `F(X) = X³ + AX² + CX + D` with integral `A = a₂/π, C = a₄/π², D = a₆/π³`. Exactly `cubicDisc V = π⁶ cubicD A C D`. Its reduced discriminant nonzero gives `I₀*`, including when `F` has no root in `k`. Otherwise apply `cubicDouble` to the residues. For a common root `R` of `F,F′`, lift and change `r = πR`. The new normalized coefficients modulo `π` are `A+3R, F′(R), F(R)`. Thus the orders are at least `(1,1,2,3,4)`. If `A+3R ≠ 0` in `k`, this is `HasStarOrders 1`. If it vanishes, the root was triple and the orders are `(1,2,2,3,4)`.
4. In the double-root branch keep the state `HasStarOrders j`, `j ≥ 1`, including the unit `a₂/π`. The following two steps alternate. All unmentioned shift parameters are zero and the scale is one.

   | State | Residual quadratic in `k` | Literal stop and progress on failure |
   |---|---|---|
   | `j = 2m+1`, `h=m+2` | `Y²+(a₃/π^h)Y−a₆/π^(2h)` | Stop at `I_j*` if `π^(j+4) ∤ b₆`. Otherwise the quadratic discriminant vanishes. Lift the double root `T` and set `t=π^hT`. This raises the orders of `a₃,a₆` to `h+1,2h+1` and preserves `π^(h+1) ∣ a₄`. |
   | `j = 2m`, `m≥1` | `(a₂/π)X²+(a₄/π^(m+2))X+a₆/π^(2m+3)` | Stop at `I_j*` if `π^(j+5) ∤ a₄²−4a₂a₆`. Otherwise lift the double root `R` and set `r=π^(m+1)R`. In `a₄′=a₄+2ra₂+3r²` and `a₆′=a₆+ra₄+r²a₂+r³` the leading residues are the derivative and value of this quadratic. The `3r²,r³` errors vanish at the required next digit since `m≥1`. Also `a₃′=a₃+ra₁` and `a₂′=a₂+3r` retain their required orders. |

   Either failed test gives `HasStarOrders (j+1)`. From the **state alone**, the orders of `(b₂,b₄,b₆,b₈)` are at least `(1,⌊(j+5)/2⌋,j+3,j+4)`. Expand the four terms in `Δ` to get `π^(j+6) ∣ Δ`. All inner changes preserve the same nonzero discriminant. Use fuel `d−(j+6)`. At fuel zero another failed test is impossible. This proves finite termination even for large wild discriminant order.
5. In the triple-root branch stop at IV* if `π⁵ ∤ b₆`. Otherwise apply the same vertical quadratic with `h=2` and change `t=π²T`. The orders become `(1,2,3,3,5)`. Stop at III* if `π⁴ ∤ a₄`, then II* if `π⁶ ∤ a₆`. The remaining orders `(1,2,3,4,6)` permit a new integral model by dividing each `aᵢ` by `πⁱ`. The scale is `π` in the fraction field, and the new nonzero discriminant has order exactly `d−12`. This is the **outer** strong induction on `d`. For integer input one may alternatively run the same digit operations with integral lifts and cast via `PadicInt.pow_p_dvd_int_iff`.

Set `f = V.Δ.valuation+1−κ.componentCount` and prove the defining natural-number equality. For `I₀` use `f=0`, for `I_n` with `n>0` use `f=1`. For additive forms the divisibility lower bounds for II, III, IV, `I_j*`, IV*, III*, II* are respectively `2,3,4,j+6,8,9,10`. These hold for **arbitrary literal witnesses**. For the early forms use `π∣b₂,b₄,b₆` at a cusp. With `π²∣a₆` one also has `π²∣b₆,b₈`. For IV use `b₄²=b₂b₆−4b₈` to get `π²∣b₄`. For the starred forms expand with their coefficient orders. Thus an additive witness gives `f≥2`. Apply `Nat.sInf_mem` to the nonempty set. Membership of a particular `f` gives `sInf (oggValues E) ≤ f`. The bad/additive *lower* bounds below apply to **all** its elements.

## 2. Relate the literal conductor to the integer model

Reproduce the following global-to-local argument for nonsingular globally minimal `W`. If `C•W = V` over the fraction field with `V` integral and `v(u)>0`, then `u,r,s,t` are integral. For the three shifts use integrally closedness and successive monic equations. With primed coefficients from `V` these are

- `r⁴−b₄r²−(u⁶b₆′+2b₆)r−(b₈−u⁸b₈′)=0`,
- `s²+a₁s+(u²a₂′−a₂−3r)=0`,
- `t²+(a₃+ra₁)t+u⁶a₆′−a₆−ra₄−r²a₂−r³=0`.

The unit-scale shift by `r,s,t` now has coefficients divisible by `π^i` for `i=1,2,3,4,6`. Match each shift by its integer approximation `.appr 6` modulo `π⁶`. The integer shifted coefficients inherit the same divisibilities. Dividing them by `pⁱ` gives a rationally equivalent integral equation with discriminant `Δ/p¹²`, contradicting `IsGloballyMinimal`. Therefore `v(u)≤0` for **every** integral model. The multipliers `u⁻¹²` for `Δ` and `u⁻⁴` for `c₄` preserve their divisibility by `p`. Bad primes exclude `I₀` in every witness. At a bad prime with `p∣c₄` all `I_n` are excluded. Hence the literal exponent `f_p` is respectively at least 1 or at least 2. At a good prime an identity-change `I₀` witness gives `f_p=0`. Identify the two base-change paths to `ℚ_[p]` by extensionality. Reduce `conductor` to the finite product over `|Δ|.primeFactors` by `finprod_eq_prod_of_mulSupport_subset`. This gives `v_p(N)=f_p` and `N≥1`.

Use `scaledShort` below to obtain the minimality caps with one argument. It works over the **fraction field** even at 2 and 3. The simultaneous divisibilities `48p⁴ ∣ c₄` and `864p⁶ ∣ c₆` in `ℤ_[p]` would produce an integral model with scale `p`, already excluded. In terms of powers of `p` the forbidden thresholds are `(8,11)` at 2, `(5,9)` at 3 and `(4,6)` for `p≥5`. Here `48=2⁴·3` and `864=2⁵·3³`. A zero invariant is divisible by every power. This formulation also covers the exceptional cases.

## 3. Assemble the exact global inequality

Put `x=|c₄|, y=|c₆|, D=|Δ|, X=x³, Y=y², Z=1728D, M=max(X,Y,Z)`. First take `xy≠0`. By `c_relation` one of these three positive naturals is the sum of the other two. `g=gcd(X,Y)=gcd(X,Y,Z)` divides all three. Order their quotients by `g` as `a+b=c`. Any two quotients are coprime and `M=g c`. Write `R=naturalRadical(a*b*c)`. In naturals prove

**`g * R ∣ 36 * x * y * N`.**

For a prime `p` write `α=v_p(x), β=v_p(y), e=min(3α,2β), δ=v_p(D), t=v_p(1728), s=v_p(36)`. The radical exponent `r` is 1 iff `max(3α,2β,t+δ)>e`, else 0. The sole local obligation is `e+r≤α+β+s+f_p`.

- Good `p≥5` has `e=0`. If `α=β=0`, all three quotients are units at `p` and `r=0`. Otherwise `r≤α+β`. Good `p=2,3` have `e≤t=6,3` respectively. Use the cap-6 line of `primeBudgets` with `s=2,f_p=0`. In particular a good wild prime can divide `g`.
- At bad `p∤c₄`, `e=0,r≤1≤f_p`. At bad `p∣c₄` use `f_p≥2`. The forbidden thresholds give `e≤10,21,16` for tame primes, 2 and 3 respectively. The three corresponding `primeBudgets` lines pay for `r`, including the extra two powers in 36 at each wild prime. The proof uses `Nat.factorization_le_iff_dvd` on nonzero naturals. For a concrete regression, `11a1` has `g=64, R=5117046, N=11` and `(36xyN)/(gR)=12`. The prime 31 in `R` is paid for by `x`.

Take `ε=1/(n+6)` over the reals and `K=integerConstant (n+5)`. Identify both namespaces’ `tower` by induction on its height. Applying `habc (n+5)` gives `M≤g K R^(1+ε)≤K(gR)^(1+ε)` since `g≥1`. From `x³,y²≤M` obtain `xy≤M^(5/6)`. Thus `M^((1−5ε)/6)≤K(36N)^(1+ε)`. The exponent is positive for every `n≥0`. Raising to its inverse gives `M≤[K(36N)^(1+ε)]^(6/(1−5ε))=(B/6)^12≤B^12`. Preserve the archive's factor 6 **outside** the root. The conductor comparison used here follows from the finite product above.

If `x=0` then `M=1728D=y²`. If `y=0` then `M=1728D=x³`. At a tame prime dividing the nonzero invariant, `p∣Δ,c₄` and `f_p≥2`. The nonzero `y` has order at most 5 or the nonzero `x` order at most 3, so `v_p(M)≤10≤5f_p` there. At 2 and 3 the uniform bounds on `v_p(M)` are 21 and 16, even at good reduction. Consequently `M ∣ 2²¹3¹⁶ N⁵`. Since `K,N≥1` and `0≤ε<1/5`, `B¹²≥6¹²(36N)⁶=6²⁴N⁶≥2²¹3¹⁶N⁵`. No ABC triple or valuation of zero occurs here.

## 4. Derive the literal height bound

For `X=B¹²`, translate the cubic by `z=x+b₂/12`. Its exact expression is `4z³−c₄z/12−c₆/216`. On the disk `‖z‖≤X^(1/6)` its norm is at most `(883/216) X^(1/2)<5X^(1/2)`. The zero set is finite. In the `Integrable` branch integrate the reciprocal bound almost everywhere over the disk of area `πX^(1/3)`. The nonnegative global integral gives `curveArea≥(2π/5)X^(−1/6)>B⁻²`, hence `faltingsHeightInt W≤log B`. In the other branch `MeasureTheory.integral_undef` and `Real.log_zero` make the literal height zero, and `B≥6`. This route proves the requested height statement without a separate analytic integrability theorem.

## Compiled starting file and return format

The seed runs with the two allowed imports. Extend it with the local witness, the finite-product comparison and the literal endpoint. Retain `#print axioms` for the final theorem as well. For submission, give the measured TAR hash, compiler version, compile exit, warning/error counts, axiom union and exactly which endpoints compiled. End with **exactly one closed Lean code fence** (three backticks followed by `lean`, closed by three backticks), holding the entire standalone module. If a named goal is still open, identify its precise missing lemma outside the fence and include only completed proofs. A theorem assuming Tate witnesses, a weighted radical bound or `Conj12Goal` itself is a conditional result.

```lean
import AbcInequalityRationals
import SzpiroConjectureSharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace W1009

private lemma primeCast_ne {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (h : p ≠ l) :
    (l : ZMod p) ≠ 0 := by
  intro hz
  rcases (Nat.dvd_prime hl).mp ((ZMod.natCast_eq_zero_iff l p).mp hz) with hp | hp
  · exact (Fact.out : p.Prime).ne_one hp
  · exact h hp

theorem quadraticDouble {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (ha : a ≠ 0) (hd : b ^ 2 - 4 * a * c = 0) :
    ∃ z : ZMod p, a * z ^ 2 + b * z + c = 0 ∧ 2 * a * z + b = 0 := by
  by_cases hp : p = 2
  · subst p
    revert a b c
    decide +revert
  have h₂ : (2 : ZMod p) ≠ 0 := primeCast_ne Nat.prime_two hp
  refine ⟨-b / (2 * a), ?_, ?_⟩
  · field_simp [ha, h₂]
    linear_combination -hd
  · field_simp [ha, h₂]
    ring

def cubicD {K : Type*} [CommRing K] (a b c : K) : K :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2

theorem cubicDouble {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (hd : cubicD a b c = 0) :
    ∃ z : ZMod p, z ^ 3 + a * z ^ 2 + b * z + c = 0 ∧
      3 * z ^ 2 + 2 * a * z + b = 0 := by
  by_cases hp : p = 2
  · subst p
    revert a b c
    decide +revert
  by_cases hp' : p = 3
  · subst p
    revert a b c
    decide +revert
  have h₂ : (2 : ZMod p) ≠ 0 := primeCast_ne Nat.prime_two hp
  have h₃ : (3 : ZMod p) ≠ 0 := primeCast_ne Nat.prime_three hp'
  let u := a ^ 2 - 3 * b
  let v := 9 * c - a * b
  let t := 2 * a ^ 3 - 9 * a * b + 27 * c
  unfold cubicD at hd
  by_cases hu : u = 0
  · have ht2 : t ^ 2 = 0 := by
      calc t ^ 2 = t ^ 2 + 27 * (a^2*b^2-4*b^3-4*a^3*c+18*a*b*c-27*c^2) := by rw [hd]; ring
           _ = 4 * u ^ 3 := by dsimp [u,t]; ring
           _ = 0 := by rw [hu]; ring
    have ht : t = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ht2
    refine ⟨-a / 3, ?_, ?_⟩
    · field_simp [h₃]
      dsimp [t] at ht
      linear_combination ht
    · field_simp [h₃]
      dsimp [u] at hu
      linear_combination -hu
  · refine ⟨v / (2 * u), ?_, ?_⟩
    · field_simp [h₂, hu]
      dsimp [v,u]
      linear_combination -t * hd
    · field_simp [h₂, hu]
      dsimp [v,u]
      linear_combination -9 * hd

open WeierstrassCurve in
theorem cuspShift {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    (hc : W.c₄ = 0) (hd : W.Δ = 0) :
    ∃ r s t : ZMod p, let V := (⟨1,r,s,t⟩ : VariableChange (ZMod p)) • W
      V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0 ∧ V.a₄ = 0 ∧ V.a₆ = 0 := by
  by_cases hp : p = 2
  · subst p
    obtain ⟨a,b,c,d,e⟩ := W
    revert a b c d e
    decide +revert
  by_cases hp' : p = 3
  · subst p
    obtain ⟨a,b,c,d,e⟩ := W
    revert a b c d e
    decide +revert
  have h₂ : (2 : ZMod p) ≠ 0 := primeCast_ne Nat.prime_two hp
  have h₃ : (3 : ZMod p) ≠ 0 := primeCast_ne Nat.prime_three hp'
  let := invertibleOfNonzero h₂
  let := invertibleOfNonzero h₃
  let V := W.toShortNF • W
  let : V.IsShortNF := W.toShortNF_spec
  have hcv : V.c₄ = 0 := by
    change (W.toShortNF • W).c₄ = 0
    rw [variableChange_c₄, hc, mul_zero]
  have hdv : V.Δ = 0 := by
    change (W.toShortNF • W).Δ = 0
    rw [variableChange_Δ, hd, mul_zero]
  have ha : V.a₄ = 0 := by
    rw [c₄_of_isShortNF] at hcv
    have hu : (48 : ZMod p) ≠ 0 := by
      convert mul_ne_zero (pow_ne_zero 4 h₂) h₃ using 1
      norm_num
    exact (mul_eq_zero.mp hcv).resolve_left (neg_ne_zero.mpr hu)
  have hb : V.a₆ = 0 := by
    rw [Δ_of_isShortNF, ha] at hdv
    have hu : (16 : ZMod p) ≠ 0 := by
      convert pow_ne_zero 4 h₂ using 1
      norm_num
    have hu' : (27 : ZMod p) ≠ 0 := by
      convert pow_ne_zero 3 h₃ using 1
      norm_num
    have h := (mul_eq_zero.mp hdv).resolve_left (neg_ne_zero.mpr hu)
    simpa [hu'] using h
  have hu : W.toShortNF.u = 1 := by simp [toShortNF, toCharNeTwoNF, VariableChange.mul_def]
  have he : (⟨1, W.toShortNF.r, W.toShortNF.s, W.toShortNF.t⟩ : VariableChange (ZMod p)) =
      W.toShortNF := by
    calc _ = ⟨W.toShortNF.u, W.toShortNF.r, W.toShortNF.s, W.toShortNF.t⟩ := by rw [hu]
         _ = W.toShortNF := rfl
  refine ⟨W.toShortNF.r, W.toShortNF.s, W.toShortNF.t, ?_⟩
  rw [he]
  exact ⟨a₁_of_isShortNF V, a₂_of_isShortNF V, a₃_of_isShortNF V, ha, hb⟩

open WeierstrassCurve in
theorem scaledShort {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (h4 : (48 * (p : ℤ_[p]) ^ 4) ∣ W.c₄)
    (h6 : (864 * (p : ℤ_[p]) ^ 6) ∣ W.c₆) :
    ∃ (V : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p]),
      (C.u : ℚ_[p]) = p ∧ C • W.baseChange ℚ_[p] = V.baseChange ℚ_[p] := by
  obtain ⟨a, ha⟩ := h4
  obtain ⟨b, hb⟩ := h6
  let E := W.baseChange ℚ_[p]
  let U := E.toShortNF • E
  let : U.IsShortNF := E.toShortNF_spec
  have hunit : E.toShortNF.u = 1 := by simp [toShortNF, toCharNeTwoNF, VariableChange.mul_def]
  have hA : U.c₄ = (W.c₄ : ℚ_[p]) := by
    change (E.toShortNF • E).c₄ = _
    rw [variableChange_c₄, hunit]
    simp [E, baseChange]
  have hB : U.c₆ = (W.c₆ : ℚ_[p]) := by
    change (E.toShortNF • E).c₆ = _
    rw [variableChange_c₆, hunit]
    simp [E, baseChange]
  have ha' : (W.c₄ : ℚ_[p]) = 48 * (p : ℚ_[p])^4 * a := by
    rw [ha]
    rfl
  have hb' : (W.c₆ : ℚ_[p]) = 864 * (p : ℚ_[p])^6 * b := by
    rw [hb]
    rfl
  rw [c₄_of_isShortNF] at hA
  rw [c₆_of_isShortNF] at hB
  have ua : U.a₄ = -(p : ℚ_[p])^4 * a := by linear_combination -(hA.trans ha') / 48
  have ub : U.a₆ = -(p : ℚ_[p])^6 * b := by linear_combination -(hB.trans hb') / 864
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let S : VariableChange ℚ_[p] := ⟨Units.mk0 (p : ℚ_[p]) hp, 0, 0, 0⟩
  let V : WeierstrassCurve ℤ_[p] := ⟨0,0,0,-a,-b⟩
  refine ⟨V, S * E.toShortNF, ?_, ?_⟩
  · simp [S, VariableChange.mul_def, hunit]
  · rw [mul_smul]
    change S • U = V.baseChange ℚ_[p]
    ext <;> simp [S, V, baseChange, WeierstrassCurve.map, variableChange_def, ua, ub, hp]

abbrev OggGoal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (U : WeierstrassCurve ℤ_[p]), U.Δ ≠ 0 →
    (SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues
      (U.baseChange ℚ_[p])).Nonempty

abbrev Conj12Goal : Prop :=
  AbcInequalityRationals.Statement →
    ∀ (n : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
      SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W → ∀ B : ℝ,
      B = SzpiroConjectureSharp.Corollaries.sizeRoot (1 / ((n + 5 : ℕ) + 1))
        (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
        (SzpiroConjectureSharp.Corollaries.ConductorCount.conductor (W.baseChange ℚ)) →
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧
        SzpiroConjectureSharp.Corollaries.faltingsHeightInt W ≤ Real.log B

theorem primeBudgets (a b r : ℕ) (hr : r ≤ 1) :
    (min (3*a) (2*b) ≤ 10 → min (3*a) (2*b) + r ≤ a+b+2) ∧
    (min (3*a) (2*b) ≤ 21 → min (3*a) (2*b) + r ≤ a+b+4) ∧
    (min (3*a) (2*b) ≤ 16 → min (3*a) (2*b) + r ≤ a+b+3) ∧
    (min (3*a) (2*b) ≤ 6 → min (3*a) (2*b) + r ≤ a+b+2) := by omega

end W1009
#print axioms W1009.quadraticDouble
#print axioms W1009.cubicDouble
#print axioms W1009.cuspShift
#print axioms W1009.primeBudgets
#print axioms W1009.scaledShort
```
