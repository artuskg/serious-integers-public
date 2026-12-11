# W15R-6P3 · P0 · Lane A · Four archive receivers from one adelic valuation construction

GPT-6 Pro · Live Lean 4.34.1 `5045d005` and Mathlib v4.34.1 `d13f23b7` · Research pin `9854b62144bcb2d032233ff0bdd333c316e7e2d9`. Use the attached original `statements_only.tar`, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Paths below are member basenames under `statements_only/`. The seed at the end is complete.

**Deliver exactly one self-contained Lean source file in one Markdown code block tagged `lean`.** Compile it in the live pinned environment. Import Mathlib and the three unmodified archive modules shown in the seed. Include every new definition, proof, concrete witness, named obstruction and benchmark in that file. Use Lean declaration comments for a short primitive count, the disposition of any open receiver and the two rival predictions. Check the final pasted bytes. A private helper import, prose essay, download or second fence cannot serve as the file.

### What the construction must explain

Construct one model-free adelic seminorm or valuation structure on actual Mathlib fields, differential modules and valuations. Specify the value group or ordered scale, the local unit ball or gauge, its admissible frames, scalar behavior, and exactly what is shared across places. Express each native field's tests using that structure. Prove its laws, including homogeneity and the appropriate triangle inequality if you claim a seminorm. For a frame-indexed valuation construction, give the common valuation law and the derived quantification over frames. Explain any adelic gluing or finite-support hypothesis in the type that uses it. Archimedean mass and a canonical identification of lattices after wild base change are separate mathematical assertions.

Prove these **four** export gates on the full printed receiver domains. Use names `integral_exact`, `logarithmic_exact`, `divisorial_exact`, and `smooth_exact`. Each left side must be an explicit application of the common construction with data calculated from the displayed inputs. Each right side below is fixed. The fresh consumer will supply arbitrary inputs, apply the first three equivalences in both directions, and rewrite the fourth as equality of sets.

| Gate | Right side and obligations |
|---|---|
| Laurent coefficients | `SharpMordellConjecture.Arithmetic.MilnorWood.IsIntegralForm m A η v`. Work in $F(\!(X)\!)$ with the actual subfield closure, derivative, extending valuation rings and the power $m$. Keep zero and $m=0$. |
| Tensor differentials | `SharpMordellConjecture.Arithmetic.SmoothCurve.IsLogarithmic ω v`. The archive asks for one $u$ and an integral scalar at each extending valuation ring. Its standalone definition quantifies over general $K/k$. Retain the order of quantifiers and the exact tensor power. |
| Divisorial frames | `BombieriLangHeights.Arithmetic.DivisorialModels.IsDivisorialForm P m k f`. Retain the chart $b$, its divisorial restriction, a nonzero logarithmic Jacobian, the factor $(P.x\, b)^k$, and the boundary-triggered unit condition on every frame entry. |
| Smooth-place multipliers | Equality of subsets of $L$ with `HeightConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers L R ω`. Derive membership for **every scalar** $c$. Respect the algebra map from $R$, essentially finite type, formal smoothness and the regular lattice of finite sums of differential wedges. |

Count $D-P$ where $D$ is the number of these four receivers recovered exactly and $P$ is the number of independent mathematical primitives introduced. Full success requires $D=4$ and $D-P>0$. Count a supplied unit-ball predicate, independent norm, choice of admissible family, gluing condition or receiver-specific oracle wherever it is hidden, even inside a field, argument or instance. Derived formulas and laws proved from the original field, valuation, derivatives and exterior algebra incur no new primitive. List names and dependencies so the count can be checked. Four fields containing the four answers, case analysis on four labels, four aliases, a free predicate argument, and tautological `Iff.rfl` wrappers earn zero recovered receivers. The seed's two changes of presentation, its negation lemma and its zero multiplier are starting facts.

**Gate A v3.** Use exact archive types or concrete Mathlib objects, including `ValuationSubring`, `WeierstrassCurve.Affine ℚ`, tensors and exterior powers. For every new predicate or structure give same-file `exists_nontrivial_satisfier` and `exists_counterexample_without_key_hyp` companions (namespaces can distinguish them). Exhibit a genuine nonzero instance and a falsifier when an essential hypothesis is removed. An uncoupled abstract transfer record earns helper status only. A presentation, split, expansion, disc product or comparison inequality supplied as a free proof field earns no credit for its construction.

**Try to break the common ball.** The seed proves that the union of the integral multiples of two coordinate axes misses their sum. Test the risk on the literal tensor predicate at $m=2$, $k=\mathbb Q$, $K=\mathbb Q(s,t)$ with the trivial base absolute value and the whole-field valuation ring among the tests. The two pure powers of $d\log s$ and $d\log t$ pass every local test. Apply two independent derivations to the sum and check whether the resulting $2\times2$ matrix can have rank one. If this disproves an additive unit-ball realization on the full domain, prove that obstruction in Lean, then try a common valuation with a derived frame condition. State any restriction to curve function fields at its exact type. The archive also allows an absolute value for which the family of extending rings can be empty. Prove a nonvacuous finite-place specialization. Test descent against $2^3\omega^4$ on $y^2=x^3-2x$, whose base and stable rates at 2 are $5/4$ and $3/4$ in $v(2)=1$ units.

**Rival predictions.** Rival 1 predicts that one intrinsic object for all three pillars can extend this valuation construction with compatible finite modifications and retain a signed power-orbit invariant. Identify a theorem that would force that extra readout, or an indistinguishable pair that defeats your proposed extension. Rival 2 predicts that a model-free arithmetic size construction yields the four comparisons while an analytic Stepanov sign or an absolute-shtuka modification requires extra data. A successful four-receiver file addresses the size prediction alone. An indispensable independent signed primitive cuts a valuation-only realization of Rival 1. A demonstrably forced signed pairing cuts the claimed independence for Rival 2. The mathematical reduction in primitive count and any negative theorem should appear in the code or its declaration comments.

### Test both Weil comparisons on a pointed elliptic curve

Work on the smooth proper completion $E:y^2=x^3-2x$ with infinity $O$, distinguished section $x_n=nP$, $P=(-1,1)$, and fixed $\Delta=\{O\}$ for $nP\ne O$. Thus $g=1$, $\deg\Delta=1$ and $2<2g+\deg\Delta$. The one-pointed elliptic curve with empty $\Delta$ misses this strict gate. The function $f=x^2/2$ has a fourth-order pole at $O$. On the fixed family $E\to\mathrm{Spec}\,\mathbb Q$ with boundary $O$, test the presentation $s=(1,f)$, $r=(1)$, $k=4$ of the fourth power of the log line. Verify the frames off and at $O$, ampleness, the fibre and marked identification in `HasHeight`, and the normalization $w_n=h_{\mathbf P^1}(f(nP))/4$. If your presentation differs, give the actual frame comparison. The seed certifies $f(P)=1/2$, $f(2P)=81/32$ and $f(3P)=1/57122$ in Mathlib's group. It also checks the normalized projective tuple heights $\log(2)/4$, $\log(81)/4$, $\log(57122)/4$. Identifying these numbers with the archive’s $w_n$ requires the presentation and fibre witnesses above. In particular, the third point tests the place 13 as well as 2.

Construct the archive pairs and show that the hypotheses have an inhabitant. Give splitting and expansion data and justify the universal expansion test for each claimed bound. Prove/test **each** restricted target with the same presentation and constants independent of the multiple.

- For `WeilOfDiscs`, exhibit $c_1$ such that for every eligible $n$ and every feasible $h$, $P_n.\mathrm{DiscLe}(h)\Rightarrow w_n\le h+c_1$.
- For `DiscsOfWeil`, exhibit $c_2$ with $P_n.\mathrm{DiscLe}(w_n+c_2)$. In positive genus retain the single auxiliary number field, the all-place marked radius witnesses, finite support and field degrees in `DivisorHeightLe`. A lower bound on an infimum does not construct these witnesses.

Start with two explicit multiples, then seek the uniform result. A finite set always permits enlarging a constant once the heights are known. Give the strongest actual disc estimate if uniformity fails, and label the finite set and remaining quantifier. Cite `SharpMordellConjecture.lean:178-193`, `SharpMordellConjecture.lean:294-295`, `SharpMordellConjecture.lean:332-349`, `SharpMordellConjecture.lean:477-487`, `SharpMordellConjecture.lean:529-550`, `SharpMordellConjecture.lean:557-565`, `SharpMordellConjecture.lean:604-609`, `SharpMordellConjecture.lean:638-651`, and `SharpMordellConjecture.lean:759-764`. An `example` which merely assumes either global comparison tests its type only.

**Pure-Mathematical Filter Rule.** Only a contradiction, explicit counterexample or proved obstruction counts against a mathematical architecture. An unavailable library lemma, time limit or incomplete formalization leaves a target open. If the full result resists proof, return the strongest compiling file, with the precise first open bridge in a Lean comment. Reserve a full-success claim for all four receivers and the orbit comparisons at their stated quantifiers.

### Verbatim archive declarations

`SharpMordellConjecture.lean:91-93`

```text
def IsIntegralForm (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) (v : AbsoluteValue F ℝ) : Prop :=
  ∀ O : ValuationSubring F⸨X⸩, (∀ a, algebraMap F F⸨X⸩ a ∈ O ↔ v a ≤ 1) → ∃ u ∈ Subfield.closure (A : Set F⸨X⸩),
    O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m
```

`SharpMordellConjecture.lean:412-414`

```text
variable {k m} in
def IsLogarithmic (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u : K, ω = c • power k m (u⁻¹ • D k K u)
```

`BombieriLangHeights.lean:156-159`

```text
def IsDivisorialForm (P : Pair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
    ∃ u : Fin P.n → P.K, P.logJacobian u ≠ 0 ∧ f / (P.x b ^ k * P.logJacobian u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)
```

`HeightConjecture.lean:153-162`

```text
def RegularOn (R : Set K) (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • exteriorPower.ιMulti K g fun i => KaehlerDifferential.D L K (f j i)

def IsSmoothPlace (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def smoothMultipliers (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O, IsSmoothPlace L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
    RegularOn L O (algebraMap L K c • ω)}
```

`SharpMordellConjecture.lean:638-651`

```text
def Pair.DiscLe {F : Type} [Field F] [NumberField F] (P : Pair F) (h : ℝ) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] u f (n : ℕ) (α : Fin n → E), P.IsPolynomial u f →
    f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) →
      diffHeight α ≤ finrank ℚ E * h) ∧
  ∀ j I, 0 < P.C.genus → IsExpansion P.x j → P.IsIdeal j I → DivisorHeightLe P.C.genus I (finrank ℚ F * h)

def ForHeights (g n : ℕ) (Q : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → ℝ → Prop) : Prop :=
  ∀ (Φ : PointedFamily) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ),
    IsAmple Φ.π Φ.log → 0 < k → IsPresentation Φ.log s r k → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F]
      (P : Pair F) (w : ℝ), P.C.genus = g → Φ.HasHeight s r k n P w → Q P w c

def WeilOfDiscs : Prop := ∀ g n, 2 < 2 * g + n → ForHeights g n fun P w c => ∀ h, P.DiscLe h → w ≤ h + c

def DiscsOfWeil : Prop := ∀ g n, 2 < 2 * g + n → ForHeights g n fun P w c => P.DiscLe (w + c)
```

### Live verification and output

### Strict Specification Integrity & Formal Verification Rules
1. **Direct Archive Imports ONLY:** Place the exact, byte-for-byte unmodified archived `statements_only/statements_only/*.lean` files into your Lake project and `import` them directly. Do NOT edit a single character of those files, and do NOT re-declare simplified or standalone copies of `Statement` or its definitions.
2. **Zero `sorryAx` & Zero Custom Axioms:** Never reference `Foo.statement` (which is a `sorry` placeholder). Take `h : Foo.Statement` as an explicit hypothesis so `#print axioms` on every exported theorem contains ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
3. **Mandatory Non-Vacuity & Falsifiability Witnesses (for any custom structure/predicate):** If you introduce any custom structure or predicate not already in `statements_only/`, you MUST prove two companion theorems in the same `.lean` file:
   - `exists_nontrivial_satisfier`: exhibits a concrete nontrivial instance satisfying all hypotheses.
   - `exists_counterexample_without_key_hyp`: exhibits a concrete bad instance (e.g., zero/trivial weight, pole-bearing Euler product, nonsmooth partner, non-Hecke ratio) refuting the predicate when the key hypothesis is dropped.
4. **Locked Interface Compliance (when a pre-dispatch `.lean` stub is supplied):** Import and satisfy the locked signature-only stub verbatim without weakening any hypothesis or conclusion.
5. **Individual Downloads ONLY & Zero External Connectors:** Output individual `.lean`, `.setup.json`, and `.md` files only (NO `.zip` bundles), and **NEVER** invoke any GitHub connector, external tool, PR, branch, or remote repository action.

For this run, the quoted artifact rule is satisfied by the single inline Lean source. Use the unmodified declarations from the three archive modules for the fixed interfaces and the printed output gates above. Every substantive result here is unconditional on the archive’s conjectural statements. Use a finite positive heartbeat setting and ordinary kernel proofs. Exclude `sorry`, `admit`, fresh axioms, `native_decide`, unsafe casts, and the archived lowercase `.statement` proofs. On the frozen output run the compiler, `leanchecker -v` on the named module and a fresh importing consumer with exact type ascriptions and concrete positive and negative cases. Audit all stored declarations, including generated/private ones, with `Lean.collectAxioms` and a transitive term walk. Permit only `propext`, `Classical.choice` and `Quot.sound`. The three archival placeholders must register `sorryAx` as positive controls in the inspection environment alone. Put executed checks in a brief Lean comment and mark any unavailable check as unexecuted.

### Compiled starter

Extract the following block as `W15RAdelicSeed.lean`, including its final LF. Source SHA-256 `a1abe8cef3e0d4c263073d59bd5ee1d2e7a9f33a45781bc1b74e067b9f13bccd`. Continue in the same file, or reproduce each retained lemma there.

```lean
import Mathlib
import SharpMordellConjecture
import BombieriLangHeights
import HeightConjecture

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace W15R
open SharpMordellConjecture.Arithmetic
open KaehlerDifferential
open scoped LaurentSeries TensorProduct

/-- Integral multiples of single generators. Closure under addition is a separate question. -/
def unitMultiples {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (O : ValuationSubring K) (S : Set V) : Set V :=
  {x | ∃ t ∈ S, ∃ a : O, (a : K) • t = x}

theorem generator_mem {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (O : ValuationSubring K) {S : Set V} {t : V} (ht : t ∈ S) : t ∈ unitMultiples O S :=
  ⟨t, ht, 1, by simp⟩

theorem exists_nontrivial_satisfier (O : ValuationSubring ℚ) :
    ∃ x : ℚ × ℚ, x ≠ 0 ∧ x ∈ unitMultiples O {((1, 0) : ℚ × ℚ), (0, 1)} := by
  exact ⟨(1, 0), by simp, generator_mem O (by simp)⟩

theorem axes_miss_sum (O : ValuationSubring ℚ) :
    ((1, 1) : ℚ × ℚ) ∉ unitMultiples O {((1, 0) : ℚ × ℚ), (0, 1)} := by
  rintro ⟨t, ht, c, hc⟩
  rcases (Set.mem_insert_iff.mp ht) with h | h
  · subst t
    have := congrArg Prod.snd hc
    simp at this
  · have ht' : t = (0, 1) := h
    subst t
    have := congrArg Prod.fst hc
    simp at this

theorem integral_iff {F : Type} [Field F] (m : ℕ) (A : Subalgebra F F⸨X⸩)
    (η : F⸨X⸩) (v : AbsoluteValue F ℝ) :
    MilnorWood.IsIntegralForm m A η v ↔
      ∀ O : ValuationSubring F⸨X⸩, (∀ a, algebraMap F F⸨X⸩ a ∈ O ↔ v a ≤ 1) →
        η ∈ unitMultiples O ((fun u : F⸨X⸩ => (LaurentSeries.derivative F u / u) ^ m) ''
          (Subfield.closure (A : Set F⸨X⸩) : Set F⸨X⸩)) := by
  constructor
  · intro h O hv
    obtain ⟨u, hu, hb⟩ := h O hv
    rw [← map_pow, O.valuation_le_iff] at hb
    obtain ⟨c, hc⟩ := hb
    exact ⟨_, ⟨u, hu, rfl⟩, c, hc⟩
  · intro h O hv
    obtain ⟨_, ⟨u, hu, rfl⟩, c, hc⟩ := h O hv
    refine ⟨u, hu, ?_⟩
    rw [← map_pow, O.valuation_le_iff]
    exact ⟨c, hc⟩

theorem logarithmic_iff {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)
    (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) :
    SmoothCurve.IsLogarithmic ω v ↔
      ∀ W : ValuationSubring K, (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) →
        ω ∈ unitMultiples W (Set.range fun u : K => SmoothCurve.power k m (u⁻¹ • D k K u)) := by
  constructor
  · intro h W hv
    obtain ⟨c, hc, u, he⟩ := h W hv
    exact ⟨_, ⟨u, rfl⟩, ⟨c, hc⟩, he.symm⟩
  · intro h W hv
    obtain ⟨_, ⟨u, rfl⟩, c, hc⟩ := h W hv
    exact ⟨(c : K), c.property, u, hc.symm⟩

theorem dlog_power {k K : Type} [Field k] [Field K] [Algebra k K]
    (m : ℕ) (u : K) (v : AbsoluteValue k ℝ) :
    SmoothCurve.IsLogarithmic (SmoothCurve.power k m (u⁻¹ • D k K u)) v := by
  intro W _
  exact ⟨1, W.one_mem, u, (one_smul K _).symm⟩

open BombieriLangHeights.Arithmetic.DivisorialModels in
theorem divisorial_neg {P : BombieriLangHeights.AbcStatement.Pair} {m k : ℕ} {f : P.K}
    (hf : IsDivisorialForm P m k f) : IsDivisorialForm P m k (-f) := by
  intro O b hdiv hchart
  obtain ⟨u, hu, hc, hunit⟩ := hf O b hdiv hchart
  exact ⟨u, hu, by simpa only [neg_div] using O.neg_mem _ hc, hunit⟩

open HeightConjecture.Arithmetic.AbelianHeights.Neron in
theorem zero_multiplier {L K : Type} [Field L] [Field K] [Algebra L K] (g : ℕ)
    (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) :
    (0 : L) ∈ smoothMultipliers L R ω := by
  intro O _ _
  refine ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, ?_⟩
  simp

open NumberField Module SmoothCurve in
theorem discLe_mono {F : Type} [Field F] [NumberField F] (p : Pair F)
    {a b : ℝ} (ha : p.DiscLe a) (hab : a ≤ b) : p.DiscLe b := by
  constructor
  · intro E _ _ _ u f n α hp hroots
    exact (ha.1 E u f n α hp hroots).trans (mul_le_mul_of_nonneg_left hab (by positivity))
  · intro j I hg hj hI
    obtain ⟨E, eF, eN, eA, χ, μ, ν, hi, hz, hd, hd', hs, h⟩ := ha.2 j I hg hj hI
    refine ⟨E, eF, eN, eA, χ, μ, ν, hi, hz, hd, hd', hs, h.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (by positivity)) (by positivity)

open WeierstrassCurve.Affine
abbrev E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -2, 0⟩

def P : E.Point := .some (-1) 1 (by norm_num [nonsingular_iff, equation_iff, E])
def Q : E.Point := .some (9/4) (-21/8) (by norm_num [nonsingular_iff, equation_iff, E])

def fValue : E.Point → Option ℚ
  | .zero => none
  | .some x _ _ => some (x^2 / 2)

theorem two_P : (2 : ℕ) • P = Q := by
  rw [two_nsmul, P, Point.add_self_of_Y_ne (W := E) (x₁ := -1) (y₁ := 1) (by norm_num [negY, E])]
  norm_num [Q, Point.some.injEq, addX, addY, negAddY, WeierstrassCurve.Affine.slope, negY, E]

theorem orbit_values :
    fValue P = some (1/2) ∧ fValue (2 • P) = some (81/32) ∧
      fValue (3 • P) = some (1/57122) := by
  rw [show (3 : ℕ) • P = 2 • P + P by rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul],
    two_P]
  rw [Q, P, Point.add_of_X_ne (W := E) (x₁ := 9/4) (x₂ := -1) (by norm_num)]
  norm_num [fValue, addX, addY, negAddY, WeierstrassCurve.Affine.slope, negY, E]

theorem tuple_height (z : ℚ) : Height.logHeight ![(1 : ℚ), z] = Height.logHeight₁ z := by
  rw [← Height.logHeight₁_div_eq_logHeight, one_div, Height.logHeight₁_inv]

theorem orbit_heights :
    (fValue P).map (fun z => Height.logHeight ![(1 : ℚ), z] / 4) = some (Real.log 2 / 4) ∧
    (fValue (2 • P)).map (fun z => Height.logHeight ![(1 : ℚ), z] / 4) = some (Real.log 81 / 4) ∧
    (fValue (3 • P)).map (fun z => Height.logHeight ![(1 : ℚ), z] / 4) = some (Real.log 57122 / 4) := by
  rw [orbit_values.1, orbit_values.2.1, orbit_values.2.2]
  have h₁ : max (1/2 : ℚ).num.natAbs (1/2 : ℚ).den = 2 := by norm_num
  have h₂ : max (81/32 : ℚ).num.natAbs (81/32 : ℚ).den = 81 := by norm_num
  have h₃ : max (1/57122 : ℚ).num.natAbs (1/57122 : ℚ).den = 57122 := by norm_num
  simp only [Option.map_some, tuple_height, Rat.logHeight₁_eq_log_max, h₁, h₂, h₃, Nat.cast_ofNat,
    and_self]

end W15R
```
