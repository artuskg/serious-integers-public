import R27Transverse67Freeze
import R27Transverse67

noncomputable section
namespace R27Transverse67.Driver
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Classification58 R27Pencil59 R27Fibre60 R27Sector65 R27Sector66
open R27Canonical64
open Polynomial Polynomial.Bivariate
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000

abbrev x : A := MvPolynomial.X 0
abbrev y : A := MvPolynomial.X 1
abbrev u : R := MvPolynomial.X 0
abbrev v : R := MvPolynomial.X 1
abbrev cubic := R27Sector66.Driver.cubic
abbrev D := R27Sector66.Driver.cubicChart

theorem separate : ¬Associated x y := by
  intro a
  have nz := Associated.map (MvPolynomial.eval ![(0:L),1]) a
  have z := nz.ne_zero_iff.mpr (by simp [y])
  exact z (by simp [x])

theorem factorization : level cubic 0 = x^2*y := by
  simp [level,cubic,R27Sector66.Driver.cubic,extend,x,y]

theorem special : doubleSupport cubic (0 : L) 2 1 :=
  ⟨x,y,MvPolynomial.X_prime,MvPolynomial.X_prime,separate,Associated.of_eq
    (by change x^2 * y^1 = level cubic 0; rw [factorization,pow_one])⟩

theorem otherValues (a : L) (ha : a ≠ 0) : Prime (level cubic a) := by
  obtain ⟨b,_,_,_,_,_,_,away⟩ := D.classified
  have e : (0:L) = b := uniqueValue (by decide) (by decide) away special
  exact away _ (e ▸ ha)

def ψ : A →+* Kt[X] :=
  (mapRingHom kinc).comp (equivMvPolynomial L).symm.toRingEquiv.toRingHom

theorem base (p : L[X]) : ψ (pol u p) = C (kinc p) := by
  have e : ψ.comp (pol u) = C.comp kinc := by
    apply Polynomial.ringHom_ext
    · intro a
      change ((equivMvPolynomial L).symm (pol u (C a))).map kinc = _
      simp [pol]
    change ((equivMvPolynomial L).symm (pol u X)).map kinc = _
    simp [pol,u,extend]
  exact DFunLike.congr_fun e p

def H : AffineChart u :=
  ⟨ψ,(Polynomial.map_injective _ (RatFunc.algebraMap_injective L)).comp
    (equivMvPolynomial L).symm.injective,base⟩

theorem generator : H.φ (extend L v) = X := by
  change ((equivMvPolynomial L).symm (extend L v)).map kinc = _
  simp [extend,v]

/- The control passes through the actual normalized components and signed
orders of the second map. The marked polynomial is y and its companion x. -/
open UniqueFactorizationMonoid R27Sector66.LaurentChart
attribute [local instance] R27Sector66.LaurentChart.normPlane

theorem components :
    ∃ i j : Component cubic, Omitted.Double i j ∧ (D.readings.factor i).2 ≠ 0 ∧
      Associated i.val y ∧ Associated j.val x ∧ mult i = 1 ∧ mult j = 2 := by
  have px : Prime x := MvPolynomial.X_prime
  have py : Prime y := MvPolynomial.X_prime
  have fs0 : fs cubic 0 = {normalize x} + {normalize x} + {normalize y} := by
    unfold fs
    rw [factorization,pow_two,normalizedFactors_mul (mul_ne_zero px.ne_zero px.ne_zero) py.ne_zero,
      normalizedFactors_mul px.ne_zero px.ne_zero,normalizedFactors_irreducible px.irreducible,
      normalizedFactors_irreducible py.irreducible]
  have xi : normalize x ∈ fs cubic 0 := by simp [fs0]
  have yi : normalize y ∈ fs cubic 0 := by simp [fs0]
  let i : Component cubic := ⟨_,0,yi⟩
  let j : Component cubic := ⟨_,0,xi⟩
  have iy : Associated i.val y := normalize_associated y
  have jx : Associated j.val x := normalize_associated x
  have n : normalize x ≠ normalize y := fun e => separate
    (jx.symm.trans ((Associated.of_eq e).trans iy))
  have ne : j ≠ i := fun e => n (congrArg Subtype.val e)
  have bi : below i = 0 := (whereOver i _).mp yi
  have bj : below j = 0 := (whereOver j _).mp xi
  have mi : mult i = 1 := by
    rw [mult,bi,fs0]
    simp [i,n,Ne.symm n]
  have mj : mult j = 2 := by
    rw [mult,bj,fs0]
    simp [j,n]
  have moves : (D.readings.factor i).2 ≠ 0 :=
    fun z => ne ((inactive (orders D.readings) i z).2 j (bj.trans bi.symm))
  obtain ⟨k,d⟩ := Omitted.force D i moves
  have same := (d.only j (bj.trans bi.symm)).resolve_left ne
  subst k
  exact ⟨i,j,d,moves,iy,jx,mi,mj⟩

theorem recoverCubic : Recovers (H.φ (extend L v)) := by
  obtain ⟨i,j,d,moves,iy,jx,mi,mj⟩ := components
  have mark : Associated i.val (extend L (v - ((0:ℕ):R))) := by
    simpa [v,y,extend] using iy
  have comp : Associated j.val (extend L u) := by simpa [u,x,extend] using jx
  have eq : cubic = product 0 1 (v - ((0:ℕ):R)) u (mult i) (mult j) := by
    rw [mi,mj]
    simp [product,cubic,R27Sector66.Driver.cubic,u,v,mul_comm]
  exact Transfer.recovery D H d moves mark comp eq _ generator

theorem legal : R27Transverse67.Frozen.Legal :=
  ⟨special,otherValues,(H.companion recoverCubic).1⟩

theorem bothCoordinates : (∃ d : ℚ[X], d ≠ 0 ∧ Generates u v d) ∧ Ruled u :=
  ⟨(H.companion recoverCubic).2,axisRuling ⟨H,_,generator⟩⟩

theorem near : R27Transverse67.Frozen.Near := by
  obtain ⟨a,sq,apart,_,_,σ,sw⟩ := R27Sector66.Driver.genuineSwap
  have ne : a ≠ -a := fun e => apart (Associated.of_eq (congrArg R27Sector66.Driver.ray e))
  have exchange : σ a = -a := by
    have e := congrArg (MvPolynomial.eval ![(0:L),1]) sw
    simpa [R27Sector66.Driver.ray,act] using e
  refine ⟨a,sq,ne,?_,?_,⟨σ,exchange⟩,?_⟩
  · intro b
    rw [← sq_eq_sq_iff_eq_or_eq_neg,sq]
    exact add_eq_zero_iff_eq_neg
  · intro b
    nlinarith [sq_nonneg b]
  intro ord h sum
  have e := h σ
  rw [exchange] at e
  omega

theorem noQuadraticInverse : ¬ Recovers ((X : Kt[X])^2) := by
  intro h
  have e := degreeOne h
  simp at e

theorem typed (tails : Tails) (ams : EmbeddingTheorem) (s : SurfaceWork tails) :
    R27Transverse67.Frozen.Goal tails := R27Transverse67.transverse tails ams s

theorem consumer : R27Transverse67.Frozen.Consumer := by
  intro tails tr other last
  have frontier := assemble tails tr other last
  exact ⟨frontier,fun tv planes =>
    R27Real66.finalApplication tv tails (sectorFromFrontier tails frontier) planes⟩

theorem strongest (ams : EmbeddingTheorem) (s : SurfaceWork tails67)
    (other : R27Transverse67.Frozen.Other tails67)
    (last : R27Transverse67.Frozen.Shear tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual tails67) : PolynomialValues.Statement :=
  (consumer tails67 (typed tails67 ams s) other last).2 tv planes

theorem direct (tv : Row27.TVSpec) (frontier : Frontier tails67)
    (planes : R27Real66.Residual tails67) : PolynomialValues.Statement :=
  R27Real66.finalApplication tv tails67 (sectorFromFrontier tails67 frontier) planes

end R27Transverse67.Driver
end
