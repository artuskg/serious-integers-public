import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace R27Local62
open IsLocalRing Polynomial
open scoped TensorProduct

/-- The fibre is the residue extension, with the action induced by the local map. -/
theorem fibre (K B A : Type) [Field K] [CommRing B] [CommRing A]
    [IsLocalRing B] [IsLocalRing A] [Algebra K B] [Algebra K A] [Algebra B A]
    [IsScalarTower K B A] [IsLocalHom (algebraMap B A)]
    [Algebra.IsSeparable K (ResidueField A)]
    (eq : (maximalIdeal B).map (algebraMap B A) = maximalIdeal A) :
    Algebra.FormallySmooth (ResidueField B) (ResidueField B ⊗[B] A) := by
  let k := ResidueField B
  let L := ResidueField A
  let _ : Algebra k L := (ResidueField.map (algebraMap B A)).toAlgebra
  have : IsScalarTower K k L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply K B (ResidueField B),
      IsScalarTower.algebraMap_apply K A (ResidueField A),
      IsScalarTower.algebraMap_apply K B A]
    exact (ResidueField.map_residue (algebraMap B A) _).symm
  have := Algebra.isSeparable_tower_top_of_isSeparable K k L
  have := Algebra.FormallyEtale.of_isSeparable k L
  let v := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A (maximalIdeal B)
  let e : L ≃+* (k ⊗[B] A) :=
    (Ideal.quotientEquivAlgOfEq B eq.symm).toRingEquiv.trans v.toRingEquiv
  refine Algebra.FormallySmooth.of_equiv (A := L) ({e with commutes' := ?_} : L ≃ₐ[ResidueField B] (ResidueField B ⊗[B] A))
  intro b
  obtain ⟨r,rfl⟩ := residue_surjective b
  change e (ResidueField.map (algebraMap B A) (residue B r)) = _
  rw [ResidueField.map_residue]
  exact v.commutes (Ideal.Quotient.mk _ r)

/-- Lift a parameter via the localized polynomial ring. Its maximal ideal
generates exactly the maximal ideal upstairs, including at nonsplit points. -/
theorem parameter (K A : Type) [Field K] [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] [Algebra.IsSeparable K (ResidueField A)]
    (u : A) (ne : u ≠ 0) (gen : maximalIdeal A = Ideal.span {u}) :
    Algebra.FormallySmooth K A := by
  have m : u ∈ maximalIdeal A := gen.symm ▸ Ideal.subset_span (Set.mem_singleton u)
  have tr : Transcendental K u := fun h => m (h.isIntegral.isUnit ne)
  let g : K[X] →+* A := (aeval u).toRingHom
  let p := (maximalIdeal A).comap g
  have : p.IsPrime := Ideal.comap_isPrime g _
  let B := Localization.AtPrime p
  have good (z : p.primeCompl) : IsUnit (g z.val) := by
    by_contra hu
    exact z.property hu
  let v : B →+* A := IsLocalization.lift good
  let _ : Algebra B A := v.toAlgebra
  have ev (z : K[X]) : algebraMap B A (algebraMap K[X] B z) = g z :=
    IsLocalization.lift_eq good z
  have : IsScalarTower K B A := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply K K[X] B,ev]
    exact ((aeval u : K[X] →ₐ[K] A).commutes x).symm
  have inj : Function.Injective g := transcendental_iff_injective.mp tr
  have : Module.IsTorsionFree B A := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    apply IsLocalization.injective_of_map_algebraMap_zero (M := p.primeCompl)
    intro x hx
    rw [ev] at hx
    rw [inj (hx.trans (map_zero g).symm),map_zero]
  have : Module.Flat B A := inferInstance
  have eq : (maximalIdeal B).map (algebraMap B A) = maximalIdeal A := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p B,Ideal.map_map,
      show (algebraMap B A).comp (algebraMap K[X] B) = g from RingHom.ext ev]
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_
    rw [gen,Ideal.span_singleton_le_iff_mem]
    have e : g X = u := aeval_X _
    exact e ▸ Ideal.mem_map_of_mem g (show X ∈ p from Ideal.mem_comap.mpr (e.symm ▸ m))
  have : IsLocalHom (algebraMap B A) :=
    ((local_hom_TFAE (algebraMap B A)).out 1 3).mpr eq.le
  have := fibre K B A eq
  have eft := Algebra.EssFiniteType.of_comp K B A
  obtain ⟨S,N,ft,loc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra B A).mp eft
  have : Algebra.FinitePresentation B S := (Algebra.FinitePresentation.of_finiteType (R := B) (A := S)).mp ft
  have : Algebra.FormallySmooth B A :=
    Algebra.FormallySmooth.of_formallySmooth_residueField_tensor (P := S) N
  have : Algebra.FormallySmooth K[X] B := Algebra.FormallySmooth.of_isLocalization p.primeCompl
  have := Algebra.FormallySmooth.comp K K[X] B
  exact Algebra.FormallySmooth.comp K B A

theorem regular (K A : Type) [Field K] [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] [Module.Finite K (ResidueField A)]
    [Algebra.IsSeparable K (ResidueField A)] (dim : ringKrullDim A = 1) :
    Algebra.FormallySmooth K A := by
  have d := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans dim
  have r : (maximalIdeal A).spanFinrank = 1 := by exact_mod_cast d
  obtain ⟨⟨u,h⟩,n⟩ := (Submodule.spanFinrank_eq_one_iff _).mp r
  exact parameter K A u (fun e => n (by simp [h,e])) h


/-- The kernel when decreasing the exponent from two to one is square-zero. -/
theorem squareZero (K A : Type) [Field K] [CommRing A] [Algebra K A] (I : Ideal A) :
    RingHom.ker (Ideal.Quotient.factorₐ K
      (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0))).toRingHom ^ 2 = ⊥ := by
  rw [sq (RingHom.ker _),eq_bot_iff,Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hb : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hy
  rw [Ideal.mem_bot,← map_mul,Ideal.Quotient.eq_zero_iff_mem,sq]
  exact Ideal.mul_mem_mul ha hb

/-- Lift the entire residue field, simultaneously over K, to the first neighbourhood. -/
theorem coefficients (K A : Type) [Field K] [CommRing A] [Algebra K A] [IsLocalRing A]
    [Algebra.IsSeparable K (ResidueField A)] :
    let q := Ideal.Quotient.factorₐ K
      (Ideal.pow_le_self (I := maximalIdeal A) (by decide : 2 ≠ 0))
    ∃ s : ResidueField A →ₐ[K] A ⧸ maximalIdeal A ^ 2, q.comp s = AlgHom.id K _ := by
  have := Algebra.FormallyEtale.of_isSeparable K (ResidueField A)
  let h := Ideal.pow_le_self (I := maximalIdeal A) (by decide : 2 ≠ 0)
  let q := Ideal.Quotient.factorₐ K h
  have sur : Function.Surjective q := Ideal.Quotient.factor_surjective h
  have nil : IsNilpotent (RingHom.ker q.toRingHom) := ⟨2,squareZero K A _⟩
  exact ⟨_,Algebra.FormallySmooth.comp_liftOfSurjective (AlgHom.id K (ResidueField A)) q sur nil⟩

/-- In any localized smooth presentation with a finite free differential
module the residue Jacobian is injective on relations modulo the maximal ideal. -/
theorem jacobian (K A : Type) [Field K] [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] [Module.Finite K (ResidueField A)]
    [Algebra.IsSeparable K (ResidueField A)] (dim : ringKrullDim A = 1)
    (S : Type) [CommRing S] [Algebra K S] [Algebra S A] [IsScalarTower K S A]
    [Algebra.FormallySmooth K S] [Module.Free S (KaehlerDifferential K S)]
    [Module.Finite S (KaehlerDifferential K S)] (sur : Function.Surjective (algebraMap S A))
    (fg : (RingHom.ker (algebraMap S A)).FG) :
    Function.Injective (KaehlerDifferential.cotangentComplexBaseChange K A S (ResidueField A)) :=
  (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField S sur fg).mp
    (regular K A dim)

theorem nonrational :
    ∃ (p : Ideal ℚ[X]) (_ : p.IsMaximal), p = Ideal.span {X^2 + C 1} ∧
      let A := Localization.AtPrime p
      Module.finrank ℚ (ResidueField A) = 2 ∧ Algebra.FormallySmooth ℚ A := by
  let q : ℚ[X] := X^2 + C 1
  have irr : Irreducible q := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show q = _ from rfl,natDegree_X_pow_add_C]
      decide
    intro x h
    simp [IsRoot,q] at h
    nlinarith [sq_nonneg x]
  let p := Ideal.span {q}
  have pr : p.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have mx : p.IsMaximal := pr.isMaximal (mt Ideal.span_singleton_eq_bot.mp irr.ne_zero)
  let A := Localization.AtPrime p
  let e : AdjoinRoot q ≃ₐ[ℚ] ResidueField A :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal p A).toRatAlgEquiv
  have rk : Module.finrank ℚ (ResidueField A) = 2 := by
    rw [← e.toLinearEquiv.finrank_eq,(AdjoinRoot.powerBasis irr.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_add_C
  have : Module.Finite ℚ (ResidueField A) := Module.finite_of_finrank_pos (by omega : 0 <
    Module.finrank ℚ (ResidueField A))
  refine ⟨p,mx,rfl,rk,parameter ℚ A (algebraMap ℚ[X] A q) ?_ ?_⟩
  · have inj := IsLocalization.injective A (M := p.primeCompl)
      (show p.primeCompl ≤ nonZeroDivisors ℚ[X] from fun z hz =>
        mem_nonZeroDivisors_of_ne_zero (fun e => hz (e.symm ▸ p.zero_mem)))
    exact fun e => irr.ne_zero (inj (e.trans (map_zero _).symm))
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p A]
    simp [p,Ideal.map_span]

/-- A lift of X across the square-zero thickening would still have
a nonzero square modulo X^4. -/
theorem singular : ¬ Algebra.FormallySmooth ℚ (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])^2}) := by
  let I := Ideal.span {(X : ℚ[X]) ^ 2}
  let h := Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0)
  let q := Ideal.Quotient.factorₐ ℚ h
  intro smooth
  have sur : Function.Surjective q := Ideal.Quotient.factor_surjective h
  have nil : IsNilpotent (RingHom.ker q.toRingHom) := ⟨2,squareZero ℚ _ I⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℚ (ℚ[X] ⧸ I)) q sur nil
  let x := Ideal.Quotient.mk I X
  have z : x^2 = 0 := by
    rw [show x = Ideal.Quotient.mk I X from rfl,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (s x)
  have eq : Ideal.Quotient.mk I a = Ideal.Quotient.mk I X := by
    change q (Ideal.Quotient.mk (I^2) a) = x
    rw [ha]
    exact Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℚ (ℚ[X] ⧸ I)) q sur nil x
  have dv : X^2 ∣ a-X := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  have sq0 : a^2 ∈ I^2 := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_pow,ha,← map_pow,z,map_zero])
  rw [show I = Ideal.span {(X : ℚ[X])^2} from rfl,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at sq0
  obtain ⟨b,hb⟩ := dv
  obtain ⟨c,hc⟩ := sq0
  have ex : a = X * (1 + X * b) := by rw [sub_eq_iff_eq_add.mp hb]; ring
  rw [ex,mul_pow,show ((X : ℚ[X])^2)^2 = X^2 * X^2 from sq _,mul_assoc] at hc
  have u := mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℚ))) hc
  have bad := congrArg (eval (0 : ℚ)) u
  simp at bad

end R27Local62
