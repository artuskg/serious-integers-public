import R27Trace70Apply
import R27Refine69

/-! The exact selected consumer and component controls on the original surface. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 IsLocalRing R27Trace70 R27Rank70
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] R27Intersection68.rat
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 240000
namespace Projection71Lock

def Target : Prop :=
  Work R27Transverse67.tails67 fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ e : Divisor Y → ℤ, Balanced e →
      ∃ (T : Divisor Y) (d c : ℕ), 0 < e T ∧ e T = d ∧
        (∃ (a : Fin 2 → FF Y) (b : Fin d → FF Y),
          (∀ i, a i ∈ sections (unitCurve T)) ∧ (∀ i, b i ∈ sections (c • unitCurve T)) ∧
          ∀ p : Fin d → R, (∑ i, b i * MvPolynomial.aeval a (p i)) = 0 → ∀ i, p i = 0) ∧
        ∀ C : Divisor Y, ∃ (E : Divisor Y) (m : ℕ), 0 < e E ∧
          Shift (unitCurve C + unitCurve E) (m • unitCurve T)

theorem exactTarget : Target = ProjectionWork R27Transverse67.tails67 := rfl

def Result : Prop :=
  RankWork R27Transverse67.tails67 ∧ Trace70Lock.Uniform R27Transverse67.tails67 ∧
    (R27Balance69.Geometry R27Transverse67.tails67 →
      R27Composed67.GeometricInput R27Composed67.tails67 → Row27.TVSpec →
      R27Real66.Residual R27Composed67.tails67 → PolynomialValues.Statement)

theorem consumer (h : Target) : Result :=
  let ranks := fromProjection R27Transverse67.tails67 h
  ⟨ranks,Trace70Apply.rankUniform _ ranks,Trace70Apply.rankSelected ranks⟩

/-- A distinct route to the rank conclusion. In particular, it is NOT Target. -/
def PlaneWork : Prop :=
  Work R27Transverse67.tails67 fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ∀ e : Divisor Y → ℤ, Balanced e →
      ∃ T : Divisor Y, e T = 1 ∧ Frame (unitCurve T) 1 0 ∧
        ∀ C : Divisor Y, ∃ (S : Effective Y) (m : ℕ),
          Shift (unitCurve C + S) (m • unitCurve T)

theorem rankConsumer (h : RankWork R27Transverse67.tails67) : Result :=
  ⟨h,Trace70Apply.rankUniform _ h,Trace70Apply.rankSelected h⟩

variable {f : R} {Y : Seat59.Fixed f}

/-- A repeated component is legal for the sum route, and cannot be a prime. -/
theorem multiple (Y : Seat59.Fixed f) :
    ∃ C : Divisor Y, Shift (unitCurve C + (unitCurve C + unitCurve C)) (3 • unitCurve C) ∧
      ¬ ∃ E : Divisor Y, unitCurve C + unitCurve C = unitCurve E := by
  obtain ⟨C,_,_,_⟩ := Balance69Apply.meeting Y
  refine ⟨C,?_,?_⟩
  · rw [show (3 : ℕ) • unitCurve C = unitCurve C + (unitCurve C + unitCurve C) by
      rw [show (3 : ℕ) = 2+1 from rfl,succ_nsmul,two_nsmul,add_assoc]]
    refine ⟨1,one_ne_zero,fun D => ?_⟩
    obtain ⟨a,_,e⟩ := lineGenerator (unitCurve C + (unitCurve C + unitCurve C)) D.val
    rw [lineAt] at e
    exact ⟨a,a,e.symm,e.symm,by rw [one_mul]⟩
  rintro ⟨E,e⟩
  have eq := DFunLike.congr_fun e C
  by_cases h : E = C
  · simp [unitCurve,h] at eq
  simp [unitCurve,h] at eq

/-- An actual pole bound for an arbitrary rational function on the supplied X. -/
theorem bounded (q : FF Y) : ∃ D : Effective Y, q ∈ sections D := by
  let η := genericPoint Y.G.X
  obtain ⟨U,hU,w,hw⟩ := Y.G.X.presheaf.exists_germ_eq (x := η) q
  have fin := finiteCurves (Y := Y) (U : Set Y.G.X)ᶜ U.isOpen.isClosed_compl
    (not_not.mpr hU)
  have ind (C : Divisor Y) : ∃ n : ℕ, (C.val ∈ U → n = 0) ∧
      ∀ t ∈ maximalIdeal (O C.val) ^ n, regularAt C.val (q * atG (Y := Y) C.val t) := by
    by_cases m : C.val ∈ U
    · refine ⟨0,fun _ => rfl,fun t _ => ⟨(Y.G.X.presheaf.germ U _ m).hom w * t,?_⟩⟩
      rw [map_mul,atGerm,hw]
    obtain ⟨a,b,hb,eq⟩ := IsFractionRing.div_surjective (O C.val) q
    have nb := mem_nonZeroDivisors_iff_ne_zero.mp hb
    obtain ⟨n,hn⟩ := orderExists C b nb
    have rel := (div_eq_iff ((map_ne_zero_iff _ (atGinj C.val)).mpr nb)).mp eq
    refine ⟨n,fun h => (m h).elim,fun t ht => ?_⟩
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp (hn.symm ▸ ht : t ∈ Ideal.span {b})
    exact ⟨a*z,by rw [map_mul,rel,map_mul,mul_assoc]⟩
  choose n hn ok using ind
  have sf : (Function.support n).Finite := fin.subset fun C h m => h (hn C m)
  let D := Finsupp.ofSupportFinite n sf
  refine ⟨D,?_⟩
  rw [← one_smul ℕ D,← poles_eq]
  change poleBound D 1 q
  intro C t ht
  rw [one_mul] at ht
  exact ok C t ht

theorem enlarge {A : Effective Y} (B : Effective Y) {a : FF Y} (h : a ∈ sections A) :
    a ∈ sections (A+B) := by
  intro x t ht
  rw [lineAdd] at ht
  exact h x t (Ideal.mul_le_left ht)

/-- The dense split plane provides genuinely independent rational coordinates. -/
theorem plane (Y : Seat59.Fixed f) :
    ∃ (j : R →ₐ[ℚ] FF Y) (D : Effective Y), Function.Injective j ∧
      ∀ i, j (MvPolynomial.X i) ∈ sections D := by
  obtain ⟨l,inj⟩ := R27Refine69.Closed.planeEmbedding (R27Refine69.initial Y)
  let j : R →ₐ[ℚ] FF Y :=
    { l with commutes' := fun c => DFunLike.congr_fun (RingHom.ext_rat
        (l.comp (algebraMap ℚ R)) (algebraMap ℚ (FF Y))) c }
  obtain ⟨A,h⟩ := bounded (Y := Y) (j (MvPolynomial.X 0))
  obtain ⟨B,k⟩ := bounded (Y := Y) (j (MvPolynomial.X 1))
  refine ⟨j,A+B,inj,fun i => ?_⟩
  fin_cases i
  · exact enlarge B h
  rw [add_comm]
  exact enlarge A k

section Quadratic
open MvPolynomial

def doubleMap : R →ₐ[ℚ] R := aeval ![(X 0 : R)^2,X 1]

theorem doubleInj : Function.Injective doubleMap := by
  let e := finSuccEquiv ℚ 1
  let k := Polynomial.expand (MvPolynomial (Fin 1) ℚ) 2
  have eq : e.toRingEquiv.toRingHom.comp doubleMap.toRingHom =
      k.toRingHom.comp e.toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [doubleMap,k,e]
      have h : (finSuccEquiv ℚ 1) (C c) = Polynomial.C (C c) :=
        (finSuccEquiv ℚ 1).commutes c
      rw [h,Polynomial.expand_C]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [doubleMap,k,e,finSuccEquiv_X_zero,Polynomial.expand_X]
    have eq : doubleMap (X (Fin.succ j)) = X (Fin.succ j) := by
      fin_cases j
      simp [doubleMap]
    change e (doubleMap (X (Fin.succ j))) = k (e (X (Fin.succ j)))
    rw [eq]
    simp [k,e,finSuccEquiv_X_succ]
  intro p q h
  apply e.injective
  apply Polynomial.expand_injective (by decide : 0 < 2)
  change (k.toRingHom.comp e.toRingEquiv.toRingHom) p =
    (k.toRingHom.comp e.toRingEquiv.toRingHom) q
  rw [← eq]
  exact congrArg e h

theorem doubleRelation (p q : R)
    (h : doubleMap p + X 0 * doubleMap q = 0) : p = 0 ∧ q = 0 := by
  let flip : R →ₐ[ℚ] R := aeval ![-(X 0 : R),X 1]
  have inv : flip.comp doubleMap = doubleMap := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [doubleMap,flip]
  have k := congrArg flip h
  rw [map_add,map_mul,← AlgHom.comp_apply,← AlgHom.comp_apply flip doubleMap,inv,
    show flip (X 0) = -X 0 by simp [flip],map_zero] at k
  have z : (2 : R) * (X 0 * doubleMap q) = 0 := by linear_combination h - k
  have u := (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by norm_num))).resolve_left
    (MvPolynomial.X_ne_zero _)
  rw [u,mul_zero,add_zero] at h
  exact ⟨doubleInj (h.trans (map_zero _).symm),doubleInj (u.trans (map_zero _).symm)⟩

theorem twoFrame (Y : Seat59.Fixed f) : ∃ H : Effective Y, Frame H 2 1 := by
  obtain ⟨j,D,inj,h⟩ := plane Y
  let a : Fin 2 → FF Y := ![(j (X 0))^2,j (X 1)]
  have eq : (aeval (R := ℚ) a) = j.comp doubleMap := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [doubleMap,a]
  refine ⟨D+D,a,![1,j (X 0)],?_,?_,?_⟩
  · intro i
    fin_cases i
    · change j (X 0) ^ 2 ∈ _
      rw [pow_two]
      exact R27Rank70.product (h 0) (h 0)
    exact enlarge D (h 1)
  · rw [one_smul]
    intro i
    fin_cases i
    · exact fun x t _ => ⟨t,(one_mul _).symm⟩
    exact enlarge D (h 0)
  intro p rel i
  rw [Fin.sum_univ_two,eq] at rel
  change 1 * j (doubleMap (p 0)) + j (X 0) * j (doubleMap (p 1)) = 0 at rel
  rw [one_mul,← map_mul,← map_add,← map_zero j] at rel
  have z := doubleRelation _ _ (inj rel)
  fin_cases i
  · exact z.1
  exact z.2

theorem degreeOne (Y : Seat59.Fixed f) : ∃ D : Effective Y, Frame D 1 0 := by
  obtain ⟨j,D,inj,h⟩ := plane Y
  let a : Fin 2 → FF Y := fun i => j (X i)
  have eq : (aeval (R := ℚ) a) = j := by ext i; simp [a]
  refine ⟨D,a,fun _ => 1,h,fun _ x t _ => ⟨t,(one_mul _).symm⟩,?_⟩
  intro p rel i
  rw [Fin.sum_univ_one,one_mul,eq] at rel
  rw [Subsingleton.elim i 0]
  exact inj (rel.trans (map_zero _).symm)

def Near : Prop :=
  ∀ {f : R} (Y : Seat59.Fixed f), ∃ (D : Effective Y) (a b : Fin 2 → FF Y),
    Function.Injective (aeval (R := ℚ) a) ∧ (∀ i, a i ∈ sections D) ∧
    (∀ i, b i ∈ sections (1 • D)) ∧ (∀ i, b i ≠ 0) ∧
    ∃ p : Fin 2 → R, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ (∑ i, b i * aeval a (p i)) = 0

theorem near : Near := by
  intro f Y
  obtain ⟨j,D,inj,h⟩ := plane Y
  let a : Fin 2 → FF Y := fun i => j (X i)
  have eq : (aeval (R := ℚ) a) = j := by ext i; simp [a]
  refine ⟨D,a,![1,j (X 0)],by rw [eq]; exact inj,h,?_,?_,![X 0,-1],X_ne_zero _,neg_ne_zero.mpr one_ne_zero,?_⟩
  · rw [one_smul]
    intro i
    fin_cases i
    · exact fun x t _ => ⟨t,(one_mul _).symm⟩
    exact h 0
  · intro i
    fin_cases i
    · exact one_ne_zero
    exact (map_ne_zero_iff _ inj).mpr (X_ne_zero _)
  rw [Fin.sum_univ_two,eq]
  simp
end Quadratic

open R27Composed67 (window windowStep)

/-- Actual subspaces, so no ambient finite-dimensionality assumption is required. -/
def WindowRank (H : Effective Y) (n k : ℕ) : Prop :=
  ∃ g : (Fin 2 → window ℚ n) →ₗ[ℚ] ↥(sections ((n+1) • H)),
    Function.Injective g ∧ Module.finrank ℚ g.range = k

theorem windowRank {H : Effective Y} (h : Frame H 2 1) (n : ℕ) :
    WindowRank H n (2 * Module.finrank ℚ (window ℚ n)) := by
  obtain ⟨g,inj⟩ := windowInjection h n
  refine ⟨g,inj,?_⟩
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem zeroWindow : Module.finrank ℚ (window ℚ 0) = 1 := by
  let _ := R27Plane65.diagFinite 0
  let _ := Fintype.ofFinite (R27Plane65.diagonal 0)
  refine (Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℚ (R27Plane65.diagonal 0))).trans ?_
  have uniq (d : R27Plane65.diagonal 0) : d.val = 0 := by
    have h := R27Plane65.diagBound d
    ext i
    have a : d.val 0 = 0 := by omega
    have b : d.val 1 = 0 := by omega
    fin_cases i
    · exact a
    exact b
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨0,by change (0 : Fin 2 →₀ ℕ).sum (fun _ v => v) ≤ 0; simp⟩,fun d => Subtype.ext (uniq d)⟩

def Legal : Prop :=
  ∀ {f : R} (Y : Seat59.Fixed f), ∃ H : Effective Y, Frame H 2 1 ∧ WindowRank H 0 2 ∧
    ∃ k : ℕ, 6 ≤ k ∧ WindowRank H 1 k ∧
      ∀ n : ℕ, ∃ a b : ℕ, WindowRank H n a ∧ WindowRank H (n+1) b ∧ a + 2*(n+2) ≤ b

theorem legal : Legal := by
  intro f Y
  obtain ⟨H,h⟩ := twoFrame Y
  have z := windowRank h 0
  rw [zeroWindow,mul_one] at z
  refine ⟨H,h,z,_,?_,windowRank h 1,fun n => ⟨_,_,windowRank h n,windowRank h (n+1),?_⟩⟩
  · have l := windowStep ℚ 0
    rw [zeroWindow] at l
    change 1 + 2 ≤ Module.finrank ℚ (window ℚ 1) at l
    omega
  have l := windowStep ℚ n
  omega

/-- The relaxed degree-zero frame exists even at the zero function on primes.
    No balance hypothesis is claimed for this deliberately weakened component. -/
theorem strictBoundary (Y : Seat59.Fixed f) :
    ∃ (T : Divisor Y) (e : Divisor Y → ℤ), e T = 0 ∧ 0 ≤ e T ∧
      e T = ((0 : ℕ) : ℤ) ∧ Frame (unitCurve T) 0 0 ∧ ¬ 0 < e T := by
  obtain ⟨T,_,_,_⟩ := Balance69Apply.meeting Y
  exact ⟨T,fun _ => 0,rfl,le_rfl,rfl,⟨fun _ => 0,Fin.elim0,
    fun _ => Submodule.zero_mem _,fun i => Fin.elim0 i,fun _ _ i => Fin.elim0 i⟩,lt_irrefl _⟩

end Projection71Lock
end
