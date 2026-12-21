import R27Terminal63Targets

noncomputable section
namespace R27Terminal63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

namespace Degree
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev F : Frame ℚ := std 1
abbrev u : BinaryPolynomial := X 1
abbrev Y : Kxy := inc u
theorem nz : Y ≠ 0 := inc_ne (X_ne_zero _)

def read : BinaryPolynomial →+* Kxy :=
  eval₂Hom (inc.comp C) ![inc (X 0) / Y,Y⁻¹]
def flip (P : BinaryPolynomial) : BinaryPolynomial := F.d (homogeneous P)

theorem atU : read u = Y⁻¹ := by simp [u,read]
theorem fy : F.d (X 1) = 1 := F.unit
theorem fx : F.d (X 0) = X 0 := F.var 0
theorem fz : F.d (X 2) = u := F.var 1
theorem ex : (infinity ℚ).d (X 0) = X 0 := (infinity ℚ).var 0
theorem ey : (infinity ℚ).d (X 1) = u := (infinity ℚ).var 1
theorem ez : (infinity ℚ).d (X 2) = 1 := (infinity ℚ).unit

theorem scaleA (i : Fin 3) :
    inc ((infinity ℚ).d (X i)) = read (F.d (X i)) * Y := by
  fin_cases i
  · erw [ex,fx,read,eval₂Hom_X']
    exact (div_mul_cancel₀ _ nz).symm
  · erw [ey,fy,map_one,one_mul]
  · erw [ez,fz,map_one,atU,inv_mul_cancel₀ nz]

theorem scaleB (i : Fin 3) :
    inc (F.d (X i)) = read ((infinity ℚ).d (X i)) * Y := by
  fin_cases i
  · erw [ex,fx,read,eval₂Hom_X']
    exact (div_mul_cancel₀ _ nz).symm
  · erw [ey,fy,map_one,atU,inv_mul_cancel₀ nz]
  · erw [ez,fz,map_one,one_mul]

theorem norm (P : BinaryPolynomial) :
    inc P = read (flip P) * Y ^ P.totalDegree := by
  have e := rescale (inc.comp (infinity ℚ).d) (read.comp F.d) Y
    (fun r => DFunLike.congr_fun
      (RingHom.ext_rat ((inc.comp (infinity ℚ).d).comp C) ((read.comp F.d).comp C)) r)
    scaleA (homogeneous_degree P)
  simpa only [RingHom.comp_apply,planeRead,flip] using e

theorem back (P : BinaryPolynomial) :
    inc (flip P) = read P * Y ^ P.totalDegree := by
  have e := rescale (inc.comp F.d) (read.comp (infinity ℚ).d) Y
    (fun r => DFunLike.congr_fun
      (RingHom.ext_rat ((inc.comp F.d).comp C) ((read.comp (infinity ℚ).d).comp C)) r)
    scaleB (homogeneous_degree P)
  simpa only [RingHom.comp_apply,planeRead,flip] using e

theorem inject : Function.Injective read := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P h
  have z := back P
  rw [h,zero_mul] at z
  have z' : flip P = 0 := (IsFractionRing.injective _ _) (z.trans (map_zero inc).symm)
  apply IsFractionRing.injective BinaryPolynomial Kxy
  rw [norm,z',map_zero,zero_mul,map_zero]

theorem flipped {P : BinaryPolynomial} (h : P ≠ 0) : flip P ≠ 0 := by
  intro e
  apply inc_ne h
  rw [norm,e,map_zero,zero_mul]

theorem regularRead (P : BinaryPolynomial) : read P ∈ Old.line.R := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [read,eval₂Hom_C,RingHom.comp_apply]
    by_cases h : r = 0
    · rw [h,map_zero,map_zero]; exact Old.line.R.zero_mem
    rw [Old.line.regular,Old.line.constant r h]
    exact .inr le_rfl
  | add P Q hp hq => rw [map_add]; exact Old.line.R.add_mem hp hq
  | mul_X P i hp =>
    rw [map_mul]
    apply Old.line.R.mul_mem hp
    fin_cases i
    · rw [read,eval₂Hom_X']
      change inc (X 0) / Y ∈ Old.line.R
      rw [Old.line.quotient (inc_ne (X_ne_zero _)) nz]
      change Old.v (inc (X 1)) ≤ Old.v (inc (X 0))
      rw [Old.polynomial _ (X_ne_zero _),Old.polynomial _ (X_ne_zero _),
        totalDegree_X,totalDegree_X]
    · change read u ∈ Old.line.R
      rw [atU,← one_div,Old.line.quotient one_ne_zero nz,Old.line.one]
      change Old.v (inc (X 1)) ≤ 0
      rw [Old.polynomial _ (X_ne_zero _),totalDegree_X]
      norm_num

theorem noDrop {P : BinaryPolynomial} (h : ¬ u ∣ P) :
    P.totalDegree ≤ (flip P).totalDegree := by
  by_contra! lt
  let n := P.totalDegree - (flip P).totalDegree
  have pos : 0 < n := Nat.sub_pos_of_lt lt
  have e : P = flip (flip P) * u ^ n := by
    apply inject
    apply mul_right_cancel₀ (pow_ne_zero P.totalDegree nz)
    rw [← back,norm (flip P),map_mul,map_pow,atU]
    have ep : Y ^ P.totalDegree = Y^n * Y^(flip P).totalDegree := by
      rw [← pow_add,Nat.sub_add_cancel lt.le]
    rw [ep,← mul_assoc, mul_assoc (read _),← mul_pow, inv_mul_cancel₀ nz,one_pow,mul_one]
  apply h
  rw [e]
  exact dvd_mul_of_dvd_right (dvd_pow_self u pos.ne') _

def p : PrimeSpectrum BinaryPolynomial :=
  ⟨Ideal.span {u},(Ideal.span_singleton_prime (X_ne_zero _)).mpr X_prime⟩

theorem denom {P : BinaryPolynomial} (h : P ∉ p.asIdeal) : (read P)⁻¹ ∈ Old.line.R := by
  have hp : P ≠ 0 := fun e => h (e.symm ▸ p.asIdeal.zero_mem)
  have le := noDrop (mt Ideal.mem_span_singleton.mpr h)
  have e := (eq_div_iff (pow_ne_zero P.totalDegree nz)).mpr (back P).symm
  rw [e,inv_div,Old.line.quotient (pow_ne_zero _ nz) (inc_ne (flipped hp)),
    Old.line.power nz]
  change Old.v (inc (flip P)) ≤ _ * Old.v (inc (X 1))
  rw [Old.polynomial _ (flipped hp),Old.polynomial _ (X_ne_zero _),totalDegree_X]
  push_cast
  linarith

abbrev A := Localization.AtPrime p.asIdeal
abbrev j := algebraMap BinaryPolynomial A
theorem units (s : p.asIdeal.primeCompl) : IsUnit (read s.val) :=
  isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ inject).mpr
    (fun e => s.property (e.symm ▸ p.asIdeal.zero_mem)))

def evalLocal : A →+* Kxy := IsLocalization.lift units
theorem evalJ (P : BinaryPolynomial) : evalLocal (j P) = read P :=
  IsLocalization.lift_eq units _
theorem faithful : Function.Injective evalLocal := by
  apply IsLocalization.injective_of_map_algebraMap_zero (M := p.asIdeal.primeCompl)
  intro P h
  rw [show P = 0 from inject (((evalJ P).symm.trans h).trans (map_zero read).symm),map_zero]

theorem inside (x : A) : evalLocal x ∈ Old.line.R := by
  obtain ⟨⟨P,s⟩,e⟩ := IsLocalization.surj p.asIdeal.primeCompl x
  have t : evalLocal x * read s.val = read P := by
    rw [← evalJ,← map_mul]
    exact (congrArg evalLocal e).trans (evalJ _)
  rw [(eq_div_iff (units s).ne_zero).mpr t]
  rw [div_eq_mul_inv]
  exact Old.line.R.mul_mem (regularRead _) (denom s.property)

theorem outside {P : BinaryPolynomial} (h : P ≠ 0) : flip P ∉ p.asIdeal := by
  intro mem
  obtain ⟨Q,e⟩ := Ideal.mem_span_singleton.mp mem
  have q : Q ≠ 0 := fun eq => flipped h (e.trans (by rw [eq,mul_zero]))
  have ne := (map_ne_zero_iff read inject).mpr q
  have vY : Old.line.v Y = -1 := by
    change Old.v (inc (X 1)) = _
    rw [Old.polynomial _ (X_ne_zero _),totalDegree_X]
    simp
  have iv : Old.line.v Y⁻¹ = 1 := by
    have := Old.line.product (inv_ne_zero nz) nz
    rw [inv_mul_cancel₀ nz,Old.line.one,vY] at this
    omega
  have hv := ((Old.line.regular _).mp (regularRead Q)).resolve_left ne
  have d := congrArg Old.line.v (norm P)
  rw [Old.line.product ((map_ne_zero_iff _ inject).mpr (flipped h)) (pow_ne_zero _ nz),
    Old.line.power nz,vY,e,map_mul,atU,Old.line.product (inv_ne_zero nz) ne,iv] at d
  have pv : Old.line.v (inc P) = -(P.totalDegree : ℤ) := Old.polynomial P h
  rw [pv] at d
  linarith

theorem onto (x : Kxy) (hx : x ∈ Old.line.R) : ∃ a, evalLocal a = x := by
  by_cases h : x = 0
  · exact ⟨0,(map_zero _).trans h.symm⟩
  obtain ⟨P,Q,hp,hq,rfl⟩ := Old.repr x h
  rw [Old.line.quotient (inc_ne hp) (inc_ne hq)] at hx
  change Old.v (inc Q) ≤ Old.v (inc P) at hx
  rw [Old.polynomial _ hq,Old.polynomial _ hp] at hx
  have le : P.totalDegree ≤ Q.totalDegree := by omega
  obtain ⟨v,hv⟩ := IsLocalization.map_units A
    (⟨flip Q,outside hq⟩ : p.asIdeal.primeCompl)
  change (v : A) = j (flip Q) at hv
  let k := Q.totalDegree - P.totalDegree
  refine ⟨j (flip P) * j u ^ k * ↑v⁻¹,?_⟩
  apply (eq_div_iff (inc_ne hq)).mpr
  rw [norm Q,norm P,← evalJ (flip Q),← hv,map_mul,map_mul,map_pow,evalJ,evalJ,atU,
    ← mul_assoc,mul_assoc _ (evalLocal ↑v⁻¹),← map_mul,Units.inv_mul,map_one,mul_one]
  have eq : Y ^ Q.totalDegree = Y^k * Y^P.totalDegree := by
    rw [← pow_add,Nat.sub_add_cancel le]
  rw [eq,← mul_assoc,mul_assoc (read _),← mul_pow,inv_mul_cancel₀ nz,one_pow,mul_one]

def equiv : A ≃+* Old.line.R :=
  RingEquiv.ofBijective (evalLocal.codRestrict Old.line.R inside)
    ⟨fun _ _ h => faithful (congrArg Subtype.val h),fun x => by
      obtain ⟨a,ha⟩ := onto x.val x.property
      exact ⟨a,Subtype.ext ha⟩⟩

end Degree
end R27Terminal63


end

noncomputable section
namespace R27Terminal63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

namespace Degree
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
def old : model.X := F.embed p

theorem nonclosed : ¬ IsClosed ({old} : Set model.X) := by
  intro h
  have hc := h.preimage F.embed.continuous
  have e : F.embed ⁻¹' ({old} : Set model.X) = ({p} : Set (sp BinaryPolynomial)) := by
    ext z
    exact F.embed.isOpenEmbedding.injective.eq_iff
  rw [e] at hc
  have mx := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hc
  let K := RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ))
  have prime : K.IsPrime := RingHom.ker_isPrime _
  have le : p.asIdeal ≤ K := by
    change Ideal.span {u} ≤ K
    rw [Ideal.span_singleton_le_iff_mem]
    rw [RingHom.mem_ker,u,eval_X]
    rfl
  have eq := mx.eq_of_le prime.ne_top le
  have x : X 0 ∈ p.asIdeal := by
    rw [eq,RingHom.mem_ker,eval_X]
    rfl
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp x
  have t := congrArg (MvPolynomial.eval ![(1 : ℚ),0]) hz
  simp [u] at t

theorem atInfinity : old ∉ Set.range model.base.ι := by
  rw [actualOpen]
  intro h
  have hm : F.embed p ∈ Zchart := by
    change F.embed p ∈ (std (R := ℚ) 2).embed.opensRange at h
    rwa [Frame.range] at h
  have hU : F.embed p ∈ (patch F.embed).val := by
    rw [show (patch F.embed).val = F.embed.opensRange from F.embed.image_top_eq_opensRange]
    exact Scheme.Hom.mem_opensRange.mpr ⟨p,rfl⟩
  rw [zOpen F _ hU,restriction _ _ _ hU] at hm
  obtain ⟨y,hy,ne⟩ := hm
  obtain rfl := F.embed.isOpenEmbedding.injective hy
  rw [fz] at ne
  exact ne (Ideal.subset_span (Set.mem_singleton _))

/-- The transition uses the actual Y-chart at its generic boundary prime. -/
def baseLocal : O old ≃+* Old.line.R := (localEquiv F.embed p).trans equiv

theorem coordinate (P : BinaryPolynomial) (h : F.embed p ∈ (patch F.embed).val) :
    (baseLocal ((model.X.presheaf.germ (patch F.embed).val old h).hom
      (onPatch F.embed P))).val = read P := by
  change evalLocal (localEquiv F.embed p _) = _
  erw [compat F.embed p h P]
  exact evalJ _

theorem uniformizer : Old.line.v (read u) = 1 := by
  have h := Old.line.product (inv_ne_zero nz) nz
  have hY : Old.line.v Y = -1 := by
    change Old.v (inc (X 1)) = _
    rw [Old.polynomial _ (X_ne_zero _),totalDegree_X]
    simp
  rw [inv_mul_cancel₀ nz,Old.line.one,hY] at h
  rw [atU]
  omega

end Degree

variable {f : BinaryPolynomial}
structure Trace (y : State f) where
  map : y.G.X ⟶ model.X
  plane : y.G.base.ι ≫ map = model.base.ι
  pt : y.G.X
  onOld : map pt = Degree.old
  iso : IsIso (map.stalkMap pt)
  nonclosed : ¬ IsClosed ({pt} : Set y.G.X)

namespace Trace
variable {x y : State f}

def startTrace (f : BinaryPolynomial) (hn : 0 < f.totalDegree) :
    Trace (projective61 f hn).1 where
  map := 𝟙 model.X
  plane := Category.comp_id _
  pt := Degree.old
  onOld := rfl
  iso := by
    change IsIso ((𝟙 model.X : model.X ⟶ model.X).stalkMap Degree.old)
    rw [Scheme.Hom.stalkMap_id]
    exact (Iso.refl (model.X.presheaf.stalk Degree.old)).isIso_hom
  nonclosed := Degree.nonclosed

theorem outside (t : Trace y) : t.pt ∉ Set.range y.G.base.ι := by
  rintro ⟨q,h⟩
  apply Degree.atInfinity
  refine ⟨q,?_⟩
  erw [← t.plane,Scheme.Hom.comp_apply,h,t.onOld]

theorem inDivisor (t : Trace y) (r : ℕ) :
    t.pt ∈ (Seat59.divisor y.G.base f r).support := by
  change t.pt ∈ ((Seat59.divisor y.G.base f r).support : Set y.G.base.X)
  rw [Seat59.support]
  rintro ⟨q,_,hq⟩
  exact t.outside ⟨q,hq⟩

theorem advance (t : Trace x) (a : Centre x) (m : Modification a y) :
    ∃ s : Trace y, s.map = m.g ≫ t.map ∧ m.g s.pt = t.pt ∧ IsIso (m.g.stalkMap s.pt) := by
  have ne : t.pt ≠ a.pt := fun h => t.nonclosed (h.symm ▸ x.closed a.pt a.mem)
  obtain ⟨z,hz,_⟩ := Successor.offPoint a m t.pt ne
  have ig := Successor.offIso a m z (hz ▸ ne)
  have it : IsIso (t.map.stalkMap (m.g z)) := by rw [hz]; exact t.iso
  have im : IsIso ((m.g ≫ t.map).stalkMap z) := by
    rw [Scheme.Hom.stalkMap_comp]
    exact ((@asIso _ _ _ _ (t.map.stalkMap (m.g z)) it) ≪≫
      (@asIso _ _ _ _ (m.g.stalkMap z) ig)).isIso_hom
  have nc : ¬ IsClosed ({z} : Set y.G.X) := by
    have := x.G.proper
    have : IsProper (m.g ≫ x.G.π) := m.ground.symm ▸ y.G.proper
    have := IsProper.of_comp m.g x.G.π
    intro h
    apply t.nonclosed
    simpa only [Set.image_singleton,hz] using m.g.isClosedMap _ h
  refine ⟨⟨m.g ≫ t.map,?_,z,?_,im,nc⟩,rfl,hz,ig⟩
  · erw [← Category.assoc,m.plane,t.plane]
  · rw [Scheme.Hom.comp_apply,hz,t.onOld]

theorem history (hn : 0 < f.totalDegree) (h : Successor.valid f hn y) : Nonempty (Trace y) := by
  unfold Successor.valid at h
  induction h with
  | refl => exact ⟨startTrace f hn⟩
  | tail _ last ih =>
    obtain ⟨_,_,a,m,_⟩ := last
    obtain ⟨t⟩ := ih
    obtain ⟨s,_⟩ := advance t a m
    exact ⟨s⟩

def oldLocal (w : model.X) (h : w = Degree.old) : O w ≃+* Old.line.R :=
  h.symm ▸ Degree.baseLocal

def fromBase (t : Trace y) : O (t.map t.pt) ≃+* O t.pt :=
  (@asIso _ _ _ _ (t.map.stalkMap t.pt) t.iso).commRingCatIsoToRingEquiv

def valuation (t : Trace y) : O t.pt ≃+* Old.line.R :=
  t.fromBase.symm.trans (oldLocal _ t.onOld)

theorem transport (t : Trace y) (b : O (t.map t.pt)) :
    t.valuation ((t.map.stalkMap t.pt).hom b) = oldLocal _ t.onOld b := by
  change oldLocal _ t.onOld (t.fromBase.symm (t.fromBase b)) = _
  rw [RingEquiv.symm_apply_apply]

theorem regularIff (t : Trace y) (z : Kxy) :
    (∃ b, (t.valuation b).val = z) ↔ z = 0 ∨ 0 ≤ Old.line.v z := by
  rw [← Old.line.regular]
  constructor
  · rintro ⟨b,rfl⟩; exact (t.valuation b).property
  intro h
  obtain ⟨b,hb⟩ := t.valuation.surjective ⟨z,h⟩
  exact ⟨b,congrArg Subtype.val hb⟩

theorem pole (t : Trace y) (P : BinaryPolynomial) (hp : P ≠ 0) :
    Old.line.v (inc P) = -(P.totalDegree : ℤ) ∧
    ((∃ b, (t.valuation b).val = inc P) ↔ P.totalDegree = 0) := by
  have h : Old.line.v (inc P) = -(P.totalDegree : ℤ) := Old.polynomial P hp
  rw [t.regularIff,h,or_iff_right (inc_ne hp)]
  exact ⟨rfl,by omega⟩

end Trace
end R27Terminal63

end

noncomputable section
namespace R27Terminal63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

open R27Smooth62
open TopologicalSpace
variable {f : BinaryPolynomial} (y : State f)

abbrev target := R27Line62.line

def morphism (hy : free y) : y.G.X ⟶ target.T := (glue y target hy).choose

theorem chart (hy : free y) (i : Bool) (x : y.G.X) :
    (∃ e : stalk y.L x ≃ₗ[O x] O x, IsUnit (e (val y x (!i)))) ↔
    ∃ a : R27Smooth62.Patch y, x ∈ a.U ∧ a.i = i ∧
      a.U.ι ≫ morphism y hy = a.U.toSpecΓ ≫ spMap (poly y a) ≫ target.chart i := by
  constructor
  · rintro ⟨e,⟨v,hv⟩⟩
    have r : Eqn y x i (e (val y x i) * ↑v⁻¹) := by
      apply e.injective
      rw [map_smul,smul_eq_mul,← hv,mul_assoc,Units.inv_mul,mul_one]
    obtain ⟨a,ha,hi⟩ := spread y x i _ r
    refine ⟨a,ha,hi,?_⟩
    rw [← hi]
    exact (glue y target hy).choose_spec a
  rintro ⟨a,hx,rfl,_⟩
  exact denominator y hy x a.i (a.eqn x hx)

theorem actual (hy : free y) :
    Glued y target (morphism y hy) ∧ Reads y target (𝟙 _) (morphism y hy) ∧
    y.G.base.ι ≫ morphism y hy =
      spMap (R27Classification58.atBase f) ≫ target.chart false ∧
    IsProper (morphism y hy) ∧ ∀ g, Glued y target g → g = morphism y hy := by
  have a : Glued y target (morphism y hy) := (glue y target hy).choose_spec
  have b := globalReads y target hy a
  have := y.G.integral
  have := target.sep
  have e : morphism y hy ≫ target.π = y.G.π := ratUnique _ _
  have : IsProper (morphism y hy ≫ target.π) := e.symm ▸ y.G.proper
  exact ⟨a,b,agree y target hy a,IsProper.of_comp _ target.π,
    fun _ hg => uniqueMap y target hy (globalReads y target hy hg) b⟩

open Polynomial in
def level (r : ℕ) : target.T :=
  target.chart false (⟨RingHom.ker (evalRingHom (r : ℚ)),RingHom.ker_isPrime _⟩ :
    PrimeSpectrum ℚ[X])

open Polynomial in
theorem level_injective : Function.Injective level := by
  intro r s e
  have := target.op false
  have he : RingHom.ker (evalRingHom (r : ℚ)) = RingHom.ker (evalRingHom (s : ℚ)) :=
    congrArg PrimeSpectrum.asIdeal ((target.chart false).isOpenEmbedding.injective e)
  have mem : X - C (r : ℚ) ∈ RingHom.ker (evalRingHom (s : ℚ)) := by
    rw [← he,RingHom.mem_ker]; simp
  rw [RingHom.mem_ker] at mem
  simpa using (sub_eq_zero.mp (show (s : ℚ) - r = 0 by simpa using mem)).symm

def infinitySet : Set y.G.X := (Set.range y.G.base.ι)ᶜ
theorem closedInfinity : IsClosed (infinitySet y) := by
  have := y.G.base.openPlane
  exact y.G.base.ι.isOpenEmbedding.isOpen_range.isClosed_compl


open Polynomial R27Classification58 in
theorem planeLevel (hy : free y) (r : ℕ) (q : PrimeSpectrum BinaryPolynomial) :
    morphism y hy (y.G.base.ι q) = level r ↔ f - r ∈ q.asIdeal := by
  have := target.op false
  erw [← Scheme.Hom.comp_apply,(actual y hy).2.2.1,Scheme.Hom.comp_apply,level,
    (target.chart false).isOpenEmbedding.injective.eq_iff]
  change PrimeSpectrum.comap (atBase f) q = _ ↔ _
  constructor
  · intro he
    have mem : X - (r : ℚ[X]) ∈ (PrimeSpectrum.comap (atBase f) q).asIdeal := by
      rw [he]
      change _ ∈ RingHom.ker _
      rw [RingHom.mem_ker]; simp
    change atBase f (X - (r : ℚ[X])) ∈ q.asIdeal at mem
    simpa only [map_sub,map_natCast,atBase,coe_eval₂RingHom,eval₂_X] using mem
  intro mem
  let a := Ideal.Quotient.mk q.asIdeal
  let c := a.comp (MvPolynomial.C : ℚ →+* BinaryPolynomial)
  have hf : a f = (r : BinaryPolynomial ⧸ q.asIdeal) :=
    (Ideal.Quotient.eq.mpr mem).trans (map_natCast a _)
  have ev : a.comp (atBase f) = c.comp (evalRingHom (r : ℚ)) := by
    apply Polynomial.ringHom_ext
    · intro b
      simp [c,atBase]
    simp [atBase,c,hf]
  apply PrimeSpectrum.ext
  ext b
  change atBase f b ∈ q.asIdeal ↔ evalRingHom (r : ℚ) b = 0
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change (a.comp (atBase f)) b = 0 ↔ _
  rw [ev,RingHom.comp_apply,map_eq_zero_iff _ c.injective]

theorem divisorSupport (hy : free y) (r : ℕ) :
    ((Seat59.divisor y.G.base f r).support : Set y.G.base.X) =
      infinitySet y ∪ (morphism y hy) ⁻¹' {level r} := by
  ext x
  by_cases h : x ∈ Set.range y.G.base.ι
  · obtain ⟨q,rfl⟩ := h
    have hq : y.G.base.ι q ∉ infinitySet y := fun e => e ⟨q,rfl⟩
    exact (Seat59.traceIff _ _ _ q).trans ((planeLevel y hy r q).symm.trans
      (or_iff_right hq).symm)
  have hx : x ∈ (Seat59.divisor y.G.base f r).support := by
    change x ∈ ((Seat59.divisor y.G.base f r).support : Set y.G.base.X)
    rw [Seat59.support]
    rintro ⟨q,_,hq⟩
    exact h ⟨q,hq⟩
  exact iff_of_true hx (Or.inl h)

theorem exactDivisor (hy : free y) (r : ℕ) :
    Seat59.divisor y.G.base f r =
      vanishing (infinitySet y ∪ (morphism y hy) ⁻¹' {level r}) := by
  erw [← divisorSupport y hy r,vanishing]
  have eq : TopologicalSpace.Closeds.closure
      ((Seat59.divisor y.G.base f r).support : Set y.G.base.X) =
      (Seat59.divisor y.G.base f r).support := by
    apply SetLike.coe_injective
    rw [TopologicalSpace.Closeds.coe_closure,
      (Seat59.divisor y.G.base f r).support.isClosed.closure_eq]
  erw [eq,Scheme.IdealSheafData.vanishingIdeal_support,Seat59.reduced]

abbrev Branch := ↥(irreducibleComponents ↥(infinitySet y))
def locus (i : Branch y) : Set y.G.X := Subtype.val '' i.val
theorem branchFinite : Finite (Branch y) := by
  have := y.G.proper
  have := QuasiCompact.compactSpace_of_compactSpace y.G.π
  have := (isNoetherian_iff y.G.X).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian y.G.π,inferInstance⟩
  have : NoetherianSpace y.G.X := AlgebraicGeometry.IsNoetherian.noetherianSpace
  have : NoetherianSpace ↥(infinitySet y) := Topology.IsInducing.subtypeVal.noetherianSpace
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

theorem branchCover (x : y.G.X) : x ∈ infinitySet y ↔ ∃ i, x ∈ locus y i := by
  constructor
  · intro hx
    let z : ↥(infinitySet y) := ⟨x,hx⟩
    exact ⟨⟨_,irreducibleComponent_mem_irreducibleComponents z⟩,z,mem_irreducibleComponent,rfl⟩
  rintro ⟨_,z,_,rfl⟩
  exact z.property

def branchClosed (i : Branch y) : IrreducibleCloseds y.G.X :=
  ⟨locus y i,i.property.1.image Subtype.val continuous_subtype_val.continuousOn,
    (closedInfinity y).isClosedMap_subtype_val _ (isClosed_of_mem_irreducibleComponents _ i.property)⟩

theorem distinct {i j : Branch y} (h : i ≠ j) : ¬ locus y i ⊆ locus y j := by
  intro le
  have s : i.val ⊆ j.val := by
    intro x hx
    obtain ⟨z,hz,e⟩ := le ⟨x,hx,rfl⟩
    exact (Subtype.ext e : z = x) ▸ hz
  exact h (Subtype.ext (le_antisymm s (i.property.2 j.property.1 s)))

/-- A proper closed piece of one rational component has only finitely many points. -/
theorem finitePiece (i : Branch y) (S : Set y.G.X) (cl : IsClosed S)
    (contained : S ⊆ locus y i) (proper : ¬ locus y i ⊆ S) : S.Finite := by
  have := y.G.integral
  have := y.G.proper
  have := QuasiCompact.compactSpace_of_compactSpace y.G.π
  have := (isNoetherian_iff y.G.X).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian y.G.π,inferInstance⟩
  have : NoetherianSpace y.G.X := AlgebraicGeometry.IsNoetherian.noetherianSpace
  let T := S
  have : NoetherianSpace ↥T := Topology.IsInducing.subtypeVal.noetherianSpace
  have fin : (irreducibleComponents ↥T).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let whole : IrreducibleCloseds y.G.X :=
    ⟨Set.univ,(irreducibleSpace_def _).mp inferInstance,isClosed_univ⟩
  have top : branchClosed y i < whole := by
    refine lt_of_le_not_ge (Set.subset_univ _) fun le => ?_
    let q : PrimeSpectrum BinaryPolynomial := ⊥
    obtain ⟨z,_,he⟩ := (show Set.univ ⊆ locus y i from le) (Set.mem_univ (y.G.base.ι q))
    exact z.property ⟨q,he.symm⟩
  let v : ↥T → y.G.X := Subtype.val
  have each (H : Set ↥T) (hh : H ∈ irreducibleComponents ↥T) : (v '' H).Finite := by
    let J : IrreducibleCloseds y.G.X :=
      ⟨v '' H,hh.1.image v continuous_subtype_val.continuousOn,
        cl.isClosedMap_subtype_val _ (isClosed_of_mem_irreducibleComponents H hh)⟩
    have sub : (J : Set y.G.X) ⊆ T := by rintro _ ⟨z,_,rfl⟩; exact z.property
    have lt : J < branchClosed y i :=
      lt_of_le_not_ge (fun _ h => contained (sub h)) fun h => proper (fun _ hx => sub (h hx))
    obtain ⟨x,hx,c⟩ := J.isClosed.exists_closed_singleton J.isIrreducible.nonempty
    let pt : IrreducibleCloseds y.G.X := ⟨{x},isIrreducible_singleton,c⟩
    have le : pt ≤ J := Set.singleton_subset_iff.mpr hx
    have eq : pt = J := le_antisymm le (by
      by_contra no
      exact R27Marked61.Extension.shortChain y.dim (lt_of_le_not_ge le no) lt top)
    change (J : Set y.G.X).Finite
    rw [← eq]
    exact Set.finite_singleton x
  apply (fin.biUnion each).subset
  intro x hx
  let z : ↥T := ⟨x,hx⟩
  exact Set.mem_iUnion₂.mpr ⟨_,irreducibleComponent_mem_irreducibleComponents z,
    z,mem_irreducibleComponent,rfl⟩


theorem intersection {i j : Branch y} (ne : i ≠ j) :
    (locus y i ∩ locus y j).Finite :=
  finitePiece y i _ ((branchClosed y i).isClosed.inter (branchClosed y j).isClosed)
    Set.inter_subset_left (fun h => distinct y ne (fun _ hx => (h hx).2))

open Polynomial in
theorem closedLevel (r : ℕ) : IsClosed ({level r} : Set target.T) := by
  let a : sp ℚ ⟶ target.T := spMap (evalRingHom (r : ℚ)) ≫ target.chart false
  have := target.sep
  have e : a ≫ target.π = 𝟙 (sp ℚ) := ratUnique _ _
  have : IsProper (a ≫ target.π) := by rw [e]; infer_instance
  have := IsProper.of_comp a target.π
  let q : PrimeSpectrum ℚ := ⊥
  have l : a q = level r := by
    unfold a
    erw [Scheme.Hom.comp_apply,level]
    apply congrArg (⇑(target.chart false))
    apply PrimeSpectrum.ext
    rfl
  have eq : a '' Set.univ = {level r} := by
    rw [← l]
    ext x
    exact ⟨by rintro ⟨z,_,rfl⟩; exact congrArg a (Subsingleton.elim z q),
      fun h => ⟨q,trivial,(Set.mem_singleton_iff.mp h).symm⟩⟩
  rw [← eq]
  exact a.isClosedMap _ isClosed_univ

def fibre (hy : free y) (r : ℕ) : Set y.G.X := (morphism y hy) ⁻¹' {level r}

theorem fibreClosed (hy : free y) (r : ℕ) : IsClosed (fibre y hy r) :=
  (closedLevel r).preimage (morphism y hy).continuous

theorem offFibre (hy : free y) (r : ℕ) (x : y.G.X) (h : x ∉ fibre y hy r) :
    idealAt (Seat59.divisor y.G.base f r) x = idealAt (vanishing (infinitySet y)) x := by
  let V : y.G.X.Opens := ⟨(fibre y hy r)ᶜ,(fibreClosed y hy r).isOpen_compl⟩
  obtain ⟨U,hU,hx,le⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ V from h)
  have e : hU.fromSpec ⁻¹' (infinitySet y ∪ fibre y hy r) =
      hU.fromSpec ⁻¹' infinitySet y := by
    ext z
    have a : hU.fromSpec z ∈ (U : Set y.G.X) := by
      rw [← hU.range_fromSpec]
      exact ⟨z,rfl⟩
    exact or_iff_left (show hU.fromSpec z ∉ fibre y hy r from le a)
  rw [exactDivisor y hy r]
  change idealAt (vanishing (infinitySet y ∪ fibre y hy r)) x = _
  rw [idealAt_affine _ x ⟨U,hU⟩ hx,idealAt_affine _ x ⟨U,hU⟩ hx,
    vanishing,vanishing,Scheme.IdealSheafData.vanishingIdeal_ideal,
    Scheme.IdealSheafData.vanishingIdeal_ideal,TopologicalSpace.Closeds.coe_closure,
    TopologicalSpace.Closeds.coe_closure,((closedInfinity y).union (fibreClosed y hy r)).closure_eq,
    (closedInfinity y).closure_eq]
  erw [e]
  rfl

theorem crossingOff (hy : free y) (r : ℕ) (x : y.G.X) (h : x ∉ fibre y hy r) :
    Crossing (@idealAt y.G.X (Seat59.divisor y.G.base f r) x) := by
  erw [offFibre y hy r x h]
  exact y.snc x

def corners : Set y.G.X := {x | ∃ i j, i ≠ j ∧ x ∈ locus y i ∩ locus y j}

theorem cornersFinite : (corners y).Finite := by
  have := branchFinite y
  have h : (⋃ i : Branch y, ⋃ j : Branch y, ⋃ _ : i ≠ j, locus y i ∩ locus y j).Finite :=
    Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
      Set.finite_iUnion fun ne => intersection y ne
  exact h.subset (by
    rintro x ⟨i,j,ne,hx⟩
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨ne,hx⟩⟩⟩)

variable (hy : free y)

def vertical : Set ℕ :=
  {r | ∃ i, ∀ x ∈ locus y i, morphism y hy x = level r}
def atCorner : Set ℕ := level ⁻¹' (morphism y hy '' corners y)
theorem finiteVertical : (vertical y hy).Finite := by
  have := branchFinite y
  have h (i : Branch y) : {r | ∀ x ∈ locus y i, morphism y hy x = level r}.Finite := by
    obtain ⟨x,hx⟩ := (branchClosed y i).isIrreducible.nonempty
    exact Set.Subsingleton.finite (fun _ hr _ hs => level_injective ((hr x hx).symm.trans (hs x hx)))
  exact (Set.finite_iUnion h).subset (fun _ e => Set.mem_iUnion.mpr e)

theorem finiteCorner : (atCorner y hy).Finite :=
  ((cornersFinite y).image _).preimage level_injective.injOn

theorem goodBoundary (r : ℕ) (hv : r ∉ vertical y hy) (hc : r ∉ atCorner y hy) :
    (∀ i, ∃ x ∈ locus y i, morphism y hy x ≠ level r) ∧
    ∀ x ∈ infinitySet y, morphism y hy x = level r → ∃! i, x ∈ locus y i := by
  constructor
  · intro i
    by_contra! h
    exact hv ⟨i,h⟩
  intro x hx he
  obtain ⟨i,hi⟩ := (branchCover y x).mp hx
  exact ⟨i,hi,fun j hj => by
    by_contra ne
    exact hc ⟨x,⟨j,i,ne,hj,hi⟩,he⟩⟩



/-- A nonclosed boundary point is already generic for its whole component. -/
theorem branchGeneric (i : Branch y) (x : y.G.X) (hx : x ∈ locus y i)
    (nc : ¬ IsClosed ({x} : Set y.G.X)) : closure ({x} : Set y.G.X) = locus y i := by
  have := y.G.integral
  have := y.G.proper
  have := QuasiCompact.compactSpace_of_compactSpace y.G.π
  let J : IrreducibleCloseds y.G.X :=
    ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
  let whole : IrreducibleCloseds y.G.X :=
    ⟨Set.univ,(irreducibleSpace_def _).mp inferInstance,isClosed_univ⟩
  have top : branchClosed y i < whole := by
    refine lt_of_le_not_ge (Set.subset_univ _) fun le => ?_
    let q : PrimeSpectrum BinaryPolynomial := ⊥
    obtain ⟨z,_,he⟩ := (show Set.univ ⊆ locus y i from le) (Set.mem_univ (y.G.base.ι q))
    exact z.property ⟨q,he.symm⟩
  have sub : J ≤ branchClosed y i :=
    closure_minimal (Set.singleton_subset_iff.mpr hx) (branchClosed y i).isClosed
  obtain ⟨w,hw,c⟩ := J.isClosed.exists_closed_singleton J.isIrreducible.nonempty
  let pt : IrreducibleCloseds y.G.X := ⟨{w},isIrreducible_singleton,c⟩
  have lt : pt < J := by
    apply lt_of_le_not_ge (Set.singleton_subset_iff.mpr hw)
    intro h
    have ex : x = w := Set.mem_singleton_iff.mp (h
      (show x ∈ J from subset_closure (Set.mem_singleton _)))
    exact nc (ex.symm ▸ c)
  exact SetLike.ext_iff.mp (le_antisymm sub (by
    by_contra no
    exact R27Marked61.Extension.shortChain y.dim lt (lt_of_le_not_ge sub no) top)) |>
      fun h => Set.ext h

theorem oldComponent (t : Trace y) : ∃! i : Branch y, closure {t.pt} = locus y i := by
  obtain ⟨i,hi⟩ := (branchCover y t.pt).mp t.outside
  have e := branchGeneric y i t.pt hi t.nonclosed
  refine ⟨i,e,fun j hj => ?_⟩
  by_contra h
  exact distinct y h (hj.symm.trans e).subset

theorem hitClosed (hy : free y) (r : ℕ) (hv : r ∉ vertical y hy)
    (x : y.G.X) (h : x ∈ infinitySet y ∩ fibre y hy r) : IsClosed ({x} : Set y.G.X) := by
  obtain ⟨i,hi⟩ := (branchCover y x).mp h.1
  by_contra nc
  have le := closure_minimal (Set.singleton_subset_iff.mpr h.2) (fibreClosed y hy r)
  rw [branchGeneric y i x hi nc] at le
  exact hv ⟨i,fun _ hx => le hx⟩

theorem markedResidue (hy : free y) (r : ℕ) (hv : r ∉ vertical y hy) (x : y.G.X)
    (h : x ∈ infinitySet y ∩ fibre y hy r) :
    ∃ a : Algebra ℚ (y.G.X.residueField x),
      @Module.Finite ℚ (y.G.X.residueField x) _ _ a.toModule ∧
      @Algebra.IsSeparable ℚ (y.G.X.residueField x) _ _ a := by
  obtain ⟨a,fin⟩ := Origin62.finiteResidue y.G x (hitClosed y hy r hv x h)
  exact ⟨a,fin,inferInstance⟩

theorem oldCrossing (t : Trace y) (hy : free y) (r : ℕ) (hv : r ∉ vertical y hy) :
    Crossing (@idealAt y.G.X (Seat59.divisor y.G.base f r) t.pt) :=
  crossingOff y hy r t.pt (fun h => t.nonclosed (hitClosed y hy r hv _ ⟨t.outside,h⟩))

theorem boundaryHits (hy : free y) (r : ℕ) (hv : r ∉ vertical y hy) :
    (infinitySet y ∩ fibre y hy r).Finite := by
  have := branchFinite y
  have each (i : Branch y) : (locus y i ∩ fibre y hy r).Finite := by
    apply finitePiece y i _ ((branchClosed y i).isClosed.inter (fibreClosed y hy r))
      Set.inter_subset_left
    intro le
    exact hv ⟨i,fun _ hx => (le hx).2⟩
  apply (Set.finite_iUnion each).subset
  intro x hx
  obtain ⟨i,hi⟩ := (branchCover y x).mp hx.1
  exact Set.mem_iUnion.mpr ⟨i,hi,hx.2⟩

end R27Terminal63

end

noncomputable section
namespace R27Terminal63
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

open R27Smooth62

theorem origin_obstruction (f : BinaryPolynomial) (hn : 0 < f.totalDegree) :
    ¬ free (projective61 f hn).1 := by
  obtain ⟨a⟩ := Successor.beginsWithCentre f hn
  intro e
  have h : a.pt ∈ ((projective61 f hn).1.Z.support : Set (projective61 f hn).1.G.X) := a.mem
  rw [show ((projective61 f hn).1.Z.support : Set (projective61 f hn).1.G.X) = ∅ from e] at h
  exact h


namespace Control
open Polynomial
/-- Critical natural values on a finite chart of a rational marked component,
including all geometric points onOld the coefficient field. -/
def ramification {K : Type} [Field K] (a b : K[X]) : Set ℕ :=
  {r | ∃ x : K, b.eval x ≠ 0 ∧ (a - C (r:K) * b).eval x = 0 ∧
      (derivative (a - C (r:K) * b)).eval x = 0}

theorem finiteRamification {K : Type} [Field K] [CharZero K] (a b : K[X])
    (sep : derivative a * b - a * derivative b ≠ 0) :
    (ramification a b).Finite := by
  classical
  let W := derivative a * b - a * derivative b
  have one (x : K) : {r : ℕ | b.eval x ≠ 0 ∧ (a - C (r:K) * b).eval x = 0}.Finite := by
    apply Set.Subsingleton.finite
    rintro r ⟨hn,hr⟩ s ⟨_,hs⟩
    rw [eval_sub,eval_mul,eval_C,sub_eq_zero] at hr hs
    exact Nat.cast_injective (mul_right_cancel₀ hn (hr.symm.trans hs))
  apply (W.roots.toFinset.finite_toSet.biUnion (fun x _ => one x)).subset
  rintro r ⟨x,hb,h,hd⟩
  refine Set.mem_iUnion₂.mpr ⟨x,?_,hb,h⟩
  rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots sep,IsRoot.def]
  rw [eval_sub,eval_mul,eval_C,sub_eq_zero] at h
  rw [map_sub,derivative_mul,derivative_C,zero_mul,zero_add,eval_sub,eval_mul,
    eval_C,sub_eq_zero] at hd
  rw [eval_sub,eval_mul,eval_mul,h,hd]
  ring

theorem verticalThree : ∀ x : ℚ, ((C 3 : ℚ[X]) - C 3 * 1).eval x = 0 := by simp

theorem markedSquare :
    (0 : ℕ) ∈ ramification ((X : ℚ[X])^2) 1 ∧
    (ramification ((X : ℚ[X])^2) 1).Finite ∧ (0 : ℕ) ∉ ramification (X : ℚ[X]) 1 := by
  refine ⟨⟨0,by simp,by simp,by simp⟩,finiteRamification _ _ ?_,?_⟩
  · intro h
    have := congrArg (Polynomial.eval (1 : ℚ)) h
    norm_num at this
  · rintro ⟨x,_,_,h⟩
    simp at h

theorem rationalCorner :
    let u := (MvPolynomial.X (0 : Fin 2) : BinaryPolynomial)
    let v := (MvPolynomial.X (1 : Fin 2) : BinaryPolynomial)
    let e := MvPolynomial.eval (0 : Fin 2 → ℚ)
    e u = 0 ∧ e v = 0 ∧ e (u+v) = 0 ∧
    e (MvPolynomial.pderiv 0 (u+v)) = 1 ∧ e (MvPolynomial.pderiv 1 (u+v)) = 1 := by
  simp [MvPolynomial.pderiv_X]

end Control

theorem legalCase : Legal :=
  ⟨Successor.begins Origin62.legal,origin_obstruction _ Origin62.legal,xMass⟩

theorem nearMiss : Near := noOrigin

theorem degreeShift (f : BinaryPolynomial) (r : ℕ) :
    (f - r).totalDegree = f.totalDegree := by
  have h (a : ℚ) : (f + MvPolynomial.C a).totalDegree ≤ f.totalDegree :=
    (MvPolynomial.totalDegree_add _ _).trans (by simp)
  have b := MvPolynomial.totalDegree_add (f - (r : BinaryPolynomial)) (MvPolynomial.C (r : ℚ))
  have a := h (-(r : ℚ))
  rw [MvPolynomial.totalDegree_C,max_eq_left (Nat.zero_le _)] at b
  exact le_antisymm (by simpa [sub_eq_add_neg] using a) (by simpa using b)

theorem everyLevel (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (r : ℕ) :
    f - r ≠ 0 ∧ Old.line.v (inc (f-r)) = -(f.totalDegree : ℤ) ∧
      (inc (f-r))⁻¹ ∈ Old.line.R := by
  have d := degreeShift f r
  have ne : f - r ≠ 0 := by
    intro eq
    rw [eq,MvPolynomial.totalDegree_zero] at d
    omega
  have v : Old.line.v (inc (f-r)) = -(f.totalDegree : ℤ) := (Old.polynomial _ ne).trans (by rw [d])
  refine ⟨ne,v,?_⟩
  rw [← one_div,Old.line.quotient one_ne_zero (inc_ne ne),Old.line.one,v]
  omega

/-- The finite exclusions and the old stalk belong to the specified reachable surface. -/
theorem reachable (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f) (hy : free y)
    (path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 f hn).1 y) :
    ∃ t : Trace y, (∀ z : Kxy, (∃ b, (t.valuation b).val = z) ↔ z = 0 ∨ 0 ≤ Old.line.v z) ∧
      (∀ P : BinaryPolynomial, P ≠ 0 → Old.line.v (inc P) = -(P.totalDegree : ℤ)) ∧
      (Glued y target (morphism y hy) ∧ IsProper (morphism y hy)) ∧
      (vertical y hy ∪ atCorner y hy).Finite ∧
      ∀ r : ℕ, r ∉ vertical y hy ∪ atCorner y hy →
        (f-r ≠ 0 ∧ Old.line.v (inc (f-r)) = -(f.totalDegree : ℤ) ∧ (inc (f-r))⁻¹ ∈ Old.line.R) ∧
        t.pt ∈ (Seat59.divisor y.G.base f r).support ∧
        Crossing (@idealAt y.G.X (Seat59.divisor y.G.base f r) t.pt) ∧
        (infinitySet y ∩ fibre y hy r).Finite ∧
        Seat59.divisor y.G.base f r = vanishing (infinitySet y ∪ (morphism y hy) ⁻¹' {level r}) ∧
        (∀ i, ∃ x ∈ locus y i, morphism y hy x ≠ level r) ∧
        ∀ x ∈ infinitySet y, morphism y hy x = level r → ∃! i, x ∈ locus y i := by
  obtain ⟨t⟩ := Trace.history hn path
  refine ⟨t,t.regularIff,Old.polynomial,⟨(actual y hy).1,(actual y hy).2.2.2.1⟩,
    (finiteVertical y hy).union (finiteCorner y hy),fun r h =>
      ⟨everyLevel f hn r,t.inDivisor r,oldCrossing y t hy r (fun e => h (.inl e)),
       boundaryHits y hy r (fun e => h (.inl e)),exactDivisor y hy r,?_⟩⟩
  exact goodBoundary y hy r (fun e => h (.inl e)) (fun e => h (.inr e))


namespace Components
open TopologicalSpace
attribute [local instance] IntegralPlane.integral IntegralPlane.proper
variable {f : BinaryPolynomial} (y : State f)

def eta (i : Branch y) := (branchClosed y i).isIrreducible.genericPoint

theorem generic (i : Branch y) : IsGenericPoint (eta y i) (locus y i) :=
  (branchClosed y i).isIrreducible.isGenericPoint_genericPoint (branchClosed y i).isClosed

theorem localPiece (i : Branch y) :
    ∃ U : y.G.X.Opens, eta y i ∈ U ∧
      ∀ x ∈ U, x ∈ infinitySet y ↔ x ∈ closure ({eta y i} : Set y.G.X) := by
  have := branchFinite y
  let W := ⋃ j : Branch y, ⋃ _ : i ≠ j, locus y j
  have cl : IsClosed W := isClosed_iUnion_of_finite (fun j =>
    isClosed_iUnion_of_finite fun _ => (branchClosed y j).isClosed)
  refine ⟨⟨Wᶜ,cl.isOpen_compl⟩,?_,?_⟩
  · intro h
    obtain ⟨j,hh⟩ := Set.mem_iUnion.mp (show eta y i ∈ W from h)
    obtain ⟨ne,hj⟩ := Set.mem_iUnion.mp hh
    apply distinct y ne
    rw [← (generic y i).def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hj) (branchClosed y j).isClosed
  intro x hx
  rw [(generic y i).def,branchCover]
  refine ⟨?_,fun h => ⟨i,h⟩⟩
  rintro ⟨j,hj⟩
  by_cases e : i = j
  · rwa [e]
  exact (hx (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨e,hj⟩⟩)).elim

theorem genericIdeal (i : Branch y) :
    idealAt (vanishing (infinitySet y)) (eta y i) = IsLocalRing.maximalIdeal (O (eta y i)) := by
  let x := eta y i
  obtain ⟨V,hV,loc⟩ := localPiece y i
  obtain ⟨U,hu,hx,le⟩ := exists_isAffineOpen_mem_and_subset hV
  let t : U := ⟨x,hx⟩
  let q := hu.primeIdealOf t
  have he : hu.fromSpec ⁻¹' ({x} : Set y.G.X) = {q} := by
    ext z
    change hu.fromSpec z = x ↔ z = q
    exact ⟨fun h => hu.fromSpec.isOpenEmbedding.injective (h.trans (hu.fromSpec_primeIdealOf t).symm),
      fun h => h.symm ▸ hu.fromSpec_primeIdealOf t⟩
  have e : hu.fromSpec ⁻¹' infinitySet y = closure ({q} : Set (PrimeSpectrum Γ(y.G.X,U))) := by
    erw [← he,← hu.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      hu.fromSpec.continuous]
    ext z
    have zU : hu.fromSpec z ∈ (U : Set y.G.X) := by
      rw [← hu.range_fromSpec]; exact ⟨z,rfl⟩
    exact loc _ (le zU)
  rw [idealAt_affine _ _ ⟨U,hu⟩ hx,vanishing,Scheme.IdealSheafData.vanishingIdeal_ideal,
    Closeds.coe_closure,(closedInfinity y).closure_eq]
  erw [e,PrimeSpectrum.vanishingIdeal_closure,PrimeSpectrum.vanishingIdeal_singleton]
  let alg : Algebra Γ(y.G.X,U) (O x) := (y.G.X.presheaf.germ U x hx).hom.toAlgebra
  have loc' : IsLocalization.AtPrime (O x) q.asIdeal := hu.isLocalization_stalk t
  exact IsLocalization.AtPrime.map_eq_maximalIdeal q.asIdeal (O x)

theorem nonzero (x : y.G.X) : idealAt (vanishing (infinitySet y)) x ≠ ⊥ := by
  let I := vanishing (infinitySet y)
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : y.G.X.Opens) from trivial)
  let U : y.G.X.affineOpens := ⟨V,hV⟩
  intro hz
  have eq : (I.ideal U).map (y.G.X.presheaf.germ V x hx).hom = ⊥ :=
    (idealAt_affine I x U hx).symm.trans hz
  have h : I.ideal U = ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (f := (y.G.X.presheaf.germ V x hx).hom)
      (germ_injective_of_isIntegral _ x hx)).mp eq
  obtain ⟨z,hz'⟩ := y.G.base.dense.exists_mem_open V.isOpen ⟨x,hx⟩
  have inside : y.G.base.ι z ∈ I.support := by
    apply (Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hz').mpr
    erw [h,y.G.X.mem_zeroLocus_iff]
    intro r hr
    have er : r = 0 := hr
    erw [er,Scheme.basicOpen_zero]
    exact id
  change y.G.base.ι z ∈ (I.support : Set y.G.X) at inside
  unfold I at inside
  erw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal,Closeds.coe_closure,(closedInfinity y).closure_eq] at inside
  exact inside ⟨z,rfl⟩

theorem dvr (i : Branch y) : IsDiscreteValuationRing (O (eta y i)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian y.G.π
  have nf : ¬ IsField (O (eta y i)) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq,← genericIdeal]
    exact nonzero y _
  apply ((IsDiscreteValuationRing.TFAE _ nf).out 1 5).mpr
  obtain ⟨ι,_,z,_,_,_,n,k,_,h⟩ := y.snc (eta y i)
  rw [← genericIdeal y i]
  exact (Submodule.isPrincipal_iff _).mpr ⟨_,h⟩

def fieldMap : Kxy ≃+* y.G.X.functionField := by
  let j : sp BinaryPolynomial ⟶ y.G.X := y.G.base.ι
  have hj : IsOpenImmersion j := y.G.base.openPlane
  let U := j ''ᵁ ⊤
  have ne : Nonempty U := ⟨⟨j (⊥ : PrimeSpectrum BinaryPolynomial),_,trivial,rfl⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen y.G.X U
    ((isAffineOpen_top _).image_of_isOpenImmersion j)
  let e : BinaryPolynomial ≃+* Γ(y.G.X,U) := onPatch j
  exact IsFractionRing.ringEquivOfRingEquiv e

def constantAt (x : y.G.X) : ℚ →+* O x :=
  (y.G.X.presheaf.germ ⊤ x trivial).hom.comp
    (y.G.π.appTop.hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom)

section Orders
variable {A K : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (e : Kxy ≃+* K) (c : ℚ →+* A)

def absVal (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A K] [IsFractionRing A K] : Valuation Kxy (WithZero (Multiplicative ℤ)) :=
  Valuation.comap e.toRingHom ((IsDiscreteValuationRing.maximalIdeal A).valuation K)

theorem mem (z : Kxy) : absVal e A z ≤ 1 ↔ ∃ a : A, algebraMap A K a = e z := by
  constructor
  · exact fun h => IsDiscreteValuationRing.exists_lift_of_le_one h
  rintro ⟨a,ha⟩
  change (IsDiscreteValuationRing.maximalIdeal A).valuation K (e z) ≤ 1
  rw [← ha,← Valuation.mem_valuationSubring_iff]
  exact (IsDiscreteValuationRing.equivValuationSubring (A := A) (K := K) a).property

include c in
theorem constantLe (q : ℚ) : absVal e A (inc (MvPolynomial.C q)) ≤ 1 := by
  apply (mem e _).mpr
  exact ⟨c q,DFunLike.congr_fun (RingHom.ext_rat ((algebraMap A K).comp c)
    (e.toRingHom.comp (inc.comp MvPolynomial.C))) q⟩

include c in
theorem constantEq (q : ℚ) (h : q ≠ 0) : absVal e A (inc (MvPolynomial.C q)) = 1 := by
  let g := inc.comp (MvPolynomial.C : ℚ →+* BinaryPolynomial)
  let v := absVal e A
  have a := constantLe e c q
  have b : v (g q⁻¹) ≤ 1 := constantLe e c q⁻¹
  have pos : 0 ≤ v (g q) := zero_le
  have w : v (g q) * v (g q⁻¹) ≤ v (g q) := (mul_le_mul_of_nonneg_left b pos).trans (mul_one _).le
  rw [← map_mul,← map_mul,mul_inv_cancel₀ h,map_one,map_one] at w
  exact le_antisymm a w

def place (e : Kxy ≃+* K) (c : ℚ →+* A) : Place where
  R := (absVal e A).valuationSubring.toSubring
  v z := - (absVal e A z).log
  regular := by
    intro z
    let v := absVal e A
    change z ∈ v.valuationSubring ↔ _
    rw [Valuation.mem_valuationSubring_iff]
    by_cases h : z = 0
    · simp [h]
    rw [or_iff_right h,neg_nonneg,← WithZero.log_le_log (v.ne_zero_iff.mpr h) one_ne_zero,
      WithZero.log_one]
  product := by
    intro z w h k
    let v := absVal e A
    rw [map_mul,WithZero.log_mul (v.ne_zero_iff.mpr h) (v.ne_zero_iff.mpr k)]
    exact neg_add _ _
  sum := by
    intro z w h k l
    let v := absVal e A
    rcases le_total (v z) (v w) with a | a
    · have b := (v.map_add z w).trans (max_eq_right a).le
      have d := (WithZero.log_le_log (v.ne_zero_iff.mpr l) (v.ne_zero_iff.mpr k)).mpr b
      exact (min_le_right _ _).trans (neg_le_neg d)
    · have b := (v.map_add z w).trans (max_eq_left a).le
      have d := (WithZero.log_le_log (v.ne_zero_iff.mpr l) (v.ne_zero_iff.mpr h)).mpr b
      exact (min_le_left _ _).trans (neg_le_neg d)
  constant := by
    intro q h
    rw [constantEq e c q h,WithZero.log_one,neg_zero]
end Orders

attribute [local instance] dvr
def componentPlace (i : Branch y) : Place :=
  place (fieldMap y) (constantAt y (eta y i))

theorem actualRing (i : Branch y) (z : Kxy) :
    z ∈ (componentPlace y i).R ↔
      ∃ a : O (eta y i), algebraMap _ y.G.X.functionField a = fieldMap y z := by
  change z ∈ (absVal (fieldMap y) (O (eta y i))).valuationSubring ↔ _
  rw [Valuation.mem_valuationSubring_iff,mem]

variable (t : Trace y)
def oldIndex : Branch y := Classical.choose (oldComponent y t).exists

theorem oldPoint : t.pt = eta y (oldIndex y t) :=
  IsGenericPoint.eq (show IsGenericPoint t.pt (locus y (oldIndex y t)) from
    Classical.choose_spec (oldComponent y t).exists) (generic y _)

open scoped Classical in
def boundary : Boundary where
  I := Branch y
  fin := branchFinite y
  old := oldIndex y t
  v i := if i = oldIndex y t then Old.line else componentPlace y i
  degree := by
    intro P hp
    rw [ite_eq_left rfl]
    exact Old.polynomial P hp

theorem indices (i : Branch y) :
    (i = oldIndex y t ∧ (boundary y t).v i = Old.line ∧ t.pt = eta y i) ∨
    (i ≠ oldIndex y t ∧ ∀ z, z ∈ ((boundary y t).v i).R ↔
      ∃ a : O (eta y i), algebraMap _ y.G.X.functionField a = fieldMap y z) := by
  classical
  by_cases h : i = oldIndex y t
  · subst i
    exact .inl ⟨rfl,ite_eq_left rfl,oldPoint y t⟩
  exact .inr ⟨h,by
    have e : (boundary y t).v i = componentPlace y i := ite_eq_right h
    rw [e]
    exact actualRing y i⟩


/-- Auxiliary valuation exclusions. This is independent of differential ramification. -/
def positiveValues : Set ℕ :=
  ⋃ i : (boundary y t).I, {r : ℕ | f - r ∈ ((boundary y t).v i).above 0}

theorem finitePositive : (positiveValues y t).Finite := by
  have := (boundary y t).fin
  exact Set.finite_iUnion fun i => ((boundary y t).v i).vertical f

def excluded (hy : free y) : Set ℕ := vertical y hy ∪ atCorner y hy ∪ positiveValues y t

theorem simultaneous (hy : free y) :
    (excluded y t hy).Finite ∧
    ∀ r : ℕ, r ∉ excluded y t hy →
      (∀ i, (inc (f-r))⁻¹ ∈ ((boundary y t).v i).R) ∧
      (infinitySet y ∩ fibre y hy r).Finite ∧
      (∀ i, ∃ x ∈ locus y i, morphism y hy x ≠ level r) ∧
      (∀ x ∈ infinitySet y ∩ fibre y hy r,
        (∃! i, x ∈ locus y i) ∧ IsClosed ({x} : Set y.G.X) ∧
        ∃ a : Algebra ℚ (y.G.X.residueField x),
          @Module.Finite ℚ (y.G.X.residueField x) _ _ a.toModule ∧
          @Algebra.IsSeparable ℚ (y.G.X.residueField x) _ _ a) ∧
      Crossing (@idealAt y.G.X (Seat59.divisor y.G.base f r) t.pt) ∧
      (∀ x ∉ fibre y hy r, Crossing (@idealAt y.G.X (Seat59.divisor y.G.base f r) x)) := by
  refine ⟨((finiteVertical y hy).union (finiteCorner y hy)).union (finitePositive y t),?_⟩
  intro r hr
  have hv : r ∉ vertical y hy := fun h => hr (.inl (.inl h))
  have hc : r ∉ atCorner y hy := fun h => hr (.inl (.inr h))
  obtain ⟨nv,hit⟩ := goodBoundary y hy r hv hc
  exact ⟨fun i => ((boundary y t).v i).inverse (fun e =>
    hr (.inr (Set.mem_iUnion.mpr ⟨i,e⟩))),boundaryHits y hy r hv,nv,
    fun x h => ⟨hit x h.1 h.2,hitClosed y hy r hv x h,markedResidue y hy r hv x h⟩,
    oldCrossing y t hy r hv,crossingOff y hy r⟩

/-- One actual boundary and one proper map before any level is chosen. -/
theorem onHistory (hn : 0 < f.totalDegree) (hy : free y)
    (path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 f hn).1 y) :
    ∃ u : Trace y, let D := boundary y u
      (∀ P : BinaryPolynomial, P ≠ 0 → (D.v D.old).v (inc P) = -(P.totalDegree : ℤ)) ∧
      (∀ z : Kxy, (∃ a, (u.valuation a).val = z) ↔ z ∈ (D.v D.old).R) ∧
      (excluded y u hy).Finite ∧
      ∀ r : ℕ, r ∉ excluded y u hy →
        f-r ≠ 0 ∧ (∀ i, (inc (f-r))⁻¹ ∈ (D.v i).R) ∧
        Seat59.divisor y.G.base f r = vanishing (infinitySet y ∪ fibre y hy r) ∧
        (infinitySet y ∩ fibre y hy r).Finite ∧
        Crossing (@idealAt y.G.X (Seat59.divisor y.G.base f r) u.pt) ∧
        (∀ x ∉ fibre y hy r, Crossing (@idealAt y.G.X (Seat59.divisor y.G.base f r) x)) := by
  obtain ⟨u⟩ := Trace.history hn path
  obtain ⟨fin,ok⟩ := simultaneous y u hy
  refine ⟨u,(boundary y u).degree,?_,fin,?_⟩
  · intro z
    have e : (boundary y u).v (boundary y u).old = Old.line := ite_eq_left rfl
    rw [e,Old.line.regular]
    exact u.regularIff z
  intro r hr
  obtain ⟨inv,small,_,_,cr,off⟩ := ok r hr
  exact ⟨(everyLevel f hn r).1,inv,exactDivisor y hy r,small,cr,off⟩

end Components

def Further : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (x : State f), Successor.valid f hn x →
    (x.Z.support : Set x.G.X).Nonempty →
    ∃ (y : State f) (a : Centre x) (m : Modification a y), Nonempty (Presentation a m)

def assemble (nextStep : Further) (finish : EndGoal)
    (f : BinaryPolynomial) (hn : 0 < f.totalDegree) : Tower f where
  start := (projective61 f hn).1
  origin := (projective61 f hn).2
  valid := Successor.valid f hn
  begins := Successor.begins hn
  produce := by
    intro x hx h
    obtain ⟨y,a,m,⟨b⟩⟩ := nextStep f hn x hx h
    exact ⟨y,Successor.preserves a m hn hx b,a,m,⟨b⟩⟩
  endCharts := fun y _ hy path => finish f hn y hy path

def sectorT (s : Further) (t : EndGoal) : SectorTowers :=
  fun _ _ f _ hd _ _ _ _ => assemble s t f (lt_trans (by decide) hd)

def planeT (s : Further) (t : EndGoal) : PlaneTowers :=
  fun _ f _ ns _ _ _ _ => assemble s t f (positive f ns)

theorem consumer : Consumer := R27Line62.assembled

theorem application (tv : Row27.TVSpec) (s : Further) (t : EndGoal)
    (sectors : SectorWork target (sectorT s t)) (planes : PlaneWork target (planeT s t)) :
    PolynomialValues.Statement :=
  consumer tv (sectorT s t) sectors (planeT s t) planes

end R27Terminal63
