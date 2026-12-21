import R27EndCharts64
import R27Canonical64

/-! A common power on a finite cover. All values are in the chosen stalk
coordinates of the net, including at points where the multiplier vanishes. -/
noncomputable section
namespace R27Tail65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.op IntegralPlane.proper
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

variable {S T : Scheme.{0}} {H D : Net S} {U V : S.Opens}

def UnitLocus (a : H.M ⊤) (U : S.Opens) : Prop :=
  ∀ x : S, x ∈ U ↔ IsUnit (a.val ⟨x,trivial⟩)

def Polar (H : Net S) : Prop := ∀ x : S, ∃ (a : H.M ⊤) (U : S.Opens),
  x ∈ U ∧ IsAffineOpen U ∧ UnitLocus a U

theorem localCoeff (t : D.M U) (i : D.I) (l : V ≤ U) (h : V ≤ D.U i) :
    ∃ b : Γ(S,V), ∀ x (hx : x ∈ V), t.val ⟨x,l hx⟩ = atO V x hx b * D.f i x := by
  obtain ⟨b,hb⟩ := t.property i
  exact ⟨res (le_inf l h) b, fun x hx => by rw [at_res]; exact hb x (l hx) (h hx)⟩

theorem pull (g : T ⟶ S) (a : H.M ⊤) (ha : UnitLocus a U) :
    ∃ b : (H.back g).M ⊤, UnitLocus b (g ⁻¹ᵁ U) := by
  let z := fun x : T => (g.stalkMap x).hom (a.val ⟨g x,trivial⟩)
  have ok : (fun x : ↥(⊤ : T.Opens) => z x.val) ∈ (H.back g).pieces ⊤ := by
    intro i
    obtain ⟨r,e⟩ := localCoeff a i le_top le_rfl
    refine ⟨res inf_le_right ((g.app _).hom r),fun x hx hi => ?_⟩
    change (g.stalkMap x).hom (a.val ⟨g x,trivial⟩) = _ * (g.stalkMap x).hom _
    erw [at_res,e (g x) hi,map_mul,g.germ_stalkMap_apply]
    rfl
  refine ⟨⟨_,ok⟩,fun x => ?_⟩
  change g x ∈ U ↔ IsUnit ((g.stalkMap x).hom _)
  exact (ha (g x)).trans (isUnit_map_iff (g.stalkMap x).hom _).symm

theorem genericEq [AlgebraicGeometry.IsIntegral S] (s t : D.M U) (x y : S)
    (hx : x ∈ U) (hy : y ∈ U) (gen : x = genericPoint S)
    (h : s.val ⟨x,hx⟩ = t.val ⟨x,hx⟩) : s.val ⟨y,hy⟩ = t.val ⟨y,hy⟩ := by
  subst x
  obtain ⟨i,hi⟩ := D.cover y
  have he := (genericPoint_specializes y).mem_open (D.U i).isOpen hi
  obtain ⟨r,hr⟩ := s.property i
  obtain ⟨q,hq⟩ := t.property i
  rw [hr _ hx he,hq _ hx he] at h
  have eq : r = q := germ_injective_of_isIntegral S (genericPoint S)
    (show genericPoint S ∈ U ⊓ D.U i from ⟨hx,he⟩) ((D.unit i _ he).mul_left_inj.mp h)
  rw [hr y hy hi,hq y hy hi,eq]

theorem finiteCover [CompactSpace S] {ι : Type} (V : ι → S.Opens)
    (cover : ∀ x : S, ∃ i, x ∈ V i) :
    ∃ s : Finset ι, ∀ x : S, ∃ i : s, x ∈ V i.val := by
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover (fun i => (V i : Set S))
    (fun i => (V i).isOpen) (fun x _ => Set.mem_iUnion.mpr (cover x))
  refine ⟨s,fun x => ?_⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (h (Set.mem_univ x))
  obtain ⟨a,b⟩ := Set.mem_iUnion.mp hi
  exact ⟨⟨i,a⟩,b⟩

theorem clearOn (hV : IsAffineOpen V) (a : Γ(S,V)) (b : Γ(S,S.basicOpen a)) :
    ∃ m : ℕ, ∀ n ≥ m, ∃ c : Γ(S,V),
      (∀ x (h : x ∈ S.basicOpen a), atO V x (S.basicOpen_le a h) c =
        atO V x (S.basicOpen_le a h) a ^ n * atO _ x h b) ∧
      ∀ x (h : x ∈ V), IsUnit (atO V x h c) → IsUnit (atO V x h a) := by
  let k : S.basicOpen a ≤ V := S.basicOpen_le _
  let alg : Algebra Γ(S,V) Γ(S,S.basicOpen a) := (res k).toAlgebra
  have loc : IsLocalization.Away a Γ(S,S.basicOpen a) := hV.isLocalization_basicOpen a
  obtain ⟨m,c,eq⟩ := IsLocalization.Away.surj a b
  change b * res k a ^ m = res k c at eq
  refine ⟨m+1,fun n hn => ⟨a * (a^(n-(m+1)) * c),?_,?_⟩⟩
  · intro x hx
    have he := congrArg (atO _ x hx) eq
    rw [map_mul,map_pow,at_res,at_res] at he
    rw [map_mul,map_mul,map_pow,← he,show n = (n-(m+1))+m+1 from by omega] -- normalize below
    simp only [Nat.add_assoc, Nat.add_sub_cancel, pow_add, pow_one]
    ring
  · intro x hx h
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_left h

theorem localExtend (a : H.M ⊤) (ha : UnitLocus a U) (t : D.M U) (hV : IsAffineOpen V)
    (i : H.I) (j : D.I) (hi : V ≤ H.U i) (hj : V ≤ D.U j) :
    ∃ m : ℕ, ∀ n ≥ m, ∃ c : ((H.pow n).prod D).M V,
      (∀ x (h : x ∈ V) (k : x ∈ U), c.val ⟨x,h⟩ =
        a.val ⟨x,trivial⟩ ^ n * t.val ⟨x,k⟩) ∧
      ∀ x (h : x ∈ V), IsUnit (c.val ⟨x,h⟩) → x ∈ U := by
  obtain ⟨r,hr⟩ := localCoeff a i le_top hi
  have inside (x : S) (hx : x ∈ V) : x ∈ U ↔ IsUnit (atO V x hx r) := by
    rw [ha,hr x hx]
    exact ⟨fun h => isUnit_of_mul_isUnit_left h,fun h => h.mul (H.unit i _ (hi hx))⟩
  have le : S.basicOpen r ≤ U := fun x h =>
    (inside x (S.basicOpen_le r h)).mpr ((S.mem_basicOpen _ _ _).mp h)
  obtain ⟨s,hs⟩ := localCoeff t j le ((S.basicOpen_le r).trans hj)
  obtain ⟨m,hm⟩ := clearOn hV r s
  refine ⟨m,fun n hn => ?_⟩
  obtain ⟨c,hc,hu⟩ := hm n hn
  refine ⟨((H.pow n).prod D).times (i,j) (le_inf hi hj) c,?_,?_⟩
  · intro x h k
    have hb := (S.mem_basicOpen r x h).mpr ((inside x h).mp k)
    change atO V x h c * (H.f i x ^ n * D.f j x) = _
    rw [hc x hb,hr x h,hs x hb,mul_pow]
    ring
  intro x h un
  exact (inside x h).mpr (hu x h (isUnit_of_mul_isUnit_left
    (show IsUnit (atO V x h c * (H.f i x ^ n * D.f j x)) from un)))

theorem extend [CompactSpace S] [AlgebraicGeometry.IsIntegral S]
    (a : H.M ⊤) (ha : UnitLocus a U) (ne : Nonempty U) (t : D.M U) :
    ∃ m : ℕ, ∀ n ≥ m, ∃ c : ((H.pow n).prod D).M ⊤,
      (∀ x (h : x ∈ U), c.val ⟨x,trivial⟩ = a.val ⟨x,trivial⟩ ^ n * t.val ⟨x,h⟩) ∧
      ∀ x, IsUnit (c.val ⟨x,trivial⟩) → x ∈ U := by
  let R := refineNet (H.prod D)
  obtain ⟨s,hs⟩ := finiteCover R.U (fun x => ⟨x,R.mem x⟩)
  let W := fun i : s => R.U i.val
  choose b hb using fun i : s => localExtend a ha t (R.aff i.val) (R.i i.val).1
    (R.i i.val).2 ((R.sub i.val).trans inf_le_left) ((R.sub i.val).trans inf_le_right)
  refine ⟨Finset.univ.sup b,fun n hn => ?_⟩
  choose c hc hu using fun i : s => hb i n ((Finset.le_sup (f := b) (Finset.mem_univ i)).trans hn)
  let P := (H.pow n).prod D
  obtain ⟨⟨z,hz⟩⟩ := ne
  have gen := (genericPoint_specializes z).mem_open U.isOpen hz
  have agree (i j : s) (x : S) (hi : x ∈ W i) (hj : x ∈ W j) :
      (c i).val ⟨x,hi⟩ = (c j).val ⟨x,hj⟩ := by
    have hg := (genericPoint_specializes x).mem_open (W i ⊓ W j).isOpen ⟨hi,hj⟩
    exact genericEq (Net.restrict (inf_le_left : W i ⊓ W j ≤ W i) (c i))
      (Net.restrict inf_le_right (c j)) _ x hg ⟨hi,hj⟩ rfl
      ((hc i _ hg.1 gen).trans (hc j _ hg.2 gen).symm)
  have all : iSup W = ⊤ := top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (hs x)
  have aux (B : S.Opens) (l : ∀ i, W i ≤ B) (e : iSup W = B) :
      ∃ u : P.M B, ∀ i, Net.restrict (l i) u = c i := by
    subst B
    exact (Net.glue W c agree).exists
  obtain ⟨u,eu⟩ := aux ⊤ (fun _ => le_top) all
  have eq (x : S) (i : s) (hi : x ∈ W i) : u.val ⟨x,trivial⟩ = (c i).val ⟨x,hi⟩ :=
    congrArg (fun v : P.M (W i) => v.val ⟨x,hi⟩) (eu i)
  refine ⟨u,fun x hx => ?_,fun x h => ?_⟩
  · obtain ⟨i,hi⟩ := hs x
    exact (eq x i hi).trans (hc i _ hi hx)
  obtain ⟨i,hi⟩ := hs x
  exact hu i x hi (eq x i hi ▸ h)

theorem promote [CompactSpace S] [AlgebraicGeometry.IsIntegral S] (H D : Net S)
    (V : S → S.Opens) (hx : ∀ x, x ∈ V x)
    (seed : ∀ x : S, ∃ (a : H.M ⊤) (U : S.Opens) (t : D.M U),
      UnitLocus a U ∧ V x ≤ U ∧ ∀ y (h : y ∈ U), y ∈ V x ↔ IsUnit (t.val ⟨y,h⟩)) :
    ∃ n : ℕ, 0 < n ∧ ∃ (s : Finset S) (c : ↥s → ((H.pow n).prod D).M ⊤),
      (∀ i, UnitLocus (c i) (V i.val)) ∧ ∀ y, ∃ i : s, y ∈ V i.val := by
  obtain ⟨s,hs⟩ := finiteCover V (fun x => ⟨x,hx x⟩)
  choose a U t ha le ht using seed
  choose b hb using fun i : s => extend (a i.val) (ha i.val) ⟨⟨i.val,le i.val (hx _)⟩⟩ (t i.val)
  let n := Finset.univ.sup b + 1
  choose c hc hu using fun i : s => hb i n (Nat.le_succ_of_le
    (Finset.le_sup (f := b) (Finset.mem_univ i)))
  refine ⟨n,Nat.succ_pos _,s,c,fun i y => ⟨fun h => ?_,fun h => ?_⟩,hs⟩
  · have l := le i.val h
    rw [hc i y l]
    exact (((ha _ _).mp l).pow n).mul ((ht _ y l).mp h)
  have l := hu i y h
  rw [hc i y l] at h
  exact (ht _ y l).mpr (isUnit_of_mul_isUnit_right h)

end R27Tail65
end

/-! Affine generating loci on the actual sequence of blowups. -/
noncomputable section
namespace R27Tail65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.op IntegralPlane.proper
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory.Limits
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S T : Scheme.{0}}

section Origin
open Twist
abbrev stdF (i : Fin 3) := std (R := ℚ) i
abbrev stdU (i : Fin 3) := (stdF i).U

theorem originPolar : ∃ H : Net (plane ℚ), Polar H := by
  have cv (x : plane ℚ) : ∃ i, x ∈ stdU i := by
    obtain ⟨i,z,rfl⟩ := (coordCover ℚ).exists_eq x
    refine ⟨i,?_⟩
    rw [show stdU i = (stdF i).embed.opensRange from (stdF i).range.symm]
    exact Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩
  let w := fun i x => poly x (stdF i).H
  let r := fun i j => ratio (stdF j) (stdF i).lin
  have eq (i j : Fin 3) (x : plane ℚ) (h : x ∈ stdU j) :
      w i x = Twist.inc x (atO _ x h (r i j)) * w j x := by
    have e := ratio_val (stdF j) (stdF i).lin x h
    rw [pow_one] at e
    exact e.symm
  have tr (i j : Fin 3) : ∃ a : Γ(plane ℚ,stdU i ⊓ stdU j),
      ∀ x (h : x ∈ stdU i ⊓ stdU j), w i x = Twist.inc x (atO _ x h a) * w j x := by
    refine ⟨EndCharts64.res inf_le_right (r i j),fun x h => ?_⟩
    rw [EndCharts64.at_res]
    exact eq i j x h.2
  let p := Net.normalize stdU 2 cv Twist.inc inj w (fun i => unit (stdF i)) tr
  let H := p.val
  obtain ⟨e,_,hu,hf⟩ := p.property
  refine ⟨H,fun x => ?_⟩
  obtain ⟨i,hi⟩ := cv x
  let z := fun y => atO _ y (cv y).choose_spec (r i (cv y).choose)
  have ez (y : plane ℚ) (j : Fin 3) (h : y ∈ stdU j) :
      z y = atO _ y h (r i j) * H.f (e j) y := by
    apply inj y
    apply (unit (stdF (cv y).choose) y (cv y).choose_spec).mul_left_inj.mp
    rw [map_mul,mul_assoc,hf j y h,← eq i j y h]
    exact (eq i _ y (cv y).choose_spec).symm
  have ok : (fun y : ↥(⊤ : (plane ℚ).Opens) => z y.val) ∈ H.pieces ⊤ := by
    intro j
    obtain ⟨k,rfl⟩ := e.surjective j
    let l : (⊤ : (plane ℚ).Opens) ⊓ H.U (e k) ≤ stdU k := inf_le_right.trans (hu k).le
    refine ⟨EndCharts64.res l (r i k),fun y h g => ?_⟩
    erw [EndCharts64.at_res]
    exact ez y k (l ⟨h,g⟩)
  refine ⟨⟨_,ok⟩,stdU i,hi,?_,fun y => ?_⟩
  · rw [show stdU i = (stdF i).embed ''ᵁ ⊤ from
      (stdF i).range.symm.trans (stdF i).embed.image_top_eq_opensRange.symm]
    exact (isAffineOpen_top _).image_of_isOpenImmersion _
  change y ∈ stdU i ↔ IsUnit (z y)
  constructor
  · intro h
    have e1 : atO _ y h (r i i) = 1 := by
      apply inj y
      rw [map_one]
      exact (unit (stdF i) y h).mul_left_inj.mp
        ((eq i i y h).symm.trans (one_mul _).symm)
    rw [ez y i h,e1,one_mul]
    exact H.unit _ y ((hu i).symm ▸ h)
  intro h
  have u : IsUnit (w i y) := by
    rw [eq i (cv y).choose y (cv y).choose_spec]
    exact (h.map (Twist.inc y)).mul (unit (stdF (cv y).choose) y (cv y).choose_spec)
  have hp : y.asHomogeneousIdeal.toIdeal.IsPrime := y.isPrime
  apply (Proj.mem_basicOpen _ _ _).mpr
  exact fun m => ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Twist.A y)
    y.asHomogeneousIdeal.toIdeal (stdF i).H).mpr m) u
end Origin

section IdealLine
variable [AlgebraicGeometry.IsIntegral S] [IsAffineHom (pullback.diagonal (terminal.from S))]

/-- The reference generator need not be invertible, only regular. -/
structure IdealFrames (J : S.IdealSheafData) where
  D : Net S
  e : ∀ x : S, O x
  reg : ∀ x, e x ∈ (O x)⁰
  idx : DivLine.Frame J ≃ D.I
  opens : ∀ i, D.U (idx i) = i.U
  read : ∀ i x h, e x * D.f (idx i) x = atO i.U x h i.r

theorem idealFrames (J : S.IdealSheafData) (eff : IsEffectiveCartier J) :
    Nonempty (IdealFrames J) := by
  classical
  choose e reg he using Division.generator J eff
  have gen (i : DivLine.Frame J) (x : S) (h : x ∈ i.U) :
      ∃ u : O x, IsUnit u ∧ atO i.U x h i.r = e x * u := by
    apply Division.generators (reg x)
    rw [← he,idealAt_affine _ _ i.V h,i.eqn,Ideal.map_span,Set.image_singleton]

  let w := fun (i : DivLine.Frame J) (x : S) =>
    if h : x ∈ i.U then (gen i x h).choose else 1
  have val (i : DivLine.Frame J) (x : S) (h : x ∈ i.U) :
      e x * w i x = atO i.U x h i.r := by
    simp only [w,dite_eq_left h]
    exact (gen i x h).choose_spec.2.symm
  have un (i : DivLine.Frame J) (x : S) (h : x ∈ i.U) : IsUnit (w i x) := by
    simp only [w,dite_eq_left h]
    exact (gen i x h).choose_spec.1
  have ch (i j : DivLine.Frame J) : ∃ u : Γ(S,i.U ⊓ j.U),
      ∀ x (h : x ∈ i.U ⊓ j.U), w i x = atO _ x h u * w j x := by
    let W : S.affineOpens := ⟨i.U ⊓ j.U,IsAffineOpen.inf i.V.property j.V.property⟩
    have l := J.map_ideal (show W ≤ i.V from (inf_le_left : i.U ⊓ j.U ≤ i.U))
    have k := J.map_ideal (show W ≤ j.V from (inf_le_right : i.U ⊓ j.U ≤ j.U))
    rw [i.eqn,Ideal.map_span,Set.image_singleton] at l
    rw [j.eqn,Ideal.map_span,Set.image_singleton] at k
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp
      ((l.trans k.symm).le (Ideal.subset_span (Set.mem_singleton _)))
    refine ⟨u,fun x h => (mul_cancel_left_mem_nonZeroDivisors (reg x)).mp ?_⟩
    rw [val i x h.1,mul_left_comm, val j x h.2,mul_comm]
    have q := congrArg (atO W.val x h) hu
    erw [map_mul,at_res,at_res] at q
    exact q
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨o,_⟩ := covered J eff x
  exact ⟨⟨⟨_,fun i => i.U,o,covered J eff,w,un,ch⟩,e,reg,Equiv.refl _,fun _ => rfl,val⟩⟩

variable {J : S.IdealSheafData} (P : IdealFrames J) {U V : S.Opens}
omit [IsAffineHom (pullback.diagonal (terminal.from S))] [AlgebraicGeometry.IsIntegral S] in
theorem divided (a : Γ(S,U))
    (h : ∀ z ∈ U, ∃ (i : DivLine.Frame J) (l : i.U ≤ U) (c : Γ(S,i.U)),
      z ∈ i.U ∧ res l a = c * i.r ∧
      ∀ x (hx : x ∈ i.U), x ∈ V ↔ IsUnit (atO _ x hx c)) :
    ∃ t : P.D.M U, ∀ x (hx : x ∈ U), x ∈ V ↔ IsUnit (t.val ⟨x,hx⟩) := by
  choose i l c mem eq unit using h
  let v := fun z : ↥U => atO _ z.val (mem _ z.property) (c _ z.property) *
    P.D.f (P.idx (i _ z.property)) z.val
  have mul (z : S) (hz : z ∈ U) (x : S) (hx : x ∈ (i z hz).U) :
      P.e x * (atO _ x hx (c z hz) * P.D.f (P.idx (i z hz)) x) =
        atO U x (l z hz hx) a := by
    rw [mul_left_comm,P.read _ _ hx,← map_mul,← eq,at_res]
  have agree (z : S) (hz : z ∈ U) (x : S) (hx : x ∈ (i z hz).U) :
      v ⟨x,l z hz hx⟩ = atO _ x hx (c z hz) * P.D.f (P.idx (i z hz)) x :=
    (mul_cancel_left_mem_nonZeroDivisors (P.reg x)).mp
      ((mul x _ x (mem x _)).trans (mul z hz x hx).symm)
  have ok : v ∈ P.D.pieces U := by
    intro k
    let B := U ⊓ P.D.U k
    let w := fun y : ↥B => v ⟨y.val,y.property.1⟩ * Ring.inverse (P.D.f k y.val)
    have loc (y : ↥B) : ∃ (W : S.Opens) (b : W ≤ B), y.val ∈ W ∧
        ∃ r : Γ(S,W), ∀ x (hx : x ∈ W), atO W x hx r = w ⟨x,b hx⟩ := by
      let z := y.val
      have hz : z ∈ U := y.property.1
      let F := i z hz
      let W := F.U ⊓ P.D.U k
      let m : W ≤ P.D.U (P.idx F) ⊓ P.D.U k := inf_le_inf (P.opens F).ge le_rfl
      refine ⟨W,inf_le_inf (l z hz) le_rfl,⟨mem z hz,y.property.2⟩,
        res inf_le_left (c z hz) * res m (P.D.tr (P.idx F) k),fun x hx => ?_⟩
      dsimp only [w]
      rw [map_mul,at_res,at_res,agree z hz x hx.1,P.D.tr_spec _ _ _ (m hx),
        ← mul_assoc,mul_assoc _ (P.D.f k x),Ring.mul_inverse_cancel _ (P.D.unit k x hx.2),mul_one]
    obtain ⟨b,hb⟩ := realizeFunctions w loc
    refine ⟨b,fun x hx hk => ?_⟩
    erw [hb]
    dsimp only [w]
    rw [mul_assoc,Ring.inverse_mul_cancel _ (P.D.unit k x hk),mul_one]
  refine ⟨⟨v,ok⟩,fun x hx => ?_⟩
  have u := P.D.unit (P.idx (i x hx)) x ((P.opens _).symm ▸ mem x hx)
  exact (unit x hx x (mem x hx)).trans
    ⟨fun g => g.mul u,fun g => isUnit_of_mul_isUnit_left g⟩
end IdealLine

namespace Affine
variable {A B : Type} [CommRing A] [CommRing B] (i : sp A ⟶ S) [IsOpenImmersion i]
abbrev U := i ''ᵁ ⊤
def sec : A ≃+* Γ(S,U i) :=
  ((i.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv

theorem unit (p : PrimeSpectrum A) (h : i p ∈ U i) (a : A) :
    IsUnit (atO _ (i p) h (sec i a)) ↔ a ∉ p.asIdeal := by
  let e := (@asIso _ _ _ _ (i.stalkMap p) (IsOpenImmersion.instIsIsoCommRingCatStalkMap i p)
    ≪≫ Spec.stalkIso (.of A) p).commRingCatIsoToRingEquiv
  have he : (i.appIso ⊤).inv ≫ S.presheaf.germ (U i) (i p) h ≫ i.stalkMap p =
      (sp A).presheaf.germ ⊤ p trivial := by
    erw [Scheme.Hom.germ_stalkMap,← Category.assoc,Scheme.Hom.appIso_inv_app]
    exact TopCat.Presheaf.germ_res _ _ _ _
  have ee : (Scheme.ΓSpecIso (.of A)).inv ≫ (i.appIso ⊤).inv ≫
      S.presheaf.germ (U i) (i p) h ≫ i.stalkMap p ≫ (Spec.stalkIso (.of A) p).hom =
      CommRingCat.ofHom (algebraMap A (Localization.AtPrime p.asIdeal)) := by
    erw [← Category.assoc _ (i.stalkMap p),← Category.assoc (i.appIso ⊤).inv,he,
      ← Category.assoc,← Spec.algebraMap_stalkIso_inv,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have val : e (atO _ (i p) h (sec i a)) = algebraMap A (Localization.AtPrime p.asIdeal) a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ee) a
  rw [← MulEquiv.isUnit_map e,val]
  exact ⟨fun t m => ((IsLocalization.AtPrime.to_map_mem_maximal_iff
    (Localization.AtPrime p.asIdeal) p.asIdeal a).mpr m) t,
    fun t => IsLocalization.map_units _ (⟨a,t⟩ : p.asIdeal.primeCompl)⟩

theorem equation (J : S.IdealSheafData) (a : A)
    (h : Cartier.source (J.comap i) = Ideal.span {a}) :
    J.ideal ⟨U i,(isAffineOpen_top _).image_of_isOpenImmersion i⟩ =
      Ideal.span {sec i a} := by
  let e := (i.appIso ⊤).symm.commRingCatIsoToRingEquiv
  let t := (Cartier.ringIso A).symm
  have eq : Cartier.topIdeal (J.comap i) = Ideal.span {t a} := by
    rw [← Set.image_singleton,← Ideal.map_span t,← h,Cartier.source]
    exact (Ideal.map_of_equiv (Cartier.ringIso A)).symm
  let W : S.affineOpens := ⟨U i,(isAffineOpen_top _).image_of_isOpenImmersion i⟩
  have he : Cartier.topIdeal (J.comap i) = Ideal.comap e (J.ideal W) :=
    J.ideal_comap_of_isOpenImmersion i ⟨⊤,isAffineOpen_top _⟩
  exact (Ideal.map_comap_eq_self_of_equiv e (J.ideal W)).symm.trans (by
    rw [← he,eq,Ideal.map_span,Set.image_singleton]; rfl)

theorem eval (a : Γ(S,U i)) :
    evalRing i (U := U i) (fun x => ⟨x,trivial,rfl⟩) a = (sec i).symm a :=
  ConcreteCategory.congr_hom (congrArg (· ≫ (Scheme.ΓSpecIso (.of A)).hom)
    (i.appIso_hom ⊤).symm) a

theorem restrict (j : sp B ⟶ T) [IsOpenImmersion j] (p : T ⟶ S) (m : A →+* B)
    (eq : j ≫ p = spMap m ≫ i) (l : U j ≤ p ⁻¹ᵁ U i) (a : A) :
    res l ((p.app _).hom (sec i a)) = sec j (m a) := by
  let x := sec i a
  apply (sec j).symm.injective
  rw [RingEquiv.symm_apply_apply,← eval]
  have hm : (spMap m).appLE ⊤ ⊤ le_rfl = (spMap m).appTop := Scheme.Hom.appLE_eq_app _
  have hl : ⊤ ≤ j ⁻¹ᵁ U j := fun z _ => ⟨z,trivial,rfl⟩
  have hg : ⊤ ≤ i ⁻¹ᵁ U i := fun z _ => ⟨z,trivial,rfl⟩
  have he : p.appLE (U i) (U j) l ≫ j.appLE (U j) ⊤ hl ≫ (Scheme.ΓSpecIso (.of B)).hom =
      (i.appLE (U i) ⊤ hg ≫ (Scheme.ΓSpecIso (.of A)).hom) ≫ CommRingCat.ofHom m := by
    rw [Category.assoc,← Scheme.ΓSpecIso_naturality,← Category.assoc (i.appLE (U i) ⊤ hg)]
    change _ = (i.appLE (U i) ⊤ hg ≫ (spMap m).appTop) ≫ _
    rw [← hm,← Category.assoc,Scheme.Hom.appLE_comp_appLE]
    refine Eq.trans ?_ (congrArg (· ≫ (Scheme.ΓSpecIso (.of B)).hom)
      (Scheme.Hom.appLE_comp_appLE (spMap m) i (U i) ⊤ ⊤ hg le_rfl)).symm
    have same (u v : sp B ⟶ S) (h : u = v) (a : ⊤ ≤ u ⁻¹ᵁ U i) (b : ⊤ ≤ v ⁻¹ᵁ U i) :
        u.appLE (U i) ⊤ a = v.appLE (U i) ⊤ b := by subst v; rfl
    exact congrArg (· ≫ (Scheme.ΓSpecIso (.of B)).hom) (same _ _ eq _ _)
  exact (ConcreteCategory.congr_hom he x).trans (congrArg m
    ((eval i x).trans ((sec i).symm_apply_apply a)))
end Affine

open Rees
theorem affineBase [AlgebraicGeometry.IsIntegral S] (r : S.functionField →+* Kxy)
    {V : S.Opens} (hv : IsAffineOpen V) (ne : Nonempty V) :
    ∃ (A : Subring Kxy) (i : sp A ⟶ S) (_ : IsOpenImmersion i), Affine.U i = V := by
  let t := r.comp (S.germToFunctionField V).hom
  have hinj : Function.Injective t := r.injective.comp (S.germToFunctionField_injective V)
  let e := RingEquiv.ofBijective t.rangeRestrict
    ⟨fun _ _ eq => hinj (congrArg Subtype.val eq), t.rangeRestrict_surjective⟩
  let i : sp t.range ≅ Spec Γ(S,V) := Scheme.Spec.mapIso e.toCommRingCatIso.op
  refine ⟨_,i.hom ≫ hv.fromSpec,inferInstance,?_⟩
  rw [Affine.U,Scheme.Hom.image_top_eq_opensRange,Scheme.Hom.opensRange_comp_of_isIso,
    hv.opensRange_fromSpec]

theorem liftSeed [AlgebraicGeometry.IsIntegral T] (I : S.IdealSheafData)
    (p : T ⟶ S) (b : Blows I p) (P : IdealFrames (I.comap p))
    {A : Subring Kxy} (i : sp A ⟶ S) [IsOpenImmersion i] (y : T) (hy : p y ∈ Affine.U i) :
    ∃ V : T.Opens, y ∈ V ∧ IsAffineOpen V ∧ V ≤ p ⁻¹ᵁ Affine.U i ∧
      ∃ t : P.D.M (p ⁻¹ᵁ Affine.U i),
        ∀ x (h : x ∈ p ⁻¹ᵁ Affine.U i), x ∈ V ↔ IsUnit (t.val ⟨x,h⟩) := by
  let J := Cartier.source (I.comap i)
  let q := projection J
  have bl : Blows (I.comap i) q := Cartier.blows _
  have eff : IsEffectiveCartier (I.comap (q ≫ i)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact bl.cartier
  obtain ⟨k,e,_⟩ := b.universal _ (.inr eff)
  have sq := Global.transition i b bl k e
  have ok : IsOpenImmersion k := IsOpenImmersion.of_isPullback sq.flip inferInstance
  let j := fun d hd nd => chart J d hd nd ≫ k
  have lying (d : A) (hd nd) : j d hd nd ≫ p = spMap (base J d) ≫ i := by
    unfold j
    rw [Category.assoc,e,← Category.assoc]
    exact congrArg (· ≫ i) (toBase J d hd nd)
  have sub (d : A) (hd nd) : Affine.U (j d hd nd) ≤ p ⁻¹ᵁ Affine.U i := by
    rintro _ ⟨w,_,rfl⟩
    exact ⟨spMap (base J d) w,trivial,(congrArg (fun g : sp (C J d) ⟶ S => g w)
      (lying d hd nd)).symm⟩
  have cv (x : T) (hx : x ∈ p ⁻¹ᵁ Affine.U i) :
      ∃ d : A, ∃ hd nd, x ∈ Affine.U (j d hd nd) := by
    obtain ⟨z,_,hz⟩ := (show p x ∈ Affine.U i from hx)
    obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback sq x z hz.symm
    obtain ⟨d,hd,nd,u,hu⟩ := covers J w
    exact ⟨d,hd,nd,u,trivial,(congrArg k hu).trans hw⟩
  obtain ⟨a,ha,na,hit⟩ := cv y hy
  let V := Affine.U (j a ha na)
  refine ⟨V,hit,(isAffineOpen_top _).image_of_isOpenImmersion _,sub a ha na,
    divided P ((p.app _).hom (Affine.sec i a)) ?_⟩
  intro z hz
  obtain ⟨d,hd,nd,mem⟩ := cv z hz
  let g := j d hd nd
  have hI : Cartier.source ((I.comap p).comap g) = Ideal.span {base J d d} := by
    rw [← Scheme.IdealSheafData.comap_comp,lying d hd nd,Scheme.IdealSheafData.comap_comp,
      Cartier.pullSpec]
    exact principal J d hd nd
  have neq : base J d d ≠ 0 := nonZeroDivisors.ne_zero (regular J d nd)
  let F : DivLine.Frame (I.comap p) :=
    ⟨⟨Affine.U g,(isAffineOpen_top _).image_of_isOpenImmersion g⟩,Affine.sec g (base J d d),
      Affine.equation g _ _ hI,fun x hx =>
        (map_ne_zero_iff _ (germ_injective_of_isIntegral _ x hx)).mpr
          ((map_ne_zero_iff _ (Affine.sec g).injective).mpr neq)⟩
  refine ⟨F,sub d hd nd,Affine.sec g (Rees.coeff J d a ha),mem,?_,?_⟩
  · refine (Affine.restrict i g p _ (lying d hd nd) (sub d hd nd) a).trans ?_
    change Affine.sec g (base J d a) = _ * Affine.sec g (base J d d)
    rw [← map_mul,mul_comm,clears J d nd a ha]
  intro x hx
  obtain ⟨w,_,rfl⟩ := (show x ∈ Affine.U g from hx)
  change g w ∈ V ↔ IsUnit (atO (Affine.U g) (g w) hx (Affine.sec g (Rees.coeff J d a ha)))
  rw [Affine.unit g w hx]
  have rel : g w ∈ V ↔ w ∈ (chart J d hd nd) ⁻¹ᵁ (chart J a ha na).opensRange := by
    constructor
    · rintro ⟨v,_,h⟩
      exact Scheme.Hom.mem_opensRange.mpr ⟨v,k.isOpenEmbedding.injective h⟩
    rintro ⟨v,h⟩
    exact ⟨v,trivial,congrArg k h⟩
  rw [rel,Cartier.overlap]
  rfl

theorem stepPolar [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsIntegral T]
    [CompactSpace T] [IsAffineHom (pullback.diagonal (terminal.from T))]
    (r : S.functionField →+* Kxy) (I : S.IdealSheafData) {p : T ⟶ S}
    (b : Blows I p) (H : Net S) (pol : Polar H) : ∃ D : Net T, Polar D := by
  obtain ⟨P⟩ := idealFrames _ b.cartier
  have loc (y : T) : ∃ V : T.Opens, y ∈ V ∧ IsAffineOpen V ∧
      ∃ (a : (H.back p).M ⊤) (U : T.Opens) (t : P.D.M U),
        UnitLocus a U ∧ V ≤ U ∧ ∀ z (h : z ∈ U), z ∈ V ↔ IsUnit (t.val ⟨z,h⟩) := by
    obtain ⟨s,U,hy,hu,hs⟩ := pol (p y)
    obtain ⟨A,i,hi,rfl⟩ := affineBase r hu ⟨⟨p y,hy⟩⟩
    obtain ⟨a,ha⟩ := pull p s hs
    obtain ⟨V,hv,aff,le,t,ht⟩ := liftSeed I p b P i y hy
    exact ⟨V,hv,aff,a,_,t,ha,le,ht⟩
  choose V hv aff seed using loc
  obtain ⟨n,_,s,c,eq,cv⟩ := promote _ _ V hv seed
  refine ⟨((H.back p).pow n).prod P.D,fun x => ?_⟩
  obtain ⟨i,hi⟩ := cv x
  exact ⟨c i,_,hi,aff _,eq i⟩

theorem polarization {f : BinaryPolynomial} {hn : 0 < f.totalDegree} {y : State f}
    {D : Net y.G.Y} (path : Built hn y D) : ∃ H : Net y.G.X, Polar H := by
  induction path with
  | start => exact originPolar
  | @next x y a m _ _ _ _ _ _ _ _ ih =>
    obtain ⟨H,pol⟩ := ih
    have sep : IsSeparated (y.G.π ≫ terminal.from _) := inferInstance
    rw [show y.G.π ≫ terminal.from _ = terminal.from y.G.X from Subsingleton.elim _ _] at sep
    have := QuasiCompact.compactSpace_of_compactSpace y.G.π
    exact stepPolar (rho x).toRingHom _ m.generic H pol
end R27Tail65
end

/-! Both lists use one ample twist. The basis change multiplies the
denominator coordinates. The test section multiplies the numerator. -/
noncomputable section
namespace R27Tail65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.op IntegralPlane.proper
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

variable {S : Scheme.{0}} {H D : Net S} {V : S.Opens}

structure Lists (D : Net S) where
  B : Net S
  ample : Polar B
  n : ℕ
  pos : 0 < n
  N : ℕ
  a : Fin N → B.M ⊤
  c : Fin N → ((B.pow n).prod D).M ⊤
  units : ∀ x : S, ∃ i, IsUnit ((a i).val ⟨x,trivial⟩) ∧ IsUnit ((c i).val ⟨x,trivial⟩)

theorem lists [CompactSpace S] [AlgebraicGeometry.IsIntegral S] (pol : Polar H) (D : Net S) :
    Nonempty (Lists D) := by
  have loc (x : S) : ∃ V : S.Opens, x ∈ V ∧ IsAffineOpen V ∧
      (∃ i, V ≤ D.U i) ∧ ∃ (a : H.M ⊤) (U : S.Opens) (t : H.M U),
        UnitLocus a U ∧ V ≤ U ∧ ∀ y (h : y ∈ U), y ∈ V ↔ IsUnit (t.val ⟨y,h⟩) := by
    obtain ⟨i,hi⟩ := D.cover x
    obtain ⟨a,U,hx,hU,ha⟩ := pol x
    obtain ⟨r,le,mem⟩ := hU.exists_basicOpen_le (V := D.U i) ⟨x,hi⟩ hx
    let t : H.M U := r • Net.restrict le_top a
    refine ⟨S.basicOpen r,mem,hU.basicOpen r,⟨i,le⟩,a,U,t,ha,S.basicOpen_le r,fun y hy => ?_⟩
    change y ∈ S.basicOpen r ↔ IsUnit (atO U y hy r * a.val ⟨y,trivial⟩)
    rw [S.mem_basicOpen r y hy]
    exact ⟨fun u => u.mul ((ha y).mp hy),fun u => isUnit_of_mul_isUnit_left u⟩
  choose V hx aff sub seed using loc
  obtain ⟨m,_,s,a,ha,cv⟩ := promote H H V hx seed
  let B := (H.pow m).prod H
  have bp : Polar B := by
    intro x
    obtain ⟨i,hi⟩ := cv x
    exact ⟨a i,_,hi,aff _,ha i⟩
  choose j hj using sub
  let t := fun i : s => D.times (j i.val) (hj i.val) 1
  choose b hb using fun i : s => extend (a i) (ha i) ⟨⟨i.val,hx _⟩⟩ (t i)
  let n := Finset.univ.sup b + 1
  choose c hc _ using fun i : s => hb i n (Nat.le_succ_of_le
    (Finset.le_sup (f := b) (Finset.mem_univ i)))
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨⟨B,bp,n,Nat.succ_pos _,_,fun i => a (e i),fun i => c (e i),fun x => ?_⟩⟩
  obtain ⟨i,hi⟩ := cv x
  have u := (ha i x).mp hi
  refine ⟨e.symm i,?_⟩
  rw [e.apply_symm_apply,hc i x hi]
  exact ⟨u,(u.pow _).mul ((isUnit_one.map (atO _ x hi)).mul (D.unit _ x (hj i.val hi)))⟩

abbrev ev (p : sp ℂ ⟶ S) := (Scheme.stalkClosedPointTo p).hom
abbrev readAt (s : ∀ x : S, O x) (p : sp ℂ ⟶ S) := ev p (s (supp p))

theorem conjRead (s : ∀ x : S, O x) (p : sp ℂ ⟶ S) :
    readAt s (spMap (starRingEnd ℂ) ≫ p) = star (readAt s p) := by
  let q := spMap (starRingEnd ℂ) ≫ p
  obtain ⟨U,h,a,e⟩ := S.presheaf.exists_germ_eq (x := supp p) (s (supp p))
  have hp := sameSupp (starRingEnd ℂ) p q rfl
  have hz : supp q ∈ U := hp ▸ h
  have eq (x : S) (he : supp p = x) (hx : x ∈ U) : atO _ x hx a = s x := by
    subst x; exact e
  exact (congrArg (ev q) (eq _ hp hz).symm).trans
    ((sameEval _ p q rfl h hz a).symm.trans (congrArg (fun z => star (ev p z)) e))

variable {M : S.Modules} (b e : StalkCoordinates M)
def change (x : S) := b x ((e x).symm 1)

theorem changes (x : S) (t : stalk M x) : b x t = e x t * change b e x := by
  have h : e x t • (e x).symm 1 = t := by
    apply (e x).injective
    rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  exact (congrArg (b x) h.symm).trans (map_smul (b x) _ _)

theorem changeUnit (x : S) : IsUnit (change b e x) :=
  isUnit_of_mul_isUnit_right (show IsUnit (e x ((b x).symm 1) * change b e x) by
    rw [← changes,LinearEquiv.apply_symm_apply]; exact isUnit_one)

namespace Lists
variable (L : Lists D)
def numerator (p : sp ℂ ⟶ S) (i : Fin L.N) :=
  readAt (fun x => (L.a i).val ⟨x,trivial⟩ ^ L.n) p

def denominator (p : sp ℂ ⟶ S) (i : Fin L.N) :=
  readAt (fun x => (L.c i).val ⟨x,trivial⟩ * change b e x) p

theorem positive (p : sp ℂ ⟶ S) :
    ∃ i, L.numerator p i ≠ 0 ∧ L.denominator b e p i ≠ 0 := by
  obtain ⟨i,u,v⟩ := L.units (supp p)
  exact ⟨i,((u.pow L.n).map (ev p)).ne_zero,((v.mul (changeUnit b e _)).map (ev p)).ne_zero⟩

end Lists

theorem scale {N : ℕ} (u : Fin N → ℂ) (c : ℂ) :
    Seat59.size (fun k => u k * c) = Seat59.size u * ‖c‖ := by
  simp only [Seat59.size,norm_mul,Finset.sum_mul]

theorem quotient {N : ℕ} (A C u v : Fin N → ℂ) (s h d : ℂ)
    (_nh : h ≠ 0) (nd : d ≠ 0) (nc : ∃ i, C i ≠ 0)
    (a : ∀ k, A k * s * d = u k * h) (c : ∀ k, C k * d = v k * h) :
    (∃ k, v k ≠ 0) ∧ Seat59.size A / Seat59.size C * ‖s‖ = Seat59.size u / Seat59.size v := by
  obtain ⟨i,hi⟩ := nc
  have nv : v i ≠ 0 := left_ne_zero_of_mul (by rw [← c]; exact mul_ne_zero hi nd)
  refine ⟨⟨i,nv⟩,?_⟩
  have e1 : Seat59.size A * ‖s‖ * ‖d‖ = Seat59.size u * ‖h‖ := by
    rw [← scale,← scale,← scale,show (fun k => A k * s * d) = _ from funext a]
  have e2 : Seat59.size C * ‖d‖ = Seat59.size v * ‖h‖ := by
    rw [← scale,← scale,show (fun k => C k * d) = _ from funext c]
  rw [div_mul_eq_mul_div,div_eq_div_iff (sizePos ⟨i,hi⟩).ne' (sizePos ⟨i,nv⟩).ne']
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr nd)
  rw [mul_right_comm _ (Seat59.size v),e1,mul_assoc (Seat59.size u) (Seat59.size C),e2]
  ring

variable {R : Type} [CommRing R] (g : sp R ⟶ S) [IsOpenImmersion g]

theorem evaluate (a : Γ(S,Affine.U g)) (q : R →+* ℂ) (h : supp (spMap q ≫ g) ∈ Affine.U g) :
    ev (spMap q ≫ g) (atO _ _ h a) = q ((Affine.sec g).symm a) :=
  (evalComp g (U := Affine.U g) (fun x => ⟨x,trivial,rfl⟩) q _ rfl h a).trans
    (congrArg q (Affine.eval g a))

theorem common {N : ℕ} (d : Γ(S,Affine.U g)) (u v : Fin N → Γ(S,S.basicOpen d)) :
    ∃ (m : ℕ) (a c : Fin N → R), ∀ (q : R →+* ℂ) (h : supp (spMap q ≫ g) ∈ S.basicOpen d) k,
      let E := ev (spMap q ≫ g)
      let r := q ((Affine.sec g).symm d)
      E (atO _ _ h (u k)) * r^m = q (a k) ∧ E (atO _ _ h (v k)) * r^m = q (c k) := by
  have aff : IsAffineOpen (Affine.U g) := (isAffineOpen_top _).image_of_isOpenImmersion g
  choose j hj using fun i : Bool × Fin N => clearOn aff d (if i.1 then u i.2 else v i.2)
  let m := Finset.univ.sup j
  choose b hb _ using fun i => hj i m (Finset.le_sup (f := j) (Finset.mem_univ i))
  refine ⟨m,fun k => (Affine.sec g).symm (b (true,k)),fun k => (Affine.sec g).symm (b (false,k)),?_⟩
  intro q h k
  have aux (i : Bool × Fin N) :
      ev (spMap q ≫ g) (atO _ _ h (if i.1 then u i.2 else v i.2)) *
        q ((Affine.sec g).symm d) ^ m = q ((Affine.sec g).symm (b i)) := by
    rw [← evaluate g (b i) q (S.basicOpen_le d h),hb i _ h,map_mul,map_pow,evaluate,mul_comm]
  exact ⟨aux (true,k),aux (false,k)⟩

theorem principal (d : Γ(S,Affine.U g)) (q : R →+* ℂ) :
    supp (spMap q ≫ g) ∈ S.basicOpen d ↔ q ((Affine.sec g).symm d) ≠ 0 := by
  have h : supp (spMap q ≫ g) ∈ Affine.U g := ⟨_,trivial,rfl⟩
  rw [S.mem_basicOpen d _ h,← evaluate g d q h,← isUnit_iff_ne_zero]
  exact (isUnit_map_iff (ev (spMap q ≫ g)) _).symm

def gauge (π : S ⟶ sp ℚ) (L : Lists D)
    (image : ∀ (U : S.Opens) (s : Γ(M,U)), (fun x : ↥U => e x.val (germ M s x.val x.property)) ∈
      D.pieces U) : Gauge π b := by
  refine ⟨L.N,L.numerator,L.denominator b e,fun p => (L.positive b e p).imp (fun _ h => h.1),
    fun p => (L.positive b e p).imp (fun _ h => h.2),
    fun p i => conjRead (fun x => (L.a i).val ⟨x,trivial⟩ ^ L.n) p,
    fun p i => conjRead (fun x => (L.c i).val ⟨x,trivial⟩ * change b e x) p,?_⟩
  intro U s _ R _ i _ hi p
  let x := supp (spMap p ≫ i)
  obtain ⟨k,hk⟩ := L.B.cover x
  obtain ⟨j,hj⟩ := D.cover x
  have hin : Affine.U i ≤ U := by rintro _ ⟨z,_,rfl⟩; exact hi z
  have aff : IsAffineOpen (Affine.U i) := (isAffineOpen_top _).image_of_isOpenImmersion i
  have hm : x ∈ Affine.U i := ⟨_,trivial,rfl⟩
  obtain ⟨d,le,mem⟩ := aff.exists_basicOpen_le (V := L.B.U k ⊓ D.U j) ⟨x,hk,hj⟩ hm
  let W := S.basicOpen d
  let ts : D.M U := ⟨_,image _ s⟩
  obtain ⟨r,hr⟩ := localCoeff ts j ((S.basicOpen_le d).trans hin) (le.trans inf_le_right)
  choose α ha using fun l => localCoeff (L.a l) k le_top (le.trans inf_le_left)
  choose β hb using fun l => localCoeff (L.c l) (k,j) le_top le
  obtain ⟨m,u,v,eq⟩ := common i d (fun l => α l ^ L.n * r) β
  refine ⟨(Affine.sec i).symm d,u,v,(principal i d p).mp mem,?_⟩
  have formula (q : R →+* ℂ) (hq : q ((Affine.sec i).symm d) ≠ 0) :
      (∃ l, q (v l) ≠ 0) ∧ Seat59.size (L.numerator (spMap q ≫ i)) /
        Seat59.size (L.denominator b e (spMap q ≫ i)) *
        ‖OAI.NumberTheory.Vojta.value b s (spMap q ≫ i) (hi _)‖ =
        Seat59.size (fun l => q (u l)) / Seat59.size (fun l => q (v l)) := by
    let z := spMap q ≫ i
    let y := supp z
    have hy := (principal i d q).mpr hq
    let h := L.B.f k y ^ L.n * D.f j y * change b e y
    have un : IsUnit h := (((L.B.unit k y (le hy).1).pow _).mul
      (D.unit j y (le hy).2)).mul (changeUnit b e y)
    apply quotient _ _ _ _ _ (ev z h) (q ((Affine.sec i).symm d) ^ m)
      (un.map _).ne_zero (pow_ne_zero _ hq) ((L.positive b e z).imp (fun _ a => a.2))
    · intro l
      have hs : e y (germ M s y (hi _)) = atO W y hy r * D.f j y := hr _ hy
      change ev z ((L.a l).val ⟨y,trivial⟩ ^ L.n) * ev z (b y (germ M s y (hi _))) * _ = q (u l) * _
      rw [ha l y hy,changes b e y,hs,← (eq q hy l).1]
      dsimp only [h,z,y,W]
      simp only [map_mul,map_pow,mul_pow]
      ring
    intro l
    have hc : (L.c l).val ⟨y,trivial⟩ = atO W y hy (β l) * (L.B.f k y ^ L.n * D.f j y) :=
      hb l y hy
    change ev z ((L.c l).val ⟨y,trivial⟩ * change b e y) * _ = q (v l) * _
    rw [hc,← (eq q hy l).2]
    dsimp only [h,z,y,W]
    simp only [map_mul]
    ring
  exact ⟨(formula p ((principal i d p).mp mem)).1,fun q hq => (formula q hq).2⟩

variable {f : BinaryPolynomial} {hn : 0 < f.totalDegree} {y : State f} {A : ModelData y hn}
  {r : ℕ}

theorem generators (A : ModelData y hn) : Nonempty (Lists A.C) := by
  obtain ⟨H,h⟩ := polarization A.built
  have := QuasiCompact.compactSpace_of_compactSpace y.G.π
  exact lists h A.C

def metric (q : Geometric A r) : Gauge y.G.π q.frames.basis :=
  gauge q.frames.basis q.link.e y.G.π (Classical.choice (generators A))
    (fun _ s => readLocal _ _ _ _ q.link.matchesAt s)

theorem allComplex (q : Geometric A r) :
    Nonempty (Hermitian y.G.π q.frames.basis) := ⟨(metric q).metric⟩
end R27Tail65
end

/-! Properness bounds an affine chart along an ultrafilter. This constructs
a cover even for complex points with transcendental coordinates. -/
noncomputable section
namespace R27Tail65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.op IntegralPlane.proper
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace Compact
open Filter Topology
variable {A B : Type} [CommRing A] [CommRing B]

def box (F : Finset A) (n : ℕ) : Set (A →+* ℂ) := {q | ∀ a ∈ F, ‖q a‖ ≤ n}

def laws (F : Finset A) (n : ℕ) : Set (A → ℂ) :=
  {q | q 0 = 0} ∩ {q | q 1 = 1} ∩
    (⋂ x, ⋂ y, {q | q (x+y) = q x + q y}) ∩
    (⋂ x, ⋂ y, {q | q (x*y) = q x * q y}) ∩ (⋂ x ∈ F, {q | ‖q x‖ ≤ n})

theorem closed (F : Finset A) (n : ℕ) : IsClosed (laws F n) := by
  have ev (x : A) : Continuous (fun f : A → ℂ => f x) := continuous_apply x
  unfold laws
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
  · exact isClosed_eq (ev 0) continuous_const
  · exact isClosed_eq (ev 1) continuous_const
  · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (ev (x+y)) ((ev x).add (ev y))
  · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (ev (x*y)) ((ev x).mul (ev y))
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le (ev x).norm continuous_const

theorem image (F : Finset A) (n : ℕ) :
    (fun q : A →+* ℂ => (q : A → ℂ)) '' box F n = laws F n := by
  ext q
  simp only [laws,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iInter]
  constructor
  · rintro ⟨f,h,rfl⟩
    exact ⟨⟨⟨⟨map_zero f,map_one f⟩,map_add f⟩,map_mul f⟩,h⟩
  rintro ⟨⟨⟨⟨z,o⟩,a⟩,m⟩,h⟩
  exact ⟨{toFun := q, map_zero' := z, map_one' := o, map_add' := a, map_mul' := m},h,rfl⟩

theorem compactBox [Algebra ℚ A] (F : Finset A) (gen : Algebra.adjoin ℚ (F : Set A) = ⊤)
    (n : ℕ) : letI : TopologicalSpace (A →+* ℂ) :=
        .induced (fun p => (p : A → ℂ)) inferInstance
      IsCompact (box F n) := by
  let _ : TopologicalSpace (A →+* ℂ) := .induced (fun p => (p : A → ℂ)) inferInstance
  have bound (x : A) : ∃ r : ℝ, ∀ q ∈ box F n, ‖q x‖ ≤ r := by
    have mem : x ∈ Algebra.adjoin ℚ (F : Set A) := gen.symm ▸ (show x ∈ (⊤ : Subalgebra ℚ A) from trivial)
    induction mem using Algebra.adjoin_induction with
    | mem a ha => exact ⟨n,fun _ h => h a ha⟩
    | algebraMap r =>
      refine ⟨‖(r : ℂ)‖,fun q _ => ?_⟩
      rw [show q (algebraMap ℚ A r) = (r : ℂ) from DFunLike.congr_fun
        (RingHom.ext_rat (q.comp (algebraMap ℚ A)) (Rat.castHom ℂ)) r]
    | add x y _ _ hx hy =>
      obtain ⟨r,hr⟩ := hx
      obtain ⟨s,hs⟩ := hy
      refine ⟨r+s,fun q h => ?_⟩
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (hr q h) (hs q h))
    | mul x y _ _ hx hy =>
      obtain ⟨r,hr⟩ := hx
      obtain ⟨s,hs⟩ := hy
      refine ⟨r*s,fun q h => ?_⟩
      rw [map_mul,norm_mul]
      exact mul_le_mul (hr q h) (hs q h) (norm_nonneg _) ((norm_nonneg _).trans (hr q h))
  choose r hr using bound
  have hc := isCompact_pi_infinite (fun a : A => isCompact_closedBall (0 : ℂ) (r a))
  have ind : IsInducing (fun q : A →+* ℂ => (q : A → ℂ)) := ⟨rfl⟩
  apply ind.isCompact_iff.mpr
  apply hc.of_isClosed_subset (by rw [image]; exact closed _ _)
  rintro _ ⟨q,hq,rfl⟩ a
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hr a q hq)

variable {S : Scheme.{0}}
theorem finite (π : S ⟶ sp ℚ) [IsProper π] {U : S.Opens} (h : IsAffineOpen U) :
    ∃ F : Finset Γ(S,U), ∀ n : ℕ,
      letI : TopologicalSpace (Γ(S,U) →+* ℂ) := .induced (fun p => (p : Γ(S,U) → ℂ)) inferInstance
      IsCompact (box F n) := by
  let t := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv
  have ft := (LocallyOfFiniteType.finiteType_appLE π (isAffineOpen_top _) h (by simp)).comp
      (RingHom.FiniteType.of_surjective t.toRingHom t.surjective)
  let _ := ((π.appLE ⊤ U (by simp)).hom.comp t.toRingHom).toAlgebra
  have fg : Algebra.FiniteType ℚ Γ(S,U) := ft
  obtain ⟨F,hF⟩ := fg.out
  exact ⟨F,compactBox F hF⟩

theorem unique {K : Type} [Field K] (f g : sp K ⟶ sp ℚ) : f = g := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective f
  obtain ⟨b,rfl⟩ := Spec.map_surjective g
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_rat a.hom b.hom))

theorem factor {K : Type} [Field K] (j : sp A ⟶ S) [IsOpenImmersion j] (p : sp K ⟶ S)
    (h : supp p ∈ Affine.U j) : ∃ q : A →+* K, spMap q ≫ j = p := by
  have le : Set.range p ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
    obtain ⟨w,_,e⟩ := h
    exact ⟨w,e⟩
  obtain ⟨q,hq⟩ := Spec.map_surjective (IsOpenImmersion.lift j p le)
  exact ⟨q.hom,by change Spec.map q ≫ j = _; rw [hq,IsOpenImmersion.lift_fac]⟩

section Limit
abbrev u : Ultrafilter ℕ := Ultrafilter.of atTop
abbrev l : Filter ℕ := u
abbrev K := Germ l ℂ
abbrev cls (f : ℕ → ℂ) : K := f

def bounded (a : K) : Prop :=
  ∃ f : ℕ → ℂ, cls f = a ∧ ∃ r : ℝ, ∀ᶠ n in l, ‖f n‖ ≤ r

theorem bound_iff (f : ℕ → ℂ) : bounded (cls f) ↔ ∃ r : ℝ, ∀ᶠ n in l, ‖f n‖ ≤ r := by
  constructor
  · rintro ⟨g,eq,r,h⟩
    refine ⟨r,?_⟩
    filter_upwards [h,Germ.coe_eq.mp eq] with n hn he
    rwa [← he]
  exact fun h => ⟨f,rfl,h⟩

def ring : ValuationSubring K where
  carrier := {a | bounded a}
  zero_mem' := ⟨fun _ => 0,rfl,0,Eventually.of_forall fun _ => (norm_zero).le⟩
  one_mem' := ⟨fun _ => 1,rfl,1,Eventually.of_forall fun _ => (norm_one).le⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,r,h⟩ ⟨g,rfl,s,k⟩
    refine ⟨fun n => f n + g n,rfl,r+s,?_⟩
    filter_upwards [h,k] with n hn kn
    exact (norm_add_le _ _).trans (add_le_add hn kn)
  neg_mem' := by
    rintro _ ⟨f,rfl,r,h⟩
    refine ⟨fun n => -f n,rfl,r,?_⟩
    filter_upwards [h] with n hn
    rwa [norm_neg]
  mul_mem' := by
    rintro _ _ ⟨f,rfl,r,h⟩ ⟨g,rfl,s,k⟩
    refine ⟨fun n => f n * g n,rfl,r*s,?_⟩
    filter_upwards [h,k] with n hn kn
    rw [norm_mul]
    exact mul_le_mul hn kn (norm_nonneg _) ((norm_nonneg _).trans hn)
  mem_or_inv_mem' := by
    intro z
    induction z using Germ.inductionOn with
    | _ f =>
      rcases Ultrafilter.eventually_or.mp (Eventually.of_forall
        (f := l) fun n => le_total ‖f n‖ 1) with h|h
      · exact .inl ⟨f,rfl,1,h⟩
      refine .inr ⟨fun n => (f n)⁻¹,rfl,1,?_⟩
      filter_upwards [h] with n hn
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hn

def rational : ℚ →+* ring :=
  (((Germ.coeRingHom l).comp (Pi.constRingHom ℕ ℂ)).comp (Rat.castHom ℂ)).codRestrict ring
    (fun r => ⟨fun _ => r,rfl,‖(r : ℂ)‖,Eventually.of_forall fun _ => le_rfl⟩)

def limit (p : ℕ → A →+* ℂ) : A →+* K := (Germ.coeRingHom l).comp (RingHom.pi p)

theorem eventually_ne (f : ℕ → ℂ) (h : cls f ≠ 0) : ∀ᶠ n in l, f n ≠ 0 := by
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall
    (f := l) fun n => eq_or_ne (f n) 0) with e|e
  · exact False.elim (h (Germ.coe_eq.mpr e))
  exact e

attribute [local instance high] ValuationRing.isLocalRing

theorem lift (π : S ⟶ sp ℚ) [IsProper π] (p : sp K ⟶ S) :
    ∃ y : sp ring ⟶ S, spMap ring.subtype ≫ y = p := by
  let sq : ValuativeCommSq π := ⟨ring,K,p,spMap rational,⟨unique _ _⟩⟩
  have hc := (inferInstance : IsProper π).toUniversallyClosed
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  let _ := hc.1 sq
  exact ⟨sq.commSq.lift,sq.commSq.fac_left⟩
end Limit

variable {F : Type} [Field F] (j : sp A ⟶ S) [IsOpenImmersion j]
abbrev atField (p : sp F ⟶ S) := (Scheme.stalkClosedPointTo p).hom

theorem evaluate (a : Γ(S,Affine.U j)) (q : A →+* F) (h : supp (spMap q ≫ j) ∈ Affine.U j) :
    atField (spMap q ≫ j) (atO _ _ h a) = q ((Affine.sec j).symm a) :=
  (evalComp j (U := Affine.U j) (fun x => ⟨x,trivial,rfl⟩) q _ rfl h a).trans
    (congrArg q (Affine.eval j a))

theorem principal (d : Γ(S,Affine.U j)) (q : A →+* F) :
    supp (spMap q ≫ j) ∈ S.basicOpen d ↔ q ((Affine.sec j).symm d) ≠ 0 := by
  have h : supp (spMap q ≫ j) ∈ Affine.U j := ⟨_,trivial,rfl⟩
  rw [S.mem_basicOpen d _ h,← evaluate j d q h,← isUnit_iff_ne_zero]
  exact (isUnit_map_iff (atField (spMap q ≫ j)) _).symm

attribute [local instance high] ValuationRing.isLocalRing
variable (p : ℕ → A →+* ℂ) (y : sp ring ⟶ S)
  (eq : spMap ring.subtype ≫ y = spMap (limit p) ≫ j)
omit [IsOpenImmersion j] in
theorem boundedValue {V : S.Opens} (hy : supp y ∈ V) (t : Γ(S,V))
    (h : supp (spMap (limit p) ≫ j) ∈ V)
    (e : spMap ring.subtype ≫ y = spMap (limit p) ≫ j) :
    bounded (atField (spMap (limit p) ≫ j) (atO V _ h t)) := by
  have all : ∀ x, y x ∈ V := by
    intro x
    change x ∈ y ⁻¹ᵁ V
    rw [Scheme.preimage_eq_top_of_closedPoint_mem y hy]
    trivial
  rw [show atField _ _ = _ from evalComp y all ring.subtype _ e.symm h t]
  exact (evalRing y all t).property

include eq in
theorem move {V : S.Opens} (hy : supp y ∈ V) :
    ∀ᶠ n in l, supp (spMap (p n) ≫ j) ∈ V := by
  have h : supp (spMap (limit p) ≫ j) ∈ V := by
    rw [← eq]
    exact allOver y hy trivial
  have a : IsAffineOpen (Affine.U j) := (isAffineOpen_top _).image_of_isOpenImmersion j
  obtain ⟨d,k,hd⟩ := a.exists_basicOpen_le (V := V) ⟨_,h⟩ ⟨_,trivial,rfl⟩
  filter_upwards [eventually_ne (fun n => p n ((Affine.sec j).symm d))
    ((principal j d _).mp hd)] with n hn
  exact k ((principal j d _).mpr hn)

include eq in
theorem control {V : S.Opens} (hy : supp y ∈ V) (t : Γ(S,V)) :
    ∀ᶠ n in l, ∀ h : supp (spMap (p n) ≫ j) ∈ V,
      ‖atField (spMap (p n) ≫ j) (atO V _ h t)‖ ≤ n := by
  have h : supp (spMap (limit p) ≫ j) ∈ V := by
    rw [← eq]
    exact allOver y hy trivial
  have a : IsAffineOpen (Affine.U j) := (isAffineOpen_top _).image_of_isOpenImmersion j
  obtain ⟨d,k,hd⟩ := a.exists_basicOpen_le (V := V) ⟨_,h⟩ ⟨_,trivial,rfl⟩
  obtain ⟨m,hm⟩ := clearOn a d (res k t)
  obtain ⟨c,hc,_⟩ := hm m le_rfl
  let C := (Affine.sec j).symm c
  let D := (Affine.sec j).symm d
  have read {E : Type} [Field E] (q : A →+* E) (nz : q D ≠ 0)
      (hv : supp (spMap q ≫ j) ∈ V) :
      atField (spMap q ≫ j) (atO V _ hv t) = q C / (q D)^m := by
    have g := (principal j d q).mpr nz
    have hx := S.basicOpen_le d g
    apply (eq_div_iff (pow_ne_zero _ nz)).mpr
    unfold C D
    rw [← evaluate j c q hx,hc _ g,map_mul,map_pow,at_res,evaluate,mul_comm]
  have bd := boundedValue j p y hy t h eq
  have nz : limit p D ≠ 0 := (principal j d _).mp hd
  rw [read _ nz] at bd
  obtain ⟨r,hr⟩ := (bound_iff (fun n => p n C / (p n D)^m)).mp bd
  have top : l ≤ atTop := Ultrafilter.of_le _
  filter_upwards [eventually_ne (fun n => p n D) nz,hr,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop r) |>.filter_mono top]
    with n hn hb he
  intro hv
  rw [read _ hn]
  exact hb.trans he

variable {ι : Type} (W : ι → S.Opens) (aff : ∀ i, IsAffineOpen (W i))
  (cv : ∀ x : S, ∃ i, x ∈ W i) (G : ∀ i, Finset Γ(S,W i))

def Good (n : ℕ) (x : sp ℂ ⟶ S) : Prop :=
  ∃ i, ∃ q ∈ box (G i) n, spMap q ≫ (aff i).fromSpec = x

include cv in
theorem boundSource (π : S ⟶ sp ℚ) [IsProper π] (g : sp A ⟶ S) [IsOpenImmersion g] :
    ∃ n, ∀ q : A →+* ℂ, Good W aff G n (spMap q ≫ g) := by
  classical
  by_contra! bad
  choose seq no using bad
  obtain ⟨Y,e⟩ := lift π (spMap (limit seq) ≫ g)
  obtain ⟨i,hi⟩ := cv (supp Y)
  let f := (aff i).fromSpec
  have hY : supp Y ∈ Affine.U f := by
    rw [Affine.U,Scheme.Hom.image_top_eq_opensRange,IsAffineOpen.opensRange_fromSpec]
    exact hi
  have h := move g seq Y e hY
  have all := (eventually_all_finite (G i).finite_toSet).mpr
    (fun a _ => control g seq Y e hY (Affine.sec f a))
  obtain ⟨n,hn,ha⟩ := (h.and all).exists
  obtain ⟨q,hq⟩ := factor f _ hn
  apply no n
  refine ⟨i,q,fun a mem => ?_,hq⟩
  have le := ha a mem hn
  have val (z : sp ℂ ⟶ S) (eq : spMap q ≫ f = z) (hz : supp z ∈ Affine.U f) :
      atField z (atO _ _ hz (Affine.sec f a)) = q a := by
    subst z
    rw [evaluate,RingEquiv.symm_apply_apply]
  rwa [val _ hq] at le

include cv in
theorem bound [Fintype ι] (π : S ⟶ sp ℚ) [IsProper π] :
    ∃ n, ∀ p : sp ℂ ⟶ S, Good W aff G n p := by
  choose m hm using fun i => boundSource W aff cv G π (aff i).fromSpec
  refine ⟨Finset.univ.sup m,fun p => ?_⟩
  obtain ⟨i,hi⟩ := cv (supp p)
  have h : supp p ∈ Affine.U (aff i).fromSpec := by
    rw [Affine.U,Scheme.Hom.image_top_eq_opensRange,IsAffineOpen.opensRange_fromSpec]
    exact hi
  obtain ⟨q,rfl⟩ := factor _ _ h
  obtain ⟨k,r,hr,e⟩ := hm i q
  exact ⟨k,r,fun a ha => (hr a ha).trans
    (Nat.cast_le.mpr (Finset.le_sup (f := m) (Finset.mem_univ i))),e⟩

open NumberField
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op
theorem patches (π : S ⟶ sp ℚ) [IsProper π] {M : S.Modules} (B : LocalFrames M) :
    ∃ P : Seat58.Archimedean π M, ∀ p : sp ℂ ⟶ S, ∃ i, ∃ q ∈ (P.P i).K,
      spMap q ≫ (P.P i).i = p := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  choose V hv mem sub using fun x => exists_isAffineOpen_mem_and_subset (B.mem x)
  obtain ⟨s,hs⟩ := finiteCover V (fun x => ⟨x,mem x⟩)
  let W := fun i : s => V i.val
  have aff : ∀ i, IsAffineOpen (W i) := fun i => hv i.val
  choose G hc using fun i => finite π (aff i)
  obtain ⟨n,hn⟩ := bound W aff hs G π
  let P : ↥s → Seat58.Patch π M := fun i =>
    ⟨B.U i.val,B.t i.val,B.gen i.val,Γ(S,W i),inferInstance,(aff i).fromSpec,inferInstance,
      fun z => sub i.val (by
        change (aff i).fromSpec z ∈ (W i : Set S)
        rw [← (aff i).range_fromSpec]
        exact ⟨_,rfl⟩),spMap (Rat.castHom ℂ),box (G i) n,hc i n,fun _ _ => unique _ _⟩
  have cover (p : sp ℂ ⟶ S) : ∃ i, ∃ q ∈ (P i).K, spMap q ≫ (P i).i = p := hn p
  refine ⟨⟨↥s,inferInstance,P,fun p v => ?_⟩,cover⟩
  obtain ⟨i,q,hq,e⟩ := cover (spMap v.embedding ≫ p.val)
  exact ⟨i,q,hq,e.symm⟩
end Compact
end R27Tail65
end

/-! Retain the same model, old branch and basis through terminal assembly. -/
noncomputable section
namespace R27Tail65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.op IntegralPlane.proper
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open R27Canonical64
attribute [local instance] Seat58.Base.openPlane
variable {f : BinaryPolynomial} {hn : 0 < f.totalDegree} {y : State f}
  {A : ModelData y hn} {r : ℕ}

theorem metrics (q : Geometric A r) :
    Nonempty (Gauge y.G.π q.frames.basis) ∧
    Nonempty (Seat58.Archimedean y.G.π (logLine y.G f r)) :=
  ⟨⟨metric q⟩,⟨(Compact.patches y.G.π q.frames).choose⟩⟩

def comparison (q : Geometric A r) : Comparison A r :=
  ⟨q,metric q,(Compact.patches y.G.π q.frames).choose⟩

theorem uniform (g : BinaryPolynomial) (h : 0 < g.totalDegree) (z : State g)
    (hz : free z) (path : Successor.valid g h z) :
    let A := (realized z h path).choose
    let t := Classical.choice (Trace.history h path)
    t.pt = eta z (oldIndex z t) ∧ (∀ i, A.a t i ≠ 0) ∧
    (∀ x hx, Generates A.D.L A.anchor x hx) ∧
    ∀ r : ℕ, (∀ i, r ∉ exceptions z hz t i) → g-r ≠ 0 →
      IsLogCanonicalBundle z.G.π (Seat59.divisor z.G.base g r) (logLine z.G g r) ∧
      ∀ q : Geometric A r, Nonempty (Gauge z.G.π q.frames.basis) ∧
        ∃ P : Seat58.Archimedean z.G.π (logLine z.G g r),
          Nonempty (Equations (A.charts t (q.link.powers q.laws))
            (q.link.transport q.frames.basis).atlas P q.link.whole) := by
  intro B t
  refine ⟨oldPoint z t,B.nz t,B.D.generates _ B.plane,fun n hr _ =>
    ⟨selectedLog z hz n (EndCharts64.pass hz t n hr) (K z) (canonical z),fun q =>
    ⟨⟨metric q⟩,(comparison q).patches,⟨q.link.equations q.laws q.frames.basis t _⟩⟩⟩⟩

theorem compare (geo : geometricWork) : compareWork := by
  intro g h z hz path t n hr ne sel
  exact (geo g h z hz path n hr ne sel).map comparison

theorem charts (geo : geometricWork) : ChartWork :=
  work (fun _ _ z _ _ => ⟨K z,canonical z⟩) (compare geo)

theorem tails (geo : geometricWork) : Tails := by
  intro g h z hz path t n hr ne
  exact (charts geo g h z hz path n hr ne).map (drop z)

theorem finish (geo : geometricWork) : EndGoal := endGoal (tails geo)

theorem application (tv : Row27.TVSpec) (geo : geometricWork)
    (sectors : R27Smooth62.SectorWork target (sectorT further (endGoal (tails geo))))
    (planes : R27Smooth62.PlaneWork target (planeT further (endGoal (tails geo)))) :
    PolynomialValues.Statement :=
  R27Canonical64.application tv (tails geo) sectors planes

/-- Equality of histories follows on the given path, independently of the level. -/
theorem mapUnique (t u : Trace y) : t.map = u.map := by
  let i : sp BinaryPolynomial ⟶ y.G.X := y.G.base.ι
  have op : IsOpenImmersion i := y.G.base.openPlane
  have dense : Dense (Set.range i) := i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  apply ext_of_fromSpecResidueField_eq t.map u.map model.π (Set.range i) dense _
    (R27Smooth62.ratUnique _ _)
  rintro _ ⟨x,rfl⟩
  let j := y.G.X.fromSpecResidueField (i x)
  have sub : Set.range j ⊆ Set.range i := by
    rintro _ ⟨a,rfl⟩
    exact ⟨x,(Scheme.fromSpecResidueField_apply (i x) a).symm⟩
  have eq := IsOpenImmersion.lift_fac i j sub
  change j ≫ t.map = j ≫ u.map
  exact (congrArg (· ≫ t.map) eq.symm).trans (by
    erw [Category.assoc,show i ≫ t.map = i ≫ u.map from t.plane.trans u.plane.symm,
      ← Category.assoc,eq])

theorem uniqueLift (path : Successor.valid f hn y) (t : Trace y) (z : y.G.X)
    (h : t.map z = Degree.old) : z = t.pt := by
  unfold Successor.valid at path
  induction path with
  | refl =>
    have e := mapUnique t (Trace.startTrace f hn)
    have ht := t.onOld
    rw [e] at h ht
    exact h.trans ht.symm
  | @tail x y path last ih =>
    obtain ⟨_,_,a,m,_⟩ := last
    obtain ⟨u⟩ := Trace.history hn path
    obtain ⟨v,ev,_⟩ := u.advance a m
    have e := (mapUnique t v).trans ev
    have ht := t.onOld
    rw [e,Scheme.Hom.comp_apply] at h ht
    have ne : u.pt ≠ a.pt := fun eq => u.nonclosed (eq.symm ▸ x.closed _ a.mem)
    exact (Successor.offPoint a m u.pt ne).unique (ih u _ h) (ih u _ ht)

theorem fixedHistory (path : Successor.valid f hn y) (u : ℕ → Trace y) :
    let t := Classical.choice (Trace.history hn path)
    ∀ r, u r = t ∧ (u r).pt = t.pt ∧ oldIndex y (u r) = oldIndex y t := by
  intro t n
  have h := mapUnique (u n) t
  have k := uniqueLift path t (u n).pt (by rw [← h]; exact (u n).onOld)
  have ext (v w : Trace y) (hv : v.map = w.map) (kv : v.pt = w.pt) : v = w := by
    cases v; cases w
    cases hv; cases kv; rfl
  have e := ext _ _ h k
  exact ⟨e,k,congrArg (oldIndex y) e⟩

end R27Tail65
end

noncomputable section
namespace R27Tail65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.op IntegralPlane.proper
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open R27Canonical64
theorem legalCase :
  let f : BinaryPolynomial := MvPolynomial.X 0
  let x := (projective61 f Origin62.legal).1
  ∃ (y : State f) (hy : free y) (path : Successor.valid f Origin62.legal y),
    let t := Classical.choice (Trace.history Origin62.legal path)
    step x y 1 1 ∧ mass y = 0 ∧ t.pt = eta y (oldIndex y t) ∧
    ∀ n, ∃ r > n, (∀ i, r ∉ exceptions y hy t i) ∧ f-r ≠ 0 ∧
      IsLogCanonicalBundle y.G.π (Seat59.divisor y.G.base f r) (logLine y.G f r) ∧
      Nonempty (Archimedean y.G.π (logLine y.G f r)) := by
  intro f x
  obtain ⟨_,_,_,⟨a⟩,next⟩ := R27Canonical64.linear
  obtain ⟨y,_,_,st,z,hy,path,old⟩ := next a
  let t := Classical.choice (Trace.history Origin62.legal path)
  refine ⟨y,hy,path,st,z,old,fun n => ?_⟩
  obtain ⟨r,gt,good,_⟩ := arbitrarilyLarge y hy t n
  obtain ⟨_,_,_,_,family⟩ := allLevels f Origin62.legal y hy path
  obtain ⟨log,F,_⟩ := family r good (everyLevel f Origin62.legal r).1
  exact ⟨r,gt,good,(everyLevel f Origin62.legal r).1,log,⟨(Compact.patches y.G.π F).choose⟩⟩

theorem nearMiss :
  (∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree), ¬ free (projective61 f hn).1) ∧
  (∀ r : Bool, ∃ i : Bool, i = r) ∧ ¬ (∃ i : Bool, ∀ r : Bool, i = r) ∧
  ¬ ((2 : ℝ) / 1 * 2 = 1) := by
  refine ⟨R27Canonical64.blocked.2,fun r => ⟨r,rfl⟩,?_,by norm_num⟩
  rintro ⟨i,hi⟩
  exact Bool.false_ne_true ((hi false).symm.trans (hi true))

open Successor63 IsLocalRing
attribute [local instance] Centre.alg Centre.field Centre.fin
/-- On the actual exceptional fibre both directions are defined.
The exceptional equations vanish. The transition is a nonidentity unit. -/
theorem overlapTest {f : BinaryPolynomial} {x : State f} (a : Centre x) :
    ∃ u v : O a.pt, maximalIdeal (O a.pt) = Ideal.span {u,v} ∧
    ∃ (g : Successor63.Chart u v →+* ResidueField (O a.pt))
      (h : Successor63.Chart v u →+* ResidueField (O a.pt)),
    g.comp (incl u v) = residue (O a.pt) ∧ h.comp (incl v u) = residue (O a.pt) ∧
    g (incl u v u) = 0 ∧ h (incl v u v) = 0 ∧
    let t := g (Ideal.Quotient.mk (Successor63.rel u v) Polynomial.X)
    let s := h (Ideal.Quotient.mk (Successor63.rel v u) Polynomial.X)
    t*s = 1 ∧ t ≠ 1 ∧ t ≠ s := by
  have ik : Infinite a.K := Infinite.of_injective (algebraMap ℚ a.K) (algebraMap ℚ a.K).injective
  have inf : Infinite (ResidueField (O a.pt)) := Infinite.of_injective a.residue a.residue.injective
  obtain ⟨u,v,gen,_,_⟩ := Successor63.parameters a
  let K := ResidueField (O a.pt)
  obtain ⟨t,ht⟩ := (Set.finite_singleton (0 : K) |>.insert 1 |>.insert (-1)).exists_notMem
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at ht
  let p := residue (O a.pt)
  have hu : p u = 0 := by
    rw [residue_eq_zero_iff,gen]; exact Ideal.subset_span (by simp)
  have hv : p v = 0 := by
    rw [residue_eq_zero_iff,gen]; exact Ideal.subset_span (by simp)
  have e : p u * t = p v := by rw [hu,hv,zero_mul]
  have d : p v * t⁻¹ = p u := by rw [hu,hv,zero_mul]
  let g := toChart p t e
  let h := toChart p t⁻¹ d
  have eg : g.comp (incl u v) = p := toChart_incl _ _ _
  have eh : h.comp (incl v u) = p := toChart_incl _ _ _
  refine ⟨u,v,gen,g,h,eg,eh,(DFunLike.congr_fun eg u).trans hu,(DFunLike.congr_fun eh v).trans hv,?_⟩
  have ni : t ≠ t⁻¹ := by
    intro he
    have q : t * t = 1 := (congrArg (t * ·) he).trans (mul_inv_cancel₀ ht.2.2)
    have z : (t-1)*(t+1) = 0 := by linear_combination q
    rcases mul_eq_zero.mp z with w|w
    · exact ht.2.1 (sub_eq_zero.mp w)
    exact ht.1 (eq_neg_of_add_eq_zero_left w)
  simpa only [g,h,toChart,Ideal.Quotient.lift_mk,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
    using And.intro (mul_inv_cancel₀ ht.2.2) (And.intro ht.2.1 ni)
end R27Tail65
end
/-! The analytic fields are nonvacuous even before the level comparison. -/
noncomputable section
namespace R27Tail65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.op IntegralPlane.proper
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

theorem actualPowers {S : Scheme.{0}} (D : Net S) (a : D.M ⊤) (n : ℕ) :
    ∃ t : (D.pow n).M ⊤, ∀ x, t.val ⟨x,trivial⟩ = a.val ⟨x,trivial⟩ ^ n := by
  have ok : (fun x : ↥(⊤ : S.Opens) => a.val x ^ n) ∈ (D.pow n).pieces ⊤ := by
    intro i
    obtain ⟨r,hr⟩ := a.property i
    refine ⟨r^n,fun x hx hi => ?_⟩
    change a.val ⟨x,hx⟩ ^ n = _ * D.f i x ^ n
    erw [hr x hx hi,mul_pow,map_pow]
    rfl
  exact ⟨⟨_,ok⟩,fun _ => rfl⟩

attribute [local instance] Seat58.Patch.ring
/-- Simultaneous data, including the actual fields of the comparison used by supply.
The fixed refinement is over the integers. Its index set and the twisting lists
are chosen before the level, the comparison and every complex point. -/
theorem simultaneous {f : BinaryPolynomial} {hn : 0 < f.totalDegree} {y : State f}
    (A : ModelData y hn) :
    ∃ (L : Lists A.C) (s : Finset y.G.Y),
      (∀ i, ∃ a : (L.B.pow L.n).M ⊤, ∀ x, a.val ⟨x,trivial⟩ = (L.a i).val ⟨x,trivial⟩ ^ L.n) ∧
      (∀ z : y.G.Y, ∃ i : s, z ∈ (refineNet A.D).U i.val) ∧
      ∀ (r : ℕ) (q : Geometric A r),
        (comparison q).gauge.N = L.N ∧
        HEq (comparison q).gauge.A L.numerator ∧
        HEq (comparison q).gauge.C (L.denominator q.frames.basis q.link.e) ∧
        (q.link.transport q.frames.basis).finiteCover.choose = s ∧
        (∀ p : sp ℂ ⟶ y.G.X, ∃ i, ∃ u ∈ ((comparison q).patches.P i).K,
          spMap u ≫ ((comparison q).patches.P i).i = p) := by
  let _ := y.G.project
  have := QuasiCompact.compactSpace_of_compactSpace y.G.p
  let F := refineNet A.D
  have cv := finiteCover F.U (fun z => ⟨z,F.mem z⟩)
  let L := Classical.choice (generators A)
  refine ⟨L,cv.choose,fun i => actualPowers L.B (L.a i) L.n,cv.choose_spec,fun r q => ?_⟩
  exact ⟨rfl,HEq.rfl,HEq.rfl,rfl,(Compact.patches y.G.π q.frames).choose_spec⟩

theorem intrinsic {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S] [CompactSpace S]
    {H : Net S} (pol : Polar H) (π : S ⟶ sp ℚ) {M : S.Modules} (line : IsLine M)
    (b : StalkCoordinates M) : Nonempty (Gauge π b) := by
  classical
  choose U mem he using line
  let E := fun x => (Classical.choice (he x)).symm
  let s := fun x => Frames.frame M (U x) (E x)
  let w := fun i (x : S) => if h : x ∈ U i then b x (germ M (s i) x h) else 1
  have hw (i x : S) (h : x ∈ U i) : b x (germ M (s i) x h) = w i x := by
    simp only [w,dite_eq_left h]
  have un (i x : S) (h : x ∈ U i) : IsUnit (w i x) := by
    rw [← hw i x h]
    exact (coordUnit b _ _ _).mp (Frames.generator M _ (E i) x h)
  have tr (i j : S) : ∃ a : Γ(S,U i ⊓ U j), ∀ x (h : x ∈ U i ⊓ U j),
      w i x = atO _ x h a * w j x := by
    let k : U i ⊓ U j ≤ U i := inf_le_left
    let l : U i ⊓ U j ≤ U j := inf_le_right
    obtain ⟨a,ha⟩ := (Frames.bij M _ (E j) l).surjective
      (M.presheaf.map (homOfLE k).op (s i))
    refine ⟨a,fun x h => ?_⟩
    have eq := Frames.at_times M _ (E j) l x h a
    rw [ha] at eq
    have g : germ M (s i) x h.1 = atO _ x h a • germ M (s j) x h.2 :=
      (M.presheaf.germ_res_apply (homOfLE k) x h (s i)).symm.trans eq
    rw [← hw i x h.1,← hw j x h.2,g,map_smul,smul_eq_mul]
  let D : Net S := ⟨S,U,genericPoint S,fun x => ⟨x,mem x⟩,w,un,tr⟩
  obtain ⟨L⟩ := lists pol D
  exact ⟨gauge b b π L (fun _ t => readLocal M D b s hw t)⟩

theorem unconditional (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f)
    (hy : free y) (path : Successor.valid f hn y) :
    let t := Classical.choice (Trace.history hn path)
    ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
    ∃ F : LocalFrames (logLine y.G f r), Nonempty (Gauge y.G.π F.basis) ∧
      Nonempty (Seat58.Archimedean y.G.π (logLine y.G f r)) := by
  let A := (realized y hn path).choose
  obtain ⟨H,h⟩ := polarization A.built
  have := QuasiCompact.compactSpace_of_compactSpace y.G.π
  intro t r hr _
  have line := R27Canonical64.logIsLine
    (selectedLog y hy r (EndCharts64.pass hy t r hr) (R27Canonical64.K y)
      (R27Canonical64.canonical y))
  obtain ⟨F,_⟩ := Frames.localFrames _ line
  exact ⟨F,intrinsic h _ line F.basis,⟨(Compact.patches _ F).choose⟩⟩
end R27Tail65
end
