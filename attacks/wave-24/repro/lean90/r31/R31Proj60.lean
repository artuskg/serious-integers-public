import R31Model59
import R31Packet59

set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Proj60
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

section Quotient
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  (G : ℕ → Submodule K A) [GradedAlgebra G] (I : Ideal A)

/-- Use the images of the actual homogeneous pieces, with no saturation. -/
def pieces (d : ℕ) : Submodule K (A ⧸ I) :=
  (G d).map (Ideal.Quotient.mkₐ K I).toLinearMap

theorem pieces_internal (hI : I.IsHomogeneous G) : DirectSum.IsInternal (pieces G I) := by
  let m := (Ideal.Quotient.mkₐ K I).toLinearMap
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    rintro _ ⟨x,hx,rfl⟩ hy
    have hz : m x ∈ (⨆ j, ⨆ (_ : j ≠ i), G j).map m := by
      simpa only [Submodule.map_iSup,pieces,m] using hy
    obtain ⟨y,hy',he⟩ := hz
    have hker : (⨆ j, ⨆ (_ : j ≠ i), G j) ≤ LinearMap.ker (GradedAlgebra.proj G i) := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      intro a ha
      exact DirectSum.decompose_of_mem_ne G ha hj
    have hy0 := LinearMap.mem_ker.mp (hker hy')
    have hx0 : x - y ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (show m (x-y) = 0 by
      rw [map_sub,he,sub_self])
    have h : GradedAlgebra.proj G i (x-y) ∈ I := hI i hx0
    rw [map_sub,hy0,sub_zero,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_same G hx] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  · unfold pieces
    rw [← Submodule.map_iSup,(DirectSum.Decomposition.isInternal G).submodule_iSup_eq_top,
      Submodule.map_top,LinearMap.range_eq_top]
    exact Ideal.Quotient.mk_surjective

@[instance_reducible] def grades (hI : I.IsHomogeneous G) : GradedAlgebra (pieces G I) := by
  letI : SetLike.GradedMonoid (pieces G I) := {
    one_mem := ⟨1,SetLike.one_mem_graded G,map_one (Ideal.Quotient.mkₐ K I)⟩
    mul_mem := by
      rintro i j _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a*b,SetLike.mul_mem_graded ha hb,map_mul (Ideal.Quotient.mkₐ K I) a b⟩ }
  exact (pieces_internal G I hI).gradedAlgebra

end Quotient

section Scaling
variable {K R ι : Type} [CommRing K] [CommRing R] [Algebra K R]

theorem scaling {p : MvPolynomial ι K} {n : ℕ} (hp : p.IsHomogeneous n)
    (x : ι → R) (b : R) :
    aeval (fun i => b * x i) p = b^n * aeval x p := by
  rw [p.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [aeval_monomial,aeval_monomial,hp.degree_eq_sum_deg_support hd,← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib]
  ring
end Scaling

section DegreeZero
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  (G : ℕ → Submodule K A) [GradedAlgebra G] (f : A)
open HomogeneousLocalization
local notation "L" => Localization.Away f
local notation "Z" => HomogeneousLocalization.Away G f

@[instance_reducible] def scalar : Algebra K Z :=
  ((algebraMap (G 0) Z).comp (algebraMap K (G 0))).toAlgebra

attribute [local instance] scalar

def inc : Z →ₐ[K] L :=
  { algebraMap Z L with
    commutes' := by
      intro a
      change algebraMap Z L (algebraMap (G 0) Z (algebraMap K (G 0) a)) = _
      rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply K A L]
      rw [IsScalarTower.algebraMap_apply (G 0) A L]
      rfl }

theorem inj_inc : Function.Injective (inc G f) :=
  HomogeneousLocalization.val_injective (Submonoid.powers f)

variable {G f}
theorem clear (hf : f ∈ G 1) (n : ℕ) (x : A) (hx : x ∈ G (n • (1 : ℕ))) :
    inc G f (Away.mk G hf n x hx) * algebraMap A L f ^ n = algebraMap A L x := by
  change (Away.mk G hf n x hx).val * _ = _
  rw [Away.val_mk,Localization.mk_eq_mk',← map_pow]
  exact IsLocalization.mk'_spec _ _ _

def ratio (hf : f ∈ G 1) {a : A} (ha : a ∈ G 1) : Z :=
  Away.mk G hf 1 a (by simpa using ha)

theorem numerator (hf : f ∈ G 1) {a : A} (ha : a ∈ G 1) :
    inc G f (ratio hf ha) * algebraMap A L f = algebraMap A L a := by
  simpa only [ratio,pow_one] using clear hf 1 a (by simpa using ha)

theorem self_ratio (hf : f ∈ G 1) : ratio hf hf = 1 := by
  apply inj_inc G f
  apply (IsLocalization.Away.algebraMap_isUnit (S := L) f).mul_right_cancel
  rw [numerator,map_one,one_mul]
end DegreeZero

open R31Model59 R31Recipes58 R31Expand56 R31Producer57 R31Query57 R31Target57 R31Walk57
open Row31 Row31.Machine OAI.NumberTheory.EffectiveVojta R31Expand56.Ready
open CategoryTheory AlgebraicGeometry
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] scalar

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {α : K} {σ : K →+* ℂ} {q : Request} {u : Cert} {v w : Pivot}
  (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)

theorem decode_homogeneous (α : K) (m : ℕ) {p : Poly} (hp : homog p = true) :
    (p.val α m).IsHomogeneous (degreeP p) := by
  simp only [homog,Bool.not_eq_true',List.any_eq_false,Bool.not_eq_false,
    same,decide_eq_true_eq] at hp
  let X' := fun i : ℕ => if h : i < m then (X (⟨i,h⟩ : Fin m) : MvPolynomial (Fin m) K) else 0
  have word (w : List ℕ) : (w.map X').prod.IsHomogeneous w.length := by
    induction w with
    | nil => exact isHomogeneous_one _ _
    | cons i w ih =>
      have h : (X' i).IsHomogeneous 1 := by
        unfold X'
        split
        · exact isHomogeneous_X _ _
        · exact isHomogeneous_zero _ _ _
      rw [List.map_cons,List.prod_cons,List.length_cons,Nat.add_comm]
      exact h.mul ih
  generalize hn : degreeP p = n at *
  clear hn
  induction p with
  | nil => exact isHomogeneous_zero _ _ _
  | cons a p ih =>
    unfold Poly.val OAI.NumberTheory.Transcendence.Effective.decodePoly
    rw [List.map_cons,List.sum_cons]
    apply IsHomogeneous.add
    · rw [← hp a List.mem_cons_self]
      exact (word a.1).C_mul _
    · exact ih fun t ht => hp t (List.mem_cons_of_mem _ ht)

def cone (q : Request) (u : Cert) : PatchData := ⟨widthQ q u.1.1,u.1.1.1.2,unitP⟩
local notation "N" => PatchData.n (cone q u)
local notation "A" => PatchData.Base (cone q u) α
local notation "M" => homogeneousSubmodule (Fin N) K

include hu in
theorem homogeneous (α : K) : ((cone q u).ideal α).IsHomogeneous M := by
  apply (Ideal.IsHomogeneous.iff_exists _ _).mpr
  let S : Set (MvPolynomial (Fin N) K) := {p | ∃ l ∈ u.1.1.1.2, l.val α N = p}
  refine ⟨{z | z.val ∈ S},?_⟩
  change Ideal.span S = _
  congr 1
  ext p
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact ⟨⟨_,degreeP l,decode_homogeneous α N ((shape_info hu).1 _ hl).2⟩,⟨l,hl,rfl⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact hz

def grading (α : K) (_hu : R31Recipes58.verify q u = true) : ℕ → Submodule K ((cone q u).Base α) :=
  pieces (homogeneousSubmodule (Fin (widthQ q u.1.1)) K) ((cone q u).ideal α)

instance gradingInst (α : K) : GradedAlgebra (grading α hu) :=
  grades _ _ (homogeneous hu α)

local notation "G" => grading α hu
local notation "Xc" => PatchData.coord (cone q u) α

theorem linear_coord (α : K) (j : ℕ) : (cone q u).coord α j ∈ grading α hu 1 := by
  by_cases hj : j < N
  · rw [(cone q u).coord_small α (⟨j,hj⟩ : Fin N)]
    exact ⟨_,isHomogeneous_X K (⟨j,hj⟩ : Fin N),rfl⟩
  · rw [PatchData.coord_bounded _ _ _ (Nat.le_of_not_lt hj)]
    exact Submodule.zero_mem _

abbrev space (α : K) : Scheme.{0} := Proj (grading α hu)

def standard (α : K) (v : Pivot) : (space hu α).Opens :=
  Proj.basicOpen (grading α hu) ((cone q u).coord α (slot q v))

theorem covers (α : K) (x : space hu α) : ∃ v ∈ pivots q u.1.1, x ∈ standard hu α v := by
  let f := fun i : Fin N => (cone q u).coord α i.val
  have he : Algebra.adjoin (↥(grading α hu 0)) (Set.range f) = ⊤ := by
    apply top_unique
    intro y hy
    clear hy
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact (Algebra.adjoin (↥(grading α hu 0)) (Set.range f)).algebraMap_mem
        ⟨_,⟨_,isHomogeneous_C (Fin N) a,rfl⟩⟩
    | add p t hp ht => rw [map_add]; exact add_mem hp ht
    | mul_X p i hp =>
      rw [map_mul,← (cone q u).coord_small α i]
      exact mul_mem hp (Algebra.subset_adjoin ⟨i,rfl⟩)
  have ht := Proj.iSup_basicOpen_eq_top' (grading α hu) f (fun i => ⟨1,linear_coord hu α i⟩) he
  have hx : x ∈ ⨆ i, Proj.basicOpen (grading α hu) (f i) := by rw [ht]; exact trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨b,k,h⟩ := slot_surj (m := u.1.1.1.1.length) (n := dimQ q + 1) i.isLt (Nat.succ_pos _)
  refine ⟨(b.val,k.val),pivot_mem b.isLt k.isLt,?_⟩
  unfold standard
  rw [show slot q (b.val,k.val) = i.val from h]
  exact hi

section Compare
local notation "B" => PatchData.Base (chart q (Prod.fst (Prod.fst u)) v) α
local notation "Xb" => PatchData.coord (chart q (Prod.fst (Prod.fst u)) v) α
local notation "F" => Xc (slot q v)
local notation "Z" => HomogeneousLocalization.Away G F
local notation "L" => Localization.Away F

theorem pivot_one (α : K) (q : Request) (u : Cert) (v : Pivot) :
    (chart q u.1.1 v).coord α (slot q v) = 1 := by
  have h := (chart q u.1.1 v).base_zero α _ List.mem_cons_self
  rwa [ev_sub,ev_atom,ev_unit,sub_eq_zero] at h

def ratios (α : K) (v : Pivot) (i : ℕ) :
    HomogeneousLocalization.Away (grading α hu) ((cone q u).coord α (slot q v)) :=
  ratio (linear_coord hu α (slot q v)) (linear_coord hu α i)

theorem scaled_coord (i : ℕ) :
    inc G F (ratios hu α v i) = IsLocalization.Away.invSelf F * algebraMap A L (Xc i) := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := L) F).mul_right_cancel
  rw [ratios,numerator,mul_right_comm,mul_comm (IsLocalization.Away.invSelf F),
    IsLocalization.Away.mul_invSelf,one_mul]

theorem forward (α : K) (v : Pivot) :
    ∃ f : (chart q u.1.1 v).Base α →ₐ[K]
        HomogeneousLocalization.Away (grading α hu) ((cone q u).coord α (slot q v)),
      f ∘ (chart q u.1.1 v).coord α = ratios hu α v := by
  apply PatchData.base_lift
  · intro i hi
    apply inj_inc
    rw [scaled_coord,PatchData.coord_bounded (cone q u) _ _ hi,map_zero,mul_zero,map_zero]
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · rw [ev_sub,ev_atom,ev_unit,sub_eq_zero]
    exact self_ratio _
  let t := (cone q u).coord α (slot q v)
  let l := Algebra.algHom K ((cone q u).Base α) (Localization.Away t)
  apply inj_inc
  rw [map_ev,map_zero]
  have he : inc (grading α hu) t ∘ ratios hu α v =
      fun j => IsLocalization.Away.invSelf t * (l ∘ (cone q u).coord α) j :=
    funext fun j => scaled_coord hu j
  rw [he,ev_homog ((shape_info hu).1 _ hp).2,← map_ev,
    PatchData.base_zero _ _ _ hp,map_zero,mul_zero]

theorem backward (α : K) (q : Request) (u : Cert) (v : Pivot) :
    let a := (cone q u).coord α
    ∃ g : Localization.Away (a (slot q v)) →ₐ[K] (chart q u.1.1 v).Base α,
      ∀ i, g (algebraMap _ _ (a i)) = (chart q u.1.1 v).coord α i := by
  intro a
  let C := chart q u.1.1 v
  obtain ⟨p,hp⟩ := (cone q u).base_lift (α := α) (x := C.coord α)
    (C.coord_bounded α) (fun l h => C.base_zero α l (List.mem_cons_of_mem _ h))
  have ht : p (a (slot q v)) = 1 := (congrFun hp _).trans (pivot_one α q u v)
  have hu' : ∀ y : Submonoid.powers (a (slot q v)), IsUnit (p y.val) := by
    rintro ⟨_,n,rfl⟩
    rw [map_pow,ht,one_pow]
    exact isUnit_one
  refine ⟨IsLocalization.liftAlgHom hu',fun i => ?_⟩
  rw [IsLocalization.liftAlgHom_apply,IsLocalization.lift_eq]
  exact congrFun hp i

/-- Degree controls the scalar on *every* lift of a homogeneous numerator. -/
theorem scale_map {d : ℕ} {a : A} (ha : a ∈ G d) (f g : A →ₐ[K] R) (t : R)
    (h : ∀ i, f (Xc i) = t * g (Xc i)) : f a = t^d * g a := by
  obtain ⟨p,hp,rfl⟩ := ha
  let m := Ideal.Quotient.mkₐ K ((cone q u).ideal α)
  have he (l : A →ₐ[K] R) :
      l.comp m = aeval (fun i : Fin N => l (Xc i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X,PatchData.coord_small]
    rfl
  change (f.comp m) p = t^d * (g.comp m) p
  rw [he,he,show (fun i : Fin N => f (Xc i)) = (fun i : Fin N => t * g (Xc i)) from
    funext fun i => h i.val]
  exact scaling hp (fun i : Fin N => g (Xc i)) t

theorem dehom_fraction {g : L →ₐ[K] B} (hg : ∀ i, g (algebraMap A L (Xc i)) = Xb i)
    (n : ℕ) (a : A) (ha : a ∈ G (n • (1:ℕ))) :
    g (inc G F (HomogeneousLocalization.Away.mk G (linear_coord hu α (slot q v)) n a ha)) =
    g (algebraMap A L a) := by
  have he := congrArg g (clear (linear_coord hu α (slot q v)) n a ha)
  rwa [map_mul,map_pow,hg,pivot_one,one_pow,mul_one] at he

theorem torsion {g : L →ₐ[K] B} (hg : ∀ i, g (algebraMap A L (Xc i)) = Xb i)
    (a : A) (n : ℕ) (ha : F ^ n * a = 0) : g (algebraMap A L a) = 0 := by
  have he := congrArg g (congrArg (algebraMap A L) ha)
  rwa [map_mul,map_pow,map_zero,map_mul,map_pow,hg,pivot_one,one_pow,one_mul,map_zero] at he

/-- Both substitutions on the real pivot quotient and the degree-zero ring. -/
theorem comparison :
    ∃ e : B ≃ₐ[K] Z, e ∘ Xb = ratios hu α v ∧
      ∃ g : L →ₐ[K] B, (∀ i, g (algebraMap A L (Xc i)) = Xb i) ∧
        ∀ z, e.symm z = g (inc G F z) := by
  obtain ⟨f,hf⟩ := forward hu α v
  obtain ⟨g,hg⟩ := backward α q u v
  let i := inc G F
  let j := Algebra.algHom K A L
  let r := g.comp i
  have hs : f.comp r = AlgHom.id K Z := by
    apply AlgHom.ext
    intro z
    obtain ⟨n,a,ha,rfl⟩ := HomogeneousLocalization.Away.mk_surjective G
      (linear_coord hu α (slot q v)) z
    change f (g (inc G F _)) = _
    rw [dehom_fraction hu hg]
    apply inj_inc
    apply ((IsLocalization.Away.algebraMap_isUnit (S := L) F).pow n).mul_right_cancel
    rw [AlgHom.id_apply,clear]
    have he : a ∈ G n := by simpa using ha
    let t : L := IsLocalization.Away.invSelf F
    have hscale := scale_map hu he (i.comp (f.comp (g.comp j))) j t (by
      intro k
      change inc G F (f (g (algebraMap A L (Xc k)))) = _
      rw [hg,show f (Xb k) = ratios hu α v k from congrFun hf k]
      exact scaled_coord hu k)
    change (i.comp (f.comp (g.comp j))) a * _ = j a
    rw [hscale,mul_comm (t ^ n),mul_assoc,← mul_pow,
      mul_comm t,show algebraMap A L F * t = 1 from IsLocalization.Away.mul_invSelf F,one_pow,mul_one]
  have hr : r.comp f = AlgHom.id K B := by
    apply PatchData.base_ext
    funext k
    change g (inc G F (f (Xb k))) = Xb k
    rw [show f (Xb k) = ratios hu α v k from congrFun hf k,ratios,ratio,
      dehom_fraction hu hg,hg]
  exact ⟨AlgEquiv.ofAlgHom f r hs hr,hf,g,hg,fun _ => rfl⟩

theorem standard_iso :
    ∃ e : B ≃ₐ[K] Z, e ∘ Xb = ratios hu α v ∧
      Nonempty ((standard hu α v).toScheme ≅ AlgebraicGeometry.Spec (CommRingCat.of B)) := by
  obtain ⟨e,he,_⟩ := comparison (α := α) (v := v) hu
  exact ⟨e,he,⟨Proj.basicOpenIsoSpec G F (linear_coord hu α (slot q v)) (Nat.succ_pos _) ≪≫
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op⟩⟩
end Compare

section Restrictions
open HomogeneousLocalization

def meet (α : K) (v w : Pivot) : (space hu α).Opens :=
  Proj.basicOpen (grading α hu) ((cone q u).coord α (slot q v) * (cone q u).coord α (slot q w))

def sectionRatio (α : K) (v : Pivot) (j : ℕ) : Γ(space hu α,standard hu α v) :=
  Proj.awayToSection (grading α hu) ((cone q u).coord α (slot q v)) (ratios hu α v j)

theorem section_self (α : K) (v : Pivot) : sectionRatio hu α v (slot q v) = 1 := by
  unfold sectionRatio ratios
  rw [self_ratio]
  exact map_one _

theorem fraction_product (v w : Pivot) (j : ℕ) :
    awayMap G (linear_coord hu α (slot q w)) (rfl : Xc (slot q v) * Xc (slot q w) = _)
        (ratios hu α v (slot q w)) *
      awayMap G (linear_coord hu α (slot q v)) (mul_comm (Xc (slot q v)) (Xc (slot q w)))
        (ratios hu α w j) =
    awayMap G (linear_coord hu α (slot q w)) (rfl : Xc (slot q v) * Xc (slot q w) = _)
        (ratios hu α v j) := by
  unfold ratios ratio
  rw [awayMap_mk,awayMap_mk,awayMap_mk]
  apply val_injective _
  rw [val_mul,Away.val_mk,Away.val_mk,Away.val_mk,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [Submonoid.coe_mul,pow_one]
  ring

theorem section_product (j : ℕ) (hv : meet hu α v w ≤ standard hu α v)
    (hw : meet hu α v w ≤ standard hu α w) :
    ((space hu α).presheaf.map (homOfLE hv).op) (sectionRatio hu α v (slot q w)) *
    ((space hu α).presheaf.map (homOfLE hw).op) (sectionRatio hu α w j) =
    ((space hu α).presheaf.map (homOfLE hv).op) (sectionRatio hu α v j) := by
  have e₁ := Proj.awayMap_awayToSection G (linear_coord hu α (slot q w))
    (rfl : Xc (slot q v) * Xc (slot q w) = Xc (slot q v) * Xc (slot q w))
  have e₂ := Proj.awayMap_awayToSection G (linear_coord hu α (slot q v))
    (mul_comm (Xc (slot q v)) (Xc (slot q w)))
  have e := congrArg (Proj.awayToSection G (Xc (slot q v) * Xc (slot q w))).hom
    (fraction_product hu v w j)
  rw [map_mul] at e
  have f₁ := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e₁) (ratios hu α v (slot q w))
  have f₂ := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e₂) (ratios hu α w j)
  have f₃ := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e₁) (ratios hu α v j)
  exact (congrArg₂ (· * ·) f₁ f₂).symm.trans (e.trans f₃)
end Restrictions

section Structural
def baseMap (α : K) : space hu α ⟶ Sp K :=
  Proj.toSpecZero (grading α hu) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (grading α hu 0)))

theorem constants : Function.Surjective (algebraMap K (G 0)) := by
  intro z
  obtain ⟨p,hp,hz⟩ := z.property
  rw [homogeneousSubmodule_zero] at hp
  obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hp
  refine ⟨a,Subtype.ext ?_⟩
  rw [← hz]
  exact ((Ideal.Quotient.mkₐ K ((cone q u).ideal α)).commutes a).symm

theorem proper (α : K) : IsProper (baseMap hu α) := by
  have h : Algebra.FiniteType (↥(grading α hu 0)) ((cone q u).Base α) := by
    let f := fun i : Fin N => (cone q u).coord α i.val
    classical
    refine ⟨⟨Finset.univ.image f,?_⟩⟩
    rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
    apply top_unique
    intro y hy
    clear hy
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact (Algebra.adjoin (↥(grading α hu 0)) (Set.range f)).algebraMap_mem
        ⟨_,⟨_,isHomogeneous_C (Fin N) a,rfl⟩⟩
    | add p t hp ht => rw [map_add]; exact add_mem hp ht
    | mul_X p i hp =>
      rw [map_mul,← (cone q u).coord_small α i]
      exact mul_mem hp (Algebra.subset_adjoin ⟨i,rfl⟩)
  have hz := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (algebraMap K (grading α hu 0))) (constants hu)
  unfold baseMap
  have h₁ : IsProper (Proj.toSpecZero (grading α hu)) := by infer_instance
  have h₂ : IsProper (Spec.map (CommRingCat.ofHom (algebraMap K (grading α hu 0)))) := by infer_instance
  exact MorphismProperty.comp_mem (@IsProper : MorphismProperty Scheme.{0}) _ _ h₁ h₂

theorem structure_on_pivot {e : (chart q u.1.1 v).Base α ≃ₐ[K]
    HomogeneousLocalization.Away G (Xc (slot q v))} :
    Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) ≫
      Proj.awayι G (Xc (slot q v)) (linear_coord hu α _) (Nat.succ_pos _) ≫ baseMap hu α =
      Spec.map (CommRingCat.ofHom (algebraMap K ((chart q u.1.1 v).Base α))) := by
  rw [baseMap,Proj.awayι_toSpecZero_assoc,← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun a => e.symm.commutes a

def active (α : K) (q : Request) (u : Cert) :=
  {v : Pivot // v ∈ pivots q u.1.1 ∧ Nontrivial ((chart q u.1.1 v).Base α)}

theorem active_cover (α : K) :
    ⨆ i : active α q u, standard hu α i.val = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨v,hv,hx⟩ := covers hu α x
  obtain ⟨_,_,⟨e⟩⟩ := standard_iso (v := v) (α := α) hu
  let y : PrimeSpectrum ((chart q u.1.1 v).Base α) := e.hom ⟨x,hx⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨v,hv,y.nontrivial⟩,hx⟩

include hc hu in
theorem populated : Nonempty (active α q u) := by
  obtain ⟨v,hv,x,hx⟩ := live_pivot hc hu
  obtain ⟨f,_⟩ := (chart q u.1.1 v).base_lift (α := α) hx.1 hx.2.1
  exact ⟨⟨v,hv,⟨0,1,fun h => zero_ne_one (α := K) (by simpa using congrArg f h)⟩⟩⟩

include hc hu in
theorem embed_ne [CharZero K] (i : active α q u) :
    (tor q u.1.1 i.val).baseDen α ≠ 0 := by
  let C := chart q u.1.1 i.val
  let T := tor q u.1.1 i.val
  have : Nontrivial (C.Base α) := i.property.2
  obtain ⟨e,_⟩ := localized hc hu i.property.1
  have : Nontrivial (T.RingOn α) :=
    Function.Injective.nontrivial (e.injective.comp (pivot_dense hc hu i.property.1).1)
  intro h
  exact (IsLocalization.Away.algebraMap_isUnit (S := T.RingOn α) (T.baseDen α)).ne_zero
    ((congrArg (algebraMap (T.Base α) (T.RingOn α)) h).trans (map_zero _))

/- One point for all nonempty pivots, using the unlocalized torus domain. -/
include hc hu in
theorem common [CharZero K] :
    ∃ x : space hu α, ∀ i : active α q u, x ∈ standard hu α i.val := by
  obtain ⟨i₀⟩ := populated hc hu
  let T := tor q u.1.1 i₀.val
  have : IsDomain (T.Base α) := tor_domain hc _ _
  let y := T.coord α
  let a := R31Model59.row α y (embedP q u.1.1)
  have h0 (j : ℕ) (hj : N ≤ j) : a j = 0 :=
    row_over _ _ (by rw [embed_len];exact hj)
  have he (p : Poly) (hp : p ∈ (cone q u).eqs) : ev α a p = 0 := by
    have ht : ([torusEq q],substP (fieldQ q) (embedP q u.1.1) p) ∈ goalsFor q u :=
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_,List.mem_map_of_mem hp,rfl⟩))
    have h := task_eq hc hu ht y (T.base_zero α)
    rwa [ev_subst hc] at h
  obtain ⟨f,hf⟩ := (cone q u).base_lift (α := α) h0 he
  let P := RingHom.ker f
  have hn (i : active α q u) : Xc (slot q i.val) ∉ (P.homogeneousCore G).toIdeal := by
    intro h
    have h' : f (Xc (slot q i.val)) = 0 := Ideal.toIdeal_homogeneousCore_le G P h
    have e : a (slot q i.val) = 0 := (congrFun hf _).symm.trans h'
    unfold a R31Model59.row y at e
    rw [PatchData.base_eval] at e
    exact embed_ne hc hu i e
  let x : ProjectiveSpectrum G :=
    ⟨P.homogeneousCore G,(RingHom.ker_isPrime f).homogeneousCore,
      fun h => hn i₀ (h (HomogeneousIdeal.mem_irrelevant_of_mem G (Nat.succ_pos _)
        (linear_coord hu α (slot q i₀.val))))⟩
  exact ⟨x,fun i => (Proj.mem_basicOpen G _ _).mpr (hn i)⟩

include hc hu in
theorem integral [CharZero K] : AlgebraicGeometry.IsIntegral (space hu α) := by
  let V := fun i : active α q u => standard hu α i.val
  have hi (i : active α q u) : AlgebraicGeometry.IsIntegral (V i).toScheme := by
    obtain ⟨_,_,⟨e⟩⟩ := standard_iso (v := i.val) (α := α) hu
    have := pivot_domain hc hu i.property.1 i.property.2
    exact AlgebraicGeometry.IsIntegral.of_isIso e.inv
  have hpre (i : active α q u) : IsPreirreducible (V i : Set (space hu α)) := by
    have := hi i
    exact isPreirreducible_iff_preirreducibleSpace.mpr
      (inferInstanceAs (PreirreducibleSpace (V i).toScheme))
  have cov (x : space hu α) : ∃ i, x ∈ V i := by
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [show iSup V = ⊤ from active_cover hu α]
    exact trivial
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  constructor
  · obtain ⟨y,hy⟩ := common hc hu
    refine @IrreducibleSpace.mk _ _ ⟨?_⟩ ⟨y⟩
    intro s t hs ht sn tn
    obtain ⟨x,_,hx⟩ := sn
    obtain ⟨z,_,hz⟩ := tn
    obtain ⟨i,hi'⟩ := cov x
    obtain ⟨j,hj⟩ := cov z
    obtain ⟨a,_,has,haj⟩ := hpre i s (V j) hs (V j).isOpen ⟨x,hi',hx⟩ ⟨y,hy i,hy j⟩
    obtain ⟨p,_,hps,hpt⟩ := hpre j s t hs ht ⟨a,haj,has⟩ ⟨z,hj,hz⟩
    exact ⟨p,trivial,hps,hpt⟩
  · let c := (space hu α).openCoverOfIsOpenCover V (active_cover hu α)
    have hred : ∀ i, AlgebraicGeometry.IsReduced (c.X i) := by
      intro i
      have := hi i
      exact inferInstanceAs (AlgebraicGeometry.IsReduced (V i).toScheme)
    exact AlgebraicGeometry.IsReduced.of_openCover _ c
end Structural

section Overlaps
def overlap (q : Request) (u : Cert) (v w : Pivot) : PatchData :=
  ⟨widthQ q u.1.1,baseI q u.1.1 v,atom (slot q w)⟩

theorem normalized_one {x : ℕ → R} (hx : ∀ p ∈ baseI q u.1.1 v, ev α x p = 0) :
    x (slot q v) = 1 := by
  have h := hx _ List.mem_cons_self
  rwa [ev_sub,ev_atom,ev_unit,sub_eq_zero] at h

def Change (q : Request) (w : Pivot) (x y : ℕ → R) : Prop :=
  ∀ j, y j * x (slot q w) = x j

theorem left_unit {x : ℕ → R} (hx : (overlap q u v w).Holds α x) :
    IsUnit (x (slot q w)) := by
  have h : IsUnit (ev α x (atom (slot q w))) := hx.2.2
  rwa [ev_atom] at h

theorem change_map {S : Type} [CommRing S] [Algebra K S] {x y : ℕ → R}
    (h : Change q w x y) (f : R →ₐ[K] S) : Change q w (f ∘ x) (f ∘ y) :=
  fun j => (map_mul f _ _).symm.trans (congrArg f (h j))

theorem change_unique {x y z : ℕ → R} (hx : IsUnit (x (slot q w)))
    (hy : Change q w x y) (hz : Change q w x z) : y = z :=
  funext fun j => hx.mul_right_cancel ((hy j).trans (hz j).symm)

theorem change_reverse {x y : ℕ → R} (hx : x (slot q v) = 1)
    (hy : Change q w x y) : Change q v y x := by
  intro i
  calc
    x i * y (slot q v) = y i * x (slot q w) * y (slot q v) := by rw [hy i]
    _ = y i := by rw [mul_assoc,mul_comm (x _),hy,hx,mul_one]

theorem cocycle {x y z : ℕ → R} {a : Pivot} (h : Change q w x y) (h' : Change q a y z) :
    Change q a x z := by
  intro j
  calc
    z j * x (slot q a) = z j * (y (slot q a) * x (slot q w)) := by rw [h]
    _ = x j := by rw [← mul_assoc,h',h]

include hu in
theorem change_exists {x : ℕ → R} (hx : (overlap q u v w).Holds α x) :
    ∃ y, (overlap q u w v).Holds α y ∧ Change q w x y := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (left_unit hx)
  let y := fun j => b * x j
  have hy : Change q w x y := by
    intro j
    unfold y
    rw [mul_comm b,mul_assoc,mul_comm b,hb,mul_one]
  refine ⟨y,⟨fun j hj => by rw [show y j = b * x j from rfl,hx.1 j hj,mul_zero],?_,?_⟩,hy⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [ev_sub,ev_atom,ev_unit,sub_eq_zero]
      exact (mul_comm _ _).trans hb
    rw [ev_homog ((shape_info hu).1 _ hp).2 x b,hx.2.1 p (List.mem_cons_of_mem _ hp),mul_zero]
  · change IsUnit (ev α y (atom (slot q v)))
    rw [ev_atom]
    exact IsUnit.of_mul_eq_one _ ((hy _).trans (normalized_one hx.2.1))

include hu in
theorem overlap_iso (α : K) (v w : Pivot) :
    let P := overlap q u v w
    let Q := overlap q u w v
    ∃ e : Q.RingOn α ≃ₐ[K] P.RingOn α,
      Change q w (P.point α) (e ∘ Q.point α) ∧
      Change q v (Q.point α) (e.symm ∘ P.point α) := by
  intro P Q
  obtain ⟨y,hy,h⟩ := change_exists hu (P.generic α)
  obtain ⟨x,hx,k⟩ := change_exists hu (Q.generic α)
  obtain ⟨f,hf⟩ := Q.lift_point hy
  obtain ⟨g,hg⟩ := P.lift_point hx
  subst y x
  have h₁ : f.comp g = AlgHom.id K (P.RingOn α) := by
    apply P.hom_ext
    exact change_unique (left_unit hy) (change_map k f)
      (change_reverse (normalized_one (P.generic α).2.1) h)
  have h₂ : g.comp f = AlgHom.id K (Q.RingOn α) := by
    apply Q.hom_ext
    exact change_unique (left_unit hx) (change_map h g)
      (change_reverse (normalized_one (Q.generic α).2.1) k)
  exact ⟨AlgEquiv.ofAlgHom f g h₁ h₂,h,k⟩

include hc hu in
theorem column_change {x y : ℕ → R} (hv : v ∈ pivots q u.1.1)
    (hw : w ∈ pivots q u.1.1) (hx : (overlap q u v w).Holds α x) (h : Change q w x y) :
    IsUnit (x (slot q (v.1,w.2))) ∧ IsUnit (x (slot q (w.1,v.2))) ∧
    (∀ j < dimQ q + 1, y (slot q (w.1,j)) * x (slot q (v.1,w.2)) = x (slot q (v.1,j))) ∧
    ev α y (divisorP q w) * x (slot q (v.1,w.2)) ^ (dimQ q + 1) =
      ev α x (divisorP q v) := by
  have hr := rank_one hc hu hv hx.2.1
  have he := hr w hw
  have hm := left_unit hx
  rw [he] at hm
  obtain ⟨ha,hb⟩ := IsUnit.mul_iff.mp hm
  have hy (j : ℕ) (hj : j < dimQ q+1) :
      y (slot q (w.1,j)) * x (slot q (v.1,w.2)) = x (slot q (v.1,j)) := by
    apply hb.mul_right_cancel
    rw [mul_assoc,← he,h]
    exact hr (w.1,j) (pivot_mem (pivot_bounds hw).1 hj)
  refine ⟨ha,hb,hy,?_⟩
  rw [divisor_eq hc,divisor_eq hc,pow_succ]
  let b := x (slot q (v.1,w.2))
  have ht : ((List.range (dimQ q)).map fun j => x (slot q (v.1,j+1))).prod =
      ((List.range (dimQ q)).map fun j => y (slot q (w.1,j+1))).prod * b ^ dimQ q := by
    rw [List.map_congr_left (g := fun j => y (slot q (w.1,j+1)) * b)
      (fun j hj => (hy _ (Nat.succ_lt_succ (List.mem_range.mp hj))).symm),
      List.prod_map_mul,List.map_const',List.prod_replicate,List.length_range]
  rw [ht,← hy 0 (Nat.succ_pos _)]
  unfold b
  ring

include hc in
theorem same_torus {x y z : ℕ → R} (_hv : v ∈ pivots q u.1.1)
    (hw : w ∈ pivots q u.1.1) (hx : (overlap q u v w).Holds α x)
    (h : Change q w x y) (hz : (tor q u.1.1 v).Holds α z)
    (hm : Matched α q u.1.1 v x z) :
    (tor q u.1.1 w).Holds α z ∧ Matched α q u.1.1 w y z ∧
      ∀ t, (tor q u.1.1 w).Holds α t → Matched α q u.1.1 w y t → t = z := by
  have h' : (tor q u.1.1 w).Holds α z := by
    refine ⟨hz.1,hz.2.1,?_⟩
    change IsUnit (R31Model59.row α z _ _)
    rw [hm]
    exact (left_unit hx).mul hz.2.2
  have hk : Matched α q u.1.1 w y z := by
    intro i
    rw [hm,hm (slot q w),← mul_assoc,h]
  exact ⟨h',hk,fun t ht mt => match_unique_y hc hw ht h' mt hk⟩
end Overlaps

section Ambient
open CategoryTheory.Limits
local notation "H" => homogeneousSubmodule (Fin N) ℤ

def ambientHom : homogeneousSubmodule (Fin N) ℤ →+*ᵍ G where
  toRingHom := (Ideal.Quotient.mk ((cone q u).ideal α)).comp (MvPolynomial.map (Int.castRingHom K))
  map_mem := by
    intro d p hp
    exact ⟨_,(show p.IsHomogeneous d from hp).map (Int.castRingHom K),rfl⟩

theorem ambient_X (i : Fin N) : ambientHom (α := α) hu (X i) = Xc i.val := by
  change Ideal.Quotient.mk _ (MvPolynomial.map _ (X i)) = _
  rw [MvPolynomial.map_X,PatchData.coord_small]

theorem irrelevant : HomogeneousIdeal.irrelevant G ≤
    HomogeneousIdeal.map (ambientHom (α := α) hu) (HomogeneousIdeal.irrelevant H) := by
  let I := (HomogeneousIdeal.map (ambientHom (α := α) hu) (HomogeneousIdeal.irrelevant H)).toIdeal
  let m := Ideal.Quotient.mk ((cone q u).ideal α)
  have hx (i : Fin N) : m (X i) ∈ I := by
    change Ideal.Quotient.mk _ (X i) ∈ _
    rw [← PatchData.coord_small,← ambient_X hu]
    exact Ideal.mem_map_of_mem (ambientHom (α := α) hu)
      (HomogeneousIdeal.mem_irrelevant_of_mem H (Nat.succ_pos _) (isHomogeneous_X ℤ i))
  have he (p : MvPolynomial (Fin N) K) : m p - m (C (constantCoeff p)) ∈ I := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p t hp ht =>
      rw [map_add,map_add,map_add,map_add,add_sub_add_comm]
      exact I.add_mem hp ht
    | mul_X p i _ =>
      simp only [map_mul,constantCoeff_X,mul_zero,map_zero,sub_zero]
      exact I.mul_mem_left _ (hx i)
  apply (HomogeneousIdeal.irrelevant_le G).mpr
  intro d hd a ha
  obtain ⟨p,hp,rfl⟩ := (show a ∈ G d from ha)
  have hz : constantCoeff p = 0 := by
    rw [constantCoeff_eq]
    exact (show p.IsHomogeneous d from hp).coeff_eq_zero (by simpa using hd.ne)
  have e := he p
  erw [hz,map_zero,map_zero,sub_zero] at e
  exact e

def ambient : space hu α ⟶ PSpace (Fin N) :=
  Proj.map (ambientHom hu) (irrelevant hu)

theorem ambient_open (i : Fin N) :
    ambient (α := α) hu ⁻¹ᵁ (PSpace.coordinateRatio i i).1 = Proj.basicOpen G (Xc i) := by
  change Proj.map _ _ ⁻¹ᵁ Proj.basicOpen H (X i) = _
  rw [Proj.map_preimage_basicOpen,ambient_X]

theorem ambient_ratio (i j : Fin N) (h : Proj.basicOpen G (Xc i) ≤
      ambient (α := α) hu ⁻¹ᵁ (PSpace.coordinateRatio i j).1) :
    (ambient hu).appLE _ _ h (PSpace.coordinateRatio i j).2 =
    Proj.awayToSection G (Xc i) (ratio (linear_coord hu α i) (linear_coord hu α j)) := by
  let f := ambientHom (α := α) hu
  have aux (a : A) (ha : a ∈ G 1) (e : f (X i) = a)
      (h' : Proj.basicOpen G a ≤ ambient hu ⁻¹ᵁ (PSpace.coordinateRatio i j).1) :
      (ambient hu).appLE _ _ h' (PSpace.coordinateRatio i j).2 =
        Proj.awayToSection G a (ratio ha (linear_coord hu α j)) := by
    subst a
    have hX : X i ∈ H 1 := isHomogeneous_X _ _
    have hY : X j ∈ H 1 := isHomogeneous_X _ _
    have he := Proj.awayToSection_comp_appLE f (irrelevant hu) hX
    let z : HomogeneousLocalization.Away H (X i) :=
      HomogeneousLocalization.mk ⟨1,⟨X j,hY⟩,⟨X i,hX⟩,Submonoid.mem_powers _⟩
    have hz : z = HomogeneousLocalization.Away.mk H hX 1 (X j) (by simpa using hY) := by
      apply HomogeneousLocalization.val_injective _
      rw [HomogeneousLocalization.Away.val_mk,show z = _ from rfl,HomogeneousLocalization.val_mk]
      congr 1
      exact Subtype.ext (pow_one _).symm
    refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) z).trans ?_
    change (Proj.awayToSection G _).hom (HomogeneousLocalization.Away.map f (X i) z) = _
    apply congrArg (Proj.awayToSection G _).hom
    rw [hz,HomogeneousLocalization.Away.map_mk]
    apply HomogeneousLocalization.val_injective _
    rw [ratio,HomogeneousLocalization.Away.val_mk,HomogeneousLocalization.Away.val_mk]
    congr 1
    exact ambient_X hu j
  exact aux _ _ (ambient_X hu i) h

/-- Scalars and normalized slots determine a map to a pivot. -/
theorem joint {D : Type} [CommRing D] {a : A} (ha : a ∈ G 1)
    (e : (chart q u.1.1 v).Base α ≃ₐ[K] HomogeneousLocalization.Away G a)
    (he : ∀ j, e ((chart q u.1.1 v).coord α j) = ratio ha (linear_coord hu α j))
    (p t : HomogeneousLocalization.Away G a →+* D)
    (h₁ : ∀ c : K, p (algebraMap K _ c) = t (algebraMap K _ c))
    (h₂ : ∀ j : Fin N, p (ratio ha (linear_coord hu α j)) =
      t (ratio ha (linear_coord hu α j))) : p = t := by
  apply RingHom.ext
  intro z
  obtain ⟨b,rfl⟩ := e.surjective z
  obtain ⟨l,rfl⟩ := Ideal.Quotient.mk_surjective b
  induction l using MvPolynomial.induction_on with
  | C c =>
    change p (e (algebraMap K _ c)) = t (e (algebraMap K _ c))
    rw [e.commutes,h₁]
  | add l r hl hr => rw [map_add,map_add,map_add,map_add,hl,hr]
  | mul_X l j hl =>
    rw [map_mul,map_mul,map_mul,map_mul,hl,← PatchData.coord_small,he]
    exact congrArg (_ * ·) (h₂ j)

theorem distinguish {i : Fin N} {a : A} (ha : a ∈ G 1)
    (hi : ambientHom (α := α) hu (X i) = a)
    (e : (chart q u.1.1 v).Base α ≃ₐ[K] HomogeneousLocalization.Away G a)
    (he : ∀ j, e ((chart q u.1.1 v).coord α j) = ratio ha (linear_coord hu α j))
    {D : CommRingCat.{0}} (f g : Spec D ⟶ Sp (HomogeneousLocalization.Away G a))
    (hb : f ≫ Proj.awayι G a ha (Nat.succ_pos _) ≫ baseMap hu α =
          g ≫ Proj.awayι G a ha (Nat.succ_pos _) ≫ baseMap hu α)
    (hj : f ≫ Proj.awayι G a ha (Nat.succ_pos _) ≫ ambient hu =
          g ≫ Proj.awayι G a ha (Nat.succ_pos _) ≫ ambient hu) : f = g := by
  subst a
  let m := ambientHom (α := α) hu
  have hX : X i ∈ H 1 := isHomogeneous_X _ _
  rw [baseMap,Proj.awayι_toSpecZero_assoc] at hb
  have hm := Proj.awayι_comp_map m (irrelevant hu) (Nat.succ_pos _) (X i) hX
  have hmono : Mono (Proj.awayι H (X i) hX (Nat.succ_pos _)) := by
    unfold Proj.awayι
    infer_instance
  change f ≫ Proj.awayι G (m (X i)) ha (Nat.succ_pos _) ≫ Proj.map m (irrelevant hu) =
    g ≫ Proj.awayι G (m (X i)) ha (Nat.succ_pos _) ≫ Proj.map m (irrelevant hu) at hj
  rw [hm,← Category.assoc,← Category.assoc g,cancel_mono] at hj
  have hb' := congrArg Spec.preimage hb
  have hj' := congrArg Spec.preimage hj
  simp only [Spec.preimage_comp,Spec.preimage_map] at hb' hj'
  suffices h : Spec.preimage f = Spec.preimage g by
    rw [← Spec.map_preimage f,← Spec.map_preimage g,h]
  apply CommRingCat.hom_ext
  apply joint hu ha e he
  · intro c
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hb') c
  · intro j
    let z := HomogeneousLocalization.Away.mk H hX 1 (X j) (by
      rw [one_smul]; exact isHomogeneous_X _ _)
    have hz : HomogeneousLocalization.Away.map m (X i) z =
        ratio ha (linear_coord hu α j) := by
      unfold z ratio
      rw [HomogeneousLocalization.Away.map_mk]
      apply HomogeneousLocalization.val_injective _
      rw [HomogeneousLocalization.Away.val_mk,HomogeneousLocalization.Away.val_mk]
      congr 1
      exact ambient_X hu j
    rw [← hz]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hj') z

theorem local_ext {W : Scheme.{0}} (f g : W ⟶ space hu α)
    (hb : f ≫ baseMap hu α = g ≫ baseMap hu α) (hj : f ≫ ambient hu = g ≫ ambient hu)
    (hv : v ∈ pivots q u.1.1) (hf : Set.range ⇑f ⊆ (standard hu α v : Set (space hu α)))
    (hg : Set.range ⇑g ⊆ (standard hu α v : Set (space hu α))) : f = g := by
  let i : Fin N := ⟨slot q v,slot_lt (pivot_bounds hv).1 (pivot_bounds hv).2⟩
  let k := Proj.awayι G (Xc (slot q v)) (linear_coord hu α _) (Nat.succ_pos _)
  have hk : Set.range ⇑k = (standard hu α v : Set (space hu α)) := by
    unfold k
    rw [← Scheme.Hom.coe_opensRange,Proj.opensRange_awayι]
    rfl
  rw [← hk] at hf hg
  let p := IsOpenImmersion.lift k f hf
  let t := IsOpenImmersion.lift k g hg
  have hp : p ≫ k = f := IsOpenImmersion.lift_fac _ _ _
  have ht : t ≫ k = g := IsOpenImmersion.lift_fac _ _ _
  suffices h : p = t by rw [← hp,← ht,h]
  obtain ⟨e,he,_⟩ := comparison (v := v) (α := α) hu
  have hl {Z S : Scheme.{0}} (a : Z ⟶ W) (b : space hu α ⟶ S) (h : f ≫ b = g ≫ b) :
      (a ≫ p) ≫ k ≫ b = (a ≫ t) ≫ k ≫ b := by
    rw [Category.assoc a p,Category.assoc a t,← Category.assoc p k,← Category.assoc t k,hp,ht,h]
  apply W.affineOpenCover.openCover.hom_ext
  intro j
  apply distinguish hu (linear_coord hu α (slot q v)) (ambient_X hu i) e (fun b => congrFun he b)
  · exact hl (W.affineOpenCover.openCover.f j) _ hb
  · exact hl (W.affineOpenCover.openCover.f j) _ hj

theorem relative_mono : Mono (prod.lift (baseMap hu α) (ambient hu)) := by
  constructor
  intro W f g h
  have hb := congrArg (fun a => a ≫ prod.fst) h
  have hj := congrArg (fun a => a ≫ prod.snd) h
  simp only [Category.assoc,prod.lift_fst,prod.lift_snd] at hb hj
  let V := fun v : {v // v ∈ pivots q u.1.1} => f ⁻¹ᵁ standard hu α v.val
  have hc : iSup V = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨v,hv,hx⟩ := covers hu α (f x)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨v,hv⟩,hx⟩
  apply (W.openCoverOfIsOpenCover V hc).hom_ext
  intro v
  let k := (V v).ι
  change k ≫ f = k ≫ g
  apply local_ext hu _ _ (by rw [Category.assoc,Category.assoc,hb])
    (by rw [Category.assoc,Category.assoc,hj]) v.property
  · rintro _ ⟨x,rfl⟩
    exact x.property
  · rintro _ ⟨x,rfl⟩
    let i : Fin N := ⟨slot q v.val,slot_lt (pivot_bounds v.property).1 (pivot_bounds v.property).2⟩
    have hU : standard hu α v.val = ambient hu ⁻¹ᵁ (PSpace.coordinateRatio i i).1 :=
      (ambient_open hu i).symm
    have hz : f (k x) ∈ standard hu α v.val := x.property
    rw [hU] at hz ⊢
    change (g ≫ ambient hu) (k x) ∈ (PSpace.coordinateRatio i i).1
    rw [← hj]
    exact hz

theorem relative_closed : IsClosedImmersion (prod.lift (baseMap hu α) (ambient hu)) := by
  apply (IsClosedImmersion.iff_isProper_and_mono _).mpr
  refine ⟨?_,relative_mono hu⟩
  have : IsProper (prod.lift (baseMap hu α) (ambient hu) ≫ prod.fst) := by
    rw [prod.lift_fst]; exact proper hu α
  have : (PSpace (Fin N)).IsSeparated := by unfold PSpace; infer_instance
  have sq : IsPullback (prod.snd : Sp K ⨯ PSpace (Fin N) ⟶ _) prod.fst
      (terminal.from (PSpace (Fin N))) (terminal.from (Sp K)) := by
    apply IsPullback.mk' (terminal.hom_ext _ _)
    · intro T a b h₁ h₂
      exact prod.hom_ext h₂ h₁
    · intro T a b _
      exact ⟨prod.lift b a,prod.lift_snd _ _,prod.lift_fst _ _⟩
  have : IsSeparated (prod.fst : Sp K ⨯ PSpace (Fin N) ⟶ _) :=
    MorphismProperty.of_isPullback (P := @IsSeparated) sq
      Scheme.IsSeparated.isSeparated_terminal_from
  exact IsProper.of_comp _ prod.fst

def embedding (α : K) : ProjectiveEmbedding (baseMap hu α) where
  ι := Fin N
  n := N
  index := Equiv.refl _
  j := ambient hu
  closed := relative_closed hu

theorem width (α : K) : (embedding hu α).n = widthQ q u.1.1 := rfl
end Ambient

section Representatives
open HomogeneousLocalization
variable {ι S : Type} [CommRing S]
local notation "H" => homogeneousSubmodule ι ℤ
local notation "P" => MvPolynomial ι ℤ

theorem degX (i : ι) : X i ∈ H 1 := isHomogeneous_X _ _

def readFrac (x : ι → R) (p : P) (hp : IsUnit (aeval x p)) : Away H p →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away p) (g := (aeval x).toRingHom) p hp).comp
    (algebraMap (Away H p) (Localization.Away p))

theorem readFrac_clear (x : ι → R) (p : P) (hp : IsUnit (aeval x p))
    {d : ℕ} (hd : p ∈ H d) (n : ℕ) (a : P) (ha : a ∈ H (n • d)) :
    readFrac x p hp (Away.mk H hd n a ha) * (aeval x p)^n = aeval x a := by
  let f := IsLocalization.Away.lift (S := Localization.Away p) (g := (aeval x).toRingHom) p hp
  have h (b : P) : f (algebraMap P (Localization.Away p) b) = aeval x b :=
    IsLocalization.Away.lift_eq p hp b
  change f (Away.mk H hd n a ha).val * _ = _
  rw [Away.val_mk,Localization.mk_eq_mk',← h,← map_pow,← map_mul,← map_pow]
  exact (congrArg f (IsLocalization.mk'_spec _ _ _)).trans (h a)

def post (x : ι → R) (i : ι) (hi : IsUnit (x i)) : Away H (X i) →+* R :=
  readFrac x (X i) (by rwa [aeval_X])

def represent (x : ι → R) (i : ι) (hi : IsUnit (x i)) : Sp R ⟶ PSpace ι :=
  Spec.map (CommRingCat.ofHom (post x i hi)) ≫ Proj.awayι H (X i) (degX i) (Nat.succ_pos _)

theorem post_clear (x : ι → R) (i : ι) (hi : IsUnit (x i))
    (n : ℕ) (a : P) (ha : a ∈ H (n • (1:ℕ))) :
    post x i hi (Away.mk H (degX i) n a ha) * x i ^ n = aeval x a := by
  simpa only [post,aeval_X] using readFrac_clear x (X i) (by rwa [aeval_X]) (degX i) n a ha

theorem changeIndex (x : ι → R) (i j : ι) (hi : IsUnit (x i)) (_hj : IsUnit (x j))
    (p : P) (e : p = X i * X j) (hp : IsUnit (aeval x p)) :
    represent x i hi = Spec.map (CommRingCat.ofHom (readFrac x p hp)) ≫
      Proj.awayι H p (e.symm ▸ SetLike.mul_mem_graded (degX i) (degX j)) (by decide) := by
  have eq : CommRingCat.ofHom (post x i hi) =
      CommRingCat.ofHom (awayMap H (degX j) e) ≫ CommRingCat.ofHom (readFrac x p hp) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective H (degX i) z
    change post x i hi _ = readFrac x p hp (awayMap H (degX j) e _)
    rw [awayMap_mk]
    apply (hp.pow n).mul_right_cancel
    rw [readFrac_clear]
    have h : aeval x p = x i * x j := by rw [e,map_mul,aeval_X,aeval_X]
    rw [h,mul_pow,← mul_assoc,post_clear,map_mul,map_pow,aeval_X]
  unfold represent
  erw [eq,Spec.map_comp,Category.assoc,Proj.SpecMap_awayMap_awayι]
  rfl

theorem rep_pivot (x : ι → R) (i j : ι) (hi : IsUnit (x i)) (hj : IsUnit (x j)) :
    represent x i hi = represent x j hj := by
  let p : P := X i * X j
  have h : IsUnit (aeval x p) := by simpa [p] using hi.mul hj
  exact (changeIndex x i j hi hj p rfl h).trans
    (changeIndex x j i hj hi p (mul_comm _ _) h).symm

theorem rep_scale (x y : ι → R) (b : R) (h : ∀ i, x i = b * y i) (i j : ι)
    (hi : IsUnit (x i)) (hj : IsUnit (y j)) : represent x i hi = represent y j hj := by
  have hy := (IsUnit.mul_iff.mp (show IsUnit (b * y i) by rwa [← h])).2
  rw [← rep_pivot y i j hy hj]
  have eq : post x i hi = post y i hy := by
    apply RingHom.ext
    intro z
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective H (degX i) z
    have h₀ : a.IsHomogeneous n := (mem_homogeneousSubmodule _ _).mp (by simpa using ha)
    apply (hi.pow n).mul_right_cancel
    rw [post_clear,show aeval x a = b^n * aeval y a from by
      rw [show x = fun k => b * y k from funext h,scaling h₀],h i,mul_pow,
      ← mul_assoc,mul_comm _ (b^n),mul_assoc,post_clear]
  unfold represent
  rw [eq]

theorem rep_map (x : ι → R) (i : ι) (hi : IsUnit (x i)) (f : R →+* S) :
    Spec.map (CommRingCat.ofHom f) ≫ represent x i hi =
      represent (f ∘ x) i (hi.map f) := by
  have eq : CommRingCat.ofHom (post x i hi) ≫ CommRingCat.ofHom f =
      CommRingCat.ofHom (post (f ∘ x) i (hi.map f)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective H (degX i) z
    have he : f.comp (aeval x : P →ₐ[ℤ] R).toRingHom = (aeval (f ∘ x)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro k
        simp
    change f (post x i hi _) = post (f ∘ x) i (hi.map f) _
    apply ((show IsUnit ((f ∘ x) i) from hi.map f).pow n).mul_right_cancel
    rw [post_clear,Function.comp_apply,← map_pow,← map_mul,post_clear]
    exact DFunLike.congr_fun he a
  unfold represent
  erw [← Category.assoc,← Spec.map_comp,eq]
end Representatives

section Projection
open HomogeneousLocalization CategoryTheory.Limits
abbrev Index (q : Request) (u : Cert) := {v // v ∈ pivots q u.1.1}
abbrev pivotX (α : K) (q : Request) (u : Cert) (i : Index q u) : (cone q u).Base α :=
  (cone q u).coord α (slot q i.val)

theorem generates : (HomogeneousIdeal.irrelevant G).toIdeal ≤
    Ideal.span (Set.range (pivotX α q u)) := by
  let I := Ideal.span (Set.range (pivotX α q u))
  let m := Ideal.Quotient.mk ((cone q u).ideal α)
  have hx (i : Fin N) : m (X i) ∈ I := by
    obtain ⟨b,k,h⟩ := slot_surj (m := u.1.1.1.1.length) (n := dimQ q + 1) i.isLt (Nat.succ_pos _)
    apply Ideal.subset_span
    refine ⟨⟨(b.val,k.val),pivot_mem b.isLt k.isLt⟩,?_⟩
    change Xc (b.val * (dimQ q + 1) + k.val) = _
    rw [h,PatchData.coord_small]
  have he (p : MvPolynomial (Fin N) K) : m p - m (C (constantCoeff p)) ∈ I := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p t hp ht =>
      rw [map_add,map_add,map_add,map_add,add_sub_add_comm]
      exact I.add_mem hp ht
    | mul_X p i _ =>
      simp only [map_mul,constantCoeff_X,mul_zero,map_zero,sub_zero]
      exact I.mul_mem_left _ (hx i)
  rw [HomogeneousIdeal.irrelevant_eq_span]
  apply Ideal.span_le.mpr
  intro a ha
  obtain ⟨d,hmem⟩ := Set.mem_iUnion.mp ha
  obtain ⟨hd,h⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨p,hp,rfl⟩ := (show a ∈ G d from h)
  have hz : constantCoeff p = 0 := by
    rw [constantCoeff_eq]
    exact (show p.IsHomogeneous d from hp).coeff_eq_zero (by simpa using hd.ne)
  have e := he p
  erw [hz,map_zero,map_zero,sub_zero] at e
  exact e

abbrev cover (α : K) : (space hu α).OpenCover :=
  (Proj.affineOpenCoverOfIrrelevantLESpan (grading α hu) (pivotX α q u)
    (fun i => linear_coord hu α (slot q i.val)) (fun _ => Nat.succ_pos _) (generates hu)).openCover

abbrev inclusion (α : K) (i : Index q u) :=
  Proj.awayι (grading α hu) (pivotX α q u i) (linear_coord hu α (slot q i.val)) (Nat.succ_pos _)

variable {r : ℕ} (hn : dimQ q = r+2)

def which (i : Index q u) : Fin (r+3) :=
  ⟨i.val.2,by have h := (pivot_bounds i.property).2; omega⟩

def column (α : K) (r : ℕ) (i : Index q u) (j : Fin (r+3)) :
    Away (grading α hu) (pivotX α q u i) :=
  ratios hu α i.val (slot q (i.val.1,j.val))

theorem chosen (α : K) (i : Index q u) : column hu α r i (which hn i) = 1 :=
  self_ratio (linear_coord hu α (slot q i.val))

def onColumn (α : K) (i : Index q u) :
    Sp (Away (grading α hu) (pivotX α q u i)) ⟶ PSpace (Fin (r+3)) :=
  represent (column hu α r i) (which hn i) (by rw [chosen];exact isUnit_one)

include hc hu in
theorem ratio_rank (i : Index q u) (j : Pivot) (hj : j ∈ pivots q u.1.1) :
    ratios hu α i.val (slot q j) =
      ratios hu α i.val (slot q (i.val.1,j.2)) * ratios hu α i.val (slot q (j.1,i.val.2)) := by
  obtain ⟨e,he,_⟩ := comparison (α := α) (v := i.val) hu
  have h := rank_one hc hu i.property ((chart q u.1.1 i.val).base_zero α) j hj
  have hm := congrArg e h
  have he' (a : ℕ) : e ((chart q u.1.1 i.val).coord α a) = ratios hu α i.val a := congrFun he a
  rwa [map_mul,he',he',he'] at hm

include hc hu in
theorem compatible (i j : Index q u) :
    pullback.fst (inclusion hu α i) (inclusion hu α j) ≫ onColumn hu hn α i =
    pullback.snd (inclusion hu α i) (inclusion hu α j) ≫ onColumn hu hn α j := by
  let a := Xc (slot q i.val)
  let b := Xc (slot q j.val)
  have ha : a ∈ G 1 := linear_coord hu α _
  have hb : b ∈ G 1 := linear_coord hu α _
  let f := awayMap G hb (rfl : a*b = a*b)
  let g := awayMap G ha (mul_comm a b)
  let l := ratios hu α i.val
  let t := ratios hu α j.val
  have hp (d : ℕ) : f (l (slot q j.val)) * g (t d) = f (l d) := fraction_product hu i.val j.val d
  have hfr : IsUnit (f (l (slot q j.val))) := by
    apply IsUnit.of_mul_eq_one _ ((hp (slot q i.val)).trans ?_)
    unfold l ratios
    rw [self_ratio,map_one]
  let c := f (l (slot q (j.val.1,i.val.2)))
  let d := f (l (slot q (i.val.1,j.val.2)))
  have he : f (l (slot q j.val)) = d * c :=
    (congrArg f (ratio_rank hc hu i j.val j.property)).trans (map_mul f _ _)
  have hcu : IsUnit c := (IsUnit.mul_iff.mp (he ▸ hfr : IsUnit (d*c))).2
  have hnrm (k : Fin (r+3)) : (f ∘ column hu α r i) k = d * (g ∘ column hu α r j) k := by
    have hk : (j.val.1,k.val) ∈ pivots q u.1.1 :=
      pivot_mem (pivot_bounds j.property).1 (by have := k.isLt; omega)
    have h := hp (slot q (j.val.1,k.val))
    rw [he] at h
    have he' : f (l (slot q (j.val.1,k.val))) = f (l (slot q (i.val.1,k.val))) * c :=
      (congrArg f (ratio_rank hc hu i _ hk)).trans (map_mul f _ _)
    rw [he',mul_right_comm] at h
    exact hcu.mul_right_cancel h.symm
  have e₁ := Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left G ha (Nat.succ_pos _) hb
    (Nat.succ_pos _) (rfl : a*b = a*b)
  have e₂ := Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right G ha (Nat.succ_pos _) hb
    (Nat.succ_pos _) (rfl : a*b = a*b)
  change pullback.fst (Proj.awayι G a ha (Nat.succ_pos _)) (Proj.awayι G b hb (Nat.succ_pos _)) ≫ _ =
    pullback.snd (Proj.awayι G a ha (Nat.succ_pos _)) (Proj.awayι G b hb (Nat.succ_pos _)) ≫ _
  erw [← e₁,← e₂,Category.assoc,Category.assoc]
  apply congrArg (_ ≫ ·)
  unfold onColumn
  erw [rep_map,rep_map]
  exact rep_scale _ _ d hnrm _ _ _ _

include hc hu in
theorem projection :
    ∃ ρ : space hu α ⟶ PSpace (Fin (r+3)), ∀ i : Index q u,
      inclusion hu α i ≫ ρ = onColumn hu hn α i := by
  let c := cover hu α
  let t : ∀ i : c.I₀, c.X i ⟶ PSpace (Fin (r+3)) := fun i => onColumn hu hn α i
  have ht : ∀ i j, pullback.fst (c.f i) (c.f j) ≫ t i = pullback.snd (c.f i) (c.f j) ≫ t j :=
    fun i j => compatible hc hu hn i j
  exact ⟨c.glueMorphisms t ht,fun i => c.ι_glueMorphisms t ht i⟩
end Projection

section Coordinates
open HomogeneousLocalization
variable {ι : Type}

theorem chart_read {D τ : Type} [CommRing D] [SetLike τ D] [AddSubgroupClass τ D]
    (H : ℕ → τ) [GradedRing H] (a : D) (ha : a ∈ H 1) (f : Away H a →+* R)
    (h : ⊤ ≤ (Sp.map f ≫ Proj.awayι H a ha (Nat.succ_pos _)) ⁻¹ᵁ Proj.basicOpen H a)
    (l : Away H a) :
    R31Model59.read (Sp.map f ≫ Proj.awayι H a ha (Nat.succ_pos _)) h
      (Proj.awayToSection H a l) = f l := by
  let W := Proj.basicOpen H a
  let t := Proj.awayι H a ha (Nat.succ_pos _)
  let b := Proj.basicOpenIsoSpec H a ha (Nat.succ_pos _)
  have ht : ⊤ ≤ t ⁻¹ᵁ W := fun y _ => (b.inv y).property
  have app : Proj.awayToSection H a ≫ t.appLE W ⊤ ht =
      (Scheme.ΓSpecIso (.of (Away H a))).inv := by
    have hι : W.ι.appLE W ⊤ (Scheme.Opens.ι_preimage_self _).ge = W.topIso.inv := by
      rw [Scheme.Opens.ι_appLE,Scheme.Opens.topIso_inv]
      rfl
    have hi : t.appLE W ⊤ ht = W.topIso.inv ≫ b.inv.appTop := by
      rw [← hι]
      exact (Scheme.Hom.appLE_comp_appLE b.inv W.ι _ ⊤ ⊤ _ le_rfl).symm
    have e := Scheme.Hom.comp_appTop b.inv b.hom
    rw [Iso.inv_hom_id,Scheme.Hom.id_appTop] at e
    have e' : b.hom.appTop = (Scheme.ΓSpecIso (.of (Away H a))).hom ≫
        Proj.awayToSection H a ≫ W.topIso.inv := Proj.basicOpenToSpec_app_top H _
    rw [hi,← cancel_epi (Scheme.ΓSpecIso (.of (Away H a))).hom,Iso.hom_inv_id]
    rw [e'] at e
    erw [Category.assoc,Category.assoc] at e
    exact e.symm
  have eq : Proj.awayToSection H a ≫ (Sp.map f ≫ t).appLE W ⊤ h ≫
      (Scheme.ΓSpecIso (.of R)).hom = CommRingCat.ofHom f := by
    have hh : (Sp.map f ≫ t).appLE W ⊤ h = t.appLE W ⊤ ht ≫
        (Spec.map (CommRingCat.ofHom f)).appTop :=
      (Scheme.Hom.appLE_comp_appLE (Sp.map f) t _ ⊤ ⊤ ht le_rfl).symm
    erw [hh,Category.assoc,Scheme.ΓSpecIso_naturality,← Category.assoc,app,Iso.inv_hom_id_assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) l

local notation "H" => homogeneousSubmodule ι ℤ

def unitOpen (i : ι) : (PSpace ι).Opens := Proj.basicOpen H (X i)

theorem rep_open (x : ι → R) (i : ι) (hi : IsUnit (x i)) (j : ι) :
    represent x i hi ⁻¹ᵁ unitOpen j = PrimeSpectrum.basicOpen (x j) := by
  let a := Away.isLocalizationElem (degX i) (degX j)
  have he : post x i hi a * x i = x j := by
    have h := post_clear x i hi 1 ((X j : MvPolynomial ι ℤ)^1)
      (by rw [pow_one,one_smul]; exact degX j)
    rw [pow_one (x i),map_pow,aeval_X,pow_one (x j)] at h
    exact h
  have hx : represent x i hi ⁻¹ᵁ unitOpen j =
      PrimeSpectrum.basicOpen (post x i hi a) := by
    unfold represent unitOpen
    erw [Scheme.Hom.comp_preimage,Proj.awayι_preimage_basicOpen H (degX i)
      (Nat.succ_pos _) (degX j) (Nat.succ_pos _)]
    exact PrimeSpectrum.comap_basicOpen _ _
  rw [hx,← he,PrimeSpectrum.basicOpen_mul]
  exact (inf_eq_left.mpr (fun p _ => (PrimeSpectrum.mem_basicOpen _ p).mpr
    (fun h => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hi)))).symm

def coordinateTorus (ι : Type) [Fintype ι] : (PSpace ι).Opens :=
  Proj.basicOpen (homogeneousSubmodule ι ℤ) (∏ i : ι, X i)

theorem coordinate_mem [Fintype ι] (z : PSpace ι) :
    z ∈ coordinateTorus ι ↔ ∀ j, z ∈ unitOpen j := by
  classical
  have h (s : Finset ι) :
      z ∈ Proj.basicOpen H (∏ j ∈ s, X j) ↔ ∀ j ∈ s, z ∈ unitOpen j := by
    induction s using Finset.induction_on with
    | empty => simp [Proj.basicOpen_one]; exact trivial
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,Proj.basicOpen_mul]
      change (z ∈ unitOpen j ∧ z ∈ Proj.basicOpen H (∏ k ∈ s, X k)) ↔ _
      rw [ih,Finset.forall_mem_insert]
  exact (h Finset.univ).trans ⟨fun h j => h j (Finset.mem_univ _),fun h j _ => h j⟩

theorem rep_coords (x : ι → R) (i : ι) (hi : IsUnit (x i)) :
    PSpace.HasCoordinates (Scheme.pt.mk (represent x i hi)) x := by
  refine ⟨Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i,rfl⟩) hi,?_⟩
  intro S _ _ f j k r h
  have h' : ∀ (m : Sp S ⟶ PSpace ι), m = Sp.map f ≫ represent x i hi →
      ∀ hh : ⊤ ≤ m ⁻¹ᵁ unitOpen j, f (x j) * R31Model59.read m hh (PSpace.coordinateRatio j k).2 =
        f (x k) := by
    rintro _ rfl
    unfold Sp.map
    rw [rep_map]
    intro hh
    have hj : IsUnit ((f ∘ x) j) := by
      have hc := hh (show IsLocalRing.closedPoint S ∈ (⊤ : (Sp S).Opens) from trivial)
      rw [rep_open] at hc
      exact IsLocalRing.notMem_maximalIdeal.mp hc
    revert hh
    rw [rep_pivot _ i j _ hj]
    intro hh
    let p := post (f ∘ x) j hj
    let a := Away.mk H (degX j) 1 (X k) (by rw [one_smul]; exact degX k)
    have he : (PSpace.coordinateRatio j k).2 = Proj.awayToSection H (X j) a := by
      apply congrArg (Proj.awayToSection H _).hom
      apply val_injective _
      rw [show a = _ from rfl,Away.val_mk,val_mk]
      congr 1
      exact Subtype.ext (pow_one _).symm
    have hv : R31Model59.read (represent (f ∘ x) j hj) hh (PSpace.coordinateRatio j k).2 = p a := by
      rw [he]
      exact chart_read H (X j) (degX j) p hh a
    rw [hv,mul_comm]
    have hp := post_clear (f ∘ x) j hj 1 (X k) (by rw [one_smul];exact degX k)
    rw [pow_one,aeval_X] at hp
    exact hp
  exact h' _ rfl h
end Coordinates

section Incidence
open HomogeneousLocalization
variable {L : Type} [Field L] {r : ℕ} (hn : dimQ q = r+2)

theorem through (x : (space hu α).pt L) :
    ∃ (i : Index q u) (f : Away G (pivotX α q u i) →+* L),
      x.hom = Sp.map f ≫ inclusion hu α i := by
  obtain ⟨v,hv,hx⟩ := covers hu α x.support
  let i : Index q u := ⟨v,hv⟩
  let k := inclusion hu α i
  have h : Set.range ⇑x.hom ⊆ Set.range ⇑k := by
    unfold k inclusion
    rw [← Scheme.Hom.coe_opensRange (Proj.awayι G (pivotX α q u i) (linear_coord hu α _) (Nat.succ_pos _)),Proj.opensRange_awayι]
    rintro _ ⟨y,rfl⟩
    exact all_spec x hx (show y ∈ (⊤ : (Sp L).Opens) from trivial)
  let p := IsOpenImmersion.lift k x.hom h
  refine ⟨i,Sp.pre p,?_⟩
  have he : Sp.map (Sp.pre p) = p := Spec.map_preimage _
  rw [he]
  exact (IsOpenImmersion.lift_fac k x.hom h).symm

theorem restrict_scalar (i : Index q u) (f : Away G (pivotX α q u i) →+* L)
    (x : (space hu α).pt L) (hx : x.hom = Sp.map f ≫ inclusion hu α i) :
    ∀ c, f (algebraMap K _ c) = ((baseMap hu α).pt x).toRingHom c := by
  intro c
  change _ = (Spec.preimage (x.hom ≫ baseMap hu α)).hom c
  rw [hx,Category.assoc,baseMap,inclusion,Proj.awayι_toSpecZero_assoc,Sp.map,
    Spec.preimage_comp,Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map,Spec.preimage_map]
  rfl

theorem actual_values (i : Index q u) (f : Away G (pivotX α q u i) →+* L)
    (x : (space hu α).pt L) (hx : x.hom = Sp.map f ≫ inclusion hu α i) :
    let z := f ∘ ratios hu α i.val
    ∀ p ∈ baseI q u.1.1 i.val,
      p.eval (((baseMap hu α).pt x).toRingHom α) (List.ofFn fun j : Fin N => z j) = 0 := by
  intro z
  let := (((baseMap hu α).pt x).toRingHom).toAlgebra
  let φ : Away G (pivotX α q u i) →ₐ[K] L := { f with commutes' := restrict_scalar hu i f x hx }
  obtain ⟨e,he,_⟩ := comparison (v := i.val) (α := α) hu
  let C := chart q u.1.1 i.val
  have hz : (φ.comp e.toAlgHom) ∘ C.coord α = z :=
    congrArg (fun y => f ∘ y) he
  have hbound (j : ℕ) (hj : N ≤ j) : z j = 0 := by
    rw [← hz,Function.comp_apply,C.coord_bounded α j hj,map_zero]
  let xs := List.ofFn fun j : Fin N => z j
  have hxs : (fun j => xs[j]?.getD 0) = z := by
    funext j
    by_cases hj : j < N
    · simp [xs,hj]
    · simp [xs,hj,hbound j (Nat.le_of_not_lt hj)]
  intro p hp
  have hv := ev_field (α := α) xs p
  rw [hxs,← hz,← map_ev,C.base_zero α p hp,map_zero] at hv
  exact hv.symm

theorem actual_scale (i : Index q u) (f : Away G (pivotX α q u i) →+* L)
    (x : (space hu α).pt L) (hx : x.hom = Sp.map f ≫ inclusion hu α i)
    (a : Fin N → L) (ha : PSpace.HasCoordinates ((ambient hu).pt x) a) :
    ∃ d : L, d ≠ 0 ∧ ∀ j : Fin N, f (ratios hu α i.val j) = d * a j := by
  let k : Fin N := ⟨slot q i.val,slot_lt (pivot_bounds i.property).1 (pivot_bounds i.property).2⟩
  have hU : ∀ j, standard hu α i.val ≤ (ambient hu) ⁻¹ᵁ (PSpace.coordinateRatio k j).1 :=
    fun _ => (ambient_open hu k).ge
  have hx' : ⊤ ≤ x.hom ⁻¹ᵁ standard hu α i.val := by
    rw [hx]
    intro y _
    exact ((Proj.basicOpenIsoSpec G (pivotX α q u i) (linear_coord hu α _) (Nat.succ_pos _)).inv
      (Sp.map f y)).property
  have hid : ((ambient hu).pt x).map (RingHom.id L) = (ambient hu).pt x := by
    change Scheme.pt.mk (Spec.map (𝟙 (CommRingCat.of L)) ≫ _) = _
    rw [Spec.map_id,Category.id_comp]
  have h (j : Fin N) : a k * f (ratios hu α i.val j) = a j := by
    have h' := ha.2 (RingHom.id L) k j
    rw [hid] at h'
    have hread : R31Model59.read x.hom hx' (sectionRatio hu α i.val j) =
        f (ratios hu α i.val j) := by
      revert hx'
      rw [hx]
      intro hx'
      exact chart_read G (pivotX α q u i) (linear_coord hu α _) f hx' _
    rw [← hread]
    have hcomp := Scheme.Hom.appLE_comp_appLE x.hom (ambient hu) _ _ _ (hU j) hx'
    have hco := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) (PSpace.coordinateRatio k j).2
    have hr : x.hom.appLE _ _ hx' (sectionRatio hu α i.val j) =
        (x.hom ≫ ambient hu).appLE (PSpace.coordinateRatio k j).1 ⊤ (hx'.trans (x.hom.preimage_mono (hU j)))
          (PSpace.coordinateRatio k j).2 := by
      change (x.hom.appLE _ _ hx').hom ((Proj.awayToSection G (Xc k)).hom
        (ratio (linear_coord hu α k) (linear_coord hu α j))) = _
      erw [← ambient_ratio hu k j (hU j)]
      exact hco
    change a k * Sp.global.symm (x.hom.appLE _ _ hx' (sectionRatio hu α i.val j)) = _
    rw [hr]
    exact h' _
  have hk : a k ≠ 0 := by
    intro hk
    apply bot_ne_top (α := Ideal L)
    refine Eq.trans ?_ ha.1
    symm
    apply Ideal.span_eq_bot.mpr
    rintro _ ⟨j,rfl⟩
    rw [← h j,hk,zero_mul]
  exact ⟨(a k)⁻¹,inv_ne_zero hk,fun j => by rw [← h j,inv_mul_cancel_left₀ hk]⟩

theorem projected_incidence (ρ : space hu α ⟶ PSpace (Fin (r+3)))
    (hρ : ∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i) :
    Incidence q u.1.1 α (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3)))
      (project u.1.1 (embedding hu α) ρ hn (width hu α)) := by
  intro F _ x a ha
  obtain ⟨i,f,hx⟩ := through hu x
  obtain ⟨d,hd,hv⟩ := actual_scale hu i f x hx a ha
  let z := f ∘ ratios hu α i.val
  let c := f ∘ column hu α r i
  have hi : IsUnit (c (which hn i)) := (show IsUnit (column hu α r i (which hn i))
    from by rw [chosen];exact isUnit_one).map f
  have he : x.hom ≫ ρ = represent c (which hn i) hi := by
    rw [hx,Category.assoc,hρ,onColumn,Sp.map,rep_map]
  refine ⟨i.val,z,d,i.property,hd,actual_values hu i f x hx,?_,?_,?_⟩
  · intro b k
    exact hv ((project u.1.1 (embedding hu α) ρ hn (width hu α)).j b k)
  · change PSpace.HasCoordinates (Scheme.pt.mk (x.hom ≫ ρ)) c
    rw [he]
    exact rep_coords _ _ _
  · intro hout
    by_contra! h
    apply hout
    change (x.hom ≫ ρ) (IsLocalRing.closedPoint F) ∈ coordinateTorus _
    rw [he,coordinate_mem]
    intro j
    change IsLocalRing.closedPoint F ∈ represent c (which hn i) hi ⁻¹ᵁ unitOpen j
    rw [rep_open]
    exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_ne_zero.mpr (h j))

/-- Scheme-wide inverse image on the actual standard-open covers. -/
theorem projected_open (ρ : space hu α ⟶ PSpace (Fin (r+3)))
    (hρ : ∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i) (i : Index q u)
    (p : PrimeSpectrum (Away G (pivotX α q u i))) :
    p ∈ inclusion hu α i ⁻¹ᵁ (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))) ↔
      ∀ j, column hu α r i j ∉ p.asIdeal := by
  change (inclusion hu α i ≫ ρ) p ∈ coordinateTorus _ ↔ _
  rw [hρ,coordinate_mem]
  apply forall_congr'
  intro j
  change p ∈ (onColumn hu hn α i) ⁻¹ᵁ unitOpen j ↔ _
  rw [onColumn,rep_open]
  exact PrimeSpectrum.mem_basicOpen _ _
end Incidence

section Refinement
open HomogeneousLocalization
variable {r : ℕ} (hn : dimQ q = r+2) {l : Site}

theorem avoid_list (p : PrimeSpectrum R) (x : ℕ → R) (s : List ℕ) :
    (s.map x).prod ∉ p.asIdeal ↔ ∀ j ∈ s, x j ∉ p.asIdeal := by
  induction s with
  | nil => simp [p.isPrime.one_notMem]
  | cons j s ih =>
    rw [List.map_cons,List.prod_cons,p.isPrime.mul_mem_iff_mem_or_mem,not_or,ih]
    simp

include hc in
theorem cut_open (ρ : space hu α ⟶ PSpace (Fin (r+3)))
    (hρ : ∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i) (i : Index q u)
    (e : (chart q u.1.1 i.val).Base α ≃ₐ[K] Away G (pivotX α q u i))
    (he : e ∘ (chart q u.1.1 i.val).coord α = ratios hu α i.val) :
    (Sp.map e.symm.toAlgHom.toRingHom ≫ inclusion hu α i) ⁻¹ᵁ (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))) =
      PrimeSpectrum.basicOpen ((chart q u.1.1 i.val).baseDen α) := by
  let C := chart q u.1.1 i.val
  let a := fun j : ℕ => C.coord α (slot q (i.val.1,j))
  have ht (j : Fin (r+3)) : e.symm (column hu α r i j) = a j := by
    have h : e (a j) = column hu α r i j := congrFun he _
    rw [← h,AlgEquiv.symm_apply_apply]
  have hd : C.baseDen α = a 0 * ((List.range (dimQ q)).map fun j => a (j+1)).prod := by
    have h := divisor_eq hc i.val (C.coord α)
    rw [PatchData.base_eval] at h
    exact h
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro p'
  let p : PrimeSpectrum (C.Base α) := p'
  let y : PrimeSpectrum (Away G (pivotX α q u i)) := PrimeSpectrum.comap e.symm.toAlgHom.toRingHom p
  change y ∈ inclusion hu α i ⁻¹ᵁ (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))) ↔ C.baseDen α ∉ p.asIdeal
  erw [projected_open hu hn ρ hρ,hd,p.isPrime.mul_mem_iff_mem_or_mem,not_or,avoid_list p]
  change (∀ j, e.symm (column hu α r i j) ∉ p.asIdeal) ↔ _
  simp only [ht,List.mem_range]
  constructor
  · intro h
    exact ⟨h ⟨0,by omega⟩,fun j hj => h ⟨j+1,by omega⟩⟩
  · rintro ⟨h₀,h⟩ ⟨j,hj⟩
    cases j with
    | zero => exact h₀
    | succ j => exact h j (by omega)

def localSite (q : Request) (u : Cert) (v : Pivot) (l : Site) : PatchData :=
  ⟨widthQ q u.1.1,baseI q u.1.1 v,l.1.1⟩

include hc hu in
theorem site_iso (hl : validSite q u v l) :
    let P := localSite q u v l
    let Q := patch q u.1.1 l
    ∃ e : Q.RingOn α ≃ₐ[K] P.RingOn α,
      e ∘ Q.point α = P.point α ∧ e.symm ∘ P.point α = Q.point α := by
  intro P Q
  obtain ⟨f,hf⟩ := Q.lift_point ((patch_iff hc hu hl _).mpr (P.generic α))
  obtain ⟨g,hg⟩ := P.lift_point ((patch_iff hc hu hl _).mp (Q.generic α))
  have hs : f.comp g = AlgHom.id K (P.RingOn α) := by
    apply P.hom_ext
    change f ∘ (g ∘ P.point α) = P.point α
    rw [hg,hf]
  have ht : g.comp f = AlgHom.id K (Q.RingOn α) := by
    apply Q.hom_ext
    change g ∘ (f ∘ Q.point α) = Q.point α
    rw [hf,hg]
  exact ⟨AlgEquiv.ofAlgHom f g hs ht,hf,hg⟩

theorem radical_compare {a b : R} {k : ℕ} (ha : a ∣ b) (hb : b ∣ a ^ k) :
    (Ideal.span {b}).radical = (Ideal.span {a}).radical := by
  apply le_antisymm
  · rintro x ⟨n,hn⟩
    exact ⟨n,(Ideal.span_singleton_le_span_singleton.mpr ha) hn⟩
  · rintro x ⟨n,hn⟩
    refine ⟨n*k,Ideal.mem_span_singleton.mpr ?_⟩
    rw [pow_mul]
    exact hb.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.mp hn) k)

include hc hu in
theorem site_jacobian (hl : validSite q u v l) (hg : Good r q.2.2.2.1.1)
    (hn' : dimQ q = r+2) :
    let Q := patch q u.1.1 l
    let x := Q.point α
    let m := widthQ q u.1.1
    let J : Matrix (Fin m) (Fin m) (Q.RingOn α) := Matrix.of fun i j =>
      ev α x (partialP j.val (getP (equations l) i.val))
    let E := (l.2.1.1.map (ev α x)).prod
    let b := ev α x (R31Recipes58.boundary q v)
    IsUnit J.det ∧ E ∣ b ∧ b ∣ E^(u.2.2+1) ∧
      (Ideal.span {b}).radical = (Ideal.span {E}).radical := by
  intro Q x m J E b
  have hx := Q.generic α
  obtain ⟨z,hz,_,_,h⟩ := site_coords hc hu hl hx.2.2
  obtain ⟨hJ,_,hE,hB⟩ := site_tests hc hu hl z (h hx.2.1)
  have he : ev α z (reducedP q l) = E := by
    rw [reducedP,ev_prod hc]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    exact ev_bound ((site_shape hl).2 p (by simp [equations,hp])) hz
  have hb : ev α z (R31Recipes58.boundary q v) = b := by
    unfold b
    rw [R31Recipes58.boundary,ev_mul hc,ev_mul hc,divisor_eq hc,divisor_eq hc]
    have hv := (pivot_bounds hl.1).1
    rw [hz _ (slot_lt (v := (v.1,0)) hv (Nat.succ_pos _))]
    apply congrArg₂ (· * ·)
    · congr 1
      apply congrArg List.prod
      apply List.map_congr_left
      intro j hj
      exact hz _ (slot_lt (v := (v.1,j+1)) hv (Nat.succ_lt_succ (List.mem_range.mp hj)))
    · unfold ev graphHom
      rw [List.map_map,List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      simp only [Function.comp_apply,List.map_map]
      congr 2
      apply List.map_congr_left
      intro j hj
      have hmem : j ∈ colWord q t.1 := by
        rcases List.mem_append.mp hj with hj|hj
        · exact List.mem_append_left _ (List.mem_append_right _ hj)
        · exact List.mem_append_right _ hj
      exact hz _ (slot_lt (v := (v.1,j)) hv (by rw [hn'];exact col_bound hn' hg t ht j hmem))
  rw [he,hb] at hE hB
  refine ⟨?_,hE,hB,radical_compare hE hB⟩
  have hlen : (equations l).length = m := (site_shape hl).1
  rw [frameJ,eval_det hc _ _ m (by rw [List.length_map]; exact hlen)] at hJ
  let B : Matrix (Fin m) (Fin m) (Q.RingOn α) := Matrix.of fun i j =>
    ev α z (partialP j.val (getP (equations l) i.val))
  have hdet : IsUnit B.det := by
    suffices (Matrix.of fun i j : Fin m =>
        R31Model59.row α z (((equations l).map (jac m))[i.val]?.getD []) j.val) = B by
      erw [this] at hJ
      exact hJ
    ext i j
    simp [B,R31Model59.row,getP,jac,show i.val < (equations l).length by rw [hlen]; exact i.isLt]
  suffices B = J by rwa [← this]
  ext i j
  let y : ℕ → Q.RingOn α := fun k => if k = j.val then 1 else 0
  have hy (k : ℕ) (hk : m ≤ k) : y k = 0 := by simp [y,show k ≠ j.val by omega]
  let p := getP (equations l) i.val
  have hip : p ∈ equations l := by
    unfold p getP
    rw [List.getElem?_eq_getElem (by rw [hlen];exact i.isLt),Option.getD_some]
    exact List.getElem_mem _
  have ht := ev_bound (α := α) ((site_shape hl).2 _ (List.mem_cons_of_mem _ hip))
    (x := tangent z y) (y := tangent x y) (fun k hk => by simp [tangent,x,hz k hk])
  have hh := congrArg TrivSqZeroExt.snd ht
  rw [differential _ _ _ hy,differential _ _ _ hy] at hh
  simpa [B,J,y,p,Fin.val_inj] using hh
end Refinement

section SquareZero
open Matrix TrivSqZeroExt

theorem small_mul {I : Ideal R} (hI : I^2 = ⊥) {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    a*b = 0 := by
  have h := Ideal.mul_mem_mul ha hb
  rw [← pow_two,hI] at h
  exact Ideal.mem_bot.mp h

theorem lift_unit {I : Ideal R} (hI : I^2 = ⊥) {a : R}
    (h : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
  have he : a*b-1 ∈ I := Ideal.Quotient.eq.mp (by rw [map_mul,map_one,hv])
  have hn : IsNilpotent (a*b-1) := ⟨2,by rw [pow_two,small_mul hI he he]⟩
  have hu := hn.isUnit_one_add
  rw [add_sub_cancel] at hu
  exact (IsUnit.mul_iff.mp hu).1

theorem linearize {I : Ideal R} (hI : I^2 = ⊥) (x y : ℕ → R) (hy : ∀ k, y k ∈ I) (p : Poly) :
    ev α (x+y) p = ev α x p + (ev α (tangent x y) p).snd := by
  have word (w : List ℕ) :
      (w.map (tangent x y)).prod.fst = (w.map x).prod ∧
      (w.map (tangent x y)).prod.snd ∈ I ∧
      (w.map (x+y)).prod = (w.map x).prod + (w.map (tangent x y)).prod.snd := by
    induction w with
    | nil => simp
    | cons a w ih =>
      obtain ⟨hf,hs,h⟩ := ih
      simp only [List.map_cons,List.prod_cons,fst_mul,tangent_fst,hf,snd_mul,op_smul_eq_mul,
        smul_eq_mul,tangent_snd,Pi.add_apply,h,true_and]
      refine ⟨I.add_mem (I.mul_mem_left _ hs) (I.mul_mem_right _ (hy a)),?_⟩
      rw [add_mul,mul_add,mul_add,small_mul hI (hy a) hs]
      ring
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    have hz : (algebraMap K (DualNumber R) (a.2.eval α)).snd = 0 := rfl
    have hf : (algebraMap K (DualNumber R) (a.2.eval α)).fst = algebraMap K R (a.2.eval α) := rfl
    simp only [ev,List.map_cons,List.sum_cons,snd_add,snd_mul,hz,hf,op_smul_eq_mul,smul_eq_mul,
      zero_mul,add_zero,(word a.1).2.2] at ih ⊢
    rw [ih]
    ring

def jacobian (α : K) (x : ℕ → R) (m : ℕ) (ps : Polys) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => ev α x (partialP j.val (getP ps i.val))

theorem jac_map {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (x : ℕ → R)
    (m : ℕ) (ps : Polys) :
    f (jacobian α x m ps).det = (jacobian α (f ∘ x) m ps).det := by
  change f.toRingHom _ = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  exact map_ev f x _

theorem newton {I : Ideal R} (hI : I^2 = ⊥) (m : ℕ) (ps : Polys)
    (x₀ : ℕ → R ⧸ I) (hx₀ : ∀ j, m ≤ j → x₀ j = 0)
    (hj : IsUnit (jacobian α x₀ m ps).det) (b : Fin m → R)
    (hb : ∀ i, Ideal.Quotient.mk I (b i) = ev α x₀ (getP ps i.val)) :
    ∃! x : ℕ → R, (∀ j, m ≤ j → x j = 0) ∧ (Ideal.Quotient.mk I ∘ x = x₀) ∧
      ∀ i : Fin m, ev α x (getP ps i.val) = b i := by
  let f := Ideal.Quotient.mkₐ K I
  choose w hw using fun i => Ideal.Quotient.mk_surjective (x₀ i)
  let x := fun j => if j < m then w j else 0
  have hx (j) (h : m ≤ j) : x j = 0 := by simp [x,Nat.not_lt.mpr h]
  have hf : f ∘ x = x₀ := by
    funext j
    change Ideal.Quotient.mk I (x j) = _
    by_cases h : j < m
    · simp [x,h,hw]
    · rw [hx j (by omega),map_zero,hx₀ j (by omega)]
  let J := jacobian α x m ps
  have hJ : IsUnit J.det := by
    apply lift_unit hI
    change IsUnit (f (jacobian α x m ps).det)
    rwa [jac_map,hf]
  let d := fun i : Fin m => b i - ev α x (getP ps i.val)
  have hd (i) : d i ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (b i - ev α x _) = 0
    rw [map_sub,map_ev,hf,sub_eq_zero]
    exact hb i
  let c := J⁻¹ *ᵥ d
  let y := fun j => if h : j < m then c ⟨j,h⟩ else 0
  have hy (j) (h : m ≤ j) : y j = 0 := by simp [y,Nat.not_lt.mpr h]
  have hyI (j) : y j ∈ I := by
    unfold y
    split
    · unfold c mulVec dotProduct
      apply I.sum_mem
      intro i _
      exact I.mul_mem_left _ (hd i)
    · exact I.zero_mem
  have eq (z : ℕ → R) (hz : ∀ j, m ≤ j → z j = 0) (hI' : ∀ j, z j ∈ I) (i : Fin m) :
      ev α (x+z) (getP ps i.val) =
      ev α x (getP ps i.val) + (J *ᵥ (fun j : Fin m => z j.val)) i := by
    rw [linearize hI x z hI',differential _ _ _ hz]
    rfl
  have cy : (fun j : Fin m => y j.val) = c := by funext j; simp [y]
  have hc' : J *ᵥ c = d := by
    unfold c
    rw [mulVec_mulVec,mul_nonsing_inv J hJ,one_mulVec]
  refine ⟨x+y,⟨fun j hj => by rw [Pi.add_apply,hx j hj,hy j hj,add_zero],?_,?_⟩,?_⟩
  · funext j
    rw [Function.comp_apply,Pi.add_apply,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (hyI j),add_zero]
    exact congrFun hf j
  · intro i
    rw [eq y hy hyI i,cy,hc']
    exact add_sub_cancel _ _
  · rintro t ⟨ht,ht',ht''⟩
    let z := t-x
    have hz (j) (h : m ≤ j) : z j = 0 := by simp [z,hx j h,ht j h]
    have hzI (j) : z j ∈ I := Ideal.Quotient.eq.mp
      ((congrFun ht' j).trans (congrFun hf j).symm)
    have hz' : x+z = t := add_sub_cancel _ _
    have he : J *ᵥ (fun j : Fin m => z j.val) = d := by
      funext i
      have h := eq z hz hzI i
      rw [hz',ht''] at h
      exact (eq_sub_iff_add_eq').mpr h.symm
    have hh := congrArg (J⁻¹ *ᵥ ·) he
    rw [mulVec_mulVec,nonsing_inv_mul J hJ,one_mulVec] at hh
    rw [← hz']
    apply congrArg (x + ·)
    funext j
    by_cases h : j < m
    · exact congrFun (hh.trans cy.symm) ⟨j,h⟩
    · rw [hz j (by omega),hy j (by omega)]
end SquareZero

section Etale
set_option synthInstance.maxHeartbeats 400000
variable (D : PatchData) (ps : Polys)
abbrev Params (K : Type) [Field K] (ps : Polys) := MvPolynomial (Fin ps.length) K

def requestRows (z : Fin ps.length → R) (i : Fin D.n) : R :=
  if h : i.val - D.eqs.length < ps.length ∧ D.eqs.length ≤ i.val then
    z ⟨_,h.1⟩ else 0

theorem rows_iff (hlen : (D.eqs ++ ps).length = D.n)
    (x : ℕ → R) (z : Fin ps.length → R) :
    (∀ i : Fin D.n, ev α x (getP (D.eqs ++ ps) i.val) = requestRows D ps z i) ↔
    (∀ p ∈ D.eqs, ev α x p = 0) ∧
      ∀ j : Fin ps.length, ev α x (getP ps j.val) = z j := by
  rw [List.length_append] at hlen
  constructor
  · intro h
    constructor
    · intro p hp
      obtain ⟨i,hi,he⟩ := List.getElem_of_mem hp
      have e := h ⟨i,by omega⟩
      simpa [getP,List.getElem?_append_left hi,hi,he,requestRows,Nat.not_le.mpr hi] using e
    · intro j
      have e := h ⟨D.eqs.length+j.val,by omega⟩
      simpa [getP,List.getElem?_append_right,requestRows] using e
  · rintro ⟨h₀,h₁⟩ i
    by_cases hi : i.val < D.eqs.length
    · simpa [getP,List.getElem?_append_left hi,hi,requestRows,Nat.not_le.mpr hi] using
        h₀ _ (List.getElem_mem hi)
    · have hle := Nat.le_of_not_lt hi
      have hj : i.val - D.eqs.length < ps.length := by omega
      simpa [getP,List.getElem?_append_right hle,requestRows,hj,hle] using
        h₁ ⟨i.val-D.eqs.length,hj⟩

def parameters (α : K) : Params K ps →ₐ[K] D.RingOn α :=
  aeval fun j : Fin ps.length => ev α (D.point α) (getP ps j.val)

theorem finite_patch (α : K) : Algebra.FiniteType K (D.RingOn α) := by
  have h : Algebra.FiniteType K (D.Base α) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K (D.ideal α))
      (Ideal.Quotient.mkₐ_surjective K _)
  exact Algebra.FiniteType.trans h (by infer_instance)

theorem parameter_lift {S : Type} [CommRing S] [Algebra K S]
    [Algebra (Params K ps) S] [IsScalarTower K (Params K ps) S]
    (g : D.RingOn α →ₐ[K] S) :
    (∀ a, g (parameters D ps α a) = algebraMap (Params K ps) S a) ↔
    ∀ j : Fin ps.length, ev α (g ∘ D.point α) (getP ps j.val) =
      algebraMap (Params K ps) S (X j) := by
  constructor
  · intro h j
    rw [← h,parameters,aeval_X,map_ev]
  · intro h
    have he : g.comp (parameters D ps α) = IsScalarTower.toAlgHom K (Params K ps) S := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply,parameters,aeval_X,map_ev]
      exact h j
    exact fun a => DFunLike.congr_fun he a

theorem parameter_etale (α : K) (hlen : (D.eqs ++ ps).length = D.n)
    (hJ : IsUnit (jacobian α (D.point α) D.n (D.eqs ++ ps)).det) :
    (parameters D ps α).toRingHom.Etale := by
  let P := Params K ps
  let Q := D.RingOn α
  let : Algebra P Q := (parameters D ps α).toRingHom.toAlgebra
  have hT : IsScalarTower K P Q :=
    IsScalarTower.of_algebraMap_eq fun k => ((parameters D ps α).commutes k).symm
  have hft := finite_patch D α
  apply (RingHom.etale_algebraMap (R := P) (S := Q)).mpr
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_,
    Algebra.FinitePresentation.of_finiteType.mp (Algebra.FiniteType.of_restrictScalars_finiteType K P Q)⟩
  intro S _ _ I hI
  let : Algebra K S := Algebra.compHom S (algebraMap K P)
  have hTS : IsScalarTower K P S := IsScalarTower.of_compHom K P S
  have hTQ : IsScalarTower K P (S ⧸ I) := IsScalarTower.of_algebraMap_eq fun k => by
    rw [IsScalarTower.algebraMap_apply K S (S ⧸ I),IsScalarTower.algebraMap_apply K P S,
        IsScalarTower.algebraMap_apply P S (S ⧸ I)]
  let f := Ideal.Quotient.mkₐ K I
  let π := Ideal.Quotient.mkₐ P I
  let b := requestRows D ps (fun j => algebraMap P S (X j))
  suffices he : ∀ g : Q →ₐ[P] (S ⧸ I), ∃! t : Q →ₐ[P] S, π.comp t = g by
    exact ⟨fun x y h => (he (π.comp y)).unique h rfl,fun g => (he g).exists⟩
  intro g
  let l := g.restrictScalars K
  let x₀ := l ∘ D.point α
  have h₀ := D.map_holds (D.generic α) l
  have hj : IsUnit (jacobian α x₀ D.n (D.eqs ++ ps)).det := by
    rw [show x₀ = l ∘ D.point α from rfl,← jac_map]
    exact hJ.map l
  have hpar := (parameter_lift D ps l).mp (fun a => g.commutes a)
  have he := (rows_iff D ps hlen x₀ (fun j => algebraMap P (S ⧸ I) (X j))).mpr ⟨h₀.2.1,hpar⟩
  have hb (i : Fin D.n) : Ideal.Quotient.mk I (b i) = ev α x₀ (getP (D.eqs ++ ps) i.val) := by
    rw [he]
    unfold b requestRows
    split
    · exact π.commutes _
    · exact map_zero _
  obtain ⟨x,⟨hx,hm,hs⟩,huq⟩ := newton hI D.n _ x₀ h₀.1 hj b hb
  obtain ⟨hf,hp⟩ := (rows_iff D ps hlen x (fun j => algebraMap P S (X j))).mp hs
  have hd : IsUnit (ev α x D.den) := by
    apply lift_unit hI
    change IsUnit (f (ev α x D.den))
    rw [map_ev,show f ∘ x = x₀ from hm]
    exact h₀.2.2
  obtain ⟨t,ht⟩ := D.lift_point (α := α) (x := x) ⟨hx,hf,hd⟩
  have hc' := (parameter_lift D ps t).mpr (by rw [ht]; exact hp)
  let t' : Q →ₐ[P] S := { t.toRingHom with commutes' := hc' }
  refine ⟨t',?_,?_⟩
  · suffices h : f.comp t = l by exact AlgHom.ext fun a => DFunLike.congr_fun h a
    apply D.hom_ext
    change f ∘ (t ∘ D.point α) = x₀
    rw [ht]
    exact hm
  · intro y hy
    let y' := y.restrictScalars K
    have hY := D.map_holds (D.generic α) y'
    have hxy : y' ∘ D.point α = x := by
      apply huq
      refine ⟨hY.1,funext fun i => DFunLike.congr_fun hy (D.point α i),?_⟩
      apply (rows_iff D ps hlen _ _).mpr
      exact ⟨hY.2.1,(parameter_lift D ps y').mp (fun a => y.commutes a)⟩
    have hh : y' = t := D.hom_ext (hxy.trans ht.symm)
    exact AlgHom.ext fun a => DFunLike.congr_fun hh a
end Etale

section SmoothSites
variable {r : ℕ} {l : Site}
abbrev ordered (l : Site) := l.2.1.1 ++ l.2.1.2
include hc hu in
theorem site_etale (hl : validSite q u v l) (hg : Good r q.2.2.2.1.1)
    (hn : dimQ q = r+2) :
    Etale (Sp.map (parameters (patch q u.1.1 l) (ordered l) α).toRingHom) := by
  let D := patch q u.1.1 l
  have e : D.eqs ++ ordered l = equations l := (List.append_assoc _ _ _).symm
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  apply parameter_etale
  · rw [e]; exact (site_shape hl).1
  · rw [e]; exact (site_jacobian hc hu hl hg hn).1

include hc hu in
theorem site_smooth (hl : validSite q u v l) (hg : Good r q.2.2.2.1.1)
    (hn : dimQ q = r+2) :
    Smooth (Sp.map (algebraMap K ((patch q u.1.1 l).RingOn α))) := by
  let P := Params K (ordered l)
  let D := patch q u.1.1 l
  let f := parameters D (ordered l) α
  have h₁ : Etale (Sp.map f.toRingHom) := site_etale hc hu hl hg hn
  have h₂ : Smooth (Sp.map (algebraMap K P)) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      ((RingHom.smooth_algebraMap (R := K) (S := P)).mpr (by infer_instance))
  have he : Sp.map f.toRingHom ≫ Sp.map (algebraMap K P) =
      Sp.map (algebraMap K (D.RingOn α)) := by
    unfold Sp.map
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes))
  rw [← he]
  infer_instance
end SmoothSites

section GlobalSmooth
variable {r : ℕ} (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)
include hc hu hg hn in
theorem pivot_smooth (hv : v ∈ pivots q u.1.1) :
    (algebraMap K ((chart q u.1.1 v).Base α)).Smooth := by
  let C := chart q u.1.1 v
  obtain ⟨ls,hs,hcov⟩ := full_cover hc hu hv
  have h := hcov (C.Base α) (C.coord α) (C.base_zero α)
  apply RingHom.Smooth.ofLocalizationSpanTarget _ _ h
  rintro ⟨_,_,hp,rfl⟩
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
  let D := patch q u.1.1 l
  let P := localSite q u v l
  obtain ⟨e,_⟩ := site_iso hc hu (hs l hl)
  have ht : (algebraMap K (D.RingOn α)).Smooth :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (site_smooth hc hu (hs l hl) hg hn)
  have h' := RingHom.Smooth.respectsIso.left _ e.toRingEquiv ht
  have he : e.toRingEquiv.toRingHom.comp (algebraMap K (D.RingOn α)) =
      (algebraMap (P.Base α) (P.RingOn α)).comp (algebraMap K (P.Base α)) := by
    ext k
    exact e.commutes k
  rw [he] at h'
  have hx : ev α (C.coord α) l.1.1 = P.baseDen α := C.base_eval α _
  change ((algebraMap (C.Base α) (Localization.Away (ev α (C.coord α) l.1.1))).comp (algebraMap K (C.Base α))).Smooth
  rw [hx]
  exact h'

include hc hu hg hn in
theorem smooth : Smooth (baseMap hu α) := by
  have : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth)
    (fun i : active α q u => standard hu α i.val) (active_cover hu α)).mpr
  intro i
  obtain ⟨e,_,_⟩ := comparison hu (α := α) (v := i.val)
  let t := Proj.basicOpenIsoSpec G ((cone q u).coord α (slot q i.val))
    (linear_coord hu α _) (Nat.succ_pos _) ≪≫ Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  have hs : Smooth (t.inv ≫ (standard hu α i.val).ι ≫ baseMap hu α) := by
    erw [← Category.assoc, Iso.trans_inv,Category.assoc]
    change Smooth ((Sp.map e.symm.toAlgHom.toRingHom ≫
      Proj.awayι G ((cone q u).coord α (slot q i.val)) (linear_coord hu α _) (Nat.succ_pos _)) ≫ baseMap hu α)
    erw [Category.assoc,structure_on_pivot hu (e := e)]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (pivot_smooth hc hu hg hn i.property.1)
  have hh := HasRingHomProperty.comp_of_isOpenImmersion (@Smooth) t.hom _ hs
  rw [Iso.hom_inv_id_assoc] at hh
  exact hh
end GlobalSmooth

section Radical
open scoped TensorProduct
variable {S T : Type} [CommRing S] [CommRing T]

theorem etale_domain_reduced (S T : Type) [CommRing S] [CommRing T] [Algebra S T]
    [Algebra.Etale S T] [IsDomain S] : _root_.IsReduced T := by
  let F := FractionRing S
  have : Module.Flat S T := Algebra.Smooth.flat S T
  have : Algebra.Etale F (F ⊗[S] T) := Algebra.Etale.baseChange S T F
  have : _root_.IsReduced (F ⊗[S] T) := Algebra.FormallyUnramified.isReduced_of_field F _
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight : T →ₐ[S] F ⊗[S] T)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective S F))

theorem prime_slice (f : S →+* T) (hf : f.Etale) {p : S} (hp : Prime p) :
    (Ideal.span {f p}).IsRadical ∧
    ∀ a : S, ¬ p ∣ a → ∀ y : T, f p ∣ f a * y → f p ∣ y := by
  let : Algebra S T := f.toAlgebra
  have : Algebra.Etale S T := (RingHom.etale_algebraMap (R := S) (S := T)).mp hf
  let I := Ideal.span {p}
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let J := I.map (algebraMap S T)
  have he : J = Ideal.span {f p} := by
    unfold J I
    rw [Ideal.map_span,Set.image_singleton]
    rfl
  have : Algebra.Etale (S ⧸ I) (T ⧸ J) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).symm
  have : Module.Flat (S ⧸ I) (T ⧸ J) := Algebra.Smooth.flat _ _
  have : Module.IsTorsionFree (S ⧸ I) (T ⧸ J) := Module.Flat.isTorsionFree
  constructor
  · rw [← he]
    exact (Ideal.isRadical_iff_quotient_reduced J).mpr (etale_domain_reduced (S ⧸ I) _)
  intro a ha y h
  have hne : Ideal.Quotient.mk I a ≠ 0 :=
    fun hz => ha (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have hm : Ideal.Quotient.mk I a • Ideal.Quotient.mk J y = 0 := by
    rw [Algebra.smul_def,← Ideal.Quotient.algebraMap_eq I,← IsScalarTower.algebraMap_apply S (S ⧸ I),
      ← Ideal.Quotient.mk_algebraMap,← map_mul,Ideal.Quotient.eq_zero_iff_mem,he]
    exact Ideal.mem_span_singleton.mpr h
  have hy := Ideal.Quotient.eq_zero_iff_mem.mp ((smul_eq_zero.mp hm).resolve_left hne)
  rw [he] at hy
  exact Ideal.mem_span_singleton.mp hy

theorem coordinates_radical {ι : Type} (f : MvPolynomial ι K →+* T) (hf : f.Etale)
    (s : Finset ι) : (Ideal.span {∏ i ∈ s, f (X i)}).IsRadical := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact fun _ _ => trivial
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    let a : MvPolynomial ι K := ∏ j ∈ s, X j
    have ha : ¬ X i ∣ a := by
      intro h
      obtain ⟨j,hj,hd⟩ := (X_prime.dvd_finsetProd_iff X).mp h
      exact hi ((X_dvd_X.mp hd).symm ▸ hj)
    obtain ⟨hr,ht⟩ := prime_slice f hf (X_prime (i := i))
    have hfa : f a = ∏ j ∈ s, f (X j) := map_prod f _ _
    rintro x ⟨n,hn⟩
    have h₁ : f (X i) ∣ x := Ideal.mem_span_singleton.mp (hr ⟨n,Ideal.mem_span_singleton.mpr
      ((dvd_mul_right _ _).trans (Ideal.mem_span_singleton.mp hn))⟩)
    have h₂ : f a ∣ x := by
      rw [hfa]
      exact Ideal.mem_span_singleton.mp (ih ⟨n,Ideal.mem_span_singleton.mpr
        ((dvd_mul_left _ _).trans (Ideal.mem_span_singleton.mp hn))⟩)
    obtain ⟨y,rfl⟩ := h₂
    rw [← hfa,mul_comm (f (X i))]
    exact Ideal.mem_span_singleton.mpr (mul_dvd_mul_left _ (ht a ha y h₁))
end Radical

section SiteBoundary
variable {r : ℕ} {l : Site}

def dIndex (l : Site) : Fin l.2.1.1.length ↪ Fin (ordered l).length :=
  Fin.castLEEmb (by simp [ordered])

theorem ordered_length (hl : validSite q u v l) : (ordered l).length = dimQ q := by
  have h := hl.2.1
  simp only [siteOK,same,decide_eq_true_eq,Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem first_parameters (D : PatchData) (α : K) (l : Site) :
    (l.2.1.1.map (ev α (D.point α))).prod =
      ∏ j, parameters D (ordered l) α (X (dIndex l j)) := by
  have he : l.2.1.1.map (ev α (D.point α)) =
      List.ofFn (fun j => parameters D (ordered l) α (X (dIndex l j))) := by
    conv_lhs => rw [← List.ofFn_get l.2.1.1,List.map_ofFn]
    congr 1
    funext j
    simp [parameters,getP,ordered,dIndex,List.getElem?_append_left,j.isLt]
  rw [he,List.prod_ofFn]

include hc hu in
theorem site_reduced (hl : validSite q u v l) (hg : Good r q.2.2.2.1.1)
    (hn : dimQ q = r+2) :
    let D := patch q u.1.1 l
    let x := D.point α
    let E := (l.2.1.1.map (ev α x)).prod
    let b := ev α x (R31Recipes58.boundary q v)
    (Ideal.span {b}).radical = Ideal.span {E} := by
  intro D x E b
  have hf := (HasRingHomProperty.Spec_iff (P := @Etale)).mp (site_etale hc hu hl hg hn)
  have h := coordinates_radical (parameters D (ordered l) α).toRingHom hf
    (Finset.univ.map (dIndex l))
  rw [Finset.prod_map] at h
  apply (site_jacobian hc hu hl hg hn).2.2.2.trans
  unfold E x
  rw [first_parameters]
  exact h.radical

theorem discard_units {ι : Type} [Fintype ι] (a : ι → R) (s : Finset ι)
    (h : ∀ i, i ∉ s → IsUnit (a i)) :
    Ideal.span {∏ i, a i} = Ideal.span {∏ i ∈ s, a i} := by
  classical
  have ht : IsUnit (∏ i ∈ sᶜ, a i) := by
    generalize he : sᶜ = t
    have ht (i) (hi : i ∈ t) := h i (Finset.mem_compl.mp (he.symm ▸ hi))
    clear he
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi]
      exact (ht i (Finset.mem_insert_self _ _)).mul
        (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
  rw [← Finset.prod_mul_prod_compl s a,← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_top.mpr ht,Ideal.mul_top]

include hc hu in
theorem site_local (hl : validSite q u v l) (hg : Good r q.2.2.2.1.1)
    (hn : dimQ q = r+2) (p : PrimeSpectrum ((patch q u.1.1 l).RingOn α)) :
    let D := patch q u.1.1 l
    let x := D.point α
    let f := algebraMap (D.RingOn α) (Localization.AtPrime p.asIdeal)
    let b := ev α x (R31Recipes58.boundary q v)
    let d := fun j => parameters D (ordered l) α (X (dIndex l j))
    ∃ s : Finset (Fin l.2.1.1.length), (∀ j, j ∈ s ↔ d j ∈ p.asIdeal) ∧
      ((Ideal.span {b}).radical.map f) = Ideal.span {∏ j ∈ s, f (d j)} := by
  classical
  intro D x f b d
  let s := Finset.univ.filter fun j => d j ∈ p.asIdeal
  have hs (j) : j ∈ s ↔ d j ∈ p.asIdeal := by simp [s]
  refine ⟨s,hs,?_⟩
  erw [site_reduced hc hu hl hg hn,Ideal.map_span,Set.image_singleton,first_parameters,map_prod]
  apply discard_units
  exact fun j hj => IsLocalization.map_units (Localization.AtPrime p.asIdeal)
    (⟨d j,show d j ∉ p.asIdeal from mt (hs j).mpr hj⟩ : p.asIdeal.primeCompl)
end SiteBoundary

section LocalRange
variable {X Y Z W : Scheme.{0}} (m : X ⟶ Y) (V U : Y.Opens)
    {L : Scheme.{0}} (a : L ≅ (m ⁻¹ᵁ V).toScheme)
    (t : Z ⟶ Y) (d : L ⟶ W) (k : W ⟶ Z)

theorem local_range [IsIso d] [IsOpenImmersion t]
    (hV : Set.range ⇑t = (V : Set Y))
    (hU : Set.range ⇑k = (t ⁻¹ᵁ U : Set Z))
    (h : a.hom ≫ (m ∣_ V) ≫ V.ι = d ≫ k ≫ t)
    (y : Y) (hy : y ∈ V) : y ∈ Set.range ⇑m ↔ y ∈ U := by
  constructor
  · rintro ⟨x,rfl⟩
    let z : (m ⁻¹ᵁ V).toScheme := ⟨x,hy⟩
    have hz : (d ≫ k ≫ t) (a.inv z) = m x := by
      rw [← h,morphismRestrict_ι,← Scheme.Hom.comp_apply,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
      rfl
    rw [← hz]
    exact (show k (d (a.inv z)) ∈ (t ⁻¹ᵁ U : Set Z) by rw [← hU];exact Set.mem_range_self _)
  · intro hu
    obtain ⟨z,rfl⟩ := (show y ∈ Set.range ⇑t by rw [hV];exact hy)
    obtain ⟨w,rfl⟩ := (show z ∈ Set.range ⇑k by rw [hU];exact hu)
    refine ⟨(m ⁻¹ᵁ V).ι (a.hom (inv d w)),?_⟩
    change (a.hom ≫ (m ⁻¹ᵁ V).ι ≫ m) (inv d w) = _
    rw [← morphismRestrict_ι,h,← Scheme.Hom.comp_apply,← Category.assoc,IsIso.inv_hom_id,Category.id_comp]
    rfl
end LocalRange

section FromCone
open HomogeneousLocalization
variable {D B τ : Type} [CommRing D] [CommRing B] [SetLike τ D] [AddSubgroupClass τ D]
    (gr : ℕ → τ) [GradedRing gr] (f : D →+* B)
    (hf : (HomogeneousIdeal.irrelevant gr).toIdeal.map f = ⊤)

def globalize := (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp f

include hf in
theorem global_irrel :
    (HomogeneousIdeal.irrelevant gr).toIdeal.map (globalize f) = ⊤ := by
  rw [globalize,← Ideal.map_map,hf,Ideal.map_top]

def fromCone : Sp B ⟶ Proj gr :=
  Proj.fromOfGlobalSections gr (globalize f) (global_irrel gr f hf)

theorem spec_change (B : Type) [CommRing B] :
    (Sp B).toSpecΓ = Spec.map (Scheme.ΓSpecIso (CommRingCat.of B)).hom :=
  Scheme.isoSpec_Spec_hom _

theorem pull_cone (t : D) (ht : t ∈ gr 1) {b : B} (hb : f t = b) :
    let m := fromCone gr f hf
    let U := Proj.basicOpen gr t
    let L := Localization.Away b
    ∃ (e : Sp L ≅ (m ⁻¹ᵁ U).toScheme) (g : Localization.Away t →+* L),
      e.hom ≫ (m ⁻¹ᵁ U).ι = Sp.map (algebraMap B L) ∧
      (∀ a, g (algebraMap D _ a) = algebraMap B L (f a)) ∧
      e.hom ≫ m ∣_ U = Sp.map (g.comp (algebraMap (Away gr t) (Localization.Away t))) ≫
        (Proj.basicOpenIsoSpec gr t ht (Nat.succ_pos _)).inv := by
  subst b
  intro m U L
  let F := globalize f
  let X := Sp B
  let J := Scheme.ΓSpecIso (CommRingCat.of B)
  let R := Γ(X, ⊤)
  let V : (AlgebraicGeometry.Spec Γ(X, ⊤)).Opens := PrimeSpectrum.basicOpen (F t)
  let p := X.toSpecΓ
  let W := p ⁻¹ᵁ V
  let H : m ⁻¹ᵁ U = X.basicOpen (F t) :=
    Proj.fromOfGlobalSections_preimage_basicOpen gr F _ (Nat.succ_pos _) ht
  have htop : W = X.basicOpen (F t) := by
    exact Scheme.toSpecΓ_preimage_basicOpen X _
  let Z := Localization.Away (F t)
  let d : Localization.Away t →+* Z := IsLocalization.Away.map _ _ F t
  let j : R →+* L := (algebraMap B L).comp J.hom.hom
  have hj (a : D) : j (F a) = algebraMap B L (f a) := by
    change algebraMap B L ((J.inv ≫ J.hom).hom (f a)) = _
    rw [Iso.inv_hom_id]; rfl
  have hunit : IsUnit (j (F t)) := by rw [hj]; exact IsLocalization.Away.algebraMap_isUnit _
  let k : Z →+* L := IsLocalization.Away.lift (F t) (g := j) hunit
  let e₀ := (X.isoOfEq H).hom ≫ (X.isoOfEq htop).inv ≫ (p ∣_ V) ≫
    (basicOpenIsoSpecAway (R := R) (F t)).hom
  have hp : IsIso p := by unfold p X; infer_instance
  have hr : IsIso (p ∣_ V) := (isPullback_morphismRestrict p V).isIso_fst_of_isIso hp
  have hi : IsIso e₀ := by unfold e₀; infer_instance
  have h₁ : e₀ ≫ Sp.map (algebraMap R Z) = (m ⁻¹ᵁ U).ι ≫ p := by
    unfold e₀
    simp only [Sp.map,Category.assoc]
    refine (congrArg (fun c => (X.isoOfEq H).hom ≫ (X.isoOfEq htop).inv ≫ (p ∣_ V) ≫ c)
      (basicOpenIsoSpecAway_hom_SpecMap (R := R) (F t))).trans ?_
    refine (congrArg (fun c => (X.isoOfEq H).hom ≫ (X.isoOfEq htop).inv ≫ c)
      (morphismRestrict_ι p V)).trans ?_
    rw [Scheme.isoOfEq_inv_ι_assoc,Scheme.isoOfEq_hom_ι_assoc]
  have h₂ : m ∣_ U = e₀ ≫ Sp.map (d.comp (algebraMap (Away gr t) (Localization.Away t))) ≫
      (Proj.basicOpenIsoSpec gr t ht (Nat.succ_pos _)).inv := by
    unfold e₀
    simp only [Category.assoc]
    unfold m U fromCone
    rw [Proj.fromOfGlobalSections_morphismRestrict _ _ _ (Nat.succ_pos _) ht]
    unfold Proj.toBasicOpenOfGlobalSections
    simp only [Category.assoc]
    rfl
  let l := Sp.map k ≫ inv e₀
  have hl : l ≫ (m ⁻¹ᵁ U).ι = Sp.map (algebraMap B L) := by
    rw [← cancel_mono p,Category.assoc,← h₁]
    unfold l p X
    rw [Category.assoc,IsIso.inv_hom_id_assoc,spec_change]
    unfold Sp.map
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x
    exact IsLocalization.Away.lift_eq (S := Z) (F t) (g := j) hunit _
  have hi' : IsIso l := by
    let a : R ≃+* B := RingEquiv.ofRingHom J.hom.hom J.inv.hom
      (congrArg CommRingCat.Hom.hom J.inv_hom_id) (congrArg CommRingCat.Hom.hom J.hom_inv_id)
    have ha : (Submonoid.powers (F t)).map a.toMonoidHom = Submonoid.powers (f t) := by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom J.inv_hom_id) (f t))
    let a' := IsLocalization.ringEquivOfRingEquiv Z L a ha
    have hk : k = a'.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (F t))
      ext x
      exact (IsLocalization.Away.lift_eq (S := Z) (F t) (g := j) hunit _).trans (IsLocalization.ringEquivOfRingEquiv_eq ha x).symm
    unfold l
    rw [hk]
    change IsIso ((Scheme.Spec.mapIso a'.toCommRingCatIso.op).hom ≫ inv e₀)
    infer_instance
  refine ⟨asIso l,k.comp d,hl,?_,?_⟩
  · intro a
    rw [RingHom.comp_apply]
    unfold d IsLocalization.Away.map
    rw [IsLocalization.map_eq]
    exact (IsLocalization.Away.lift_eq (S := Z) (F t) (g := j) hunit _).trans (hj a)
  · change l ≫ _ = _
    rw [h₂]
    unfold l Sp.map
    rw [Category.assoc,IsIso.inv_hom_id_assoc,← Category.assoc,← Spec.map_comp]
    rfl
end FromCone
section TorusOpen
open HomogeneousLocalization
abbrev total (q : Request) (u : Cert) := tor q u.1.1 (0,0)
abbrev torRow (α : K) (q : Request) (u : Cert) :=
  R31Model59.row α ((total q u).coord α) (embedP q u.1.1)

include hc hu in
theorem cone_values :
    ∃ f : (cone q u).Base α →ₐ[K] (total q u).Base α,
      (∀ j, f ((cone q u).coord α j) = torRow α q u j) ∧
      (HomogeneousIdeal.irrelevant G).toIdeal.map f.toRingHom = ⊤ := by
  let T := total q u
  let y := T.coord α
  let a := torRow α q u
  have h0 (j : ℕ) (hj : N ≤ j) : a j = 0 :=
    row_over _ _ (by rw [embed_len];exact hj)
  have he (p : Poly) (hp : p ∈ (cone q u).eqs) : ev α a p = 0 := by
    have ht : ([torusEq q],substP (fieldQ q) (embedP q u.1.1) p) ∈ goalsFor q u :=
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_,List.mem_map_of_mem hp,rfl⟩))
    have h := task_eq hc hu ht y (T.base_zero α)
    rwa [ev_subst hc] at h
  obtain ⟨f,hf⟩ := (cone q u).base_lift (α := α) h0 he
  refine ⟨f,fun j => congrFun hf j,top_unique ?_⟩
  rw [← tor_cover hc hu u.1.1 (0,0)]
  apply Ideal.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨j,hj,hv⟩ := List.getElem_of_mem hp
  have h : f ((cone q u).coord α j) = ev α y p := by
    change (f ∘ (cone q u).coord α) j = _
    rw [hf]
    unfold a torRow R31Model59.row getP
    rw [List.getElem?_eq_getElem hj,Option.getD_some,hv]
  rw [← h]
  exact Ideal.mem_map_of_mem f.toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem G (Nat.succ_pos _) (linear_coord hu α j))

variable (f : (cone q u).Base α →ₐ[K] (total q u).Base α)
    (hf : ∀ j, f ((cone q u).coord α j) = torRow α q u j)


include hf in
theorem den_eq (i : Index q u) : f.toRingHom (pivotX α q u i) = (tor q u.1.1 i.val).baseDen α :=
  (hf _).trans (PatchData.base_eval _ _ _)

theorem tor_row_loc (i : Index q u) (j : ℕ) :
    let T := tor q u.1.1 i.val
    algebraMap (T.Base α) (T.RingOn α) (torRow α q u j) =
      R31Model59.row α (T.point α) (embedP q u.1.1) j := by
  intro T
  unfold torRow R31Model59.row
  rw [PatchData.base_eval,PatchData.coord_eval]
  rfl

include hc hu hf in
theorem tor_compare (i : Index q u)
    (g : Localization.Away (pivotX α q u i) →+* (tor q u.1.1 i.val).RingOn α)
    (hg : ∀ a, g (algebraMap ((cone q u).Base α) _ a) =
      algebraMap ((tor q u.1.1 i.val).Base α) _ (f a)) :
    let C := chart q u.1.1 i.val
    let T := tor q u.1.1 i.val
    let b := g.comp (algebraMap (Away G (pivotX α q u i)) (Localization.Away (pivotX α q u i)))
    ∃ (e : C.Base α ≃ₐ[K] Away G (pivotX α q u i)) (d : C.RingOn α ≃ₐ[K] T.RingOn α),
      e ∘ C.coord α = ratios hu α i.val ∧
      b = d.toAlgHom.toRingHom.comp ((algebraMap (C.Base α) (C.RingOn α)).comp e.symm.toAlgHom.toRingHom) ∧
      ∀ j, b (ratios hu α i.val j) * algebraMap (T.Base α) (T.RingOn α) (T.baseDen α) =
        algebraMap (T.Base α) (T.RingOn α) (torRow α q u j) := by
  intro C T b
  have hh (j : ℕ) : b (ratios hu α i.val j) * algebraMap (T.Base α) (T.RingOn α) (T.baseDen α) =
        algebraMap (T.Base α) (T.RingOn α) (torRow α q u j) := by
    have hd : f (pivotX α q u i) = T.baseDen α := den_eq f hf i
    have h := congrArg g (numerator (linear_coord hu α (slot q i.val)) (linear_coord hu α j))
    rw [map_mul,hg,hg,hf j,hd] at h
    exact h
  obtain ⟨e,he,_⟩ := comparison (α := α) (v := i.val) hu
  obtain ⟨d,hd,_⟩ := localized hc hu i.property
  refine ⟨e,d,he,?_,hh⟩
  apply joint hu (linear_coord hu α (slot q i.val)) e (fun j => congrFun he j)
  · intro c
    change g (algebraMap _ _ (algebraMap K ((cone q u).Base α) c)) =
      d (algebraMap (C.Base α) (C.RingOn α) (e.symm (algebraMap K _ c)))
    rw [hg,f.commutes,e.symm.commutes,← IsScalarTower.algebraMap_apply K (C.Base α),d.commutes]
    rfl
  · intro j
    apply (IsLocalization.Away.algebraMap_isUnit (S := T.RingOn α) (T.baseDen α)).mul_right_cancel
    change b (ratios hu α i.val j) * _ = d (algebraMap (C.Base α) (C.RingOn α)
      (e.symm (ratios hu α i.val j))) * _
    rw [hh,← show e (C.coord α j) = ratios hu α i.val j from congrFun he j,e.symm_apply_apply]
    have hj : algebraMap (C.Base α) (C.RingOn α) (C.coord α j) = C.point α j := by
      exact (congrArg (algebraMap (C.Base α) (C.RingOn α))
        (C.coord_small α j)).trans (C.point_x α j).symm
    rw [hj,tor_row_loc i,hd]
    congr 1
    exact (tor_row_loc (α := α) i (slot q i.val)).symm.trans
      (congrArg (algebraMap (T.Base α) (T.RingOn α)) (T.base_eval α _))
include hc hu hf in
theorem tor_square (hI : Ideal.map f.toRingHom (HomogeneousIdeal.irrelevant (grading α hu)).toIdeal =
      (⊤ : Ideal ((total q u).Base α))) (i : Index q u) :
    let C := chart q u.1.1 i.val
    let T := tor q u.1.1 i.val
    let m := fromCone G f.toRingHom hI
    let U := standard hu α i.val
    ∃ (e : C.Base α ≃ₐ[K] Away G (pivotX α q u i))
      (d : C.RingOn α ≃ₐ[K] T.RingOn α)
      (a : Sp (T.RingOn α) ≅ (m ⁻¹ᵁ U).toScheme),
      e ∘ C.coord α = ratios hu α i.val ∧
      a.hom ≫ (m ⁻¹ᵁ U).ι = Sp.map (algebraMap (T.Base α) (T.RingOn α)) ∧
      a.hom ≫ (m ∣_ U) ≫ U.ι =
        Sp.map d.toAlgHom.toRingHom ≫ Sp.map (algebraMap (C.Base α) (C.RingOn α)) ≫
        Sp.map e.symm.toAlgHom.toRingHom ≫ inclusion hu α i := by
  intro C T m U
  obtain ⟨a,g,ha,hg,he⟩ := pull_cone G f.toRingHom hI (pivotX α q u i) (linear_coord hu α _)
    (den_eq f hf i)
  obtain ⟨e,d,he',hb,_⟩ := tor_compare hc hu f hf i g hg
  refine ⟨e,d,a,he',ha,?_⟩
  erw [← Category.assoc,he,hb,Category.assoc]
  unfold Sp.map
  rw [← Category.assoc (Spec.map _ : Sp (C.RingOn α) ⟶ _),← Spec.map_comp,
    ← Category.assoc (Spec.map _ : Sp (T.RingOn α) ⟶ _),← Spec.map_comp]
  rfl

include hc hu hf in
theorem tor_immersion (hI : Ideal.map f.toRingHom (HomogeneousIdeal.irrelevant (grading α hu)).toIdeal =
      (⊤ : Ideal ((total q u).Base α))) : IsOpenImmersion (fromCone G f.toRingHom hI) := by
  let m := fromCone G f.toRingHom hI
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsOpenImmersion)
    (fun i : active α q u => standard hu α i.val) (active_cover hu α)).mpr
  intro j
  let i : Index q u := ⟨j.val,j.property.1⟩
  let C := chart q u.1.1 i.val
  let U := standard hu α i.val
  obtain ⟨e,d,a,_,_,h⟩ := tor_square hc hu f hf hI i
  have hi : IsOpenImmersion (Sp.map (algebraMap (C.Base α) (C.RingOn α))) :=
    IsOpenImmersion.of_isLocalization (C.baseDen α)
  have hd : IsIso (Sp.map d.toAlgHom.toRingHom) :=
    (Scheme.Spec.mapIso d.toRingEquiv.toCommRingCatIso.op).isIso_hom
  have he : IsIso (Sp.map e.symm.toAlgHom.toRingHom) :=
    (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).isIso_inv
  have hm : IsOpenImmersion ((m ∣_ U) ≫ U.ι) := by
    erw [← Iso.inv_hom_id_assoc a ((m ∣_ U) ≫ U.ι),h]
    have : IsOpenImmersion (inclusion hu α i) := by unfold inclusion Proj.awayι; infer_instance
    infer_instance
  exact IsOpenImmersion.of_comp (m ∣_ U) U.ι
include hc hu hf in
theorem tor_image (hI : Ideal.map f.toRingHom (HomogeneousIdeal.irrelevant (grading α hu)).toIdeal =
      (⊤ : Ideal ((total q u).Base α))) {r : ℕ} (hn : dimQ q = r+2) (ρ : space hu α ⟶ PSpace (Fin (r+3)))
    (hρ : ∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i) :
    Set.range ⇑(fromCone G f.toRingHom hI) =
      (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3)) : Set (space hu α)) := by
  let m := fromCone G f.toRingHom hI
  let U := ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))
  ext y
  obtain ⟨v,hv,hy⟩ := covers hu α y
  let i : Index q u := ⟨v,hv⟩
  let C := chart q u.1.1 v
  let T := tor q u.1.1 v
  obtain ⟨e,d,a,he,_,h⟩ := tor_square hc hu f hf hI i
  let t := Sp.map e.symm.toAlgHom.toRingHom ≫ inclusion hu α i
  have hd : IsIso (Sp.map d.toAlgHom.toRingHom) :=
    (Scheme.Spec.mapIso d.toRingEquiv.toCommRingCatIso.op).isIso_hom
  have hi : IsIso (Sp.map e.symm.toAlgHom.toRingHom) :=
    (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).isIso_inv
  have : IsOpenImmersion (inclusion hu α i) := by unfold inclusion Proj.awayι; infer_instance
  have ht : Set.range ⇑t = (standard hu α v : Set (space hu α)) := by
    unfold t
    rw [← Scheme.Hom.coe_opensRange,Scheme.Hom.opensRange_comp_of_isIso]
    unfold inclusion
    rw [Proj.opensRange_awayι]
    rfl
  have hk : Set.range ⇑(Sp.map (algebraMap (C.Base α) (C.RingOn α))) = (t ⁻¹ᵁ U : Set (Sp (C.Base α))) := by
    have he' : t ⁻¹ᵁ U = PrimeSpectrum.basicOpen (C.baseDen α) := cut_open hc hu hn ρ hρ i e he
    rw [he']
    exact PrimeSpectrum.localization_away_comap_range (C.RingOn α) (C.baseDen α)
  exact local_range m (standard hu α v) U a t (Sp.map d.toAlgHom.toRingHom) _ ht hk h y hy

include hu in
theorem tor_scalar (hI : Ideal.map f.toRingHom (HomogeneousIdeal.irrelevant (grading α hu)).toIdeal =
      (⊤ : Ideal ((total q u).Base α))) : fromCone G f.toRingHom hI ≫ baseMap hu α =
    Sp.map (algebraMap K ((total q u).Base α)) := by
  unfold fromCone baseMap
  rw [Proj.fromOfGlobalSections_toSpecZero_assoc,spec_change]
  unfold Sp.map
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext k
  let J := Scheme.ΓSpecIso (CommRingCat.of ((total q u).Base α))
  change (J.inv ≫ J.hom).hom (f (algebraMap K ((cone q u).Base α) k)) = _
  rw [Iso.inv_hom_id,f.commutes]
  rfl
end TorusOpen

section TorusRing
open R31Graph57 (Torus rel scalars)
include hc in
theorem torus_val :
    (torusEq q).val α (dimQ q+1) = rel K (dimQ q) := by
  let n := dimQ q + 1
  let y : ℕ → MvPolynomial (Fin n) K := fun i => if h : i < n then X ⟨i,h⟩ else 0
  have h : aeval (R := K) (fun j : Fin n => y j) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [y]
  have hv := ev_val (α := α) (n := n) y (torusEq q)
    (fun i hi => by simp [y,Nat.not_lt.mpr hi])
  rw [h,AlgHom.id_apply] at hv
  apply hv.trans
  rw [torusEq,ev_sub,ev_prod hc,ev_unit,rel]
  simp only [List.map_map,Function.comp_def,ev_atom]
  have hz : (List.range n).map y = List.ofFn (fun i : Fin n => (X i : MvPolynomial (Fin n) K)) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,List.length_ofFn]
    · intro i hi hj
      have hlt : i < n := by simpa only [List.length_map,List.length_range] using hi
      rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      simp [y,hlt]
  rw [hz,List.prod_ofFn]

include hc in
theorem torus_kernel (s : R31Recipes58.Spec) (v : Pivot) :
    (tor q s v).ideal α = Ideal.span {rel K (dimQ q)} := by
  unfold PatchData.ideal
  congr 1
  ext x
  simp [tor,torus_val hc]

variable {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U : Y.Opens} {n : ℕ}
theorem ring_torus {B : Type} [CommRing B] [Algebra K B]
    (j : Sp B ⟶ Y) [IsOpenImmersion j] (h : Set.range ⇑j = (U : Set Y))
    (hs : j ≫ π = Sp.map (algebraMap K B))
    (g : MvPolynomial (Fin (n+1)) K →ₐ[K] B)
    (hg : Function.Surjective g) (hk : RingHom.ker g.toRingHom = Ideal.span {rel K n}) :
    ∃ T : Torus π U n, ∃ b : B →+* Γ(Y,U), Function.Injective b ∧ Sp.map b ≫ j = T.aff.fromSpec ∧
      ∀ x, T.ρ x = b (g x) := by
  have hm : Set.range ⇑j = Set.range ⇑U.ι := h.trans U.range_ι.symm
  have ha : IsAffineOpen U := IsAffine.of_isIso (IsOpenImmersion.isoOfRangeEq j U.ι hm).inv
  let e := IsOpenImmersion.isoOfRangeEq ha.fromSpec j (ha.range_fromSpec.trans h.symm)
  let b := Spec.preimage e.hom
  have hb : Spec.map b ≫ j = ha.fromSpec := by
    rw [show b = _ from rfl,Spec.map_preimage]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hi : IsIso b := by
    let c := Spec.preimage e.inv
    refine ⟨c,?_,?_⟩
    · unfold b c
      rw [← Spec.preimage_comp,Iso.inv_hom_id,Spec.preimage_id]
    · unfold b c
      rw [← Spec.preimage_comp,Iso.hom_inv_id,Spec.preimage_id]
  have bij : Function.Bijective b.hom := ConcreteCategory.bijective_of_isIso b
  let a := b.hom.comp g.toRingHom
  have he (k : K) : a (C k) = scalars π ha k := by
    unfold scalars
    rw [← hb,Category.assoc,hs,Sp.map,Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map]
    exact congrArg b.hom (g.commutes k)
  refine ⟨⟨ha,a,he,bij.2.comp hg,?_⟩,b.hom,bij.1,hb,fun _ => rfl⟩
  exact (RingHom.ker_comp_of_injective g.toRingHom bij.1).trans hk
end TorusRing

section Read
open R31Model59
variable {Y : Scheme.{0}} {U : Y.Opens} {B : Type} [CommRing B]

theorem read_pre (x : Sp B ⟶ Y) (f : B →+* R) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (h' : ⊤ ≤ (Sp.map f ≫ x) ⁻¹ᵁ U) (s : Γ(Y,U)) :
    R31Model59.read (Sp.map f ≫ x) h' s = f (R31Model59.read x h s) := by
  have e : (Sp.map f ≫ x).appLE U ⊤ h' ≫ (Scheme.ΓSpecIso (.of R)).hom =
      x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of B)).hom ≫ CommRingCat.ofHom f := by
    rw [← Scheme.ΓSpecIso_naturality]
    have eq : (Sp.map f).appLE ⊤ ⊤ le_rfl = (Sp.map f).appTop := (Sp.map f).appLE_eq_app
    unfold Sp.map at eq ⊢
    rw [← Category.assoc,← eq]
    exact congrArg (fun k => k ≫ (Scheme.ΓSpecIso (.of R)).hom)
      (Scheme.Hom.appLE_comp_appLE (Sp.map f) x U ⊤ ⊤ h le_rfl).symm
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) s

theorem read_affine (a : IsAffineOpen U) (h : ⊤ ≤ a.fromSpec ⁻¹ᵁ U) (s : Γ(Y,U)) :
    R31Model59.read a.fromSpec h s = s := by
  have hι : U.ι.appLE U ⊤ (Scheme.Opens.ι_preimage_self _).ge = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE,Scheme.Opens.topIso_inv]
    rfl
  have hi : a.fromSpec.appLE U ⊤ h = U.topIso.inv ≫ a.isoSpec.inv.appTop := by
    rw [← hι]
    exact (Scheme.Hom.appLE_comp_appLE a.isoSpec.inv U.ι _ ⊤ ⊤ _ le_rfl).symm
  have ht : a.fromSpec.appLE U ⊤ h ≫ (Scheme.ΓSpecIso Γ(Y,U)).hom = 𝟙 _ := by
    rw [hi,a.isoSpec_inv_appTop,Iso.inv_hom_id_assoc,Iso.inv_hom_id]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ht) s

theorem read_inj (j : Sp B ⟶ Y) [IsOpenImmersion j] (hj : Set.range ⇑j = (U : Set Y))
    (h : ⊤ ≤ j ⁻¹ᵁ U) : Function.Injective (R31Model59.read j h) := by
  have hm : Set.range ⇑j = Set.range ⇑U.ι := hj.trans U.range_ι.symm
  have a : IsAffineOpen U := IsAffine.of_isIso (IsOpenImmersion.isoOfRangeEq j U.ι hm).inv
  let e := IsOpenImmersion.isoOfRangeEq a.fromSpec j (a.range_fromSpec.trans hj.symm)
  let b := (Spec.preimage e.hom).hom
  have he : Sp.map b ≫ j = a.fromSpec := by
    change Spec.map (Spec.preimage e.hom) ≫ _ = _
    rw [Spec.map_preimage]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have ht (s : Γ(Y,U)) : b (R31Model59.read j h s) = s := by
    have hu' : ⊤ ≤ (Sp.map b ≫ j) ⁻¹ᵁ U := by rw [he,a.fromSpec_preimage_self]
    rw [← read_pre _ _ _ hu']
    revert hu'
    rw [he]
    exact fun h' => read_affine a h' s
  exact Function.LeftInverse.injective ht
end Read

section Presentation
open R31Graph57 (Torus rel)
variable {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U : Y.Opens} {n : ℕ}

include hc in
theorem presentation (j : Sp ((total q u).Base α) ⟶ Y) [IsOpenImmersion j]
    (h : Set.range ⇑j = (U : Set Y)) (hs : j ≫ π = Sp.map (algebraMap K ((total q u).Base α)))
    (hn : dimQ q = n) :
    ∃ T : Torus π U n, ∀ (p : Poly) (hj : ⊤ ≤ j ⁻¹ᵁ U),
      R31Model59.read j hj (T.ρ (p.val α (n+1))) = ev α ((total q u).coord α) p := by
  subst n
  let D := total q u
  let g := Ideal.Quotient.mkₐ K (D.ideal α)
  have hk : RingHom.ker g.toRingHom = Ideal.span {rel K (dimQ q)} :=
    Ideal.mk_ker.trans (torus_kernel hc u.1.1 (0,0))
  obtain ⟨T,b,hbi,hb,hρ⟩ := ring_torus (π := π) j h hs g (Ideal.Quotient.mkₐ_surjective K (D.ideal α)) hk
  refine ⟨T,fun p hj => ?_⟩
  rw [PatchData.base_eval]
  have ht : ⊤ ≤ (Sp.map b ≫ j) ⁻¹ᵁ U := by rw [hb,T.aff.fromSpec_preimage_self]
  have hl (s : Γ(Y,U)) : b (R31Model59.read j hj s) = s := by
    rw [← read_pre _ _ _ ht]
    revert ht
    rw [hb]
    exact fun h' => read_affine _ h' s
  have hr (x : D.Base α) : R31Model59.read j hj (b x) = x := by
    exact hbi (hl (b x))
  rw [hρ]
  exact hr _
end Presentation

section Ratios
open R31Graph57 (Torus)
open HomogeneousLocalization
variable {U : (space hu α).Opens} {n : ℕ}
theorem slot_index (i : Fin N) : ∃ v : Index q u, slot q v.val = i.val := by
  obtain ⟨b,j,h⟩ := slot_surj (m := u.1.1.1.1.length) (n := dimQ q + 1) i.isLt (by omega)
  exact ⟨⟨(b,j),pivot_mem b.isLt j.isLt⟩,h⟩

theorem tor_ratios (m : Sp ((total q u).Base α) ⟶ space hu α) [IsOpenImmersion m]
    (hm : Set.range ⇑m = (U : Set (space hu α)))
    (T : Torus (baseMap hu α) U n)
    (hT : ∀ (p : Poly) (hj : ⊤ ≤ m ⁻¹ᵁ U),
      R31Model59.read m hj (T.ρ (p.val α (n+1))) = ev α ((total q u).coord α) p)
    (hl : ∀ i : Index q u, let D := tor q u.1.1 i.val
          let f := algebraMap (D.Base α) (D.RingOn α)
          let j := Sp.map f ≫ m
          Set.range ⇑j = (U ⊓ standard hu α i.val : (space hu α).Opens).carrier ∧
          ∃ g : Away G (pivotX α q u i) →+* D.RingOn α, j = Sp.map g ≫ inclusion hu α i ∧
            ∀ k, g (ratios hu α i.val k) * f (torRow α q u (slot q i.val)) = f (torRow α q u k)) :
    RatioData T α (embedding hu α) (embedP q u.1.1) := by
  let w := fun k : Fin N => getP (embedP q u.1.1) k.val
  have hw : List.ofFn w = embedP q u.1.1 := by
    apply List.ext_getElem
    · rw [List.length_ofFn,embed_len]; rfl
    · intro k _ hk
      rw [List.getElem_ofFn]
      simp [w,getP,hk]
  refine ⟨w,hw,?_⟩
  intro i₀ j₀
  let i : Fin N := i₀
  let k : Fin N := j₀
  let r := PSpace.coordinateRatio i k
  let V := U ⊓ (ambient hu) ⁻¹ᵁ r.1
  let c := fun a : Fin N => (space hu α).presheaf.map (homOfLE (show V ≤ U from inf_le_left)).op
    (T.ρ ((w a).val α (n+1)))
  change c i * (ambient hu).appLE r.1 V inf_le_right r.2 = c k
  obtain ⟨v,hv⟩ := slot_index (q := q) (u := u) i
  let D := tor q u.1.1 v.val
  let f := algebraMap (D.Base α) (D.RingOn α)
  let j := Sp.map f ≫ m
  obtain ⟨hr,g,hj,hg⟩ := hl v
  have he : (ambient (α := α) hu) ⁻¹ᵁ r.1 = standard hu α v.val := by
    change (ambient (α := α) hu) ⁻¹ᵁ (PSpace.coordinateRatio i i).1 = _
    rw [ambient_open,standard,hv]
  have hV : Set.range ⇑j = (V : Set (space hu α)) := by unfold V; rw [he]; exact hr
  have hV' : ⊤ ≤ j ⁻¹ᵁ V := fun x _ => (show j x ∈ (V : Set (space hu α)) by rw [← hV]; exact Set.mem_range_self _)
  have : IsOpenImmersion (Sp.map f) := IsOpenImmersion.of_isLocalization (D.baseDen α)
  have hm' : ⊤ ≤ m ⁻¹ᵁ U := fun x _ => (show m x ∈ (U : Set (space hu α)) by rw [← hm];exact Set.mem_range_self _)
  have hc' (a : Fin N) : R31Model59.read j hV' (c a) = f (torRow α q u a.val) := by
    unfold c
    rw [read_res]
    exact (read_pre m f hm' _ _).trans (congrArg f (hT _ hm'))
  have hv' : V ≤ standard hu α v.val := inf_le_right.trans he.le
  have hs : R31Model59.read j hV' ((ambient hu).appLE r.1 V inf_le_right r.2) =
      g (ratios hu α v.val k) := by
    have hp : standard hu α v.val ≤ ambient hu ⁻¹ᵁ r.1 := he.ge
    have hr' : (ambient hu).appLE r.1 V inf_le_right r.2 =
        (space hu α).presheaf.map (homOfLE hv').op (sectionRatio hu α v.val k) := by
      have h₀ : (ambient hu).appLE r.1 (standard hu α v.val) hp r.2 = sectionRatio hu α v.val k := by
        have aux (b : ℕ) (hb : b = i.val)
            (h : Proj.basicOpen G ((cone q u).coord α b) ≤ ambient hu ⁻¹ᵁ r.1) :
            (ambient hu).appLE r.1 _ h r.2 =
              Proj.awayToSection G ((cone q u).coord α b)
                (ratio (linear_coord hu α b) (linear_coord hu α k)) := by
          subst b
          exact ambient_ratio hu i k h
        exact aux _ hv hp
      rw [← h₀]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        ((ambient hu).appLE_map hp (homOfLE hv').op).symm) _
    rw [hr',read_res]
    suffices ht : ∀ h : ⊤ ≤ j ⁻¹ᵁ standard hu α v.val,
        R31Model59.read j h (sectionRatio hu α v.val k) = g (ratios hu α v.val k) from ht _
    rw [show j = _ from hj]
    intro h
    exact chart_read G _ (linear_coord hu α _) g h _
  have : IsOpenImmersion j := by
    change IsOpenImmersion ((Sp.map f : Sp (D.RingOn α) ⟶ Sp ((total q u).Base α)) ≫ m)
    exact @IsOpenImmersion.comp _ _ _ _ _ ‹IsOpenImmersion (Sp.map f)› _
  apply read_inj j hV hV'
  rw [map_mul,hc',hc',hs,mul_comm,← hv]
  exact hg _
end Ratios

section Construction
open HomogeneousLocalization
open R31Graph57 (Torus)

theorem preimage_range {X Y L : Scheme.{0}} (m : X ⟶ Y)
    (U V : Y.Opens) (hm : Set.range ⇑m = (U : Set Y))
    (a : L ≅ (m ⁻¹ᵁ V).toScheme) (k : L ⟶ X) (hk : a.hom ≫ (m ⁻¹ᵁ V).ι = k) :
    Set.range ⇑(k ≫ m) = (U ⊓ V : Y.Opens).carrier := by
  rw [← hk]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(show m _ ∈ (U : Set Y) by rw [← hm];exact Set.mem_range_self _),(a.hom x).property⟩
  · rintro ⟨hz,hv⟩
    obtain ⟨x,rfl⟩ := (show z ∈ Set.range ⇑m by rw [hm]; exact hz)
    let y : (m ⁻¹ᵁ V).toScheme := ⟨x,hv⟩
    refine ⟨a.inv y,?_⟩
    rw [← Scheme.Hom.comp_apply,← Category.assoc,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
    rfl

include hc hu in
theorem torus {r : ℕ} (hn : dimQ q = r+2) (ρ : space hu α ⟶ PSpace (Fin (r+3)))
    (hρ : ∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i) :
    let U := ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))
    ∃ T : Torus (baseMap hu α) U (r+2), RatioData T α (embedding hu α) (embedP q u.1.1) := by
  intro U
  obtain ⟨f,hf,hI⟩ := cone_values hc hu
  let m := fromCone G f.toRingHom hI
  have hi : IsOpenImmersion m := tor_immersion hc hu f hf hI
  have hm : Set.range ⇑m = (U : Set (space hu α)) := tor_image hc hu f hf hI hn ρ hρ
  obtain ⟨T,hT⟩ := presentation (u := u) (π := baseMap hu α) hc m hm (tor_scalar hu f hI) hn
  refine ⟨T,tor_ratios hu m hm T hT ?_⟩
  intro i D l j
  obtain ⟨a,g,ha,hg,he⟩ := pull_cone G f.toRingHom hI (pivotX α q u i) (linear_coord hu α _)
    (den_eq f hf i)
  let b := g.comp (algebraMap (Away G (pivotX α q u i)) (Localization.Away (pivotX α q u i)))
  refine ⟨preimage_range m U (standard hu α i.val) hm a _ ha,b,?_,?_⟩
  · have h₁ : a.hom ≫ (m ⁻¹ᵁ standard hu α i.val).ι = Sp.map l := ha
    change Sp.map l ≫ m = _
    erw [← h₁,Category.assoc,← morphismRestrict_ι,← Category.assoc,he,Category.assoc]
  · intro k
    obtain ⟨_,_,_,_,h⟩ := tor_compare hc hu f hf i g hg
    have hb : torRow α q u (slot q i.val) = D.baseDen α := D.base_eval α _
    rw [hb]
    exact h k
end Construction

section Handoff
open HomogeneousLocalization R31Realize58 OAI.NumberTheory.Vojta
open R31Graph57 (Torus)
variable {r : ℕ} (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)

include hc hu hg in
theorem refinement (ρ : space hu α ⟶ PSpace (Fin (r+3)))
    (hρ : ∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i) (i : Index q u) :
    let C := chart q u.1.1 i.val
    ∃ (a : C.Base α ≃ₐ[K] Away G (pivotX α q u i))
      (t : Sp (C.Base α) ≅ (standard hu α i.val).toScheme),
      a ∘ C.coord α = ratios hu α i.val ∧
      t.hom ≫ (standard hu α i.val).ι = Sp.map a.symm.toAlgHom.toRingHom ≫ inclusion hu α i ∧
      (t.hom ≫ (standard hu α i.val).ι) ⁻¹ᵁ (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))) =
        PrimeSpectrum.basicOpen (C.baseDen α) ∧
      ∃ ls : List Site, spanAt α (C.coord α) (ls.map fun l => l.1.1) = ⊤ ∧
        ∀ l ∈ ls, let D := patch q u.1.1 l
                  let P := localSite q u i.val l
                  let x := D.point α
                  validSite q u i.val l ∧ (ordered l).length = r+2 ∧
                  (∃ e : D.RingOn α ≃ₐ[K] P.RingOn α, e ∘ x = P.point α ∧ e.symm ∘ P.point α = x) ∧
                  Etale (Sp.map (parameters D (ordered l) α).toRingHom) ∧
                  (Ideal.span {ev α x (R31Recipes58.boundary q i.val)}).radical =
                    Ideal.span {(l.2.1.1.map (ev α x)).prod} := by
  intro C
  obtain ⟨a,ha,_⟩ := comparison (α := α) (v := i.val) hu
  let t := (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op).symm ≪≫
    (Proj.basicOpenIsoSpec G (pivotX α q u i) (linear_coord hu α _) (Nat.succ_pos _)).symm
  have ht : t.hom ≫ (standard hu α i.val).ι = Sp.map a.symm.toAlgHom.toRingHom ≫ inclusion hu α i := by
    erw [Iso.trans_hom,Category.assoc]
  refine ⟨a,t,ha,ht,?_,?_⟩
  · erw [ht]
    exact cut_open hc hu hn ρ hρ i a ha
  obtain ⟨ls,hs,hcov⟩ := full_cover hc hu i.property
  refine ⟨ls,hcov _ _ (C.base_zero α),fun l hl => ?_⟩
  exact ⟨hs l hl,(ordered_length (hs l hl)).trans hn,site_iso hc hu (hs l hl),
    site_etale hc hu (hs l hl) hg hn,site_reduced hc hu (hs l hl) hg hn⟩

end Handoff


section Cotangent
open IsLocalRing OAI.NumberTheory.Vojta
variable {ι : Type}

theorem regular_crossing [Fintype ι] [IsRegularLocalRing R] (z : ι → maximalIdeal R)
    (hi : LinearIndependent (ResidueField R) ((maximalIdeal R).toCotangent ∘ z)) :
    Crossing (Ideal.span {∏ i, (z i : R)}) := by
  classical
  let I := maximalIdeal R
  let F := ResidueField R
  have hz : Function.Injective z := Function.Injective.of_comp hi.injective
  have hs : LinearIndepOn F I.toCotangent (Set.range z) :=
    (linearIndepOn_range_iff hz _).mpr hi
  let W := hs.extend (Set.subset_univ _)
  have he : Submodule.span F (I.toCotangent '' W) = ⊤ := by
    rw [show W = _ from rfl,hs.span_image_extend_eq_span_image,Set.image_univ,
      Set.range_eq_univ.mpr I.toCotangent_surjective,Submodule.span_univ]
  have hl := (hs.linearIndepOn_extend (Set.subset_univ _)).linearIndependent
  have hW : Finite W := hl.finite
  let b := Module.Basis.mk hl (le_of_eq (by rw [← Set.image_eq_range];exact he.symm))
  let e := Fintype.equivFin ι
  let a : ι → W := fun i => ⟨z i,hs.subset_extend _ (Set.mem_range_self i)⟩
  have ha : Function.Injective a := fun _ _ h => hz (congrArg Subtype.val h)
  refine ⟨W,hW,fun w => w.val.val,Subtype.val_injective.comp Subtype.val_injective,?_,?_,
    Fintype.card ι,a ∘ e.symm,ha.comp e.symm.injective,?_⟩
  · have h := (CotangentSpace.span_image_eq_top_iff.mp he)
    have h' := congrArg (Submodule.map I.subtype) h
    rw [Submodule.map_subtype_top,Submodule.map_span,Set.image_eq_range] at h'
    exact h'.symm
  · exact ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).symm.trans
      (congrArg (fun j : ℕ => (j : WithBot ℕ∞)) (Module.finrank_eq_nat_card_basis b))
  · congr 2
    exact Fintype.prod_equiv e _ _ fun i => by simp [a]

theorem independent_by_derivations [IsLocalRing R] [DecidableEq ι] (z : ι → maximalIdeal R)
    (h : ∀ i, ∃ d : R → R, (∀ x y, d (x+y) = d x + d y) ∧
      (∀ x y, d (x*y) = x * d y + y * d x) ∧
      ∀ j, d (z j) = if i = j then (1 : R) else 0) :
    LinearIndependent (ResidueField R) ((maximalIdeal R).toCotangent ∘ z) := by
  apply linearIndependent_iff'.mpr
  intro s g hg i hi
  obtain ⟨d,ha,hm,hd⟩ := h i
  let F := ResidueField R
  let I := maximalIdeal R
  let f : I →ₗ[R] F := {
    toFun := fun x => residue R (d x)
    map_add' := by intro x y; simp [ha]
    map_smul' := by
      intro r x
      change residue R (d (r * x)) = r • residue R (d x)
      rw [hm,map_add,map_mul,map_mul,(residue_eq_zero_iff _).mpr x.property,zero_mul,add_zero,
        Algebra.smul_def,ResidueField.algebraMap_eq]
  }
  have hf (x y : I) : f (x*y) = 0 := by
    change residue R (d ((x : R)*y)) = 0
    rw [hm,map_add,map_mul,map_mul,(residue_eq_zero_iff _).mpr x.property,
      (residue_eq_zero_iff _).mpr y.property,zero_mul,zero_mul,add_zero]
  let l : CotangentSpace R →ₗ[F] F := LinearMap.extendScalarsOfSurjective
    (show Function.Surjective (algebraMap R F) from residue_surjective) (Ideal.Cotangent.lift f hf)
  have hl (j) : l (I.toCotangent (z j)) = if i = j then 1 else 0 := by
    change Ideal.Cotangent.lift f hf (I.toCotangent (z j)) = _
    rw [Ideal.Cotangent.lift_toCotangent]
    change residue R (d (z j)) = _
    rw [hd]
    split <;> simp
  have hh := congrArg l hg
  simp only [map_sum,map_smul,Function.comp_apply,map_zero] at hh
  simpa [hl,I,hi,smul_eq_mul] using hh
end Cotangent

section RegularEtale
open IsLocalRing
variable {S T : Type} [CommRing S] [CommRing T]

theorem regular_flat (S T : Type) [CommRing S] [CommRing T] [IsRegularLocalRing S]
    [IsLocalRing T] [IsNoetherianRing T] [Algebra S T] [Module.Flat S T]
    [IsLocalHom (algebraMap S T)] [Algebra.EssFiniteType S T]
    [Algebra.FormallyUnramified S T] : IsRegularLocalRing T := by
  let p := maximalIdeal S
  let P := maximalIdeal T
  have h : P.LiesOver p := ⟨(maximalIdeal_comap (algebraMap S T)).symm⟩
  have : Algebra.HasGoingDown S T := Algebra.HasGoingDown.of_flat
  have hd : ringKrullDim S ≤ ringKrullDim T := by
    rw [← maximalIdeal_height_eq_ringKrullDim,← maximalIdeal_height_eq_ringKrullDim]
    change (↑p.height : WithBot ℕ∞) ≤ (↑P.height : WithBot ℕ∞)
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P]
    exact WithBot.coe_le_coe.mpr le_self_add
  have hle := Ideal.spanFinrank_map_le_of_fg (algebraMap S T) (IsNoetherian.noetherian p)
  unfold p at hle
  rw [Algebra.FormallyUnramified.map_maximalIdeal] at hle
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  apply le_trans _ hd
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact_mod_cast hle

theorem regular_etale [IsRegularRing S] [IsNoetherianRing T] (f : S →+* T)
    (hf : f.Etale) (P : Ideal T) [P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
  let : Algebra S T := f.toAlgebra
  let p := Ideal.comap f P
  let L := Localization.AtPrime p
  let B := Localization.AtPrime P
  let b := Localization.localRingHom p P f rfl
  let : Algebra L B := b.toAlgebra
  have het : Algebra.Etale S T := (RingHom.etale_algebraMap (R := S) (S := T)).mp hf
  have ht : IsScalarTower S L B := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S T B]
    exact (Localization.localRingHom_to_map p P f rfl x).symm
  have h₀ : Algebra.FormallyEtale S B := Algebra.FormallyEtale.instLocalization P.primeCompl
  have h₁ : Algebra.FormallyEtale L B := Algebra.FormallyEtale.localization_base p.primeCompl
  have h₂ : Algebra.EssFiniteType S B := Algebra.EssFiniteType.comp S T B
  have h₃ : Algebra.EssFiniteType L B := Algebra.EssFiniteType.of_comp S L B
  have h₄ : Module.Flat L B := by
    have h : f.Flat := RingHom.flat_algebraMap_iff.mpr (Algebra.Smooth.flat S T)
    exact RingHom.flat_algebraMap_iff.mp (h.localRingHom P p rfl)
  have h₅ : IsLocalHom (algebraMap L B) := by
    change IsLocalHom (Localization.localRingHom p P f rfl)
    infer_instance
  exact regular_flat L B
end RegularEtale

section Directions
open TrivSqZeroExt IsLocalRing OAI.NumberTheory.Vojta
variable {ι κ S : Type} [CommRing S]
theorem direction [Algebra (MvPolynomial ι K) S] [Algebra.FormallySmooth (MvPolynomial ι K) S]
    (v : ι → S) :
    ∃ d : S → S, (∀ x y, d (x+y) = d x + d y) ∧
      (∀ x y, d (x*y) = x * d y + y * d x) ∧
      ∀ i, d (algebraMap (MvPolynomial ι K) S (X i)) = v i := by
  let P := MvPolynomial ι K
  let f := algebraMap P S
  let D := DualNumber S
  let F : D →+* S := (fstHom S S S).toRingHom
  let j := inlHom S S
  let I := RingHom.ker F
  have hI : I ^ 2 = ⊥ := by
    rw [pow_two,eq_bot_iff,Ideal.mul_le]
    intro a ha b hb
    have ha' : a.fst = 0 := ha
    have hb' : b.fst = 0 := hb
    apply TrivSqZeroExt.ext
    · rw [fst_mul,ha',zero_mul];rfl
    · rw [snd_mul,ha',hb',zero_smul,op_smul_eq_mul,mul_zero,add_zero];rfl
  let w : ι → D := fun i => ⟨f (X i),v i⟩
  let g : P →+* D := MvPolynomial.eval₂Hom (j.comp (f.comp C)) w
  have hg : F.comp g = f := by
    apply MvPolynomial.ringHom_ext
    · intro k
      rw [RingHom.comp_apply]
      unfold g
      rw [eval₂Hom_C]
      rfl
    · intro i
      rw [RingHom.comp_apply]
      unfold g
      rw [eval₂Hom_X']
      rfl
  let : Algebra P D := g.toAlgebra
  let φ := (Ideal.Quotient.mk I).comp j
  have hφ (a : P) : φ (f a) = algebraMap P (D ⧸ I) a := by
    change Ideal.Quotient.mk I (j (f a)) = Ideal.Quotient.mk I (g a)
    rw [Ideal.Quotient.eq]
    change F _ = 0
    rw [map_sub,sub_eq_zero]
    exact (DFunLike.congr_fun hg a).symm
  let ψ : S →ₐ[P] (D ⧸ I) := { φ with commutes' := hφ }
  obtain ⟨l,hl⟩ := Algebra.FormallySmooth.comp_surjective P S I hI ψ
  have hl' (x : S) : (l x).fst = x := by
    have e : Ideal.Quotient.mk I (l x) = Ideal.Quotient.mk I (j x) := DFunLike.congr_fun hl x
    have e' : F (l x - j x) = 0 := Ideal.Quotient.eq.mp e
    rw [map_sub,sub_eq_zero] at e'
    exact e'
  refine ⟨fun x => (l x).snd,?_,?_,?_⟩
  · intro x y
    exact (congrArg TrivSqZeroExt.snd (map_add l x y)).trans (snd_add _ _)
  · intro x y
    refine (congrArg TrivSqZeroExt.snd (map_mul l x y)).trans ((snd_mul _ _).trans ?_)
    rw [hl',hl',smul_eq_mul,op_smul_eq_mul,mul_comm _ y]
  · intro i
    change (l (algebraMap P S (X i))).snd = _
    rw [l.commutes]
    change (g (X i)).snd = _
    unfold g
    rw [eval₂Hom_X']
    rfl

theorem etale_crossing [Fintype ι] [Fintype κ] [IsNoetherianRing S]
    (f : MvPolynomial ι K →+* S) (hf : f.Etale)
    (p : Ideal S) [p.IsPrime] (a : κ ↪ ι) (ha : ∀ j, f (X (a j)) ∈ p) :
    Crossing (Ideal.span {∏ j, algebraMap S (Localization.AtPrime p) (f (X (a j)))}) := by
  classical
  let P := MvPolynomial ι K
  let L := Localization.AtPrime p
  let : Algebra P S := f.toAlgebra
  have het : Algebra.Etale P S := (RingHom.etale_algebraMap (R := P) (S := S)).mp hf
  have hl : Algebra.FormallyEtale P L := Algebra.FormallyEtale.instLocalization p.primeCompl
  have hr : IsRegularLocalRing L := regular_etale f hf p
  let z : κ → maximalIdeal L := fun j => ⟨algebraMap S L (f (X (a j))),
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L p _).mpr (ha j)⟩
  apply regular_crossing z
  apply independent_by_derivations
  intro i
  obtain ⟨d,hd,hp,h⟩ := direction (K := K) (fun j => if a i = j then (1 : L) else 0)
  refine ⟨d,hd,hp,fun j => ?_⟩
  have e := h (a j)
  rw [IsScalarTower.algebraMap_apply P S L] at e
  simpa only [EmbeddingLike.apply_eq_iff_eq] using! e
end Directions

section LocalCrossing
open OAI.NumberTheory.Vojta
variable {r : ℕ} {l : Site}
include hc hu in
theorem site_crossing (hl : validSite q u v l) (hg : Good r q.2.2.2.1.1)
    (hn : dimQ q = r+2) (p : PrimeSpectrum ((patch q u.1.1 l).RingOn α)) :
    let D := patch q u.1.1 l
    let x := D.point α
    let f := algebraMap (D.RingOn α) (Localization.AtPrime p.asIdeal)
    let b := ev α x (R31Recipes58.boundary q v)
    Crossing ((Ideal.span {b}).radical.map f) := by
  intro D x f b
  obtain ⟨s,hs,h⟩ := site_local hc hu hl hg hn p
  let a : s ↪ Fin (ordered l).length :=
    ⟨fun i => dIndex l i.val,fun _ _ ht => Subtype.ext ((dIndex l).injective ht)⟩
  let g := (parameters D (ordered l) α).toRingHom
  have hf : g.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp (site_etale hc hu hl hg hn)
  have ht (i : s) : g (X (a i)) ∈ p.asIdeal := (hs i.val).mp i.property
  erw [h,← Finset.prod_coe_sort]
  exact etale_crossing g hf p.asIdeal a ht
end LocalCrossing

section Stalk
open OAI.NumberTheory.Vojta
open R31Plane56 (top_stalk affine_pull stalk_eq)
variable {S : Type} [CommRing S]
theorem crossing_equiv [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S)
    {I : Ideal R} (h : Crossing I) : Crossing (I.map e) := by
  obtain ⟨ι,hi,z,hz,hm,hd,n,i,hi',he⟩ := h
  refine ⟨ι,hi,e ∘ z,e.injective.comp hz,?_,e.ringKrullDim.symm.trans hd,n,i,hi',?_⟩
  · rw [← IsLocalRing.map_ringEquiv_maximalIdeal e,hm,Ideal.map_span,Set.range_comp]
  · rw [he,Ideal.map_span,Set.image_singleton,map_prod]
    rfl

theorem stalk_crossing {Y : Scheme.{0}} (U : Y.Opens) (p : Sp R ⟶ Y) [IsOpenImmersion p]
    (b E : R) (hr : (Ideal.span {b}).radical = Ideal.span {E})
    (h : p ⁻¹ᵁ U = PrimeSpectrum.basicOpen b)
    (x : Sp R)
    (hx : Crossing ((Ideal.span {b}).radical.map (algebraMap R (Localization.AtPrime (show PrimeSpectrum R from x).asIdeal)))) :
    Crossing (idealAt ((R31Realize58.boundary U).comap p) x) := by
  let Z : TopologicalSpace.Closeds Y := ⟨(U : Set Y)ᶜ,U.isOpen.isClosed_compl⟩
  have he : (Ideal.span {E}).IsRadical := by
    rw [← hr]; exact (Ideal.radical_idem _).le
  have hz : p ⁻¹' (Z : Set Y) = PrimeSpectrum.zeroLocus {E} := by
    have hb : p ⁻¹' (Z : Set Y) = PrimeSpectrum.zeroLocus {b} := by
      change ((p ⁻¹ᵁ U : Set (Sp R)))ᶜ = _
      rw [h]
      ext z
      change ¬ b ∉ z.asIdeal ↔ ({b} : Set R) ⊆ z.asIdeal
      simp
    rw [hb,← PrimeSpectrum.zeroLocus_span,← PrimeSpectrum.zeroLocus_radical,hr,
      PrimeSpectrum.zeroLocus_span]
  let P : PrimeSpectrum R := x
  let e : Localization.AtPrime P.asIdeal ≃+* O (X := Sp R) x :=
    (Spec.stalkIso (.of R) P).symm.commRingCatIsoToRingEquiv
  rw [hr,Ideal.map_span,Set.image_singleton] at hx
  have ht := crossing_equiv e hx
  rw [Ideal.map_span,Set.image_singleton] at ht
  unfold R31Realize58.boundary
  erw [top_stalk,affine_pull Z p E he hz,Ideal.map_span,Set.image_singleton,stalk_eq P E]
  exact ht
end Stalk

section Support
open R31Graph57 (Torus)
open R31Realize58 HomogeneousLocalization
variable {L : Type} [Field L] {r : ℕ} (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)

include hc hg hn in
theorem boundary_eval [Algebra K L] (v : Pivot) (x : ℕ → L) :
    ev α x (R31Recipes58.boundary q v) =
      R31Graph57.Column.value (colForm q r) (algebraMap K L α)
        (fun i => x (slot q (v.1,i.val))) := by
  let z := fun j => x (slot q (v.1,j))
  have h : ev α x (divisorP q v) = ((List.range (dimQ q + 1)).map z).prod := by
    rw [divisor_eq hc,List.range_succ_eq_map]
    simp [z,Function.comp_def]
  have hm (c : L) (s : List L) : c*s.sum = (s.map (c * ·)).sum := by
    induction s with
    | nil => simp
    | cons a s ih => simp [mul_add,ih]
  rw [R31Recipes58.boundary,ev_mul hc,h,graphHom,ev,List.map_map,hm,
    R31Graph57.Column.value,colForm,List.map_map]
  apply congrArg List.sum
  simp only [List.map_map]
  apply List.map_congr_left
  intro t ht
  have he : ((colWord q t.1).map (fun i => z (i % (r+3)))) = (colWord q t.1).map z := by
    apply List.map_congr_left
    intro i hi
    rw [Nat.mod_eq_of_lt (col_bound hn hg t ht i hi)]
  simp only [Function.comp_apply,R31Graph57.coeffMap,List.map_map,Function.comp_def]
  change _ = _ * ((colWord q t.1).map (fun i => z (i % (r+3)))).prod
  rw [he,colWord,List.map_append,List.prod_append,List.map_append,
    List.prod_append]
  simp only [z,List.map_append,List.prod_append,List.map_map,Function.comp_def]
  ring

theorem column_scale {n d : ℕ} (w : R31Graph57.Column.Form n) (β : L)
    (hw : ∀ a ∈ w, a.1.length = d) (x y : Fin n → L) (t : L) (h : ∀ j, x j = t * y j) :
    R31Graph57.Column.value w β x = t^d * R31Graph57.Column.value w β y := by
  have e := R31Graph57.Column.columnValue w id β hw (RingHom.id L) x y t h
  have e' := R31Graph57.Column.columnValue w id β hw (RingHom.id L) x x 1 (fun _ => (one_mul _).symm)
  simpa using e'.symm.trans e

theorem graph_nonzero {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U : Y.Opens}
    (T : Torus π U (r+2)) (P : Projection π (r+3))
    (h : Chart T α q.2.2.2.1.1 P)
    (x : Y.pt L) (hx : x.support ∈ U) (c : Fin (r+3) → L)
    (hy : PSpace.HasCoordinates (P.ρ.pt x) c) (k : Fin (r+3)) (hk : c k = 1) :
    x.support ∈ T.patch.outside α (graphWord r q.2.2.2.1.1) ↔
      R31Graph57.Column.value P.l ((π.pt x).toRingHom α) c ≠ 0 := by
  obtain ⟨w,t,hw,hp⟩ := split_torus T x hx
  obtain ⟨hy',_,he⟩ := h.onT x hx w t hw
  obtain ⟨d,hd⟩ := common_scale hy' hy
  have hd' : d ≠ 0 := by
    intro h₀
    have e := hd k
    rw [hk,h₀,zero_mul] at e
    exact one_ne_zero e
  rw [R31Graph57.outside T _ _ x hx,hw,column_scale _ _ P.degree _ _ _ hd,he,
    mul_ne_zero_iff,mul_ne_zero_iff,and_iff_right hp,and_iff_right (pow_ne_zero _ hd')]
include hc hu hg hn in
theorem pivot_graph (ρ : space hu α ⟶ PSpace (Fin (r+3)))
    (hρ : ∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i)
    (T : Torus (baseMap hu α) (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))) (r+2))
    (ht : Chart T α q.2.2.2.1.1 (project u.1.1 (embedding hu α) ρ hn (width hu α)))
    (i : Index q u)
    (e : (chart q u.1.1 i.val).Base α ≃ₐ[K] Away G (pivotX α q u i))
    (he : e ∘ (chart q u.1.1 i.val).coord α = ratios hu α i.val) :
    let C := chart q u.1.1 i.val
    let m := Sp.map e.symm.toAlgHom.toRingHom ≫ inclusion hu α i
    m ⁻¹ᵁ T.patch.outside α (graphWord r q.2.2.2.1.1) =
      PrimeSpectrum.basicOpen (ev α (C.coord α) (R31Recipes58.boundary q i.val)) := by
  intro C m
  let U := ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))
  let V := T.patch.outside α (graphWord r q.2.2.2.1.1)
  have hc' : m ⁻¹ᵁ U = PrimeSpectrum.basicOpen (C.baseDen α) := cut_open hc hu hn ρ hρ i e he
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro p'
  let p : PrimeSpectrum (C.Base α) := p'
  change m p ∈ V ↔ ev α (C.coord α) (R31Recipes58.boundary q i.val) ∉ p.asIdeal
  by_cases hp : m p ∈ U
  · obtain ⟨F,hF,g,hg',hk⟩ := R31Plane56.field_at p
    let x : (space hu α).pt F := ⟨Sp.map g ≫ m⟩
    have hx : x.support = m p := congrArg m hg'
    let φ := g.comp e.symm.toAlgHom.toRingHom
    let c := φ ∘ column hu α r i
    have hu' : IsUnit (column hu α r i (which hn i)) := by rw [chosen];exact isUnit_one
    have hproj : x.hom ≫ ρ = represent c (which hn i) (hu'.map φ) := by
      change (Sp.map g ≫ Sp.map e.symm.toAlgHom.toRingHom ≫ inclusion hu α i) ≫ ρ = _
      rw [Category.assoc,Category.assoc,hρ,onColumn,Sp.map,Sp.map,← Category.assoc,← Spec.map_comp]
      exact rep_map _ _ _ φ
    have hco : PSpace.HasCoordinates (ρ.pt x) c := by
      change PSpace.HasCoordinates (Scheme.pt.mk (x.hom ≫ ρ)) _
      rw [hproj]
      exact rep_coords _ _ _
    let P := project u.1.1 (embedding hu α) ρ hn (width hu α)
    have h₁ := graph_nonzero T P ht x (hx.symm ▸ hp) c hco (which hn i)
      (by unfold c;rw [Function.comp_apply,chosen,map_one])
    have hb : ((baseMap hu α).pt x).toRingHom = g.comp (algebraMap K (C.Base α)) := by
      change (Spec.preimage ((Sp.map g ≫ Sp.map e.symm.toAlgHom.toRingHom ≫ inclusion hu α i) ≫
        baseMap hu α)).hom = _
      erw [Category.assoc,Category.assoc,structure_on_pivot hu (e := e),Sp.map,
        Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map]
      rfl
    let : Algebra K F := (g.comp (algebraMap K (C.Base α))).toAlgebra
    let l : C.Base α →ₐ[K] F := { g with commutes' := fun _ => rfl }
    have he' (j : Fin (r+3)) : c j = (l ∘ C.coord α) (slot q (i.val.1,j.val)) := by
      have hj : column hu α r i j = e (C.coord α (slot q (i.val.1,j.val))) := (congrFun he _).symm
      unfold c φ
      rw [Function.comp_apply,hj,RingHom.comp_apply]
      exact congrArg g (e.symm_apply_apply _)
    rw [← hk]
    change m p ∈ V ↔ l _ ≠ 0
    rw [map_ev,boundary_eval hc hg hn]
    rw [hx,hb,funext he'] at h₁
    exact h₁
  · have hden : C.baseDen α ∈ p.asIdeal := by
      by_contra he'
      apply hp
      change p ∈ m ⁻¹ᵁ U
      rw [hc']
      exact he'
    refine iff_of_false (fun h => hp h.1) ?_
    rw [R31Recipes58.boundary,ev_mul hc]
    have hd : ev α (C.coord α) (divisorP q i.val) = C.baseDen α := C.base_eval α _
    rw [hd]
    exact fun h => h (p.asIdeal.mul_mem_right _ hden)
end Support

section SiteCover
open OAI.NumberTheory.Vojta R31Realize58 HomogeneousLocalization
open R31Graph57 (Torus)
variable {r : ℕ} (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)

include hc hu in
theorem site_cover (hv : v ∈ pivots q u.1.1) (x : Sp ((chart q u.1.1 v).Base α)) :
    let C := chart q u.1.1 v
    ∃ l : Site, validSite q u v l ∧
      let D := patch q u.1.1 l
      ∃ k : Sp (D.RingOn α) ⟶ Sp (C.Base α), IsOpenImmersion k ∧ x ∈ Set.range ⇑k ∧
        ∀ p, k ⁻¹ᵁ (PrimeSpectrum.basicOpen (ev α (C.coord α) p)) =
          PrimeSpectrum.basicOpen (ev α (D.point α) p) := by
  intro C
  let s : PrimeSpectrum (C.Base α) := x
  obtain ⟨ls,hs,hcov⟩ := full_cover hc hu hv
  have ht : ∃ l ∈ ls, ev α (C.coord α) l.1.1 ∉ s.asIdeal := by
    by_contra! he
    have h' : spanAt α (C.coord α) (ls.map (fun l => l.1.1)) ≤ s.asIdeal := by
      apply Ideal.span_le.mpr
      rintro _ ⟨_,hp,rfl⟩
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
      exact he l hl
    rw [hcov _ _ (C.base_zero α)] at h'
    exact s.isPrime.ne_top (top_unique h')
  obtain ⟨l,hl,hx⟩ := ht
  have h := hs l hl
  let P := localSite q u v l
  let D := patch q u.1.1 l
  obtain ⟨e,_,he⟩ := site_iso hc hu h
  let f := algebraMap (P.Base α) (P.RingOn α)
  let g := e.symm.toAlgHom.toRingHom
  let k := Sp.map g ≫ Sp.map f
  have hg : IsIso (Sp.map g) := (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).isIso_inv
  have hf : IsOpenImmersion (Sp.map f) := IsOpenImmersion.of_isLocalization (P.baseDen α)
  refine ⟨l,h,k,@IsOpenImmersion.comp _ _ _ (Sp.map g) (Sp.map f) (IsOpenImmersion.of_isIso _) hf,?_,?_⟩
  · have hy : s ∈ PrimeSpectrum.basicOpen (P.baseDen α) := by
      have e' : ev α (C.coord α) l.1.1 = P.baseDen α := C.base_eval α _
      rw [e'] at hx
      exact hx
    have hr : Set.range ⇑k = (PrimeSpectrum.basicOpen (P.baseDen α) : Set (PrimeSpectrum (P.Base α))) := by
      unfold k
      rw [← Scheme.Hom.coe_opensRange,Scheme.Hom.opensRange_comp_of_isIso,Scheme.Hom.coe_opensRange]
      exact PrimeSpectrum.localization_away_comap_range _ _
    erw [hr]
    exact hy
  · intro p
    have hd : (g.comp f) (ev α (C.coord α) p) = ev α (D.point α) p := by
      change g (f (ev α (P.coord α) p)) = _
      rw [PatchData.base_eval]
      have h' : f (Ideal.Quotient.mk (P.ideal α) (p.val α P.n)) = ev α (P.point α) p :=
        (P.coord_eval α p).symm
      rw [h']
      exact (map_ev e.symm.toAlgHom (P.point α) p).trans (congrArg (fun z => ev α z p) he)
    rw [← hd]
    rfl

include hc hu hg hn in
theorem crossing (ρ : space hu α ⟶ PSpace (Fin (r+3)))
    (hρ : ∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i)
    (T : Torus (baseMap hu α) (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))) (r+2))
    (ht : Chart T α q.2.2.2.1.1 (project u.1.1 (embedding hu α) ρ hn (width hu α))) :
    let D := R31Realize58.boundary (T.patch.outside α (graphWord r q.2.2.2.1.1))
    ∀ x, ∃ (Z : Scheme.{0}) (p : Z ⟶ space hu α), Etale p ∧
      ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y) := by
  intro D x
  obtain ⟨v,hv,hx⟩ := covers hu α x
  let i : Index q u := ⟨v,hv⟩
  let C := chart q u.1.1 v
  obtain ⟨a,t,ha,ht',_,_⟩ := refinement hc hu hg hn ρ hρ i
  let m := t.hom ≫ (standard hu α i.val).ι
  let s := t.inv ⟨x,hx⟩
  have hmx : m s = x := by
    change (t.inv ≫ t.hom ≫ (standard hu α i.val).ι) ⟨x,hx⟩ = x
    rw [Iso.inv_hom_id_assoc]
    rfl
  obtain ⟨l,hl,k,hi,⟨y,hy⟩,hk⟩ := site_cover hc hu hv s
  let Q := patch q u.1.1 l
  let p := k ≫ m
  have hio : IsOpenImmersion p := by unfold p m; infer_instance
  have hp : p y = x := (congrArg m hy).trans hmx
  refine ⟨Sp (Q.RingOn α),p,inferInstance,y,hp,?_⟩
  let V := T.patch.outside α (graphWord r q.2.2.2.1.1)
  let b := R31Recipes58.boundary q v
  have hm : m ⁻¹ᵁ V = PrimeSpectrum.basicOpen (ev α (C.coord α) b) := by
    unfold m
    rw [ht']
    exact pivot_graph hc hu hg hn ρ hρ T ht i a ha
  have hcut : p ⁻¹ᵁ V = PrimeSpectrum.basicOpen (ev α (Q.point α) b) := by
    change k ⁻¹ᵁ (m ⁻¹ᵁ V) = _
    rw [hm]
    exact hk b
  exact stalk_crossing V p _ _ (site_reduced hc hu hl hg hn) hcut y
    (site_crossing hc hu hl hg hn y)
end SiteCover

section Handoff
open HomogeneousLocalization R31Realize58 OAI.NumberTheory.Vojta
open R31Graph57 (Torus)
variable {r : ℕ} (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)

include hc hu hg in
theorem to_lines [CharZero K] (he : (embedding hu α).n = widthQ q u.1.1)
    (ρ : space hu α ⟶ PSpace (Fin (r+3)))
    (hρ : ∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i)
    (T : Torus (baseMap hu α) (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))) (r+2))
    (hr : RatioData T α (embedding hu α) (embedP q u.1.1)) :
    let Y := space hu α
    let π := baseMap hu α
    let U := ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))
    let e := embedding hu α
    let D := R31Realize58.boundary (T.patch.outside α (graphWord r q.2.2.2.1.1))
    IsProper π ∧ Smooth π ∧ AlgebraicGeometry.IsIntegral Y ∧
    (∀ x, ∃ (Z : Scheme.{0}) (p : Z ⟶ Y), Etale p ∧
      ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)) ∧
    Incidence q u.1.1 α U (project u.1.1 e ρ hn he) ∧ RatioData T α e (embedP q u.1.1) ∧
    Chart T α q.2.2.2.1.1 (project u.1.1 e ρ hn he) := by
  intro Y π U e D
  have hi : Incidence q u.1.1 α U (project u.1.1 e ρ hn he) :=
    @R31Proj60.projected_incidence K _ α q u hu r hn ρ hρ
  have ht := actual_chart hc hu e ρ hn he hg T hr hi
  exact ⟨proper hu α,smooth hc hu hg hn,integral hc hu,crossing hc hu hg hn ρ hρ T ht,hi,hr,ht⟩
end Handoff

section Application
open OAI.NumberTheory.Vojta
open R31Graph57 (Torus)
open R31Roots57 R31Relations57 Row31.Ladder R31Realize58 HomogeneousLocalization
open OAI.NumberTheory.EffectiveVojta.Solvers
/-- The Builders inputs, with a dependent proof of acceptance for this very quotient. -/
theorem application :
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve R31Recipes58.service) R31Disc57.discriminant t →
  ∀ a ∈ openState (install (payload t)), alone a.1.2.1 = false →
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → Polynomial K) (b : ℕ → K) (G' : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Fixed σ α z c o ambient V v → Local σ z c o ambient V v a.1 a.2 p b G' g →
    ∀ (u : Cert) (hu : R31Recipes58.verify (ask a) u = true),
      let q := ask a
      let Y := space hu α
      let π := baseMap hu α
      let e := embedding hu α
      AffineResult α q u ∧
      ∃ (hn : dimQ q = r+2) (he : e.n = widthQ q u.1.1)
        (ρ : Y ⟶ PSpace (Fin (r+3))),
        let U := ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))
        ∃ T : Torus π U (r+2),
        let D := R31Realize58.boundary (T.patch.outside α (graphWord r q.2.2.2.1.1))
        IsProper π ∧ Smooth π ∧ AlgebraicGeometry.IsIntegral Y ∧
        (∀ x, ∃ (Z : Scheme.{0}) (p : Z ⟶ Y), Etale p ∧
          ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)) ∧
        (∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i) ∧
        Incidence q u.1.1 α U (project u.1.1 e ρ hn he) ∧
        RatioData T α e (embedP q u.1.1) ∧
        Chart T α q.2.2.2.1.1 (project u.1.1 e ρ hn he) ∧
        (∀ i : Index q u,
          let C := chart q u.1.1 i.val
          ∃ (a : C.Base α ≃ₐ[K] Away (grading α hu) (pivotX α q u i))
            (t : Sp (C.Base α) ≅ (standard hu α i.val).toScheme),
            a ∘ C.coord α = ratios hu α i.val ∧
            t.hom ≫ (standard hu α i.val).ι = Sp.map a.symm.toAlgHom.toRingHom ≫ inclusion hu α i ∧
            (t.hom ≫ (standard hu α i.val).ι) ⁻¹ᵁ (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))) =
              PrimeSpectrum.basicOpen (C.baseDen α) ∧
            ∃ ls : List Site, spanAt α (C.coord α) (ls.map fun l => l.1.1) = ⊤ ∧
              ∀ l ∈ ls, let D := patch q u.1.1 l
                        let P := localSite q u i.val l
                        let x := D.point α
                        validSite q u i.val l ∧ (ordered l).length = r+2 ∧
                        (∃ e : D.RingOn α ≃ₐ[K] P.RingOn α, e ∘ x = P.point α ∧ e.symm ∘ P.point α = x) ∧
                        Etale (Sp.map (parameters D (ordered l) α).toRingHom) ∧
                        (Ideal.span {ev α x (R31Recipes58.boundary q i.val)}).radical =
                          Ideal.span {(l.2.1.1.map (ev α x)).prod}) := by
  intro f _ _ t ht a ha hne K hK hN σ α z c o n ambient V v p b G' r g hf hx u hu
  have af := (R31Model59.application f t ht a ha hne K hK hN σ α z c o n ambient V v p b G'
    r g hf hx u hu).1
  have hc : Isolates (fieldQ (ask a)) (σ α) := by
    change Isolates a.2.1 (σ α)
    rw [hx.1,hf.1.2.1]
    exact hf.1.1
  have hn := (ask_spec hf.1 hx hne).2.1
  have hg := (ask_spec hf.1 hx hne).2.2.1
  obtain ⟨ρ,hρ⟩ := projection hc hu hn
  obtain ⟨T,hT⟩ := torus hc hu hn ρ hρ
  have hi := @R31Proj60.projected_incidence K hK α (ask a) u hu r hn ρ hρ
  have ht' := actual_chart hc hu (embedding hu α) ρ hn (width hu α) hg T hT hi
  exact ⟨af,hn,width hu α,ρ,T,proper hu α,smooth hc hu hg hn,integral hc hu,
    crossing hc hu hg hn ρ hρ T ht',hρ,hi,hT,ht',refinement hc hu hg hn ρ hρ⟩

/-- Projection to the literal geometric fields in GlobalData, in their dependent order. -/
theorem geometric_prefix :
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve R31Recipes58.service) R31Disc57.discriminant t →
  ∀ a ∈ openState (install (payload t)), alone a.1.2.1 = false →
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → Polynomial K) (b : ℕ → K) (G' : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Fixed σ α z c o ambient V v → Local σ z c o ambient V v a.1 a.2 p b G' g →
    ∀ u, R31Recipes58.verify (ask a) u = true →
      let q := ask a
      let s := u.1.1
      ∃ (Y : Scheme.{0}) (π : Y ⟶ Sp K) (U : Y.Opens) (T : Torus π U (r+2))
        (e : ProjectiveEmbedding π) (ρ : Y ⟶ PSpace (Fin (r+3)))
        (hn : dimQ q = r+2) (he : e.n = widthQ q s),
        let D := R31Realize58.boundary (T.patch.outside α (graphWord r q.2.2.2.1.1))
        IsProper π ∧ Smooth π ∧ AlgebraicGeometry.IsIntegral Y ∧
        (∀ x, ∃ (Z : Scheme.{0}) (p : Z ⟶ Y), Etale p ∧
          ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)) ∧
        Incidence q s α U (project s e ρ hn he) ∧ RatioData T α e (embedP q s) := by
  intro f hf' hp' t ht a ha hne K hK hN σ α z c o n ambient V v p b G' r g hf hx u hu
  obtain ⟨_,hn,he,ρ,T,hp,hs,hi,hnc,_,hinc,hr,_⟩ :=
    application f hf' hp' t ht a ha hne K hK hN σ α z c o n ambient V v p b G' r g hf hx u hu
  exact ⟨space hu α,baseMap hu α,ρ ⁻¹ᵁ coordinateTorus (Fin (r+3)),T,embedding hu α,ρ,
    hn,he,hp,hs,hi,hnc,hinc,hr⟩
end Application

end R31Proj60
