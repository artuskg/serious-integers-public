import R27Marks69
import R27Adjoint69Marks

/-! Signed pole filtrations of the punctured generic curve on the selected plane. -/
noncomputable section
namespace R27Degree70
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500

open Module (finrank)
variable {f : R} {Y : Seat59.Fixed f} {P : Extension Y} {tr : Transcendental ℚ f}
local notation "F" => E f
local notation "L₀" => R27Pencil59.K

section Windows
variable (d : LocalMarks P tr)

/-- All affine functions on the generic plane fibre with these signed allowances. -/
def space (k : Mark P → ℤ) : Submodule F L₀ :=
  (toField f).toLinearMap.range ⊓ ⨅ x, Poles.step d x (-k x)

theorem mem (k : Mark P → ℤ) (w : L₀) :
    w ∈ space d k ↔ w ∈ Set.range (toField f) ∧ ∀ x, w = 0 ∨ -k x ≤ (d.v x).v w := by
  rw [space,Submodule.mem_inf,Submodule.mem_iInf]
  rfl

theorem incl {k l : Mark P → ℤ} (le : k ≤ l) : space d k ≤ space d l := by
  intro w hw
  rw [mem] at hw ⊢
  exact ⟨hw.1,fun x => (hw.2 x).imp_right (le_trans (neg_le_neg (le x)))⟩

theorem scale (x : Mark P) (i : ℤ) : ∃ a : L₀, a ≠ 0 ∧ (d.v x).v a = i := by
  obtain ⟨h,nh,e⟩ := d.norm x
  have pos (n : ℕ) : (d.v x).v (h^n) = n := by rw [(d.v x).power nh,e,mul_one]
  refine ⟨h^i.toNat / h^(-i).toNat,div_ne_zero (pow_ne_zero _ nh) (pow_ne_zero _ nh),?_⟩
  have r := (d.v x).product (div_ne_zero (pow_ne_zero i.toNat nh)
    (pow_ne_zero (-i).toNat nh)) (pow_ne_zero (-i).toNat nh)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ nh),pos,pos] at r
  omega

abbrev Parts (k l : Mark P → ℤ) :=
  (x : Mark P) → Fin (l x - k x).toNat → Fin (weight P x) → E f

def deg [Fintype (Mark P)] (k : Mark P → ℤ) : ℤ := ∑ x, k x * (weight P x : ℤ)

theorem partsSize [Fintype (Mark P)] (k l : Mark P → ℤ) (le : k ≤ l) :
    (finrank F (Parts k l) : ℤ) = deg l - deg k := by
  unfold Parts deg
  rw [Module.finrank_pi_fintype,← Finset.sum_sub_distrib,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Module.finrank_pi_fintype]
  simp [← sub_mul,Int.toNat_of_nonneg (sub_nonneg.mpr (le x))]

def Strip (k l : Mark P → ℤ) (φ : space d l →ₗ[F] Parts k l) : Prop :=
  ∀ w : space d l, φ w = 0 ↔ w.val ∈ space d k

theorem kernelSize (k l : Mark P → ℤ) (le : k ≤ l)
    (φ : space d l →ₗ[F] Parts k l) (cut : Strip d k l φ) :
    finrank F (LinearMap.ker φ) = finrank F (space d k) := by
  let V := space d l
  have eq : (LinearMap.ker φ).map V.subtype = space d k := by
    ext w
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (cut u).mp (LinearMap.mem_ker.mp hu)
    intro h
    exact ⟨⟨w,incl d le h⟩,LinearMap.mem_ker.mpr ((cut _).mpr h),rfl⟩
  exact ((LinearMap.ker φ).equivMapOfInjective V.subtype V.subtype_injective).finrank_eq.trans
    (congrArg (fun W : Submodule F L₀ => finrank F W) eq)

end Windows

variable {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y) (B : R27Marks69.Atlas z)
    (Q : Extension z.fixed) (htr : Transcendental ℚ f)
local notation "data₀" => marks z τ B Q htr
local notation "W₀" => space data₀
local notation "D₀" => orders z τ B

/-- An extension of the actual residue map. The projection outside the local
ring is arbitrary. Only the regular arguments enter the kernel proof. -/
theorem coeff (x : Mark Q) :
    ∃ r : L₀ →ₗ[F] (Fin (weight Q x) → F),
      ∀ a : L₀, a ≠ 0 → 0 ≤ ((data₀).v x).v a → (r a = 0 ↔ 0 < ((data₀).v x).v a) := by
  let i := idx z Q htr x
  let st := Poles.St data₀ x
  let U := localSpace D₀ i (StalkAt.horizontal st)
  obtain ⟨h,nh,oh⟩ := (data₀).norm x
  let _ := (Q.residueMap x.val).toAlgebra
  obtain ⟨fin,_,_⟩ := Q.residueSplits htr x.val x.property
  let r := StalkAt.residue D₀ i st
  let b := (Module.finBasis F (Q.curve.residueField x.val : Type)).equivFun
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective U.subtype
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  refine ⟨b.toLinearMap.comp (r.comp p),fun a na ok => ?_⟩
  let v := (data₀).v x
  let u : U := ⟨a,(v.regular a).mpr (.inr ok)⟩
  have ret : p a = u := LinearMap.congr_fun hp u
  have eq : LinearMap.ker r = divisibleSpace D₀ i (StalkAt.horizontal st) h :=
    (StalkAt.exactResidue D₀ i st nh oh).2
  change b (r (p a)) = 0 ↔ _
  rw [ret,map_eq_zero_iff _ b.injective,← LinearMap.mem_ker,eq]
  change a/h ∈ v.R ↔ 0 < v.v a
  rw [v.quotient na nh]
  change v.v h = 1 at oh
  omega

/-- Simultaneous layers at all closed marks. A failed bound is detected at the
unique layer where the scaled argument is a unit. -/
theorem strips (k l : Mark Q → ℤ) :
    ∃ φ : W₀ l →ₗ[F] Parts k l, Strip data₀ k l φ := by
  choose r hr using coeff z τ B Q htr
  choose a na oa using scale data₀
  let φ : W₀ l →ₗ[F] Parts k l := LinearMap.pi fun x => LinearMap.pi fun j =>
    (r x).comp ((LinearMap.mulRight F (a x (k x + j.val + 1))).comp (W₀ l).subtype)
  refine ⟨φ,fun w => ?_⟩
  have inL := (mem data₀ l w.val).mp w.property
  by_cases zero : w.val = 0
  · have hz : w = 0 := Subtype.ext zero
    rw [hz,map_zero]
    exact iff_of_true rfl (Submodule.zero_mem _)
  have test (x : Mark Q) (j : Fin (l x - k x).toNat)
      (ok : 0 ≤ ((data₀).v x).v w.val + (k x + j.val + 1)) :
      φ w x j = 0 ↔ 0 < ((data₀).v x).v w.val + (k x + j.val + 1) := by
    let n := k x + j.val + 1
    have eq := (((data₀).v x).product zero (na x n)).trans (congrArg
      (((data₀).v x).v w.val + ·) (oa x n))
    exact (hr x _ (mul_ne_zero zero (na x n)) (eq.symm ▸ ok)).trans
      (by rw [eq])
  rw [mem]
  constructor
  · intro hz
    refine ⟨inL.1,fun x => .inr ?_⟩
    by_contra! bad
    have low := (inL.2 x).resolve_left zero
    let j : Fin (l x - k x).toNat :=
      ⟨(-((data₀).v x).v w.val - k x - 1).toNat,by omega⟩
    have eq : ((data₀).v x).v w.val + (k x + j.val + 1) = 0 := by unfold j; simp only; omega
    exact (test x j eq.ge).mp (congrFun (congrFun hz x) j) |>.ne' <| eq
  intro h
  funext x j
  have ok := (h.2 x).resolve_left zero
  exact (test x j (by omega)).mpr (by omega)

theorem constants (reg : Regular f) :
    W₀ 0 = LinearMap.range (Algebra.linearMap F L₀) := by
  ext w
  rw [mem]
  constructor
  · rintro ⟨a,h⟩
    have c := constantAtMarks z τ B Q htr reg w a (fun x =>
      (((data₀).v x).regular _).mpr (by simpa using h x))
    exact ⟨⟨_,c⟩,rfl⟩
  rintro ⟨c,rfl⟩
  refine ⟨⟨scalar f c,(toField f).commutes c⟩,fun x => ?_⟩
  by_cases nc : c.val = 0
  · exact .inl nc
  exact .inr (by simpa using ((Poles.St data₀ x).trivial c nc).ge)

theorem constantRank (reg : Regular f) : finrank F (W₀ 0) = 1 := by
  rw [constants z τ B Q htr reg,LinearMap.finrank_range_of_inj
    (show Function.Injective (Algebra.linearMap F L₀) from (algebraMap F L₀).injective),
    Module.finrank_self]

variable [Fintype (Mark Q)]

theorem finiteSpace (reg : Regular f) (k : Mark Q → ℤ) : Module.Finite F (W₀ k) := by
  let V := W₀ k
  let U := W₀ 0
  have fin : Module.Finite F U := by
    unfold U
    rw [constants z τ B Q htr reg]
    infer_instance
  obtain ⟨φ,hφ⟩ := strips z τ B Q htr 0 k
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective U.subtype
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let g := φ.prod (p.comp V.subtype)
  apply Module.Finite.of_injective g
  apply (injective_iff_map_eq_zero g).mpr
  intro w hw
  let a : U := ⟨w.val,(hφ w).mp (congrArg Prod.fst hw)⟩
  have r : p w.val = a := LinearMap.congr_fun hp a
  have q : p w.val = 0 := congrArg Prod.snd hw
  exact Subtype.ext (congrArg (fun u : U => u.val) (r.symm.trans q))

def defect (k : Mark Q → ℤ) : ℤ := 1 + deg k - (finrank F (W₀ k) : ℤ)

theorem variation (reg : Regular f) (k l : Mark Q → ℤ) (le : k ≤ l)
    (φ : W₀ l →ₗ[F] Parts k l) (cut : Strip data₀ k l φ) :
    defect z τ B Q htr l - defect z τ B Q htr k =
      (finrank F (Parts k l ⧸ LinearMap.range φ) : ℤ) := by
  let _ := finiteSpace z τ B Q htr reg l
  have ker := kernelSize data₀ k l le φ cut
  have a := φ.finrank_range_add_finrank_ker
  have b := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  have r := partsSize k l le
  unfold defect
  omega

theorem increasing (reg : Regular f) : Monotone (defect z τ B Q htr) := by
  intro k l le
  obtain ⟨φ,c⟩ := strips z τ B Q htr k l
  exact sub_nonneg.mp ((variation z τ B Q htr reg k l le φ c).symm ▸
    (Int.natCast_nonneg _))

def ceilingAt (n : ℕ) (x : Mark Q) : ℤ := (n:ℤ)*poleSize ((data₀).v x)

omit [Fintype (Mark Q)] in
theorem planeWindow (n : ℕ) : genericWindow f n ≤ W₀ (ceilingAt z τ B Q htr n) := by
  intro w hw
  rw [mem]
  constructor
  · obtain ⟨p,hp⟩ := hw
    exact ⟨R27Fibre60.evaluate f p.val,hp⟩
  intro x
  by_cases nw : w = 0
  · exact .inl nw
  obtain ⟨l,da,_,_⟩ := layerAt z τ B Q htr x
  have h := windowOrder D₀ (idx z Q htr x) (StalkAt.horizontal (Poles.St data₀ x))
    _ l.reg l.coords n w hw
  let v := (data₀).v x
  have le := ((v.regular _).mp h).resolve_left (mul_ne_zero nw (pow_ne_zero n l.na))
  rw [v.product nw (pow_ne_zero n l.na),v.power l.na,da] at le
  exact .inr (neg_le_iff_add_nonneg.mpr le)

theorem upperDefect (hd : 0 < f.totalDegree) (reg : Regular f) (k : Mark Q → ℤ) :
    defect z τ B Q htr k ≤ ((f.totalDegree:ℤ)-1)^2 := by
  obtain ⟨m,hm⟩ := (Set.finite_range (fun x => (k x).toNat)).bddAbove
  let n := m + f.totalDegree
  let l := ceilingAt z τ B Q htr n
  have up : k ≤ l := by
    intro x
    have h : (k x).toNat ≤ m := hm (Set.mem_range_self x)
    have p := Nat.le_mul_of_pos_right n (polePos z τ B Q htr x)
    change k x ≤ (n:ℤ)*_
    rw [← Nat.cast_mul]
    unfold n at *
    omega
  have dl : deg l = (n:ℤ)*f.totalDegree := by
    rw [← poleDegree z τ B Q htr hd reg]
    simp only [deg,l,ceilingAt,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum,mul_assoc]
  have fin := finiteSpace z τ B Q htr reg l
  have rank : f.totalDegree*(m+2) ≤ finrank F (W₀ l) :=
    (genericRank hd m).trans (Submodule.finrank_mono (planeWindow z τ B Q htr n))
  refine (increasing z τ B Q htr reg up).trans ?_
  change 1 + deg l - (finrank F (W₀ l) : ℤ) ≤ _
  rw [dl]
  have c : (f.totalDegree:ℤ)*(m+2) ≤ (finrank F (W₀ l):ℤ) := by exact_mod_cast rank
  unfold n
  push_cast
  linarith

def Stable (γ : ℕ) : Prop :=
  (∀ k, defect z τ B Q htr k ≤ γ) ∧ ∃ k, ∀ l ≥ k, defect z τ B Q htr l = γ

theorem stable (hd : 0 < f.totalDegree) (reg : Regular f) :
    ∃ γ : ℕ, Stable z τ B Q htr γ ∧ (γ:ℤ) ≤ ((f.totalDegree:ℤ)-1)^2 := by
  let bound := ((f.totalDegree:ℤ)-1)^2
  let e := defect z τ B Q htr
  have zero : e 0 = 0 := by simp [e,defect,deg,constantRank z τ B Q htr reg]
  have ex : ∃ n : ℕ, ∃ k, (bound - e k).toNat = n := ⟨_,0,rfl⟩
  obtain ⟨k,hk⟩ := Nat.find_spec ex
  have maximal (l) : e l ≤ e k := by
    have a := Nat.find_min' ex (show ∃ q, (bound - e q).toNat = (bound - e l).toNat from ⟨l,rfl⟩)
    have b : e l ≤ bound := upperDefect z τ B Q htr hd reg l
    omega
  have ge := maximal 0
  have eq := Int.toNat_of_nonneg (zero ▸ ge : 0 ≤ e k)
  refine ⟨(e k).toNat,⟨fun a => (maximal a).trans eq.ge,k,fun l le => ?_⟩,
    eq.le.trans (upperDefect z τ B Q htr hd reg k)⟩
  exact ((maximal l).antisymm (increasing z τ B Q htr reg le)).trans eq.symm

theorem uniqueIndex {a b : ℕ}
    (u : Stable z τ B Q htr a) (v : Stable z τ B Q htr b) : a = b := by
  obtain ⟨k,hk⟩ := u.2
  obtain ⟨l,hl⟩ := v.2
  have e := (hk (k ⊔ l) le_sup_left).symm.trans (hl _ le_sup_right)
  exact Int.ofNat_inj.mp e

theorem rr {γ : ℕ} (h : Stable z τ B Q htr γ) (k : Mark Q → ℤ) :
    1 + deg k ≤ (finrank F (W₀ k) : ℤ) + γ := by
  have := h.1 k
  unfold defect at this
  omega

theorem fullAtZero (reg : Regular f) (h : Stable z τ B Q htr 0)
    (k : Mark Q → ℤ) (hk : 0 ≤ k) :
    (finrank F (W₀ k) : ℤ) = 1 + deg k := by
  have a := increasing z τ B Q htr reg hk
  have b := h.1 k
  have zero : defect z τ B Q htr 0 = 0 := by simp [defect,deg,constantRank z τ B Q htr reg]
  have r : defect z τ B Q htr k = 0 := by omega
  unfold defect at r
  omega

/-- Existence at every closed mark, including a nonsplit one. The pole is
simple there and nowhere else on the completed affine leaf. -/
theorem simpleAtZero (reg : Regular f) (h : Stable z τ B Q htr 0)
    (x : Mark Q) :
    ∃ u : FibreRing f, toField f u ≠ 0 ∧ ((data₀).v x).v (toField f u) = -1 ∧
       ∀ y : Mark Q, y ≠ x → 0 ≤ ((data₀).v y).v (toField f u) := by
  let k := fun y : Mark Q => if y = x then (1:ℤ) else 0
  have hk : 0 ≤ k := by intro y; simp only [Pi.zero_apply,k]; split <;> norm_num
  have degk : deg k = (weight Q x:ℤ) := by simp [deg,k,ite_mul]
  have gt : ¬ W₀ k ≤ W₀ 0 := by
    intro sub
    have eq := le_antisymm sub (incl data₀ hk)
    have r := fullAtZero z τ B Q htr reg h k hk
    rw [eq,constantRank z τ B Q htr reg,degk] at r
    have wt := (counted Q htr x).2.1
    omega
  obtain ⟨w,hw,out⟩ := Set.not_subset.mp
    (show ¬ (W₀ k : Set L₀) ⊆ (W₀ 0 : Set L₀) from gt)
  obtain ⟨⟨u,rfl⟩,all⟩ := (mem data₀ k w).mp hw
  have nz : toField f u ≠ 0 := fun e => out (e.symm ▸ (W₀ 0).zero_mem)
  have ok (y) (ne : y ≠ x) : 0 ≤ ((data₀).v y).v (toField f u) := by
    simpa [k,ne] using (all y).resolve_left nz
  refine ⟨u,nz,?_,ok⟩
  have low := (all x).resolve_left nz
  simp only [k,ite_true] at low
  by_contra e
  apply out
  refine (mem data₀ 0 _).mpr ⟨⟨u,rfl⟩,fun y => .inr ?_⟩
  simp only [Pi.zero_apply,neg_zero]
  by_cases a : y = x
  · subst y; omega
  exact ok y a

theorem simplePoleZero (reg : Regular f) (h : Stable z τ B Q htr 0)
    (x : Mark Q) : SimplePole z τ B Q htr x := by
  obtain ⟨u,n,o,_⟩ := simpleAtZero z τ B Q htr reg h x
  exact ⟨u,n,o⟩

section Differentiation
open IsLocalRing Polynomial

/-- Strengthen R27Local62.parameter by retaining the polynomial base before
the last composition. Lift X ↦ u + ε. The lifted tangent kills the full
parameter field, including its nonconstant elements. -/
theorem tangent (K A : Type) [Field K] [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] [Algebra.IsSeparable K (ResidueField A)]
    (u : A) (ne : u ≠ 0) (gen : maximalIdeal A = Ideal.span {u}) :
    ∃ δ : A → A, δ u = 1 ∧ (∀ c : K, δ (algebraMap K A c) = 0) ∧
      (∀ a b, δ (a+b) = δ a + δ b) ∧ ∀ a b, δ (a*b) = a * δ b + δ a * b := by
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
  have := R27Local62.fibre K B A eq
  have eft := Algebra.EssFiniteType.of_comp K B A
  obtain ⟨S,N,ft,loc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra B A).mp eft
  have : Algebra.FinitePresentation B S := (Algebra.FinitePresentation.of_finiteType (R := B) (A := S)).mp ft
  have : Algebra.FormallySmooth B A :=
    Algebra.FormallySmooth.of_formallySmooth_residueField_tensor (P := S) N
  have : Algebra.FormallySmooth K[X] B := Algebra.FormallySmooth.of_isLocalization p.primeCompl
  let _ : Algebra K[X] A := g.toAlgebra
  have : IsScalarTower K[X] B A := IsScalarTower.of_algebraMap_eq (fun z => (ev z).symm)
  have := Algebra.FormallySmooth.comp K[X] B A
  let J := TrivSqZeroExt A A
  let q := (TrivSqZeroExt.fstHom A A A).toRingHom
  let w : J := TrivSqZeroExt.inl u + TrivSqZeroExt.inr (1:A)
  let t : K[X] →+* J := (aeval w).toRingHom
  let _ : Algebra K[X] J := t.toAlgebra
  have e : q.comp t = g := by
    ext c
    · change q (aeval w (C c)) = aeval u (C c)
      rw [aeval_C,aeval_C]
      rfl
    · change q (aeval w X) = aeval u X
      rw [aeval_X,aeval_X]
      exact add_zero _
  let r : J →ₐ[K[X]] A := { q with commutes' := fun x => DFunLike.congr_fun e x }
  have sur : Function.Surjective r := TrivSqZeroExt.fst_surjective
  have nil : IsNilpotent (RingHom.ker r.toRingHom) := ⟨2,TrivSqZeroExt.kerIdeal_sq A A⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K[X] A) r sur nil
  have fst (a : A) : (s a).fst = a :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K[X] A) r sur nil a
  have comm (p : K[X]) : s (aeval u p) = aeval w p := s.commutes p
  refine ⟨fun a => (s a).snd,?_,?_,?_,?_⟩
  · have h := comm X
    rw [aeval_X,aeval_X] at h
    dsimp only
    rw [h]; exact zero_add _
  · intro c
    have h := comm (C c)
    rw [aeval_C,aeval_C] at h
    dsimp only
    rw [h]; rfl
  · intro a b; dsimp only; rw [map_add]; rfl
  · intro a b; dsimp only; rw [map_mul,TrivSqZeroExt.snd_mul,fst,fst]; rfl

variable (d : LocalMarks P tr) (x : Mark P)

abbrev embedAt : O x.val →+* L₀ :=
  (d.v x).R.subtype.comp (Poles.St d x).iso.toRingHom

theorem embedAtRange : (d.v x).R = (embedAt d x).range := by
  ext a
  constructor
  · intro ha
    exact ⟨(Poles.St d x).iso.symm ⟨a,ha⟩,congrArg Subtype.val
      ((Poles.St d x).iso.apply_symm_apply _)⟩
  rintro ⟨b,rfl⟩
  exact ((Poles.St d x).iso b).property

theorem embedAtInj : Function.Injective (embedAt d x) :=
  (d.v x).R.subtype_injective.comp (Poles.St d x).iso.injective

structure Parameter where
  u : O x.val
  nz : embedAt d x u ≠ 0
  ord : (d.v x).v (embedAt d x u) = 1
  deriv : O x.val → O x.val
  dt : deriv u = 1
  base : ∀ c : E f, deriv (action P x.val c) = 0
  add : ∀ a b, deriv (a+b) = deriv a + deriv b
  mul : ∀ a b, deriv (a*b) = a * deriv b + deriv a * b

theorem parameterAt : Nonempty (Parameter d x) := by
  let i := embedAt d x
  let v := d.v x
  have := P.proper
  have := P.integral tr
  let e := baseIso F (P.p x.val)
  let _ := (action P x.val).toAlgebra
  have eft : Algebra.EssFiniteType F (O x.val) :=
    (RingHom.FiniteType.of_surjective e.hom.hom
      (ConcreteCategory.bijective_of_isIso e.hom).surjective).essFiniteType.comp
      (LocallyOfFiniteType.stalkMap P.p x.val)
  have fin : Module.Finite F (ResidueField (O x.val)) := by
    have h := finiteAt P x.val (P.closed tr _ x.property)
    rw [← induced P x.val] at h
    exact h
  obtain ⟨b,nb,ob⟩ := d.norm x
  change v.v b = 1 at ob
  have memB := (v.regular b).mpr (.inr (by omega))
  obtain ⟨u,hu⟩ := (embedAtRange d x).le memB
  change i u = b at hu
  have nz : i u ≠ 0 := hu.symm ▸ nb
  have ord : v.v (i u) = 1 := hu.symm ▸ ob
  have test := EndCharts64.posIff v i (embedAtInj d x) (embedAtRange d x)
  have gen : maximalIdeal (O x.val) = Ideal.span {u} := by
    refine le_antisymm ?_ ?_
    swap
    · rw [Ideal.span_singleton_le_iff_mem]
      exact (test u nz).mp (by omega)
    intro a ha
    rw [Ideal.mem_span_singleton]
    by_cases h : i a = 0
    · rw [show a = 0 from embedAtInj d x (h.trans (map_zero i).symm)]; exact dvd_zero _
    have pos := (test a h).mpr ha
    obtain ⟨w,hw⟩ := (embedAtRange d x).le ((v.quotient h nz).mpr (by omega))
    refine ⟨w,embedAtInj d x ?_⟩
    rw [map_mul,hw,mul_div_cancel₀ _ nz]
  obtain ⟨δ,dt,bc,add,mul⟩ := tangent F (O x.val) u
    (fun a => nz (by rw [a,map_zero])) gen
  exact ⟨u,nz,ord,δ,dt,bc,add,mul⟩

/-- Local coefficient of dw in the uniformizer basis for w = a/u^n.
The numerator is u*da - n*a because du is the chosen basis element. -/
def differential (p : Parameter d x) (a : O x.val) (n : ℕ) : L₀ :=
  embedAt d x (p.u * p.deriv a - n*a) / embedAt d x p.u ^ (n+1)

theorem poleDifferential (p : Parameter d x) {w : L₀} (nw : w ≠ 0)
    {n : ℕ} (pos : 0 < n) (pole : (d.v x).v w = -(n:ℤ)) :
    ∃ a : O x.val, embedAt d x a = w * embedAt d x p.u ^ n ∧ IsUnit a ∧
      differential d x p a n ≠ 0 ∧ (d.v x).v (differential d x p a n) = -(n:ℤ)-1 := by
  let i := embedAt d x
  let v := d.v x
  have test := EndCharts64.posIff v i (embedAtInj d x) (embedAtRange d x)
  have nu : i p.u ≠ 0 := p.nz
  have ou : v.v (i p.u) = 1 := p.ord
  have val : v.v (w * i p.u ^ n) = 0 := by rw [v.product nw (pow_ne_zero _ nu),v.power nu,ou,pole]; ring
  obtain ⟨a,ha⟩ := (embedAtRange d x).le ((v.regular _).mpr (.inr val.ge))
  have na : i a ≠ 0 := ha.symm ▸ mul_ne_zero nw (pow_ne_zero _ nu)
  have ua : IsUnit a := by
    by_contra h
    have q := (test a na).mpr h
    rw [ha,val] at q
    exact lt_irrefl _ q
  let c := p.u * p.deriv a - n*a
  have hu : p.u ∈ maximalIdeal (O x.val) := (test _ nu).mp (by omega)
  have un : IsUnit (n : O x.val) := by
    let _ := (action P x.val).toAlgebra
    have unit := ((isUnit_iff_ne_zero.mpr (by exact_mod_cast pos.ne' : (n : F) ≠ 0)).map
      (action P x.val))
    rw [map_natCast] at unit
    exact unit
  have uc : IsUnit c := by
    by_contra h
    have m : p.u * p.deriv a - c ∈ maximalIdeal (O x.val) :=
      sub_mem (Ideal.mul_mem_right _ _ hu) h
    rw [show p.u * p.deriv a - c = (n:O x.val)*a by unfold c; ring] at m
    exact m (un.mul ua)
  have nc := (uc.map i).ne_zero
  have oc : v.v (i c) = 0 :=
    le_antisymm (not_lt.mp (fun h => (test c nc).mp h uc))
      (((v.regular _).mp ((embedAtRange d x).ge ⟨c,rfl⟩)).resolve_left nc)
  have nz := div_ne_zero nc (pow_ne_zero (n+1) nu)
  refine ⟨a,ha,ua,nz,?_⟩
  have q := v.product nz (pow_ne_zero (n+1) nu)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ nu),oc,v.power nu,ou] at q
  change v.v (i c / i p.u ^ (n+1)) = _
  omega

end Differentiation

section Adjunction
/-- One actual coordinate of maximal pole order at each closed mark. -/
def maxAxis (x : Mark Q) : Fin 2 := Classical.choose (Poles.axes data₀ x).2

def partialAt (x : Mark Q) : L₀ :=
  inc (R27Composed67.jac (MvPolynomial.X (maxAxis z τ B Q htr x)) f)

def ordinary (x : Mark Q) : ℤ :=
  -(poleSize ((data₀).v x):ℤ) - 1 - ((data₀).v x).v (partialAt z τ B Q htr x)

omit [Fintype (Mark Q)] in
theorem actualDerivative (x : Mark Q) (p : Parameter data₀ x) :
    let w := Poles.axis (maxAxis z τ B Q htr x)
    let n := poleSize ((data₀).v x)
    ∃ a : O x.val, embedAt data₀ x a = w * embedAt data₀ x p.u ^ n ∧ IsUnit a ∧
      differential data₀ x p a n ≠ 0 ∧
      ((data₀).v x).v (differential data₀ x p a n) = -(n:ℤ)-1 :=
  poleDifferential data₀ x p (Seat59.inc_ne (MvPolynomial.X_ne_zero _))
    (polePos z τ B Q htr x) (Classical.choose_spec (Poles.axes data₀ x).2)

/-- Local comparison still required. The chosen relative form is dw / J(w,f).
The extra uniformizer is the logarithmic twist. The unit is in the curve stalk. -/
def Frame : Prop :=
  ∀ x : Mark Q, ∃ (p : Parameter data₀ x) (a c : O x.val),
    let w := Poles.axis (maxAxis z τ B Q htr x)
    let n := poleSize ((data₀).v x)
    embedAt data₀ x a = w * embedAt data₀ x p.u ^ n ∧ IsUnit c ∧
    (data₀).a x * partialAt z τ B Q htr x =
      embedAt data₀ x c * embedAt data₀ x p.u * differential data₀ x p a n

omit [Fintype (Mark Q)] in
theorem compareOrder (frame : Frame z τ B Q htr) (x : Mark Q) :
    partialAt z τ B Q htr x ≠ 0 ∧
    ((data₀).v x).v ((data₀).a x) = ordinary z τ B Q htr x + 1 := by
  obtain ⟨p,a,c,ha,hc,e⟩ := frame x
  obtain ⟨b,hb,_,nd,od⟩ := actualDerivative z τ B Q htr x p
  have h : a = b := embedAtInj data₀ x (ha.trans hb.symm)
  subst b
  let i := embedAt data₀ x
  let v := (data₀).v x
  have nc := (hc.map i).ne_zero
  have oc : v.v (i c) = 0 :=
    le_antisymm (not_lt.mp (fun k => (EndCharts64.posIff v i (embedAtInj data₀ x)
      (embedAtRange data₀ x) c nc).mp k hc))
      (((v.regular _).mp ((embedAtRange data₀ x).ge ⟨c,rfl⟩)).resolve_left nc)
  have nj : partialAt z τ B Q htr x ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at e
    exact mul_ne_zero (mul_ne_zero nc p.nz) nd e.symm
  have q := congrArg v.v e
  rw [v.product ((data₀).nonzero x) nj,v.product (mul_ne_zero nc p.nz) nd,
    v.product nc p.nz,oc,p.ord,od] at q
  refine ⟨nj,?_⟩
  unfold ordinary
  change v.v _ + v.v _ = _ at q
  exact (eq_sub_iff_add_eq.mpr (by linarith) : v.v ((data₀).a x) =
    -(poleSize v:ℤ) - v.v (partialAt z τ B Q htr x)) |>.trans (by ring)

theorem signedDegree (frame : Frame z τ B Q htr) :
    signed z τ B Q htr = deg (ordinary z τ B Q htr) + ((∑ x, weight Q x : ℕ) : ℤ) := by
  unfold signed deg
  rw [Nat.cast_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [(compareOrder z τ B Q htr frame x).2,add_mul,one_mul]

theorem traceDegree (hd : 0 < f.totalDegree) (reg : Regular f) (frame : Frame z τ B Q htr) :
    signed z τ B Q htr =
      -(f.totalDegree:ℤ) - ∑ x, ((data₀).v x).v (partialAt z τ B Q htr x) * (weight Q x:ℤ) := by
  rw [← poleDegree z τ B Q htr hd reg]
  unfold signed
  rw [Nat.cast_sum,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [(compareOrder z τ B Q htr frame x).2,Nat.cast_mul]
  unfold ordinary
  ring

/-- A symmetric truncation for the ordinary differential. The lower cut is
κ − l. The tests pair against the image of a basis of affine functions.
Their range and kernel must both be accounted for. -/
def Duality (κ : Mark Q → ℤ) : Prop :=
  ∀ bound : Mark Q → ℤ, ∃ l : Mark Q → ℤ, bound ≤ l ∧
    ∃ (φ : W₀ l →ₗ[F] Parts (κ-l) l)
      (res : Parts (κ-l) l →ₗ[F] (Parts (κ-l) l →ₗ[F] F)),
      Strip data₀ (κ-l) l φ ∧
      ∀ [Module.Finite F (W₀ l)],
      let ψ : Parts (κ-l) l →ₗ[F] (Fin (finrank F (W₀ l)) → F) :=
        LinearMap.pi fun j => res (φ (Module.finBasis F (W₀ l) j))
      LinearMap.ker ψ = LinearMap.range φ ∧ Function.Surjective ψ

omit [Fintype (Mark Q)] in
theorem negativeCut (reg : Regular f) (k : Mark Q → ℤ) (hk : ∀ x, k x < 0) :
    W₀ k = ⊥ := by
  apply eq_bot_iff.mpr
  intro w hw
  change w = 0
  by_contra nw
  have h := (mem data₀ k w).mp hw
  have a : w ∈ W₀ 0 := incl data₀ (show k ≤ 0 from fun x => (hk x).le) hw
  rw [constants z τ B Q htr reg] at a
  obtain ⟨c,rfl⟩ := a
  obtain ⟨x,hx⟩ := Q.punctured htr
  let y : Mark Q := ⟨x,hx⟩
  have r := (h.2 y).resolve_left nw
  have e := (Poles.St data₀ y).trivial c nw
  change -k y ≤ ((data₀).v y).v c.val at r
  have := hk y
  omega

theorem ordinaryDegree (reg : Regular f) {γ : ℕ} (stableAt : Stable z τ B Q htr γ)
    (κ : Mark Q → ℤ) (dual : Duality z τ B Q htr κ) :
    deg κ = 2*(γ:ℤ) - 2 := by
  obtain ⟨b,hb⟩ := stableAt.2
  obtain ⟨l,hl,φ,pair,cut,exactPair⟩ := dual (fun x => max (b x) (max 0 (κ x + 1)))
  have bound (x) : b x ≤ l x ∧ 0 ≤ l x ∧ κ x < l x := by
    have := hl x
    dsimp at this
    omega
  have zero := negativeCut z τ B Q htr reg (κ-l) (fun x =>
    sub_neg.mpr (bound x).2.2)
  have le : κ-l ≤ l := fun x => (sub_neg.mpr (bound x).2.2).le.trans (bound x).2.1
  have ker := kernelSize data₀ _ _ le φ cut
  rw [zero,finrank_bot] at ker
  have fin := finiteSpace z τ B Q htr reg l
  let ψ : Parts (κ-l) l →ₗ[F] (Fin (finrank F (W₀ l)) → F) :=
    LinearMap.pi fun j => pair (φ (Module.finBasis F (W₀ l) j))
  have ex : LinearMap.ker ψ = LinearMap.range φ := exactPair.1
  have onto : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr exactPair.2
  have eq := ψ.finrank_range_add_finrank_ker
  rw [ex,onto,finrank_top,Module.finrank_pi] at eq
  simp only [Fintype.card_fin] at eq
  have inj := φ.finrank_range_add_finrank_ker
  have sz := partsSize _ _ le
  have diff : deg (κ-l) = deg κ - deg l := by
    simp only [deg,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [diff] at sz
  have ss := hb l (fun x => (bound x).1)
  unfold defect at ss
  omega

theorem adjunction (reg : Regular f) {γ : ℕ} (h : Stable z τ B Q htr γ)
    (frame : Frame z τ B Q htr) (dual : Duality z τ B Q htr (ordinary z τ B Q htr)) :
    signed z τ B Q htr = 2*(γ:ℤ)-2+((∑ x, weight Q x : ℕ):ℤ) := by
  rw [signedDegree z τ B Q htr frame,ordinaryDegree z τ B Q htr reg h _ dual]

end Adjunction

section Split
/-- If x and y are rational and exhaust the marks, remove the residue at y
without changing the simple pole at x. Balance forces a simple zero at y. -/
theorem opposite (hd : 0 < f.totalDegree) (reg : Regular f) (h : Stable z τ B Q htr 0)
    (x y : Mark Q) (ne : y ≠ x) (ry : RationalPoint Q y) (ex : ∀ w, w = x ∨ w = y)
    (wx : weight Q x = 1) (wy : weight Q y = 1) :
    ∃ u : FibreRing f, toField f u ≠ 0 ∧ ((data₀).v x).v (toField f u) = -1 ∧
       ((data₀).v y).v (toField f u) = 1 := by
  obtain ⟨u,nu,pole,regu⟩ := simpleAtZero z τ B Q htr reg h x
  let v := (data₀).v
  obtain ⟨c,hc⟩ : ∃ c : F, toField f u - c.val = 0 ∨ 0 < (v y).v (toField f u - c.val) := by
    rcases (regu y ne).eq_or_lt with e|lt
    · obtain ⟨c,q⟩ := cancelAt z τ B Q htr y ry _ _ nu one_ne_zero (e.symm.trans (v y).one.symm)
      rw [mul_one,← e] at q
      exact ⟨c,q⟩
    exact ⟨0,Or.inr (by simpa using lt)⟩
  let b := u - scalar f c
  have eq : toField f b = toField f u - c.val := by
    unfold b
    rw [map_sub]
    exact congrArg (toField f u - ·) ((toField f).commutes c)
  have base : c.val ∈ (v x).R := baseRegular D₀ (idx z Q htr x)
    (StalkAt.horizontal (Poles.St data₀ x)) c
  have bad : toField f b ∉ (v x).R := by
    intro good
    have t := add_mem good base
    rw [eq,sub_add_cancel] at t
    have k := (((v x).regular _).mp t).resolve_left nu
    rw [pole] at k
    omega
  have nb : toField f b ≠ 0 := by intro e; apply bad; rw [e]; exact zero_mem _
  have lp : (v x).v (toField f b) = -1 := by
    have a : toField f u ∈ Poles.step data₀ x (-1) := Or.inr pole.ge
    have d : c.val ∈ Poles.step data₀ x (-1) :=
      (((v x).regular _).mp base).imp_right (le_trans (by decide : (-1:ℤ) ≤ 0))
    have t := (Poles.step data₀ x (-1)).sub_mem a d
    rw [← eq] at t
    have l : -1 ≤ (v x).v (toField f b) := Or.resolve_left t nb
    have upper : ¬0 ≤ (v x).v (toField f b) := fun k => bad (((v x).regular _).mpr (.inr k))
    omega
  rw [← eq] at hc
  have pos := hc.resolve_left nb
  have sum := (balance z τ B Q htr hd reg (toField f b) ⟨b,rfl⟩ nb).2
  have all : (Finset.univ : Finset (Mark Q)) = {x,y} := by ext i; simp [ex i]
  rw [all,Finset.sum_pair ne.symm,wx,wy,lp] at sum
  simp only [Nat.cast_one,mul_one] at sum
  exact ⟨b,nb,lp,by unfold v at *; omega⟩

omit [Fintype (Mark Q)] in
theorem clearLaurent (reg : Regular f) (x y : Mark Q) (ex : ∀ w, w = x ∨ w = y)
    (rx : RationalPoint Q x) (u : FibreRing f) (nu : toField f u ≠ 0)
    (ox : ((data₀).v x).v (toField f u) = -1) (oy : ((data₀).v y).v (toField f u) = 1)
    (b : FibreRing f) :
    ∃ (m : ℕ) (p : Polynomial F), Polynomial.aeval u p = b*u^m := by
  let W := Algebra.adjoin F {u}
  let v := (data₀).v
  have hu := Algebra.subset_adjoin (R := F) (Set.mem_singleton u)
  have const (b : FibreRing f) (h : ∀ a, toField f b ∈ (v a).R) : b ∈ W := by
    have k := constantAtMarks z τ B Q htr reg _ ⟨b,rfl⟩ h
    have s : algebraMap F (FibreRing f) ⟨_,k⟩ = b := toField_injective f ((toField f).commutes ⟨_,k⟩)
    rw [← s]; exact W.algebraMap_mem _
  have uy := ((v y).regular _).mpr (.inr (show 0 ≤ (v y).v (toField f u) by rw [oy]; omega))
  have all (n : ℕ) (a : FibreRing f) (ok : toField f a ∈ (v y).R)
      (low : -(n:ℤ) ≤ (v x).v (toField f a)) : a ∈ W := by
    induction n generalizing a with
    | zero =>
      apply const
      intro w
      rcases ex w with rfl|rfl
      · exact ((v w).regular _).mpr (.inr (by simpa using low))
      exact ok
    | succ n ih =>
      by_cases za : toField f a = 0
      · exact const _ (fun w => by rw [za]; exact zero_mem _)
      by_cases l : -(n:ℤ) ≤ (v x).v (toField f a)
      · exact ih a ok l
      have o : (v x).v (toField f a) = (v x).v (toField f u^(n+1)) := by
        rw [(v x).power nu,ox]
        omega
      obtain ⟨c,hc⟩ := cancelAt z τ B Q htr x rx _ _ za (pow_ne_zero _ nu) o
      let t := algebraMap F (FibreRing f) c * u^(n+1)
      have ht : t ∈ W := W.mul_mem (W.algebraMap_mem _) (W.pow_mem hu _)
      have eq : toField f (a-t) = toField f a - c.val * toField f u^(n+1) := by
        unfold t
        rw [map_sub,map_mul,map_pow,(toField f).commutes]
        rfl
      rw [← eq] at hc
      have sub : a-t ∈ W := by
        rcases hc with zero|lt
        · exact const _ (fun w => by rw [zero]; exact zero_mem _)
        apply ih
        · rw [eq]
          exact sub_mem ok (mul_mem (baseRegular D₀ (idx z Q htr y)
            (StalkAt.horizontal (Poles.St data₀ y)) c) (pow_mem uy _))
        change (v x).v (toField f a) < (v x).v (toField f (a-t)) at lt
        omega
      simpa using W.add_mem sub ht
  let m := (-(v y).v (toField f b)).toNat
  have ok : toField f (b*u^m) ∈ (v y).R := by
    rw [map_mul,map_pow]
    by_cases e : toField f b = 0
    · rw [e,zero_mul]; exact zero_mem _
    apply ((v y).regular _).mpr
    right
    rw [(v y).product e (pow_ne_zero _ nu),(v y).power nu,oy]
    unfold m
    omega
  have ha := all (-(v x).v (toField f (b*u^m))).toNat _ ok (by omega)
  unfold W at ha
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  exact ⟨m,ha⟩
end Split

section Descent
open Polynomial
open scoped nonZeroDivisors

theorem scalarPlane (r : R) (p : ℚ[X]) :
    extend L (atBase r p) = pol r (p.map (algebraMap ℚ L)) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,ha,hb,Polynomial.map_add,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,baseC,map_pow,baseX,map_mul,map_pow,
      Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,map_mul,map_pow]
    simp [pol,extend]

theorem upTr {k l V : Type} [Field k] [Field l] [CommRing V]
    [Algebra k l] [Algebra k V] [Algebra l V] [IsScalarTower k l V]
    [Algebra.IsAlgebraic k l] {a : V} (tr : Transcendental k a) : Transcendental l a := by
  intro h
  let S := Algebra.adjoin l {a}
  have : Module.Finite l S := Algebra.finite_adjoin_simple_of_isIntegral h.isIntegral
  have alg := Algebra.IsAlgebraic.trans k l S
  let t : S := ⟨a,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  exact tr ((Algebra.IsAlgebraic.isAlgebraic (R := k) t).algHom (S.val.restrictScalars k))

theorem extensionMap (trf : Transcendental ℚ f) :
    ∃ j₁ : FibreRing f →+* generic f, Function.Injective j₁ ∧
      (∀ a : R, j₁ (j f a) = embed f (extend L a)) ∧
      (∀ p : ℚ[X], j₁ (scalar f (param f p)) =
        embed f (pol f (p.map (algebraMap ℚ L)))) := by
  have tri : Transcendental L (extend L f) := by
    let g : R →ₐ[ℚ] A := { extend L with commutes' := fun a => MvPolynomial.map_C _ _ }
    have h : Function.Injective g := MvPolynomial.map_injective _ (algebraMap ℚ L).injective
    apply upTr (k := ℚ)
    change Transcendental ℚ (g f)
    intro bad
    obtain ⟨p,np,hp⟩ := bad
    exact trf ⟨p,np,h (by rw [← aeval_algHom_apply,hp,map_zero])⟩
  have nd : denominators f ≤ A⁰ := by
    rintro _ ⟨p,hp,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _
      (transcendental_iff_injective.mp tri)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hp))
  let t := (embed f).comp (extend L)
  have units (a : S f) : IsUnit (t a.val) := by
    obtain ⟨ha,na⟩ := memS.mp a.property
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p,hp⟩ := ha
    change atBase f p = a.val at hp
    have np : p ≠ 0 := fun eq => na (by rw [← hp,eq,map_zero])
    have n : p.map (algebraMap ℚ L) ≠ 0 := fun e => np
      (Polynomial.map_injective _ (algebraMap ℚ L).injective (e.trans (Polynomial.map_zero _).symm))
    change IsUnit (embed f (extend L a.val))
    rw [← hp,scalarPlane]
    exact IsLocalization.map_units (generic f) (⟨_,_,mem_nonZeroDivisors_of_ne_zero n,rfl⟩ : denominators f)
  let l : FibreRing f →+* generic f := IsLocalization.lift units
  have applyj (a : R) : l (j f a) = embed f (extend L a) := IsLocalization.lift_eq units a
  refine ⟨l,?_,applyj,fun p => by rw [commute,applyj,scalarPlane]⟩
  apply IsLocalization.injective_of_map_algebraMap_zero (M := S f)
  intro a ha
  change l (j f a) = 0 at ha
  rw [applyj] at ha
  have z : a = 0 := MvPolynomial.map_injective _ (algebraMap ℚ L).injective
    (IsLocalization.injective (generic f) nd (ha.trans (by rw [map_zero,map_zero])))
  rw [z,map_zero]

theorem fieldExtension (trf : Transcendental ℚ f) :
    ∃ b : F →+* Kt, ∀ p : ℚ[X], b (param f p) =
      algebraMap L[X] Kt (p.map (algebraMap ℚ L)) := by
  have := parameterFraction trf
  let g := (algebraMap L[X] Kt).comp (Polynomial.mapRingHom (algebraMap ℚ L))
  have inj : Function.Injective g :=
    (RatFunc.algebraMap_injective L).comp (Polynomial.map_injective _ (algebraMap ℚ L).injective)
  exact ⟨IsFractionRing.lift inj,fun p => IsFractionRing.lift_algebraMap inj p⟩

theorem constantAlgebraic (U V : Type) [Field U] [Field V] [CharZero U] [CharZero V]
    [Algebra U V] (g : L →+* V) (c : L) : IsAlgebraic U (g c) := by
  have : IsScalarTower ℚ U V :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat (algebraMap ℚ V)
      ((algebraMap U V).comp (algebraMap ℚ U)))
  let d : L →ₐ[ℚ] V := { g with commutes' := DFunLike.congr_fun (RingHom.ext_rat (g.comp (algebraMap ℚ L)) (algebraMap ℚ V)) }
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom d).tower_top U

theorem algExtension (b : F →+* Kt)
    (hb : ∀ p : ℚ[X], b (param f p) = algebraMap L[X] Kt (p.map (algebraMap ℚ L))) :
    letI := b.toAlgebra
    Algebra.IsAlgebraic F Kt := by
  let _ := b.toAlgebra
  let Z := algebraicClosure F Kt
  have poly (p : L[X]) : algebraMap L[X] Kt p ∈ Z := by
    induction p using Polynomial.induction_on' with
    | add a c ha hc => rw [map_add]; exact Z.add_mem ha hc
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      apply Z.mul_mem
      · rw [RatFunc.algebraMap_C]
        apply mem_algebraicClosure_iff.mpr
        exact constantAlgebraic F Kt (algebraMap L Kt) c
      apply pow_mem
      have h := hb X
      rw [map_X] at h
      rw [← h]
      exact Z.algebraMap_mem _
  constructor
  intro r
  apply mem_algebraicClosure_iff.mp
  rw [← RatFunc.num_div_denom r]
  exact Z.div_mem (poly _) (poly _)

theorem geometricBase (f : R) :
    ∃ c : Kt →+* generic f, ∀ p : L[X], c (algebraMap L[X] Kt p) = embed f (pol f p) := by
  let g := (embed f).comp (pol f)
  have u (p : L[X]⁰) : IsUnit (g p.val) :=
    IsLocalization.map_units (generic f) (⟨_,p.val,p.property,rfl⟩ : denominators f)
  exact ⟨IsLocalization.lift u,fun p => IsLocalization.lift_eq u p⟩

/-- Scalar transport with an explicit lift on the original level parameter.
Polynomial multiples of powers suffice before passing to L(t). -/
theorem transport (trf : Transcendental ℚ f) (u : FibreRing f)
    (tu : Transcendental F u) (unit : IsUnit u)
    (clear : ∀ a : FibreRing f, ∃ (m : ℕ) (p : F[X]), aeval u p = a * u^m) :
    Multiplicative f := by
  obtain ⟨g,inj,plane,base⟩ := extensionMap trf
  obtain ⟨b,hb⟩ := fieldExtension trf
  obtain ⟨c,hc⟩ := geometricBase f
  let _ := b.toAlgebra
  let _ := c.toAlgebra
  let _ := (c.comp b).toAlgebra
  have : IsScalarTower F Kt (generic f) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have alg : Algebra.IsAlgebraic F Kt := algExtension b hb
  have comm : g.comp (scalar f) = c.comp b := by
    have := parameterFraction trf
    apply IsLocalization.ringHom_ext ℚ[X]⁰
    apply RingHom.ext
    intro p
    change g (scalar f (param f p)) = c (b (param f p))
    rw [base,hb,hc]
  let G : FibreRing f →ₐ[F] generic f := { g with commutes' := DFunLike.congr_fun comm }
  let v := G u
  have tv : Transcendental Kt v := by
    apply upTr (k := F)
    rintro ⟨p,np,hp⟩
    exact tu ⟨p,np,inj (show G (aeval u p) = G 0 by rw [← aeval_algHom_apply,map_zero]; exact hp)⟩
  let ok (a : generic f) := ∃ (m : ℕ) (p : Kt[X]), aeval v p = a * v^m
  have constant (a : Kt) : ok (c a) :=
    ⟨0,C a,by rw [aeval_C,pow_zero,mul_one]; rfl⟩
  have mul {x y} (hx : ok x) (hy : ok y) : ok (x*y) := by
    obtain ⟨m,p,hp⟩ := hx
    obtain ⟨n,q,hq⟩ := hy
    exact ⟨m+n,p*q,by rw [map_mul,hp,hq,pow_add]; ring⟩
  have onA (a : A) : ok (embed f a) := by
    induction a using MvPolynomial.induction_on with
    | C r =>
      have eq := hc (C r)
      rw [show pol f (C r) = MvPolynomial.C r by simp [pol]] at eq
      rw [← eq]
      exact constant _
    | add a b ha hb' =>
      obtain ⟨m,p,hp⟩ := ha
      obtain ⟨n,q,hq⟩ := hb'
      refine ⟨m+n,p*X^n + q*X^m,?_⟩
      rw [map_add,map_mul,map_mul,map_pow,map_pow,aeval_X,hp,hq,map_add,pow_add]
      ring
    | mul_X a i ha =>
      rw [map_mul]
      apply mul ha
      obtain ⟨m,p,hp⟩ := clear (j f (MvPolynomial.X i))
      refine ⟨m,p.map (algebraMap F Kt),?_⟩
      rw [aeval_map_algebraMap]
      change aeval (G u) p = _
      rw [aeval_algHom_apply,hp,map_mul,map_pow]
      have e : G (j f (MvPolynomial.X i)) = embed f (MvPolynomial.X i) := by
        change g _ = _
        rw [plane]; simp [extend]
      rw [e]
  have all (a : generic f) : ok a := by
    obtain ⟨⟨w,⟨_,q,hq,rfl⟩⟩,eq⟩ := IsLocalization.surj (denominators f) a
    change a * embed f (pol f q) = embed f w at eq
    have ne := RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hq)
    have e : a = embed f w * c (algebraMap L[X] Kt q)⁻¹ := by
      rw [← eq,← hc,mul_assoc,← map_mul,mul_inv_cancel₀ ne,map_one,mul_one]
    rw [e]
    exact mul (onA w) (constant _)
  obtain ⟨e,he⟩ := R27Adjoint69Marks.localIso v (unit.map G)
    (transcendental_iff_injective.mp tv) all
  refine ⟨e.symm,fun p => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  exact (hc _).symm.trans (he _).symm
end Descent

section TwoMarks
open Polynomial
theorem chartOfUnit (mult : Multiplicative f) : R27Marks69.Two.Chart f := by
  obtain ⟨e,base⟩ := mult
  obtain ⟨r,inj,poly,ran⟩ := laurentImage
  let g := r.comp e.toRingHom
  have image (w) : w ∈ g.range ↔ FiniteOK X w := by
    rw [← ran]
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨e a,rfl⟩
    rintro ⟨a,rfl⟩
    exact ⟨e.symm a,by change r (e (e.symm a)) = _; rw [e.apply_symm_apply]⟩
  refine ⟨X,g,.inl rfl,inj.comp e.injective,?_,?_,?_⟩
  · intro p
    change r (e _) = _
    rw [base,← toLaurent_C,poly]
  · intro i
    exact ⟨(image _).mp ⟨_,rfl⟩,fun a => by simp at a⟩
  intro i _
  exact (image _).mpr ((denominatorCriterion X_ne_zero _).mpr ⟨X^i,1,by rw [pow_one]⟩)

theorem split (hd : 0 < f.totalDegree) (reg : Regular f) (h : Stable z τ B Q htr 0)
    (x y : Mark Q) (ne : y ≠ x) (ex : ∀ w, w = x ∨ w = y)
    (wx : weight Q x = 1) (wy : weight Q y = 1) : R27Marks69.Two.Chart f := by
  have rx := degreeOne x wx htr
  have ry := degreeOne y wy htr
  obtain ⟨u,nu,ox,oy⟩ := opposite z τ B Q htr hd reg h x y ne ry ex wx wy
  obtain ⟨v,nv,py,px⟩ := opposite z τ B Q htr hd reg h y x ne.symm rx (fun w => (ex w).symm) wy wx
  have prod : ∀ w, toField f (u*v) ∈ ((data₀).v w).R := by
    intro w
    rw [map_mul]
    apply (((data₀).v w).regular _).mpr
    right
    rw [((data₀).v w).product nu nv]
    rcases ex w with a|a
    · rw [a,ox,px]; decide
    rw [a,oy,py]; decide
  let c : F := ⟨_,constantAtMarks z τ B Q htr reg _ ⟨u*v,rfl⟩ prod⟩
  have nc : c ≠ 0 := by
    intro zero
    have eq : toField f (u*v) = 0 := congrArg Subtype.val zero
    rw [map_mul] at eq
    exact mul_ne_zero nu nv eq
  have unit : IsUnit u := by
    have eq : u*v = scalar f c := toField_injective f ((toField f).commutes c).symm
    exact isUnit_of_dvd_unit (dvd_mul_right u v) (eq.symm ▸ (isUnit_iff_ne_zero.mpr nc).map (scalar f))
  have tu : Transcendental F u := by
    intro alg
    have memU := relativelyClosed reg _ (alg.algHom (toField f))
    have o := (Poles.St data₀ x).trivial ⟨_,memU⟩ nu
    exact (by decide : (-1:ℤ) ≠ 0) (ox.symm.trans o)
  exact chartOfUnit (transport htr u tu unit (clearLaurent z τ B Q htr reg x y ex rx u nu ox oy))

theorem twoCases (hd : 0 < f.totalDegree) (reg : Regular f) (h : Stable z τ B Q htr 0)
    (two : (∑ x, weight Q x) = 2) :
    R27Marks69.Two.Chart f ∨ ∃ x : Mark Q, weight Q x = 2 ∧ ∀ y : Mark Q, y = x := by
  obtain ⟨a,ha⟩ := Q.punctured htr
  let x : Mark Q := ⟨a,ha⟩
  by_cases only : ∀ y : Mark Q, y = x
  · right
    have eq : (Finset.univ : Finset (Mark Q)) = {x} := by ext w; simp [only w]
    rw [eq,Finset.sum_singleton] at two
    exact ⟨x,two,only⟩
  push Not at only
  obtain ⟨y,ne⟩ := only
  have small : Fintype.card (Mark Q) ≤ 2 := by
    have cap := Finset.sum_le_sum (s := Finset.univ)
      (fun w _ => show 1 ≤ weight Q w from (counted Q htr w).2.1)
    simpa [two] using cap
  have eq : ({x,y} : Finset (Mark Q)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ,Finset.card_pair ne.symm]; exact small)
  rw [← eq,Finset.sum_pair ne.symm] at two
  have wx := (counted Q htr x).2.1
  have wy := (counted Q htr y).2.1
  left
  refine split z τ B Q htr hd reg h x y ne ?_ (by omega) (by omega)
  intro w
  have hx := Finset.mem_univ w
  rw [← eq] at hx
  simpa using hx
end TwoMarks

section Vertical
def logOrders (m : ℕ) (x : Mark Q) : ℤ :=
  (m:ℤ) * ((data₀).v x).v ((data₀).a x)

theorem logSum (m : ℕ) : deg (logOrders z τ B Q htr m) = (m:ℤ) * signed z τ B Q htr := by
  simp only [deg,logOrders,signed,Finset.mul_sum,mul_assoc]

/-- Clear a whole basis over the parameter field into plane polynomials.
Each denominator belongs to E and is invisible at every closed mark. -/
theorem liftFamily (reg : Regular f) (m : ℕ) :
    ∃ V : Submodule ℚ R, Module.Finite ℚ V ∧
      finrank ℚ V = finrank F (W₀ (logOrders z τ B Q htr m)) ∧
      ∀ p ∈ V, inc p ∈ W₀ (logOrders z τ B Q htr m) := by
  let k := logOrders z τ B Q htr m
  let V := W₀ k
  have fin := finiteSpace z τ B Q htr reg k
  let I := Fin (finrank F V)
  let b := Module.finBasis F V
  have clear (i : I) : ∃ (p : R) (c : F), c ≠ 0 ∧ inc p = c • (b i).val := by
    obtain ⟨a,ha⟩ := ((mem data₀ k _).mp (b i).property).1
    obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj (S f) a
    obtain ⟨sub,ns⟩ := memS.mp s.property
    let c : F := ⟨inc s.val,memField sub⟩
    refine ⟨p,c,fun h => Seat59.inc_ne ns (congrArg Subtype.val h),?_⟩
    change a * j f s.val = j f p at hs
    have e := congrArg (toField f) hs
    rw [map_mul,toField_j,toField_j,ha,mul_comm] at e
    exact e.symm
  choose p c nc hp using clear
  have li : LinearIndependent ℚ p := by
    rw [linearIndependent_iff']
    intro s a ha i hi
    have eq := congrArg inc ha
    have r : ∑ j ∈ s, ((algebraMap ℚ F (a j)) * c j) • b j = 0 := by
      apply V.subtype_injective
      rw [map_sum,map_zero]
      simp only [map_sum,MvPolynomial.smul_eq_C_mul,map_mul,hp,map_zero] at eq
      refine (Finset.sum_congr rfl fun j _ => ?_).trans eq
      rw [map_smul,mul_smul]
      change (algebraMap ℚ L₀ (a j)) * (c j • (b j).val) = _
      rw [show algebraMap ℚ L₀ (a j) = inc (MvPolynomial.C (a j)) from
        DFunLike.congr_fun (RingHom.ext_rat _ (inc.comp MvPolynomial.C)) (a j)]
    exact (map_eq_zero_iff _ (algebraMap ℚ F).injective).mp
      ((mul_eq_zero.mp (linearIndependent_iff'.mp b.linearIndependent s _ r i hi)).resolve_right (nc i))
  let U := Submodule.span ℚ (Set.range p)
  have finU : Module.Finite ℚ U := Module.Finite.span_of_finite _ (Set.finite_range p)
  refine ⟨U,finU,?_,?_⟩
  · unfold U; rw [finrank_span_eq_card li,Fintype.card_fin]
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    rw [hp]
    exact V.smul_mem _ (b i).property
  | zero => rw [map_zero]; exact V.zero_mem
  | add a b _ _ h j => rw [map_add]; exact V.add_mem h j
  | smul a w _ h =>
    rw [MvPolynomial.smul_eq_C_mul,map_mul]
    have eq : inc (MvPolynomial.C a) = (algebraMap ℚ F a).val :=
      DFunLike.congr_fun (RingHom.ext_rat (inc.comp MvPolynomial.C)
        ((algebraMap F L₀).comp (algebraMap ℚ F))) a
    rw [eq]
    exact V.smul_mem (algebraMap ℚ F a) h

abbrev Vert := {i : (D₀).I // ¬ overBase D₀ i}

def cutAt (m : ℕ) (i : Vert z τ B) : Submodule ℚ R :=
  ((D₀).v i.val).above (-((m:ℤ)*((D₀).v i.val).v ((D₀).a i.val))-1)

def loss (m : ℕ) (V : Submodule ℚ R) (i : Vert z τ B) :=
  finrank ℚ (V ⧸ (cutAt z τ B m i).comap V.subtype)

omit [Fintype (Mark Q)] in
theorem globalOfCuts (m : ℕ) {p : R} (h : inc p ∈ W₀ (logOrders z τ B Q htr m))
    (cuts : ∀ i, p ∈ cutAt z τ B m i) : p ∈ z.fixed.adj.W m := by
  apply ((D₀).regular m p).mpr
  intro i
  by_cases np : p = 0
  · rw [np,map_zero,zero_mul]; exact zero_mem _
  by_cases horiz : overBase D₀ i
  · obtain ⟨x,_,eq,e⟩ := allOver z τ B Q htr i (baseRegular D₀ i horiz)
    have ax : (data₀).a x = (D₀).a i := e
    rw [← ax]
    change _ ∈ ((R27Terminal63.Components.boundary z.y τ).v i).R
    rw [← eq]
    apply (((data₀).v x).regular _).mpr
    right
    rw [((data₀).v x).product (Seat59.inc_ne np) (pow_ne_zero _ ((data₀).nonzero x)),
      ((data₀).v x).power ((data₀).nonzero x)]
    exact neg_le_iff_add_nonneg.mp (((mem data₀ _ _).mp h).2 x |>.resolve_left (Seat59.inc_ne np))
  have low : -((m:ℤ)*((D₀).v i).v ((D₀).a i))-1 < ((D₀).v i).v (inc p) :=
    Or.resolve_left (cuts ⟨i,horiz⟩) np
  have na : (D₀).a i ≠ 0 := EndCharts64.all_ne z.y B.C B.plane τ i
  apply (((D₀).v i).regular _).mpr
  right
  rw [((D₀).v i).product (Seat59.inc_ne np) (pow_ne_zero _ na),((D₀).v i).power na]
  change 0 ≤ ((D₀).v i).v (inc p) + (m:ℤ)*((D₀).v i).v ((D₀).a i)
  omega

theorem jointRank {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (U : ι → Submodule ℚ V) (d : ℕ)
    (bound : ∀ K : Submodule ℚ V, (∀ w ∈ K, ∀ i, w ∈ U i) → finrank ℚ K ≤ d) :
    finrank ℚ V ≤ (∑ i, finrank ℚ (V ⧸ U i)) + d := by
  let φ : V →ₗ[ℚ] (∀ i, V ⧸ U i) := LinearMap.pi fun i => (U i).mkQ
  have b : finrank ℚ (LinearMap.ker φ) ≤ d := by
    apply bound
    intro w hw i
    have e : (U i).mkQ w = 0 := congrFun (LinearMap.mem_ker.mp hw) i
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at e
    exact e
  have a := Submodule.finrank_le (LinearMap.range φ)
  have free : ∀ i, Module.Free ℚ (V ⧸ U i) := fun _ => by infer_instance
  have fin : ∀ i, Module.Finite ℚ (V ⧸ U i) := fun _ => by infer_instance
  rw [Module.finrank_pi_fintype] at a
  exact φ.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add a b)

omit [Fintype (Mark Q)] in
/-- No simultaneous vertical interpolation is assumed. Each loss is the
codimension of just one valuation test on the very same rational space. -/
theorem verticalCount (m : ℕ) (V : Submodule ℚ R) (fin : Module.Finite ℚ V)
    (h : ∀ p ∈ V, inc p ∈ W₀ (logOrders z τ B Q htr m)) [Fintype (Vert z τ B)] :
    finrank ℚ V ≤ (∑ i, loss z τ B m V i) + finrank ℚ (z.fixed.adj.W m) := by
  let U := fun i => (cutAt z τ B m i).comap V.subtype
  apply jointRank U
  intro K hK
  have sub : K.map V.subtype ≤ z.fixed.adj.W m := by
    rintro _ ⟨w,hw,rfl⟩
    exact globalOfCuts z τ B Q htr m (h w.val w.property) (hK w hw)
  have fW := Submodule.finiteDimensional_of_le (R27Plane65.oldBound z.fixed m)
  exact (K.equivMapOfInjective V.subtype V.subtype_injective).finrank_eq.le.trans
    (Submodule.finrank_mono sub)

end Vertical

section Motion

def Lift (m : ℕ) (V : Submodule ℚ R) : Prop :=
  Module.Finite ℚ V ∧ finrank ℚ V = finrank F (W₀ (logOrders z τ B Q htr m)) ∧
    ∀ p ∈ V, inc p ∈ W₀ (logOrders z τ B Q htr m)

def Budget (γ : ℕ) : Prop :=
  letI := (D₀).fin
  letI := Fintype.ofFinite (Vert z τ B)
  ∃ (m : ℕ) (V : Submodule ℚ R), 0 < m ∧ Lift z τ B Q htr m V ∧
    ((∑ i, loss z τ B m V i : ℕ):ℤ) + γ < (m:ℤ)*(2*(γ:ℤ)-2+((∑ x, weight Q x : ℕ):ℤ))

theorem rankGrowth {γ : ℕ} (h : Stable z τ B Q htr γ) (m : ℕ)
    (V : Submodule ℚ R) (lift : Lift z τ B Q htr m V) :
    1 + (m:ℤ)*signed z τ B Q htr ≤ (finrank ℚ V:ℤ) + γ := by
  rw [lift.2.1,← logSum z τ B Q htr m]
  exact rr z τ B Q htr h _

/-- When a global moving pair fails, the sum of the actual vertical
codimensions must pay for every dimension beyond one. -/
theorem price {γ : ℕ} (h : Stable z τ B Q htr γ) (m : ℕ)
    (V : Submodule ℚ R) (lift : Lift z τ B Q htr m V) [Fintype (Vert z τ B)]
    (low : finrank ℚ (z.fixed.adj.W m) ≤ 1) :
    (m:ℤ)*signed z τ B Q htr ≤ ((∑ i, loss z τ B m V i : ℕ):ℤ) + γ := by
  have a := rankGrowth z τ B Q htr h m V lift
  have b := verticalCount z τ B Q htr m V lift.1 lift.2.2
  omega

theorem move {γ : ℕ} (h : Stable z τ B Q htr γ)
    (adj : signed z τ B Q htr = 2*(γ:ℤ)-2+((∑ x, weight Q x : ℕ):ℤ))
    (cost : Budget z τ B Q htr γ) : Moving z.fixed := by
  let _ := (D₀).fin
  let _ := Fintype.ofFinite (Vert z τ B)
  obtain ⟨m,V,hm,lift,lt⟩ := cost
  refine ⟨m,hm,lt_of_not_ge fun low => ?_⟩
  have bad := price z τ B Q htr h m V lift low
  rw [adj] at bad
  exact lt.not_ge bad
end Motion

/-- Sufficient geometric data still to be proved on the guarded pencil. -/
def GeometryAt : Prop :=
  letI := (Q.finite htr).fintype
  ∀ γ, Stable z τ B Q htr γ →
    (2 < 2*γ + ∑ x, weight Q x →
      Frame z τ B Q htr ∧ Duality z τ B Q htr (ordinary z τ B Q htr) ∧ Budget z τ B Q htr γ) ∧
    (γ = 0 → ∀ x : Mark Q, weight Q x = 2 → (∀ y : Mark Q, y = x) →
      R27Marks69.Two.Chart f)

omit [Fintype (Mark Q)] in
theorem discharge (hd : 0 < f.totalDegree) (reg : Regular f)
    (comp : Composed z.fixed) (geo : GeometryAt z τ B Q htr) :
    RemainingAt z τ B Q htr := by
  let _ := (Q.finite htr).fintype
  obtain ⟨γ,h,_⟩ := stable z τ B Q htr hd reg
  obtain ⟨high,quad⟩ := geo γ h
  refine ⟨γ,fun pos => ?_,fun pos => ?_,fun zero x _ _ => ?_,fun zero two => ?_⟩
  · obtain ⟨frame,dual,cost⟩ := high pos
    have adj := adjunction z τ B Q htr reg h frame dual
    exact (movingPair z.fixed hd comp (move z τ B Q htr h adj cost)).1
  · exact adjunction z τ B Q htr reg h (high pos).1 (high pos).2.1
  · subst γ
    exact simplePoleZero z τ B Q htr reg h x
  subst γ
  rcases twoCases z τ B Q htr hd reg h two with chart|⟨x,w,o⟩
  · exact chart
  exact quad rfl x w o

def Geometry : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
    Composed z.fixed →
    let τ := Classical.choice (Trace.history (lt_trans (by decide : 0 < 2) hd) z.valid)
    let B := Classical.choice (R27Marks69.anchored z)
    GeometryAt z τ B P (nonconstant (domainRegular f _ ns).1)

theorem remaining (g : Geometry) : R27Marks69.Remaining R27Composed67.tails67 := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res cases neg comp
  let t₀ := Classical.choice (Trace.history (lt_trans (by decide : 0 < 2) hd) z.valid)
  exact discharge z t₀ (Classical.choice (R27Marks69.anchored z)) P _
    (by omega) (domainRegular f _ ns) comp
    (g s t f hs hd hi hu ns arc cl gi cmp sm miss small res cases neg comp)

end R27Degree70
end
