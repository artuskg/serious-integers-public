import R31Target57
import R31Bounds56
import R31Graph57

set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Arith
open R31Effective R31Expand56 R31Producer57 R31Relations57 R31Places57
open R31Finite57 R31Pullback57 R31Successors57 R31Walk57 R31Query57 R31Target57
open R31Expand56.Ready Row31 Row31.Machine
open NumberField Height
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num
namespace R31Realize58
open R31Graph57 (Torus)
variable {K F : Type} [Field K] [Field F] {n r : ℕ}
  {S : Scheme.{0}} {π : S ⟶ Sp K} {α : K}

def boundary (U : S.Opens) : S.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨(U : Set S)ᶜ,U.isOpen.isClosed_compl⟩

theorem support (U : S.Opens) (x : S) :
    x ∈ ((boundary U).support : Set S) ↔ x ∉ U := by
  rw [boundary,Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

/-- Column data before passing to the homogeneous contact interface. -/
structure Projection (π : S ⟶ Sp K) (n : ℕ) where
  ρ : S ⟶ PSpace (Fin n)
  e : ProjectiveEmbedding π
  s : ℕ
  j : Fin s → Fin n → Fin e.n
  cover : ∀ k, ∃ b i, j b i = k
  l : R31Graph57.Column.Form n
  d : ℕ
  degree : ∀ a ∈ l, a.1.length = d

namespace Projection
open R31Graph57.Column
variable (A : Projection π n)

def words : List Poly := List.ofFn fun b => code A.l (A.j b)

def equations (α : K) := A.words.map fun p => p.val α A.e.n

theorem member (α : K) (b : Fin A.s) :
    (code A.l (A.j b)).val α A.e.n ∈ A.equations α :=
  List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨b,rfl⟩,rfl⟩

def Shape (u : Fin A.e.n → F) (z : Fin n → F) : Prop :=
  ∀ b, ∃ a : F, ∀ i, u (A.j b i) = a * z i

theorem zero_iff (x : S.pt F) (u : Fin A.e.n → F) (hu : A.e.HasCoordinates x u)
    (z : Fin n → F) (hs : A.Shape u z) (α : K) :
    (∀ p ∈ A.equations α, p.eval₂ (π.pt x).toRingHom u = 0) ↔
      R31Graph57.Column.value A.l ((π.pt x).toRingHom α) z = 0 := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ : ∃ k, u k ≠ 0 := by
      by_contra! h'
      have he : Ideal.span (Set.range (u ∘ A.e.index.symm)) = ⊥ :=
        Ideal.span_eq_bot.mpr (by rintro _ ⟨i,rfl⟩; exact h' _)
      exact bot_ne_top (he.symm.trans hu.1)
    obtain ⟨b,i,rfl⟩ := A.cover k
    obtain ⟨a,ha⟩ := hs b
    rw [ha] at hk
    have q := h _ (A.member α b)
    rw [columnValue _ _ _ A.degree _ _ _ _ ha] at q
    exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero _ (left_ne_zero_of_mul hk))
  · intro h p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hv
    obtain ⟨a,ha⟩ := hs b
    rw [columnValue _ _ _ A.degree _ _ _ _ ha,h,mul_zero]

/-- A test on the first projection and factorization of each column. -/
def Graph (α : K) (U : S.Opens) : Prop :=
  ∀ {L : Type} [Field L] (x : S.pt L) (u : Fin A.e.n → L), A.e.HasCoordinates x u →
    ∃ z : Fin n → L, PSpace.HasCoordinates (A.ρ.pt x) z ∧ A.Shape u z ∧
      (x.support ∈ U ↔ R31Graph57.Column.value A.l ((π.pt x).toRingHom α) z ≠ 0)

theorem cuts {U : S.Opens} (h : A.Graph α U) :
    A.e.CutsOut (boundary U).support (A.equations α) := by
  constructor
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨A.d,homogeneous _ _ _ A.degree⟩
  · intro L _ x u hu
    obtain ⟨z,_,hs,he⟩ := h x u hu
    rw [support,he,not_ne_iff,A.zero_iff x u hu z hs]

def contact [NumberField K] {U : S.Opens} (h : A.Graph α U) (B : Finset (FinPlace K)) :
    Homogeneous π (boundary U).support :=
  ⟨B,A.e,A.equations α,A.cuts h⟩

include A in
theorem projective : Projective (𝟙 S ≫ π) := by
  rw [Category.id_comp]
  exact ⟨A.e.ι,Finite.of_equiv _ A.e.index,A.e.j,A.e.closed⟩

end Projection

namespace Plane
open R31Plane56
def quarticWords : R31Graph57.Column.Form 3 :=
  [([0,1,2,0],[(1,1)]),([0,1,2,1],[(1,1)]),([0,1,2,2],[(1,1)])]

def projected (K : Type) [Field K] : Projection (R31Plane56.π K) 3 where
  ρ := j K
  e := embedding K
  s := 1
  j := fun _ i => i
  cover := fun k => ⟨0,k,rfl⟩
  l := quarticWords
  d := 4
  degree := by simp [quarticWords]

theorem graph (α : K) : (projected K).Graph α (j K ⁻¹ᵁ R31Plane56.good) := by
  intro L _ x u hu
  refine ⟨u,hu,fun _ => ⟨1,fun _ => (one_mul _).symm⟩,?_⟩
  change (x.hom ≫ j K) (cp L) ∈ R31Plane56.good ↔
    R31Graph57.Column.value quarticWords (((R31Plane56.π K).pt x).toRingHom α) u ≠ 0
  rw [criterion _ (u : I → L) hu.1 (chart_coords K x u hu)]
  have hv : ∀ (β : L) (w : I → L), R31Graph57.Column.value quarticWords β w = form w := by
    intro β w
    simp [R31Graph57.Column.value,quarticWords,Coeff.eval,form]
    ring
  erw [hv]

theorem actual [NumberField K] (α : K) :
    (projected K).contact (graph α) (bad K) = model K := by
  have eq : (projected K).equations α = [quartic K] := by
    change [R31Effective.Plane.divisor.val α 3] = _
    rw [decode]
  unfold Projection.contact model
  congr 1
end Plane


open Polynomial

theorem map_eval (p : Poly) (α : K) (σ : K →+* F) (l : List K) :
    σ (p.eval α l) = p.eval (σ α) (l.map σ) := by
  rw [Poly.eval,Poly.eval,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,map_mul,R31Graph57.coeffMap,map_list_prod,List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  rw [List.getElem?_map]
  cases h : l[i]? <;> simp [h]

def grid (w : Fin n → K) (t : K) :=
  (List.ofFn w ++ [t]) ++ [((List.ofFn w ++ [t]).prod)⁻¹]

theorem grid_map (σ : K →+* F) (w : Fin n → K) (t : K) :
    (grid w t).map σ = grid (σ ∘ w) (σ t) := by
  simp [grid,List.map_ofFn,map_list_prod,Function.comp_def]

theorem nonzero_grid [Infinite K] (H : Polynomial (MvPolynomial (Fin n) K)) (h : H ≠ 0) :
    ∃ (w : Fin n → K) (t : K), (List.ofFn w ++ [t]).prod ≠ 0 ∧
      (H.map (MvPolynomial.eval w)).eval t ≠ 0 := by
  let P : MvPolynomial (Fin n) K := ∏ i, MvPolynomial.X i
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
  by_contra! h0
  apply h
  apply Polynomial.ext
  intro j
  rw [coeff_zero]
  apply (mul_right_injective₀ hp)
  apply MvPolynomial.funext
  intro w
  rw [map_mul,map_mul,map_zero]
  by_cases hw : (∏ i, w i) = 0
  · simp [P,hw]
  have hz : H.map (MvPolynomial.eval w) = 0 := by
    apply mul_right_injective₀ Polynomial.X_ne_zero
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_mul,eval_zero,eval_X]
    by_cases ht : t = 0
    · simp [ht]
    rw [h0 w t (by rw [List.prod_append,List.prod_singleton,List.prod_ofFn]; exact mul_ne_zero hw ht)]
  have he := congrArg (fun f => Polynomial.coeff f j) hz
  simp only [coeff_map,coeff_zero] at he
  rw [he]

theorem on_grid (α : K) (q : Poly) (w : Fin n → K) (t : K)
    (hd : (List.ofFn w ++ [t]).prod ≠ 0) :
    ((R31Graph57.Clear.H α n q).map (MvPolynomial.eval w)).eval t ≠ 0 ↔
      q.eval α (grid w t) ≠ 0 := by
  have he := R31Graph57.Clear.evaluate α (RingHom.id K) q w t hd
  change ((R31Graph57.Clear.H α n q).map (MvPolynomial.eval w)).eval t =
    q.eval α (grid w t) * _ at he
  rw [he]
  exact ⟨left_ne_zero_of_mul,fun h => mul_ne_zero h (pow_ne_zero _ hd)⟩

theorem complex_witness [Infinite K] (σ : K →+* ℂ) (q : Poly)
    (h : R31Graph57.Clear.H α n q ≠ 0) :
    ∃ f : ℕ → ℂ, (∏ i ∈ Finset.range (n+1), f i) ≠ 0 ∧
      q.eval (σ α) (point (n+1) f) ≠ 0 := by
  obtain ⟨w,t,hd,hv⟩ := nonzero_grid _ h
  let l := (List.ofFn w ++ [t]).map σ
  let f := fun i : ℕ => l[i]?.getD 0
  have hl : l.length = n+1 := by simp [l]
  have he : (List.range (n+1)).map f = l := by
    apply List.ext_getElem
    · simp [hl]
    intro i _ hi
    simp [f,hi]
  have eq : ∏ i ∈ Finset.range (n+1), f i = σ (List.ofFn w ++ [t]).prod := by
    rw [map_list_prod,← List.toFinset_range, List.prod_toFinset _ List.nodup_range,he]
  refine ⟨f,by rw [eq]; exact (map_ne_zero σ).mpr hd,?_⟩
  have hc := (map_ne_zero σ).mpr ((on_grid α q w t hd).mp hv)
  rw [map_eval,grid,List.map_append,List.map_singleton,map_inv₀] at hc
  rw [point,eq,he]
  exact hc

def row (g : Fin r → Kˣ) (m : ℕ) : Fin (r+1) → K :=
  Fin.cons (m : K) fun j => (g j : K)^m

theorem row_point (σ : K →+* ℂ) (g : Fin r → Kˣ) (m : ℕ) (t : K) :
    (grid (row g m) t).map σ = point (r+2) (tuple σ g m t) := by
  have hl : (List.ofFn (row g m) ++ [t]).map σ =
      (List.range (r+2)).map (tuple σ g m t) := by
    rw [List.range_succ,List.map_append,List.map_singleton,List.map_append,List.map_singleton,tuple_last]
    congr 1
    rw [row,List.ofFn_succ,List.range_succ_eq_map]
    simp only [Fin.cons_zero,Fin.cons_succ,List.map_cons,tuple_zero,map_natCast,List.map_map]
    congr 1
    apply List.ext_getElem
    · simp
    intro i _ hi
    have h : i < r := by simpa using hi
    simpa [h] using (tuple_mid σ g m t ⟨i,h⟩).symm
  rw [grid,List.map_append,List.map_singleton,map_inv₀,map_list_prod,hl,point,
    ← List.toFinset_range,List.prod_toFinset _ List.nodup_range]

theorem row_prod [CharZero K] (g : Fin r → Kˣ) {m : ℕ} (hm : 0 < m) {t : K} (ht : t ≠ 0) :
    (List.ofFn (row g m) ++ [t]).prod ≠ 0 := by
  rw [List.prod_append,List.prod_singleton,row,List.ofFn_succ,List.prod_cons,List.prod_ofFn]
  simp only [Fin.cons_zero,Fin.cons_succ]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
    (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Units.ne_zero _))) ht


theorem first_coords {q : Poly} (hq : Good r q) (β : F) (z : Fin (r+1) → F) (t : F) :
    q.eval β (grid z t) = q.eval β (List.ofFn z) := by
  unfold Poly.eval
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  congr 2
  apply List.map_congr_left
  intro j hj
  have h : j < (List.ofFn z).length := by simpa using Nat.lt_succ_of_le ((hq a ha).1 j hj)
  have h' : j < (List.ofFn z ++ [t]).length := by simp only [List.length_append]; omega
  simp only [grid,List.getElem?_append,h,h',↓reduceIte]

def graphWord (r : ℕ) (q : Poly) : Poly := q ++ [([r+1],[(1,1)])]

theorem graph_eval {q : Poly} (hq : Good r q) (β : F) (z : Fin (r+1) → F) (t : F) :
    (graphWord r q).eval β (grid z t) = q.eval β (List.ofFn z) + t := by
  rw [← first_coords hq β z t]
  have ht : (grid z t)[r+1]? = some t := by simp [grid]
  simp [graphWord,Poly.eval,ht,Coeff.eval]

theorem scalar_pt [Algebra K F] (x : Pt π F) :
    (π.pt (⟨x.val⟩ : S.pt F)).toRingHom = algebraMap K F := by
  change (Spec.preimage (x.val ≫ π)).hom = _
  rw [x.property,spMap,Spec.preimage_map]
  rfl

theorem base_coord {U : S.Opens} (T : Torus π U n) (x : Pt π K) (hx : supp x.val ∈ U)
    (L : Type) [Field L] [Algebra K L] :
    T.patch.coord ⟨(R31Graph57.basePoint x L).val⟩ =
      (T.patch.coord (⟨x.val⟩ : S.pt K)).map (algebraMap K L) := by
  let y := R31Graph57.basePoint x L
  have hy : supp y.val ∈ U := (R31Graph57.sameSupport x L).symm ▸ hx
  have hg : R31Graph57.sectionEv (⟨y.val⟩ : S.pt L) hy =
      (algebraMap K L).comp (R31Graph57.sectionEv (⟨x.val⟩ : S.pt K) hx) := by
    apply_fun fun f => Spec.map (CommRingCat.ofHom f) using
      fun _ _ eq => congrArg CommRingCat.Hom.hom (Spec.map_injective eq)
    apply (cancel_mono T.aff.fromSpec).mp
    dsimp only
    erw [R31Graph57.sectionMap]
    change _ = Spec.map (CommRingCat.ofHom (R31Graph57.sectionEv (⟨x.val⟩ : S.pt K) hx) ≫ CommRingCat.ofHom (algebraMap K L)) ≫ _
    rw [Spec.map_comp,Category.assoc]
    exact congrArg (fun f => spMap (algebraMap K L) ≫ f)
      (R31Graph57.sectionMap T.aff (⟨x.val⟩ : S.pt K) hx).symm
  refine (T.coords (⟨y.val⟩ : S.pt L) hy).trans ?_
  rw [T.coords (⟨x.val⟩ : S.pt K) hx,List.map_ofFn,hg]
  rfl

theorem split_torus {U : S.Opens} (T : Torus π U (n+1)) (x : S.pt F) (h : x.support ∈ U) :
    ∃ (w : Fin n → F) (t : F), T.patch.coord x = grid w t ∧
      (List.ofFn w ++ [t]).prod ≠ 0 := by
  let f := (π.pt x).toRingHom
  let := f.toAlgebra
  have he : π.pt x = Sp.pt (algebraMap K F) :=
    congrArg Scheme.pt.mk (Spec.map_preimage (π.pt x).hom).symm
  have ht := ((T.encoded 0).2 (T.patch.coord x)).mpr ⟨x,he,h,rfl⟩
  rw [R31Effective.Code.equation_spec] at ht
  obtain ⟨v,b,hv⟩ := R31Graph57.Clear.split _ ht.1
  obtain ⟨w,t,hw⟩ := R31Graph57.Clear.split (n := n) (List.ofFn v) (by simp)
  rw [hw] at hv
  have hp := ht.2
  rw [hv,List.prod_append,List.prod_singleton] at hp
  exact ⟨w,t,by rw [grid,hv,inv_eq_of_mul_eq_one_right hp],left_ne_zero_of_mul_eq_one hp⟩

def baseVector (w : Fin n → F) (t : F) : Fin (n+2) → F := Fin.cons 1 (Fin.snoc w t)

structure Chart {U : S.Opens} (T : Torus π U (r+2)) (α : K) (q : Poly)
    (A : Projection π (r+3)) : Prop where
  off : ∀ {L : Type} [Field L] (x : S.pt L), x.support ∉ U →
    ∀ u, A.e.HasCoordinates x u → ∃ z : Fin (r+3) → L,
      PSpace.HasCoordinates (A.ρ.pt x) z ∧ A.Shape u z ∧
      R31Graph57.Column.value A.l ((π.pt x).toRingHom α) z = 0
  onT : ∀ {L : Type} [Field L] (x : S.pt L), x.support ∈ U →
    ∀ (w : Fin (r+1) → L) (t : L), T.patch.coord x = grid w t →
      PSpace.HasCoordinates (A.ρ.pt x) (baseVector w t) ∧
      (∀ u, A.e.HasCoordinates x u → A.Shape u (baseVector w t)) ∧
      R31Graph57.Column.value A.l ((π.pt x).toRingHom α) (baseVector w t) =
        (List.ofFn w ++ [t]).prod * (graphWord r q).eval ((π.pt x).toRingHom α) (grid w t)

theorem chart_graph {U : S.Opens} {T : Torus π U (r+2)} {q : Poly}
    {A : Projection π (r+3)} (h : Chart T α q A) :
    A.Graph α (T.patch.outside α (graphWord r q)) := by
  intro L _ x u hu
  by_cases hx : x.support ∈ U
  · obtain ⟨w,t,hc,hp⟩ := split_torus T x hx
    obtain ⟨hz,hs,hv⟩ := h.onT x hx w t hc
    refine ⟨_,hz,hs u hu,?_⟩
    rw [R31Graph57.outside T _ _ x hx,hc,hv,mul_ne_zero_iff]
    exact (and_iff_right hp).symm
  · obtain ⟨z,hz,hs,hv⟩ := h.off x hx u hu
    exact ⟨_,hz,hs,iff_of_false (fun h' => hx h'.1) (fun e => e hv)⟩

variable [NumberField K]

/-- Materialization data for a resolved model. The two generators use a
single twist. The isomorphism of the top exterior power is transported
to the bundle selected by the universal property. -/
structure Model (α : K) (r : ℕ) (q : Poly) where
  S : Scheme.{0}
  π : S ⟶ Sp K
  proper : IsProper π
  smooth : Smooth π
  integral : AlgebraicGeometry.IsIntegral S
  U : S.Opens
  T : Torus π U (r+2)
  A : Projection π (r+3)
  chart : Chart T α q A
  nc : ∀ x, ∃ (Y : Scheme.{0}) (p : Y ⟶ S), Etale p ∧
    ∃ y, p y = x ∧ Crossing (idealAt ((boundary (T.patch.outside α (graphWord r q))).comap p) y)
  Ω : S.Modules
  B : S.Modules
  canon : FixedRank.Canonical π Ω
  divisor : LineOf (boundary (T.patch.outside α (graphWord r q))) B
  plus : Generator S
  minus : Generator S
  err : Generator S
  twist : Nonempty (tensor (tensor Ω B) minus.L ≅ plus.L)
  big : Big π err.L

namespace Model
variable {q : Poly} (M : Model α r q)

abbrev D := boundary (M.T.patch.outside α (graphWord r q))
def kd : Presentation (pb (𝟙 M.S) (FixedRank.logCanonicalBundle M.π M.D)) where
  pos := M.plus
  neg := M.minus
  presents := by
    let := M.integral
    obtain ⟨e⟩ := R31Plane56.Canon.selected M.canon M.divisor ⟨Iso.refl _⟩
    exact ⟨R31Plane56.Canon.tensorIso ((Scheme.Modules.pullbackId M.S).app _ ≪≫ e)
      (Iso.refl _) ≪≫ M.twist.some⟩

def hom (B : Finset (FinPlace K)) := M.A.contact (chart_graph M.chart) B

def problem (B : Finset (FinPlace K)) (k cap : ℕ) (hu : 0 < cap) : Problem where
  K := K
  X := M.S
  π := M.π
  proper := M.proper
  smooth := M.smooth
  integral := M.integral
  D := M.D
  nc := M.nc
  err := M.err.L
  line := M.err.line
  big := M.big
  Y := M.S
  f := 𝟙 _
  integralY := M.integral
  projective := M.A.projective
  patches := [M.T.patch]
  iso_over := fun p _ => by infer_instance
  nonempty := by
    obtain ⟨x,_,hx,_⟩ := M.T.point (fun _ => (1 : K)) (by simp)
    exact ⟨_,List.mem_singleton_self _,x.support,hx⟩
  hKD := M.kd
  hA := R31Plane56.present M.err (Iso.refl _)
  contact := Sum.inr (M.hom B)
  b := 1
  ε := 1 / (R31Graph57.Request.denom (Module.finrank ℚ K) k cap : ℚ)
  degree_pos := le_rfl
  eps_pos := by
    have : 0 < Module.finrank ℚ K := Module.finrank_pos
    unfold R31Graph57.Request.denom
    positivity
end Model


variable {σ : K →+* ℂ} {z : ℂ} {c : FieldCode} {o l : List Fr} {g : Fin r → Kˣ}

theorem quota_height [NumberField F] (hc : Isolates c z) (hb : Based z l σ g) (j : Fin r)
    (f : K →+* F) :
    logHeight₁ (f (g j : K)) ≤ 2 * Real.log (quota c (dataAt l j.val)) * Module.finrank ℚ F := by
  let q := quota c (dataAt l j.val)
  obtain ⟨L,hL,hl,hi,ha⟩ := quota_spec hc hb j
  have hi' : IsIntegral ℤ ((L : F) * f (g j : K)) := by
    have h : IsIntegral ℤ (f ((L : K) * (g j : K))) := hi.map f.toIntAlgHom
    simpa using h
  let x : Fin 2 → F := (L : F) • ![f (g j : K),1]
  have hne : x ≠ 0 := by
    intro e
    have hh := congrFun e 1
    simp [x,hL.ne'] at hh
  have hint (i : Fin 2) : IsIntegral ℤ (x i) := by
    fin_cases i
    · exact hi'
    · simpa [x] using (isIntegral_natCast (R := ℤ) (B := F) L)
  have har (v : InfinitePlace F) (i : Fin 2) : v (x i) ≤ (q : ℝ) := by
    fin_cases i
    · rw [← v.norm_embedding_eq]
      change ‖v.embedding ((L : F) * f (g j : K))‖ ≤ _
      simpa [RingHom.comp_apply] using ha (v.embedding.comp f)
    · simpa [x,InfinitePlace.map_natCast] using (show (L : ℝ) ≤ q by exact_mod_cast hl)
  have hu := R31Plane56.Bounds.log_upper x hne q hint har
  rw [logHeight₁_eq_logHeight,← logHeight_smul_eq_logHeight _ (Nat.cast_ne_zero.mpr hL.ne' : (L:F) ≠ 0)]
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast hL.trans_le hl
  exact hu.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
    (Real.log_nonneg hq) (by norm_num)) (Nat.cast_nonneg _))

theorem allowance_height [NumberField F] (hc : Isolates c z) (hb : Based z l σ g)
    (f : K →+* F) {p : ℕ} (hp : 0 < p) (hs : p ≤ separator c o + 2) :
    (1+2*Real.log p) * Module.finrank ℚ F + ∑ j, logHeight₁ (f (g j : K)) ≤
      (R31Query57.allowance c o l : ℝ) * Module.finrank ℚ F := by
  have h := mul_le_mul_of_nonneg_right (quota_bound hc hb hp hs)
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ F))
  rw [add_mul,Finset.sum_mul] at h
  exact le_trans (add_le_add_right (Finset.sum_le_sum fun j _ => quota_height hc hb j f) _) h

open IsDedekindDomain
def excluded (K : Type) [Field K] [NumberField K] (N : ℕ) : Finset (FinPlace K) :=
  (HeightOneSpectrum.Support.finite (𝓞 K) ((N : K)⁻¹)).toFinset

theorem mem_excluded {N : ℕ} (hN : 0 < N) (w : FinPlace K) :
    w ∈ excluded K N ↔ w.valuation K (N : K) < 1 := by
  rw [excluded,Set.Finite.mem_toFinset]
  change 1 < w.valuation K ((N : K)⁻¹) ↔ _
  rw [map_inv₀,one_lt_inv₀ ((w.valuation K).pos_iff.mpr (Nat.cast_ne_zero.mpr hN.ne'))]

theorem mem_ideal {N : ℕ} (hN : 0 < N) (w : FinPlace K) :
    w ∈ excluded K N ↔ (N : 𝓞 K) ∈ w.asIdeal := by
  rw [mem_excluded hN,← w.valuation_lt_one_iff_mem (K := K)]
  simp

theorem guard_unit [NumberField F] (f : K →+* F) {N p : ℕ} (hN : 0 < N)
    (w : FinPlace F) (hw : w.comap f ∉ excluded K N) (hp : p ∣ N) :
    w.valuation F (p : F) = 1 := by
  have h : (p : 𝓞 K) ∉ (w.comap f).asIdeal := by
    intro h
    apply hw
    rw [mem_ideal hN]
    exact Ideal.mem_of_dvd _ (map_dvd (Nat.castRingHom (𝓞 K)) hp) h
  let := f.toAlgebra
  change (p : 𝓞 K) ∉ (HeightOneSpectrum.under (𝓞 K) w).asIdeal at h
  rw [HeightOneSpectrum.under_asIdeal,Ideal.mem_under,map_natCast] at h
  have e := le_antisymm (w.valuation_le_one (K := F) p)
    (not_lt.mp fun hv => h ((w.valuation_lt_one_iff_mem (K := F) p).mp hv))
  simpa [RingOfIntegers.coe_eq_algebraMap] using e

omit [NumberField K] in
theorem clear_val [NumberField F] (f : K →+* F) {N : ℕ}
    (w : FinPlace F) (hw : w.valuation F (N : F) = 1) (b : K)
    (hb : IsIntegral ℤ ((N : K)*b)) : w.valuation F (f b) ≤ 1 := by
  have hi : IsIntegral ℤ (f ((N : K)*b)) := hb.map f.toIntAlgHom
  have hv := w.valuation_le_one (K := F) (⟨_,hi⟩ : 𝓞 F)
  change w.valuation F (f ((N : K)*b)) ≤ 1 at hv
  rwa [map_mul,map_natCast,map_mul,hw,one_mul] at hv


open R31Graph57 (basePoint bottom)
open R31Graph57.Request (proj unitCode denom)

/-- Formula values are in the chosen common frames. -/
def values (l : List Poly) (a : F) (xs : List F) : Fin l.length → F :=
  fun i => (l.get i).eval a xs

theorem list_values (l : List Poly) (a : F) (xs : List F) :
    List.ofFn (values l a xs) = l.map (fun q => q.eval a xs) := by
  change List.ofFn ((fun q : Poly => q.eval a xs) ∘ l.get) = _
  rw [← List.map_ofFn,List.ofFn_get]

def FibreFrame {U : S.Opens} (T : Torus π U n) (α : K) (G : Generator S) (l : List Poly) : Prop :=
  ∀ {L : Type} [Field L] [Algebra K L] (x : S.pt L),
    π.pt x = Sp.pt (algebraMap K L) → x.support ∈ U →
      List.ofFn (values l (algebraMap K L α) (T.patch.coord x)) ∈ G.valueLists x

omit [NumberField K] in
theorem realizes {U : S.Opens} {T : Torus π U n} {G : Generator S} {l : List Poly}
    (h : FibreFrame T α G l) :
    G.Realizes (𝟙 S) T.patch α (R31Effective.Code.recipe l) := by
  apply R31Graph57.Request.realizes
  intro L _ _ x
  rw [show Scheme.Hom.pt (𝟙 S) x = x from congrArg Scheme.pt.mk (Category.comp_id _)]
  intro he hx
  rw [← list_values]
  exact h x he hx

structure Packet {q : Poly} (M : Model α r q) (J : Poly) (g : Fin r → Kˣ) (N : ℕ) where
  guard : ℕ
  pos : List Poly
  neg : List Poly
  emb : List Poly
  nonzero : 0 < guard
  away : 2*N ∣ guard
  units : ∀ j, IsIntegral ℤ ((guard : K)*(g j : K)) ∧ IsIntegral ℤ ((guard : K)*(g j : K)⁻¹)
  integral : ∀ b e, IsIntegral ℤ ((guard : K)*
    (((R31Graph57.Column.code M.A.l (M.A.j b)).val α M.A.e.n).coeff e))
  coordinates : ∀ {L : Type} [Field L] (x : M.S.pt L), x.support ∈ M.U →
    ∃ u, M.A.e.HasCoordinates x u ∧ List.ofFn u =
      emb.map (fun p => p.eval ((M.π.pt x).toRingHom α) (M.T.patch.coord x))
  kdPos : FibreFrame M.T α M.plus pos
  kdNeg : FibreFrame M.T α M.minus neg
  error : FibreFrame M.T α M.err (proj (r+2))
  j : Fin 3 × Fin neg.length → Fin pos.length
  products : ∀ (w : Fin (r+1) → K) (t : K), (List.ofFn w ++ [t]).prod ≠ 0 →
    let xs := grid w t
    values neg α xs ≠ 0 ∧ ∀ b, values pos α xs (j b) =
      ![q.eval α xs + t,t,J.eval α xs] b.1 * values neg α xs b.2

variable {q J : Poly} {M : Model α r q} {N : ℕ}
namespace Packet
variable (R : Packet M J g N)
def lists : Recipes :=
  ((R.pos,R.neg),(proj (r+2),[unitCode]),[[(R.guard,1)]],R.emb,M.A.words)

abbrev B := excluded K R.guard

def P (k cap : ℕ) (hu : 0 < cap) := M.problem R.B k cap hu

theorem encoded {a : Coeff} (ha : a.Represents α) (k cap : ℕ) (hu : 0 < cap) :
    (R.P k cap hu).Encoded α (R31Effective.Code.packet
      (R31Graph57.Request.data a (r+2) R.pos R.neg R.emb M.A.words R.guard
       (Module.finrank ℚ K) k cap)) := by
  refine R31Graph57.Request.encoded (P := R.P k cap hu) M.T rfl α a ha
    _ _ _ _ R.guard k cap R.nonzero hu rfl rfl ⟨?_,?_⟩
    ⟨?_,?_⟩ (M.hom R.B) rfl (fun w hw => ((mem_excluded R.nonzero w).mp hw).ne) ?_ rfl
  · change M.plus.Realizes (𝟙 M.S) M.T.patch α (R31Effective.Code.recipe R.pos)
    exact realizes R.kdPos
  · change M.minus.Realizes (𝟙 M.S) M.T.patch α (R31Effective.Code.recipe R.neg)
    exact realizes R.kdNeg
  · change M.err.Realizes (𝟙 M.S) M.T.patch α (R31Effective.Code.recipe (proj (r+2)))
    exact realizes R.error
  · change (R31Plane56.negative M.S).Realizes (𝟙 M.S) M.T.patch α (R31Effective.Code.recipe [unitCode])
    apply R31Graph57.Request.realizes
    intro L _ _ y _ _
    simpa [unitCode,Poly.eval,Coeff.eval] using R31Plane56.negative_value y
  · intro L _ x hx
    rw [R31Effective.Code.recipe_spec]
    exact ⟨Set.singleton_nonempty _,fun ys hy => by
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact R.coordinates x hx⟩

omit [NumberField K] in
theorem unit [NumberField F] (f : K →+* F) (w : FinPlace F)
    (hw : w.valuation F (R.guard : F) = 1) (j : Fin r) :
    w.valuation F (f (g j : K)) = 1 := by
  have hi := clear_val f w hw _ (R.units j).2
  rw [map_inv₀,map_inv₀] at hi
  exact (clear_val f w hw _ (R.units j).1).antisymm
    ((inv_le_one₀ ((w.valuation F).pos_iff.mpr ((map_ne_zero f).mpr (Units.ne_zero _)))).mp hi)
end Packet

abbrev Low (K : Type) [Field K] := ↥(⊥ : IntermediateField K (AlgebraicClosure K))
local instance lowField : NumberField (Low K) := NumberField.of_module_finite K _

/-- Two field comparisons, independent of any algorithm, recipe, and answer. -/
def AbsoluteComparison (K : Type) [Field K] [NumberField K] :=
  ∀ {ι : Type} [Finite ι] (u : ι → K) (l : List K),
    (∀ a, a ∈ l ↔ ∃ i, u i = a) →
    ∀ b : AlgebraicClosure K, b ≠ 0 →
    coordHeight (l.map (fun a => b * algebraMap K (AlgebraicClosure K) a)) =
      logHeight (fun i => algebraMap K (Low K) (u i)) /
        Module.finrank ℚ (Low K)

def PlaceComparison (K : Type) [Field K] [NumberField K] :=
  let L := Low K
  ∀ v : FinitePlace K, ∃ w : FinPlace L,
    ∀ a : K, FinitePlace.mk w (algebraMap K L a) = v a


abbrev low := algebraMap K (Low K)

section Transport
open IsDedekindDomain

def ideals {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Ideal A ≃* Ideal B where
  toFun := Ideal.map e
  invFun := Ideal.map e.symm
  left_inv I := by
    change Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom I) = _
    simp [Ideal.map_map]
  right_inv I := by
    change Ideal.map e.toRingHom (Ideal.map e.symm.toRingHom I) = _
    simp [Ideal.map_map]
  map_mul' := Ideal.map_mul e

theorem transport [NumberField F] (e : K ≃+* F) (v : FinPlace K) :
    ∃ w : FinPlace F, ∀ a : K, FinitePlace.mk w (e a) = FinitePlace.mk v a := by
  let E := RingOfIntegers.mapRingEquiv e
  let w : FinPlace F := ⟨Ideal.map E v.asIdeal,Ideal.map_isPrime_of_equiv E,
    mt (Ideal.map_eq_bot_iff_of_injective E.injective).mp v.ne_bot⟩
  have hn : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal :=
    Nat.card_congr (Ideal.quotientEquiv v.asIdeal w.asIdeal E rfl).symm.toEquiv
  have h (a : 𝓞 K) : FinitePlace.mk w (e (a:K)) = FinitePlace.mk v (a:K) := by
    by_cases ha : a = 0
    · simp [ha]
    have he : E a ≠ 0 := (map_ne_zero_iff _ E.injective).mpr ha
    have h1 := (FinitePlace.mk w).apply_mul_absNorm_pow_eq_one he
    have h2 := (FinitePlace.mk v).apply_mul_absNorm_pow_eq_one ha
    have hh : multiplicity w.asIdeal (Ideal.span {E a}) =
        multiplicity v.asIdeal (Ideal.span {a}) := by
      rw [← multiplicity_map_eq (ideals E)]
      change _ = multiplicity w.asIdeal (Ideal.map E (Ideal.span {a}))
      rw [Ideal.map_span,Set.image_singleton]
    rw [FinitePlace.maximalIdeal_mk,hn,hh] at h1
    rw [FinitePlace.maximalIdeal_mk] at h2
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h2) (h1.trans h2.symm)
  refine ⟨w,fun a => ?_⟩
  obtain ⟨b,c,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) a
  rw [map_div₀,map_div₀,map_div₀,← RingOfIntegers.coe_eq_algebraMap,
    ← RingOfIntegers.coe_eq_algebraMap,h,h]

theorem compare_places (K : Type) [Field K] [NumberField K] : PlaceComparison K := by
  intro v
  obtain ⟨w,rfl⟩ := FinitePlace.equivHeightOneSpectrum.symm.surjective v
  obtain ⟨u,hu⟩ := transport (F := Low K) (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.toRingEquiv w
  refine ⟨u,fun a => ?_⟩
  have hh := (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.commutes a
  exact (congrArg (fun t => FinitePlace.mk u t) hh.symm).trans (hu a)

end Transport

namespace Extension
open Height
open scoped nonZeroDivisors
variable {ι : Type} [Finite ι] [NumberField F]

omit [Finite ι] in
theorem arch [Algebra K F] (x : ι → K) :
    (∏ w : InfinitePlace F, (⨆ i, w (algebraMap K F (x i))) ^ w.mult) =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ Module.finrank K F := by
  classical
  let f := fun w : InfinitePlace F => w.comap (algebraMap K F)
  rw [← Finset.prod_fiberwise _ f,← Finset.prod_pow]
  refine Finset.prod_congr rfl ?_
  intro v _
  have eq (w : InfinitePlace F) : f w = v ↔ w.LiesOver v := by
    change f w = v ↔ AbsoluteValue.LiesOver w.val v.val
    exact ⟨fun h => ⟨congrArg (fun u : InfinitePlace K => u.val) h⟩,fun h => Subtype.ext h.1⟩
  have hset : Finset.univ.filter (fun w => f w = v) = (v.placesOver F).toFinset := by
    ext w
    rw [Finset.mem_filter,Set.mem_toFinset,eq,and_iff_right (Finset.mem_univ _)]
    rfl
  rw [hset,← InfinitePlace.sum_inertiaDeg_eq_finrank K F v,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl ?_
  intro w hw
  have hv : w.LiesOver v := by rw [Set.mem_toFinset] at hw; exact hw
  have hh (i) : w (algebraMap K F (x i)) = v (x i) := by
    rw [← InfinitePlace.comap_apply]
    exact congrArg (fun t : InfinitePlace K => t (x i)) ((eq w).mpr hv)
  simp only [hh,← pow_mul,InfinitePlace.inertiaDeg_eq_finrank,InfinitePlace.mult_mul_finrank]

theorem integral [Algebra K F] (x : ι → 𝓞 K) (hx : x ≠ 0) :
    mulHeight (fun i => algebraMap K F (x i)) =
      mulHeight (fun i => (x i : K)) ^ Module.finrank K F := by
  let y : ι → 𝓞 F := fun i => algebraMap (𝓞 K) (𝓞 F) (x i)
  have hh (i) : (y i : F) = algebraMap K F (x i) := by
    simp only [y,RingOfIntegers.coe_eq_algebraMap,← IsScalarTower.algebraMap_apply]
  have hn : (fun i => (x i : K)) ≠ 0 := fun h =>
    hx (funext fun i => RingOfIntegers.ext (by simpa using congrFun h i))
  have hy : (fun i => (y i : F)) ≠ 0 := by
    simp only [hh]
    exact fun h => hn (funext fun i => (map_eq_zero_iff _ (algebraMap K F).injective).mp (congrFun h i))
  have hne : y ≠ 0 := fun h => hy (by funext i; simp [h])
  have hf := absNorm_mul_finprod_finitePlace_eq_one hne
  have hk := absNorm_mul_finprod_finitePlace_eq_one hx
  have hi : Ideal.span (Set.range y) =
      Ideal.map (algebraMap (𝓞 K) (𝓞 F)) (Ideal.span (Set.range x)) := by
    rw [Ideal.map_span,← Set.range_comp]
    rfl
  rw [hi,Ideal.absNorm_algebraMap,← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F,Nat.cast_pow] at hf
  rw [← funext hh,NumberField.mulHeight_eq hy,NumberField.mulHeight_eq hn,mul_pow]
  rw [eq_inv_of_mul_eq_one_right hf,eq_inv_of_mul_eq_one_right hk,inv_pow]
  simp only [hh,arch]

theorem normalized (f : K →+* F) (x : ι → K) :
    logHeight (fun i => f (x i)) / Module.finrank ℚ F =
      logHeight x / Module.finrank ℚ K := by
  let := f.toAlgebra
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ x
  have h (i) : ∃ y : 𝓞 K, (y : K) = (b.val : K)*x i := by
    obtain ⟨y,hy⟩ := hb i
    exact ⟨y,hy.trans (Algebra.smul_def _ _)⟩
  choose y hy using h
  have h0 : (b.val : K) ≠ 0 := (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr
    (nonZeroDivisors.ne_zero b.property)
  have h1 : (fun i => (y i : K)) = (b.val : K) • x := funext hy
  have h2 : y ≠ 0 := by
    intro he
    apply smul_ne_zero h0 hx
    rw [← h1,he]
    funext i
    simp
  have h3 : (fun i => algebraMap K F (y i)) = f (b.val : K) • (fun i => f (x i)) := by
    funext i
    change f (y i) = f (b.val : K) * f (x i)
    rw [hy,map_mul]
  have eq := integral (F := F) y h2
  rw [h3,mulHeight_smul_eq_mulHeight _ ((map_ne_zero f).mpr h0),h1,mulHeight_smul_eq_mulHeight _ h0] at eq
  have hd : 0 < Module.finrank K F := Module.finrank_pos
  rw [logHeight_eq_log_mulHeight,eq,Real.log_pow,logHeight_eq_log_mulHeight,
    ← Module.finrank_mul_finrank ℚ K F,Nat.cast_mul]
  rw [mul_comm (Module.finrank ℚ K : ℝ),mul_div_mul_left _ _ (by positivity)]

theorem same_range {κ : Type} [Finite κ] (u : ι → K) (w : κ → K)
    (h : ∀ a, (∃ i, u i = a) ↔ ∃ j, w j = a) : logHeight u = logHeight w := by
  choose f hf using fun i => (h _).mp ⟨i,rfl⟩
  choose g hg using fun j => (h _).mpr ⟨j,rfl⟩
  exact le_antisymm ((congrArg logHeight (show w ∘ f = u from funext hf)).symm.trans_le
    (logHeight_comp_le f w)) ((congrArg logHeight (show u ∘ g = w from funext hg)).symm.trans_le
      (logHeight_comp_le g u))

open IntermediateField
theorem generated (T : IntermediateField K (AlgebraicClosure K)) [NumberField T]
    (x : ι → AlgebraicClosure K) (u : ι → T) (he : ∀ i, (u i : AlgebraicClosure K) = x i) :
    projectiveHeight x = logHeight u / Module.finrank ℚ T := by
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  have hx := R31Plane56.Bounds.finite_field x
  let := hx.2
  have hle : E ≤ T.restrictScalars ℚ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    rw [← he i]
    exact (u i).property
  let h : E →+* T := (IntermediateField.inclusion hle).toRingHom
  let y : ι → E := fun i => ⟨x i,IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  have hy : (fun i => h (y i)) = u := funext fun i => Subtype.ext (he i).symm
  have hs := normalized h y
  rw [hy] at hs
  rw [projectiveHeight,dite_eq_left hx]
  exact hs.symm

theorem absolute (K : Type) [Field K] [NumberField K] : AbsoluteComparison K := by
  intro κ _ u l h b hb
  let T := K⟮b⟯
  have : FiniteDimensional K T := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral b)
  let : NumberField T := NumberField.of_module_finite K T
  let c : T := ⟨b,IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  have hc : c ≠ 0 := fun e => hb (congrArg Subtype.val e)
  let m := l.map (fun a => b * algebraMap K (AlgebraicClosure K) a)
  let w : κ → T := fun i => algebraMap K T (u i)
  have hv (a : AlgebraicClosure K) : a ∈ m ↔ ∃ i, ((c • w) i : AlgebraicClosure K) = a := by
    change a ∈ l.map _ ↔ ∃ i, b * algebraMap K (AlgebraicClosure K) (u i) = a
    rw [List.mem_map]
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨i,rfl⟩ := (h _).mp ht
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨u i,(h _).mpr ⟨i,rfl⟩,rfl⟩
  have hm (i : Fin m.length) : m.get i ∈ T := by
    obtain ⟨j,hj⟩ := (hv (m.get i)).mp (List.get_mem _ _)
    rw [← hj]
    exact Subtype.property _
  let y : Fin m.length → T := fun i => ⟨_,hm i⟩
  have eq (a : T) : (∃ i, y i = a) ↔ ∃ j, (c • w) j = a := by
    have ha := hv a
    rw [List.mem_iff_get] at ha
    exact (exists_congr fun i => (Subtype.ext_iff (a1 := y i) (a2 := a))).trans
      (ha.trans (exists_congr fun i => Subtype.ext_iff.symm))
  change projectiveHeight m.get = _
  rw [generated T m.get y (fun _ => rfl),same_range y _ eq,logHeight_smul_eq_logHeight w hc]
  exact (normalized (algebraMap K T) u).trans (normalized (low (K := K)) u).symm
end Extension

theorem height_from_list (h : AbsoluteComparison K) {ι : Type} [Finite ι]
    (G : Generator S) (y : S.pt (AlgebraicClosure K)) (u : ι → K) (l : List K)
    (he : ∀ a, a ∈ l ↔ ∃ i, u i = a)
    (hl : l.map (algebraMap K (AlgebraicClosure K)) ∈ G.valueLists y) :
    G.height y = logHeight (fun i => low (u i)) / Module.finrank ℚ (Low K) := by
  obtain ⟨b,hb,hg⟩ := R31Plane56.Differential.up_to_scale G y _ hl
  rw [hg,List.map_map]
  exact h u l he b hb

omit [NumberField K] in
theorem on_lift {U : S.Opens} {T : Torus π U n} {G : Generator S} {l : List Poly}
    (h : FibreFrame T α G l) (x : Pt π K) (hx : supp x.val ∈ U)
    {a : List K} (ha : T.patch.coord (⟨x.val⟩ : S.pt K) = a) :
    (List.ofFn (values l α a)).map (algebraMap K (AlgebraicClosure K)) ∈
      G.valueLists ⟨(basePoint x (AlgebraicClosure K)).val⟩ := by
  let y := basePoint x (AlgebraicClosure K)
  have he : π.pt (⟨y.val⟩ : S.pt (AlgebraicClosure K)) =
      Sp.pt (algebraMap K (AlgebraicClosure K)) := congrArg Scheme.pt.mk y.property
  have hy : supp y.val ∈ U := (R31Graph57.sameSupport x (AlgebraicClosure K)).symm ▸ hx
  have hv := h _ he hy
  have ec := (base_coord T x hx (AlgebraicClosure K)).trans
    (congrArg (List.map (algebraMap K (AlgebraicClosure K))) ha)
  change T.patch.coord (⟨y.val⟩ : S.pt (AlgebraicClosure K)) = _ at ec
  rw [ec] at hv
  rw [List.map_ofFn]
  have eq : (algebraMap K (AlgebraicClosure K)) ∘ values l α a =
      values l (algebraMap K (AlgebraicClosure K) α) (a.map (algebraMap K (AlgebraicClosure K))) :=
    funext (fun i => map_eval (l.get i) _ _ _)
  rw [eq]
  exact hv

omit [NumberField K] in
theorem row_values (g : Fin r → Kˣ) (m : ℕ) (t : K) (a : K) :
    a ∈ 1 :: (List.ofFn (row g m) ++ [t]) ↔
      ∃ i, R31Graph57.Error.row (R31Graph57.Error.family (fun j => (g j : K)) m t) i = a := by
  simp only [row,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.mem_cons,List.mem_append,
    List.mem_ofFn,Option.exists,R31Graph57.Error.row,R31Graph57.Error.family]
  aesop

namespace Packet
variable (R : Packet M J g N)
theorem lifted (h : AbsoluteComparison K) (m : ℕ) (t : K)
    (hd : (List.ofFn (row g m) ++ [t]).prod ≠ 0)
    (x : Pt M.π K) (hx : supp x.val ∈ M.U)
    (ha : M.T.patch.coord ⟨x.val⟩ = grid (row g m) t)
    (k cap : ℕ) (hu : 0 < cap) :
    let xs := grid (row g m) t
    ∀ y : M.S.pt (AlgebraicClosure K), y.hom ≫ 𝟙 M.S = (basePoint x (AlgebraicClosure K)).val →
      Nonempty (R31Graph57.Transfer.Lists (P := R.P k cap hu) x y
        (fun j => low (g j : K)) m (low t) (low (q.eval α xs+t)) (low (J.eval α xs))) := by
  intro xs y hy
  rw [Category.comp_id] at hy
  have ey : y = ⟨(basePoint x (AlgebraicClosure K)).val⟩ := congrArg Scheme.pt.mk hy
  subst y
  let y : M.S.pt (AlgebraicClosure K) := ⟨(basePoint x (AlgebraicClosure K)).val⟩
  obtain ⟨hn,hp⟩ := R.products _ _ hd
  let pos := values R.pos α xs
  let neg := values R.neg α xs
  have hpos := height_from_list h M.plus y pos (List.ofFn pos)
    (fun _ => List.mem_ofFn) (on_lift R.kdPos x hx ha)
  have hneg := height_from_list h M.minus y neg (List.ofFn neg)
    (fun _ => List.mem_ofFn) (on_lift R.kdNeg x hx ha)
  refine ⟨⟨_,_,fun i => low (pos i),fun i => low (neg i),?_,R.j,?_,?_,?_⟩⟩
  · intro hz
    exact hn (funext fun i => (map_eq_zero_iff _ (low (K := K)).injective).mp (congrFun hz i))
  · rintro ⟨i,j⟩
    have he : pos (R.j (i,j)) =
        ![q.eval α xs+t,t,J.eval α xs] i * neg j := hp (i,j)
    change low (pos (R.j (i,j))) = ![low (q.eval α xs+t),low t,low (J.eval α xs)] i * low (neg j)
    rw [he,map_mul]
    fin_cases i <;> rfl
  · change M.plus.height y - M.minus.height y = _
    rw [hpos,hneg,← sub_div]
    rfl
  · have hv := on_lift R.error x hx ha
    have ep : List.ofFn (values (proj (r+2)) α xs) = 1 :: (List.ofFn (row g m) ++ [t]) := by
      rw [list_values]
      have he := R31Graph57.Request.projection (n := r+2) α (List.ofFn (row g m) ++ [t])
        ((List.ofFn (row g m) ++ [t]).prod)⁻¹ (by simp)
      rw [R31Effective.Code.recipe_spec,Set.singleton_eq_singleton_iff] at he
      exact he
    rw [ep] at hv
    have he := height_from_list h M.err y _ _ (row_values g m t) hv
    change M.err.height y - (R31Plane56.negative M.S).height y = _
    rw [R31Plane56.Differential.negative_zero,sub_zero,he]
    have eq :
        (fun i => low (R31Graph57.Error.row (R31Graph57.Error.family (fun j => (g j : K)) m t) i)) =
        R31Graph57.Error.row (R31Graph57.Error.family (fun j => low (g j : K)) m (low t)) := by
      funext i
      rcases i with _|(_|(_|i)) <;> simp [R31Graph57.Error.row,R31Graph57.Error.family]
    rw [eq]
    rfl
end Packet


def ShiftForm (p : ℕ) (y : K) := y = ((p : K)^2)⁻¹ ∨ y = (p : K)^2

omit [NumberField K] in
theorem shift_power {p : ℕ} {y : K} (hs : ShiftForm p y) (m : ℕ) :
    low (y^m) = ((p : Low K)^(2*m))⁻¹ ∨ low (y^m) = (p : Low K)^(2*m) := by
  rcases hs with rfl|rfl <;> simp [pow_mul,inv_pow]

theorem choose_shift (hN : 0 < N) {v : AbsoluteValue K ℝ} (h : Normal N v) :
    ∃ (p : ℕ) (y : K), 0 < p ∧ p ∣ 2*N ∧ p ≤ N+2 ∧ ShiftForm p y ∧ y ≠ 0 ∧ v y * 4 ≤ 1 := by
  rcases h with ⟨ρ,hρ⟩|⟨w,p,d,hp,hd,_,_,_,he⟩
  · have hv : v 2 = 2 := by rw [hρ,map_ofNat]; norm_num
    have hs := R31Graph57.Shift.atInfinity v hv 1
    refine ⟨2,((2:K)^2)⁻¹,by decide,dvd_mul_right _ _,by omega,.inl (by norm_num),?_⟩
    simpa using hs
  · have hv : v (p : K) = (p : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left he
    have hs := R31Graph57.Shift.finite v 1 p hp.two_le hv
    exact ⟨p,(p:K)^2,hp.pos,dvd_mul_of_dvd_right hd _,
      (Nat.le_of_dvd hN hd).trans (by omega),.inr rfl,by simpa using hs⟩

theorem finite_bad {v : FinitePlace K} {G : ℕ} (hG : 0 < G) (hv : v (G : K) < 1) :
    v.maximalIdeal ∈ excluded K G := by
  obtain ⟨w,rfl⟩ := FinitePlace.equivHeightOneSpectrum.symm.surjective v
  rw [mem_ideal hG]
  change (G : 𝓞 K) ∈ (FinitePlace.mk w).maximalIdeal.asIdeal
  rw [FinitePlace.maximalIdeal_mk]
  apply (FinitePlace.norm_lt_one_iff_mem K w (G : 𝓞 K)).mp
  rw [map_natCast]
  exact hv

theorem charge_target (pc : PlaceComparison K) {v : AbsoluteValue K ℝ} (h : Normal N v)
    {G : ℕ} (hG : 0 < G) (hd : 2*N ∣ G) (a : K) :
    (∃ w ∈ multisetInfinitePlace (Low K), v a ≤ max 1 (w (low a))) ∨
      ∃ w : FinPlace (Low K), w.comap low ∈ excluded K G ∧
        v a ≤ max 1 (FinitePlace.mk w (low a)) := by
  rcases h with ⟨ρ,hρ⟩|⟨w,p,d,hp,hpN,hd',_,hw,he⟩
  · let e := IntermediateField.botEquiv K (AlgebraicClosure K)
    let u := InfinitePlace.mk (ρ.comp e.toAlgHom.toRingHom)
    refine .inl ⟨u.val,mem_multisetInfinitePlace.mpr u.isInfinitePlace,?_⟩
    rw [hρ]
    apply le_trans _ (le_max_right _ _)
    change ‖ρ a‖ ≤ ‖ρ (e (algebraMap K (Low K) a))‖
    rw [e.commutes]
    exact le_rfl
  · obtain ⟨u,hu⟩ := pc w
    have hpg := (dvd_mul_of_dvd_right hpN 2).trans hd
    have hlt : w (p : K) < 1 := by
      rw [← hw,eq_inv_of_mul_eq_one_left he]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) hd'.ne'
    have hlt' : w (G : K) < 1 := by
      obtain ⟨b,hb⟩ := hpg
      rw [hb,Nat.cast_mul,map_mul]
      exact (mul_le_of_le_one_right (w.val.nonneg _) (below_one w b)).trans_lt hlt
    have hmem : u.comap low ∈ excluded K G := by
      by_contra hmem
      have heq := guard_unit low hG u hmem (dvd_refl G)
      have hv := hu G
      rw [map_natCast] at hv
      have hbad := finite_bad (v := FinitePlace.mk u) hG (hv.trans_lt hlt')
      rw [FinitePlace.maximalIdeal_mk,mem_excluded hG,heq] at hbad
      exact (lt_irrefl _ hbad)
    refine .inr ⟨u,hmem,?_⟩
    rw [hu,← hw]
    rcases le_total (v a) 1 with hh|hh
    · exact hh.trans (le_max_left _ _)
    exact (le_self_pow₀ hh hd'.ne').trans (le_max_right _ _)

theorem above_bill (x : Node) (a : Context) (cut : Poly) (Δ C m : ℕ)
    (h : (Ready.run (planOf (billJob x a cut Δ C))).1 ≤ m) : 0 < m := by
  have hs (k D N M C other : ℕ) : 0 < cost k D N M C other := by
    unfold cost
    exact lt_of_lt_of_le (Nat.succ_pos _) ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  exact (hs _ _ _ _ _ _).trans_le h


namespace Packet
variable (R : Packet M J g N)

theorem away_row (f : K →+* Low K) {p : ℕ} {y : K} (hp : p ∣ 2*N) (hs : ShiftForm p y)
    (m i : ℕ) (w : FinPlace (Low K)) (hw : w.comap f ∉ R.B)
    (hm : w.valuation (Low K) (m : Low K) = 1)
    (hi : w.valuation (Low K) (i : Low K) = 1) :
    let V := w.valuation (Low K)
    let t := f (y^m*i)
    let z := f ∘ row g m
    V t = 1 ∧ V (List.ofFn z ++ [t]).prod = 1 ∧
      (∀ j, V (baseVector z t j) = 1) ∧
      ∀ b e, V (f (((R31Graph57.Column.code M.A.l (M.A.j b)).val α M.A.e.n).coeff e)) ≤ 1 := by
  intro V t z
  have hG := guard_unit f R.nonzero w hw (dvd_refl _)
  have hP := guard_unit f R.nonzero w hw (hp.trans R.away)
  have ht : V t = 1 := by
    rcases hs with rfl|rfl <;> simp [V,t,hP,hi]
  have hz (j : Fin (r+1)) : V (z j) = 1 := by
    cases j using Fin.cases with
    | zero => simp [z,row,V,hm]
    | succ j => simp [z,row,V,R.unit f w hG]
  refine ⟨ht,?_,?_,fun b e => clear_val f w hG _ (R.integral b e)⟩
  · simp only [List.prod_append,List.prod_singleton,List.prod_ofFn,map_mul,map_prod,hz,
      Finset.prod_const_one,ht,one_mul]
  · intro j
    cases j using Fin.cases with
    | zero => simp [baseVector]
    | succ j =>
      cases j using Fin.lastCases with
      | last => simpa [baseVector] using ht
      | cast j => simpa [baseVector] using hz j

def columns (hq : Good r q) {p : ℕ} {y : K} (hp : p ∣ 2*N) (hs : ShiftForm p y)
    (m i : ℕ) (x : Pt M.π K) (hx : supp x.val ∈ M.U)
    (ha : M.T.patch.coord ⟨x.val⟩ = grid (row g m) (y^m*i)) :
    R31Graph57.Transfer.Columns (M.hom R.B) ⟨(bottom x).desc.val⟩ m i
      (low (y^m*i)) (low (q.eval α (List.ofFn (row g m)) + y^m*i)) := by
  let t := y^m*(i : K)
  let f := low (K := K)
  let u := basePoint x (Low K)
  let a : M.S.pt (Low K) := ⟨u.val⟩
  have hu : a.support ∈ M.U := by
    change supp (basePoint x (Low K)).val ∈ M.U
    rwa [R31Graph57.sameSupport]
  have he : (M.π.pt a).toRingHom = f := scalar_pt u
  have hc : M.T.patch.coord a = grid (f ∘ row g m) (f t) :=
    (base_coord M.T x hx (Low K)).trans ((congrArg (List.map f) ha).trans (grid_map f _ _))
  obtain ⟨_,hh,hv⟩ := M.chart.onT a hu _ _ hc
  refine ⟨_,_,_,M.A.l,α,M.A.degree,M.A.j,M.A.cover,M.A.member α,_,hh,
    (List.ofFn (f ∘ row g m) ++ [f t]).prod,?_,?_⟩
  · change R31Graph57.Column.value M.A.l ((M.π.pt a).toRingHom α)
      (baseVector (f ∘ row g m) (f t)) = _ * f (q.eval α (List.ofFn (row g m)) + t)
    rw [hv,he,graph_eval hq,map_add,map_eval,List.map_ofFn]
  · change ∀ w : FinPlace (Low K), w.comap (M.π.pt a).toRingHom ∉ R.B → _
    rw [he,scalar_pt (bottom x).desc]
    exact R.away_row f hp hs m i

theorem answer (hq : Good r q) (k cap : ℕ) (hu : 0 < cap) (e : Cut) (C : ℤ)
    (he : (R.P k cap hu).Solved α e C) :
    R31Graph57.Clear.H α (r+1) e.2 ≠ 0 ∧
    ∀ (w : Fin (r+1) → K) (t : K), (List.ofFn w ++ [t]).prod ≠ 0 →
      e.2.eval α (grid w t) ≠ 0 → q.eval α (List.ofFn w) + t ≠ 0 →
      ∃ x : Pt M.π K, supp x.val ∈ M.U ∧ M.T.patch.coord ⟨x.val⟩ = grid w t ∧
        R31Graph57.eligible (R.P k cap hu) C x := by
  have bd : ∀ (x : Pt M.π K) (w : Fin (r+1) → K) (t : K),
      supp x.val ∈ M.U → M.T.patch.coord ⟨x.val⟩ = grid w t →
      q.eval α (List.ofFn w) + t ≠ 0 → supp x.val ∉ (M.D.support : Set M.S) := by
    intro x w t hx hc hv
    rw [Model.D,support,not_not]
    change (⟨x.val⟩ : M.S.pt K).support ∈ M.T.patch.outside α (graphWord r q)
    rw [R31Graph57.outside M.T _ _ (⟨x.val⟩ : M.S.pt K) hx,scalar_pt x,hc,graph_eval hq]
    exact hv
  obtain ⟨_,hn,hp⟩ := R31Graph57.answer (P := R.P k cap hu) M.T rfl α e C he
    (fun w => q.eval α (List.ofFn w)) bd
  refine ⟨hn,?_⟩
  intro w t hd ht hg
  obtain ⟨x,hx,hc,_,_,ho⟩ := hp w t hd ((on_grid α _ _ _ hd).mpr ht) hg
  exact ⟨x,hx,hc,ho⟩

theorem pay (ah : AbsoluteComparison K) (pc : PlaceComparison K)
    (hq : Good r q) {p : ℕ} {y : K} (hp : p ∣ 2*N) (hp' : 0 < p) (hs : ShiftForm p y)
    (hy : y ≠ 0) {v : AbsoluteValue K ℝ} (hv : Normal N v)
    (k cap : ℕ) (hu : 0 < cap)
    (hc : (1+2*Real.log p) * Module.finrank ℚ (Low K) + ∑ j, logHeight₁ (low (g j : K)) ≤
      (cap : ℝ) * Module.finrank ℚ (Low K))
    (e : Cut) (C : ℤ) (hC : 0 < C) (he : (R.P k cap hu).Solved α e C)
    (m i B : ℕ) (hm : 0 < m) (hi : 0 < i) (hiB : i ≤ B)
    (ht : e.2.eval α (grid (row g m) (y^m*i)) ≠ 0)
    (hg : q.eval α (List.ofFn (row g m)) + y^m*i ≠ 0) :
    LocalBill (Module.finrank ℚ K) (slow k) B (NumberField.discr K).natAbs C.toNat m
      (Real.log (v (J.eval α (grid (row g m) (y^m*i)) /
        (q.eval α (List.ofFn (row g m))+y^m*i)))) := by
  let t := y^m*(i : K)
  let G := q.eval α (List.ofFn (row g m))+t
  let E := J.eval α (grid (row g m) t)
  have hd := row_prod g hm (mul_ne_zero (pow_ne_zero m hy) (Nat.cast_ne_zero.mpr hi.ne'))
  obtain ⟨x,hx,ha,ho⟩ := (R.answer hq k cap hu e C he).2 _ _ hd ht hg
  have hl := R.lifted ah m t hd x hx ha k cap hu
  have col := R.columns hq hp hs m i x hx ha
  have hG : low G ≠ 0 := (_root_.map_ne_zero low).mpr hg
  have ht' : low t = low (y^m) * i := by rw [show t = _ from rfl,map_mul,map_natCast]
  have hg' : q.eval α (grid (row g m) t) + t = G := by rw [first_coords hq]
  dsimp only at hl
  rw [hg'] at hl
  erw [ht'] at hl col
  refine R31Graph57.Transfer.localBill (P := R.P k cap hu) x C hC ho (M.hom R.B) rfl
    k m i B p cap hm hi hiB hp' hu rfl (fun j => low (g j : K))
    (low (y^m)) (low G) (low E) hG (shift_power hs m) hc hl col (v (E/G)) (v.nonneg _) ?_
  have hc' := charge_target pc hv R.nonzero R.away (E/G)
  rw [map_div₀ low] at hc'
  have hx' : (M.π.pt (⟨(bottom x).desc.val⟩ : M.S.pt (Low K))).toRingHom = low :=
    scalar_pt (basePoint x (Low K))
  rcases hc' with h | ⟨w,hw,h⟩
  · exact .inl h
  · refine .inr ⟨w,?_,h⟩
    change w.comap (M.π.pt (⟨(bottom x).desc.val⟩ : M.S.pt (Low K))).toRingHom ∈ R.B
    rwa [hx']
end Packet


variable {V : ℕ → AbsoluteValue K ℝ} {v : AbsoluteValue K ℝ} {ambient : Fin n → Kˣ}
  {a : Context} {x : Node} {p : ℕ → K[X]} {b : ℕ → K} {G : Subgroup Kˣ}

abbrev FJ (x : Node) (a : Context) := (ask (x,a)).2.2.2.1
abbrev quotaAt (c : FieldCode) (o : List Fr) (a : Context) :=
  R31Query57.allowance c o a.2.2.2.1

theorem quota_pos (c : FieldCode) (o : List Fr) (a : Context) : 0 < quotaAt c o a := by
  unfold quotaAt R31Query57.allowance
  positivity

theorem field_values (hf : Fixed σ α z c o ambient V v)
    (hx : Local σ z c o ambient V v x a p b G g) (ha : alone x.2.1 = false)
    (m : ℕ) (t : K) :
    let xs := grid (row g m) t
    let d := translateBase g x a.2.2.2.2.2 b
    let e := weights x.2.1 a.2.2.2.2.2 r
    (FJ x a).1.eval α (List.ofFn (row g m)) = expSum x.2.1.toFinset p d m ∧
    (FJ x a).2.eval α xs = euler x.2.1.toFinset (weight e) p d m := by
  intro xs d e
  obtain ⟨_,_,hq,_,ht,_⟩ := ask_spec hf.1 hx ha
  rw [← first_coords hq α (row g m) t]
  constructor
  · apply σ.injective
    rw [map_eval,row_point,hf.1.2.1]
    exact (ht m t).1
  · apply σ.injective
    unfold xs
    rw [map_eval,row_point,hf.1.2.1]
    exact (ht m t).2

theorem all_answers
    (hf : Fixed σ α z c o ambient V v) (hx : Local σ z c o ambient V v x a p b G g)
    (ha : alone x.2.1 = false)
    {M : Model α r (FJ x a).1} (R : Packet M (FJ x a).2 g (separator c o)) :
    ∀ (e : Cut) (C : ℤ), 0 < C →
      (R.P x.2.2.1 (quotaAt c o a) (quota_pos c o a)).Solved α e C →
      Invoice σ z V v x a p b g e.2 (NumberField.discr K).natAbs C.toNat := by
  obtain ⟨_,_,hq,_,_⟩ := ask_spec hf.1 hx ha
  have hv := fixed_target hf a
  obtain ⟨p₀,y,hp₀,hdiv,hS,hs,hy,hv'⟩ := choose_shift hf.2.1 hv
  have hcap := allowance_height hf.1.1 hx.2.2.2.2.2.1 (low (K := K)) hp₀ hS
  intro e C hC he
  have hn := (R.answer hq _ _ _ e C he).1
  have hw := complex_witness σ e.2 hn
  rw [hf.1.2.1] at hw
  refine ⟨hw,y,hy,hv',?_⟩
  intro m hm i hi hiN hcut hg
  let t := y^m*(i : K)
  obtain ⟨hF,hJ⟩ := field_values hf hx ha m t
  have hg' : (FJ x a).1.eval α (List.ofFn (row g m)) + t ≠ 0 := by rw [hF]; exact hg
  have ht : e.2.eval α (grid (row g m) t) ≠ 0 := by
    apply (map_ne_zero σ).mp
    rw [map_eval,row_point,hf.1.2.1]
    exact hcut
  have hh := R.pay (Extension.absolute K) (compare_places K) hq hdiv hp₀ hs hy hv _ _ _ hcap e C hC he m i _
    (above_bill _ _ _ _ _ _ hm) hi hiN ht hg'
  unfold t at hJ
  rw [hF,hJ,← scene_dim hf.1,← hx.1] at hh
  exact hh

variable {service : Provider} {f : Solver}

theorem geometric
    (hf : Fixed σ α z c o ambient V v) (hx : Local σ z c o ambient V v x a p b G g)
    (ha : alone x.2.1 = false)
    {M : Model α r (FJ x a).1} (R : Packet M (FJ x a).2 g (separator c o))
    (hr : R.lists ∈ service (ask (x,a))) :
    Geometric (serve service) σ z V v x a p b g := by
  have hd : (fill (ask (x,a)) R.lists).2.1 = r+2 := (ask_spec hf.1 hx ha).2.1
  refine ⟨_,Part.mem_map (fill (ask (x,a))) hr,rfl,hd,
    R.P x.2.2.1 (quotaAt c o a) (quota_pos c o a),α,?_,all_answers hf hx ha R⟩
  have eq : fill (ask (x,a)) R.lists =
      R31Graph57.Request.data (minimal c) (r+2) R.pos R.neg R.emb M.A.words R.guard
        (Module.finrank ℚ K) x.2.2.1 (quotaAt c o a) := by
    unfold fill
    rw [(ask_spec hf.1 hx ha).1,(ask_spec hf.1 hx ha).2.1]
    change (_,_,_,_,_,_,_,denominator x a - 1) = _
    rw [denominator,hx.1,hx.2.1,scene_dim hf.1]
    rfl
  rw [eq]
  exact R.encoded hf.2.2.2.2.1 _ _ _

open R31Disc57 R31Roots57 Row31.Ladder

def Certified (f : Solver) (service : Provider) :=
  ∀ t, Path f (serve service) discriminant t → ∀ a ∈ openState (install (payload t)),
    alone a.1.2.1 = false →
    ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
      (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
      (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
      (p : ℕ → K[X]) (b : ℕ → K) (G : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
      Fixed σ α z c o ambient V v → Local σ z c o ambient V v a.1 a.2 p b G g →
      ∃ (M : Model α r (FJ a.1 a.2).1) (R : Packet M (FJ a.1 a.2).2 g (separator c o)),
        R.lists ∈ service (ask a)

theorem provides (hr : Certified f service) : Provides f (serve service) := by
  intro t ht a ha hn K hK hN σ α z c o n ambient V v p b G r g hf hx
  obtain ⟨M,R,hs⟩ := hr t ht a ha hn K hK hN σ α z c o n ambient V v p b G r g hf hx
  exact geometric hf hx hn R hs

theorem cutoff (hf : Partrec f) (hs : Positive f)
    (he : Partrec service) (hr : Certified f service) :
    ∃ B : Datum → ℕ, Computable B ∧
      (∀ d, B d ∈ PFun.fix (walkStep (prepared (runOnce f (serve service) discriminant)))
        (beginWork first d)) ∧
      ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false :=
  cutoff_normalized hf hs he (provides hr)

theorem positive_cutoff (hs : solveSpec) (he : Partrec service)
    (hr : ∀ f : Solver, Partrec f → Positive f → Certified f service) :
    ∃ B : Datum → ℕ, Computable B ∧
      ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false := by
  obtain ⟨f,hf,hp⟩ := positive_iff.mp hs
  obtain ⟨B,hB,_,ht⟩ := cutoff hf hp he (hr f hf hp)
  exact ⟨B,hB,ht⟩

theorem rank_positive (hx : Local σ z c o ambient V v x a p b G g)
    (ha : alone x.2.1 = false) : 0 < r := by
  have ht := hx.2.2.2.2.2.2.2.1
  exact lt_of_le_of_lt (Nat.zero_le _) (weights_spec ht (many ht.1 ha)).1

theorem arbitrary_intercept (P : Problem) (β : P.K) (e : Cut) {C : ℤ}
    (h : P.Solved β e C) (D : ℤ) (hd : C ≤ D) : P.Solved β e D := by
  obtain ⟨p,hp,hcl,hn,hs⟩ := h
  refine ⟨p,hp,hcl,hn,?_⟩
  intro x hz hx F hf
  obtain ⟨hu,hb⟩ := hs x hz hx F hf
  exact ⟨hu,fun y hy => (hb y hy).trans (add_le_add_right (by exact_mod_cast hd) _)⟩
namespace Homogenize
open R31Graph57.Column
open R31Query57
variable {d : ℕ}

def index (n i : ℕ) : Fin (n+1) := if h : i < n then (⟨i,h⟩ : Fin n).succ else 0
def term (n d : ℕ) (a : List ℕ × Coeff) : List (Fin (n+1)) × Coeff :=
  (List.finRange (n+1) ++ List.replicate (d - a.1.length) 0 ++ a.1.map (index n),a.2)

def form (n d : ℕ) (q : Poly) : Form (n+1) := q.map (term n d)

theorem degree {q : Poly} (hd : ∀ a ∈ q, a.1.length ≤ d) :
    ∀ a ∈ form n d q, a.1.length = n+1+d := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  simp only [term,List.length_append,List.length_finRange,List.length_replicate,List.length_map]
  have := hd b hb
  omega

theorem factor (v : Fin (n+1) → F) (b : List ℕ × Coeff) :
    ((term n d b).1.map v).prod = (∏ i, v i) * (v 0)^(d-b.1.length) *
      (b.1.map (v ∘ index n)).prod := by
  simp only [term,List.map_append,List.map_replicate,List.map_map,List.prod_append,
    List.prod_replicate,← List.ofFn_eq_map,List.prod_ofFn]

theorem at_zero (β : F) (q : Poly) (v : Fin (n+1) → F) (hv : ∃ i, v i = 0) :
    R31Graph57.Column.value (form n d q) β v = 0 := by
  obtain ⟨i,hi⟩ := hv
  have hz : (∏ j, v j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  induction q with
  | nil => rfl
  | cons a q ih =>
    change a.2.eval β * ((term n d a).1.map v).prod + R31Graph57.Column.value (form n d q) β v = 0
    rw [factor,hz,ih,zero_mul,zero_mul,mul_zero,zero_add]

theorem at_one (β : F) (q : Poly) (hq : ∀ a ∈ q, ∀ j ∈ a.1, j < n)
    (v : Fin n → F) (W : F) :
    R31Graph57.Column.value (form n d q) β (Fin.cons 1 v) =
      (List.ofFn v).prod * q.eval β (List.ofFn v ++ [W]) := by
  induction q with
  | nil => simp [form,R31Graph57.Column.value,Poly.eval]
  | cons a q ih =>
    let z : Fin (n+1) → F := Fin.cons 1 v
    have he : a.1.map (z ∘ index n) =
        a.1.map (fun j => (List.ofFn v ++ [W])[j]?.getD 0) := by
      apply List.map_congr_left
      intro j hj
      have h := hq a List.mem_cons_self j hj
      simp [z,index,h,List.getElem?_append]
      rfl
    change a.2.eval β * ((term n d a).1.map z).prod + R31Graph57.Column.value (form n d q) β (Fin.cons 1 v) =
      _ * (a.2.eval β * _ + Poly.eval q β (List.ofFn v ++ [W]))
    rw [factor,he,ih (fun b hb => hq _ (List.mem_cons_of_mem a hb))]
    simp only [z,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,one_pow,mul_one,one_mul,List.prod_ofFn]
    ring

theorem letters {q : Poly} (h : Good r q) :
    ∀ a ∈ graphWord r q, ∀ j ∈ a.1, j < r+2 := by
  intro a ha j hj
  rcases List.mem_append.mp ha with ha|ha
  · exact Nat.lt_succ_of_le (Nat.le_succ_of_le ((h a ha).1 j hj))
  obtain rfl := List.mem_singleton.mp ha
  simpa using (List.mem_singleton.mp hj ▸ Nat.lt_succ_self (r+1) : j < r+2)

omit [Field F] in
theorem snoc (v : Fin n → F) (t : F) :
    List.ofFn (Fin.snoc v t : Fin (n+1) → F) = List.ofFn v ++ [t] := by
  rw [List.ofFn_succ']
  simp

omit [NumberField K] in
/-- The off-torus equations need only one zero in the base. On the
torus the projective row and factorization suffice in every field. -/
theorem chart {S : AlgebraicGeometry.Scheme.{0}} {π : S ⟶ Sp K}
    {U : S.Opens} {T : R31Graph57.Torus π U (r+2)} {α : K} {q : Poly}
    {A : Projection π (r+3)} (hq : Good r q)
    (hl : A.l = form (r+2) d (graphWord r q))
    (off : ∀ {L : Type} [Field L] (x : S.pt L), x.support ∉ U →
      ∀ u, A.e.HasCoordinates x u → ∃ z : Fin (r+3) → L,
        PSpace.HasCoordinates (A.ρ.pt x) z ∧ A.Shape u z ∧ ∃ i, z i = 0)
    (onT : ∀ {L : Type} [Field L] (x : S.pt L), x.support ∈ U →
      ∀ (w : Fin (r+1) → L) (t : L), T.patch.coord x = grid w t →
        PSpace.HasCoordinates (A.ρ.pt x) (baseVector w t) ∧
        (∀ u, A.e.HasCoordinates x u → A.Shape u (baseVector w t))) :
    Chart T α q A := by
  constructor
  · intro L _ x hx u hu
    obtain ⟨z,hz,hs,hv⟩ := off x hx u hu
    exact ⟨z,hz,hs,by rw [hl]; exact at_zero _ _ _ hv⟩
  · intro L _ x hx w t h
    obtain ⟨h1,h2⟩ := onT x hx w t h
    refine ⟨h1,h2,?_⟩
    rw [hl,baseVector,at_one _ _ (letters hq) _ ((List.ofFn w ++ [t]).prod)⁻¹,snoc]
    rfl
end Homogenize

namespace Divided
variable {R : Type} [CommRing R] [IsDomain R]

theorem residual {a : R} (ha : a ≠ 0) (b : R) :
    (Ideal.span {a*b}).colon (Ideal.span {a} : Ideal R) = Ideal.span {b} := by
  ext x
  rw [Submodule.mem_colon,Ideal.mem_span_singleton]
  constructor
  · intro h
    have hx : x*a ∈ Ideal.span {a*b} := h a (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨u,mul_left_cancel₀ ha (by rw [mul_comm a x,hu,mul_assoc])⟩
  · rintro ⟨u,rfl⟩ y hy
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact Ideal.mem_span_singleton.mpr ⟨u*v,by rw [smul_eq_mul]; ring⟩

omit [IsDomain R] in
theorem unit_of_combination [IsLocalRing R] {ι : Type} [Fintype ι]
    (s c : ι → R) (h : ∑ i, c i * s i = 1) : ∃ i, IsUnit (s i) := by
  by_contra! hn
  have hh : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← h]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      ((IsLocalRing.mem_maximalIdeal _).mpr (hn i))
  exact ((IsLocalRing.mem_maximalIdeal (1:R)).mp hh) isUnit_one

/-- With respect to the local dual boundary frame, Aᵢ/b has
coefficient qᵢ. This test includes points where both b and Aᵢ vanish. -/
theorem pivot [IsLocalRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (A c : ι → R) (d e : κ → R)
    (hA : ∀ i, A i ∈ (Ideal.span {a*b}).colon (Ideal.span {a} : Ideal R))
    (h : ∑ i, c i * A i = b) (hd : ∑ k, e k * d k = 1) :
    ∃ Q : ι → R, (∀ i, A i = b * Q i) ∧ (∃ k i, IsUnit (d k * Q i)) ∧
      (∀ Q' : ι → R, (∀ i, A i = b * Q' i) → Q' = Q) := by
  have hv (i) : b ∣ A i := by
    rw [← Ideal.mem_span_singleton,← residual ha]
    exact hA i
  choose Q hQ using hv
  have hc : ∑ i, c i * Q i = 1 := by
    apply mul_left_cancel₀ hb
    rw [Finset.mul_sum,mul_one]
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    rw [hQ]
    ring
  obtain ⟨i,hi⟩ := unit_of_combination Q c hc
  obtain ⟨k,hk⟩ := unit_of_combination d e hd
  exact ⟨Q,hQ,⟨k,i,hk.mul hi⟩,fun _ he =>
    funext fun j => mul_left_cancel₀ hb ((he j).symm.trans (hQ j))⟩
end Divided
end R31Realize58
