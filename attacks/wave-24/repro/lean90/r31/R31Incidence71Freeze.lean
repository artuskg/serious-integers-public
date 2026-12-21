import R31SevenApply70
import R31Histories70

/-! The exact obligation and its original consumer. The auxiliary problem starts
with unprojected charts, before any incidence ideal or linear system is chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Incidence71
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69
open R31Repair67 (Sq)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
open R31Model69 (Strict scalar column poly)
open R31Seven70
variable {K F A k : Type} [Field K] [Field F] [CommRing A] [Field k]
  {q : Request} {α : K} {n l : ℕ}

def Exact : Prop :=
  ∀ (f : Solver) a, Away a → (¬ ∃ j, j ∈ execute f (serve service) discriminant a) →
    ∀ req : Required f a, Bad req → dimQ (ask a) = 3 → ¬ Sq req → ¬ SmallBox req →
    let o := observed req
    letI := o.fld
    Actual o.α (ask a) → readP o.α (ask a).2.2.2.1.1 ≠ 0 →
    (∀ c, readP o.α (graphP (ask a)) = cuspPoly o.K c → Prepared o.α (ask a) c →
      Incidence o.α (ask a) (pointRows o.K (ask a) c)) ∧
    ((∀ c, readP o.α (graphP (ask a)) ≠ cuspPoly o.K c) →
      Incidence o.α (ask a) [1])

def Result : Prop := Bounded ∧ Need ∧ SurfaceInput ∧ Outside ∧ Freeze.Terminal ∧
  (R31Image68.OnRoots @R31Model69.AtModification →
   R31Image68.OnChildren @R31Model69.AtModification → R31Tail69.Supply → solveSpec →
   SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full)

theorem consume (g : Exact) : Result := by
  obtain ⟨b,m⟩ := compression g
  obtain ⟨s,o⟩ := R31Rows69.assemble m
  exact ⟨b,m,s,o,R31Rows69.applyRows m,fun r c t =>
    R31Model69.Apply.combined r c o (R31Tail69.remaining t)⟩

/-- One affine integral boundary chart, with a point lift and the three
derivative columns of the ambient threefold, including transverse motion. -/
structure Frame (K : Type) [Field K] (n : ℕ) where
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [alg : Algebra K R]
  [ft : Algebra.FiniteType K R]
  dim : ringKrullDim R ≤ ↑(2 : ℕ)
  x : Fin n → R
  d : Fin 3 → Fin n → R

attribute [instance] Frame.ring Frame.dom Frame.alg Frame.ft

def Ray (D : List (Frame K n)) (c : K →+* k) (v : Fin n → k) : Prop :=
  ∃ e ∈ D, ∃ p : e.R →+* k, (∀ a, p (algebraMap K e.R a) = c a) ∧
    ∃ b : k, ∀ i, v i = b * p (e.x i)

def Jet (D : List (Frame K n)) (c : K →+* k) (v : Fin n → k) : Prop :=
  ∃ e ∈ D, ∃ p : e.R →+* k, (∀ a, p (algebraMap K e.R a) = c a) ∧
    ∃ (b : k) (w : Fin 3 → k), ∀ i, v i = b * p (e.x i) + ∑ j, w j * p (e.d j i)

def Covered (D : List (Frame K n)) (J : Ideal (Small K n)) : Prop :=
  ∀ (k : Type) [Field k] (c : K →+* k) (v : Fin n → k), v ≠ 0 →
    (Ray D c v ∨ (∃ a b, Ray D c a ∧ Ray D c b ∧ v = a - b) ∨ Jet D c v) → Hits J c v

def Family : Prop := ∀ {K : Type} [Field K] {n : ℕ} (D : List (Frame K n)),
  ∃ J : Ideal (Small K n), Five J ∧ Covered D J

/-- An element locally given by a quotient of the indicated coordinates. -/
def LocalRatio (s : A →+* k) (B : Subring A) (x : A) : Prop :=
  ∃ b ∈ B, s b ≠ 0 ∧ x*b ∈ B

/-- On the torus the base projection already determines the coordinates.
The extra prescribed factor is regular locally in the original coordinates.
No tests on pairs of points, linear forms, finite maps or incidence ideals. -/
def LocalData [Algebra K A] (D : List (Frame K n)) (i₀ : Fin n)
    (Z : Fin n → A) (C' : ℕ → A) (l : ℕ) (T : List A) : Prop :=
  (∀ B : Subring A, (∀ a : K, algebraMap K A a ∈ B) → (∀ j < l, C' j ∈ B) →
    (∀ i, Z i ∈ B) → (∀ x ∈ T, x ∈ B) → ∀ a, a ∈ B) ∧
  ∀ (k : Type) [Field k] (s : A →+* k),
    (s (Z i₀) = 0 ↔ ∃ j < l, s (C' j) = 0) ∧
    (∀ B : Subring A, (∀ a : K, algebraMap K A a ∈ B) → (∀ j < l, C' j ∈ B) →
      ((s (Z i₀) ≠ 0 → ∀ i, LocalRatio s B (Z i)) ∧
       ((∀ i, Z i ∈ B) → ∀ x ∈ T, LocalRatio s B x))) ∧
    (s (Z i₀) = 0 → Ray D (s.comp (algebraMap K A)) (fun i => s (Z i)) ∧
      ∀ δ : A → k, (∀ a b, δ (a+b) = δ a + δ b) →
        (∀ a b, δ (a*b) = s a * δ b + s b * δ a) →
        (∀ a : K, δ (algebraMap K A a) = 0) →
        Jet D (s.comp (algebraMap K A)) (fun i => δ (Z i)))

/-- One simultaneous source model. The denominator is a single arbitrary
linear combination, with no restriction on the rest of any projection. -/
def Supply (α : K) (q : Request) (H : Rows K q) : Prop :=
  ∃ (n : ℕ) (D : List (Frame K n)) (i₀ : Fin n) (Y : Fin n → Laurent α q),
    IsUnit (Y i₀) ∧
    ∃ (F : Type) (_ : Field F) (t : Laurent α q →+* F), Function.Injective t ∧
    ∀ h ∈ H, ∀ z : Laurent α q, (z = Y i₀ ∨ ∃ u, z = lin (scalar α q) Y u) →
      ∀ j < dimQ q + 1, Ideal.Quotient.mk (rel α q) h ≠ 0 → z ≠ 0 → column α q j ≠ 0 →
      ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A)
        (Z : Fin n → A) (C' : ℕ → A) (T : Small K (dimQ q+1) → A) (ι : A →+* F),
        Function.Injective ι ∧ (∀ a, ι (algebraMap K A a) = t (scalar α q a)) ∧
        (∀ i, ι (Z i) * t z = t (Y i)) ∧
        (∀ i < dimQ q+1, ι (C' i) * t (column α q j) = t (column α q i)) ∧
        (∀ g ∈ H, ι (T g) * t (Ideal.Quotient.mk (rel α q) h) =
          t (Ideal.Quotient.mk (rel α q) g)) ∧
        LocalData D i₀ Z C' (dimQ q+1) (H.map T) ∧
        R31Histories70.Crosses K (dimQ q) (R31Histories70.support α q (0,0) C')

def Construction : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {α : K} {σ : K →+* ℂ} {q : Request},
    InputData σ α q → dimQ q = 3 → ∀ H : Rows K q, Supply α q H → Incidence α q H

def Target : Prop := Family ∧ Construction ∧ (Guarded @Supply → Exact)

theorem consumeTarget (t : Target) (h : Guarded @Supply) : Result := consume (t.2.2 h)

namespace Controls
open scoped ENat
abbrev V := Fin 6 → ℚ
abbrev S := Small ℚ 6
def e (i : Fin 6) : V := fun j => if j = i then 1 else 0
def axes : List V := (List.finRange 6).map e
def miss : List V := [e 0,e 1,e 2,e 3,e 4,e 0]
def locus : S := ∏ i : Fin 6, (1 - X i)
def J : Ideal S := Ideal.span {locus}
def point (v : V) := RingHom.ker (MvPolynomial.eval v)

theorem atPoint (v : V) (u : V) :
    form u ∈ point v ↔ lin (RingHom.id ℚ) v u = 0 := by
  rw [point,RingHom.mem_ker]
  simp [R31Seven70.form,lin]

theorem normalizedPoint (v : V) (i : Fin 6) (h : v i = 1) : J ≤ point v := by
  rw [J,Ideal.span_singleton_le_iff_mem,point,RingHom.mem_ker,locus,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])

theorem rankFive : Five J := by
  classical
  have nz : locus ≠ 0 := by
    intro h
    have hh := congrArg (MvPolynomial.eval (0 : V)) h
    simp [locus] at hh
  have bound (P : Ideal S) (hp : P.IsPrime) (le : J ≤ P) :
      Order.coheight (⟨P,hp⟩ : PrimeSpectrum S) ≤ ((5 : ℕ) : ℕ∞) := by
    let x : PrimeSpectrum S := ⟨⊥,inferInstance⟩
    let y : PrimeSpectrum S := ⟨P,hp⟩
    have lt : x < y := by
      apply (PrimeSpectrum.asIdeal_lt_asIdeal x y).mp
      change (⊥ : Ideal S) < P
      exact bot_lt_iff_ne_bot.mpr (fun e => nz (Ideal.mem_bot.mp
        (show locus ∈ (⊥ : Ideal S) from e ▸ le (Ideal.subset_span rfl))))
    have h : Order.coheight x ≤ ((6 : ℕ) : ℕ∞) := by
      apply WithBot.coe_le_coe.mp
      rw [Order.coheight_eq_krullDim_Ici]
      exact (Order.krullDim_le_of_strictMono (fun z : Set.Ici x => z.val)
        (fun _ _ h => h)).trans (R31Dim62.poly_dimension ℚ 6).le
    have step := (Order.coheight_add_one_le lt).trans h
    have finite := (le_trans (self_le_add_right _ _ : Order.coheight y ≤ Order.coheight y + 1)
      step).trans_lt (ENat.natCast_lt_top 6)
    have num := ENat.toNat_le_toNat step (ENat.natCast_lt_top 6).ne
    rw [ENat.toNat_add finite.ne (by simp),ENat.toNat_one,ENat.toNat_natCast] at num
    change Order.coheight y ≤ _
    rw [← ENat.natCast_toNat finite.ne]
    exact_mod_cast (by omega : (Order.coheight y).toNat ≤ 5)
  let rank := fun P : Ideal S => if h : P.IsPrime then
    5 - (Order.coheight (⟨P,h⟩ : PrimeSpectrum S)).toNat else 0
  refine ⟨rank,?_,?_⟩
  · intro P hp le
    refine ⟨?_,by simp [rank,hp]⟩
    by_contra! all
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr (show locus ∈ P from le (Ideal.subset_span rfl))
    have erase (i : Fin 6) : Ideal.Quotient.mk P (X i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (all i)
    simp [locus,erase] at hh
  intro P Q hp hq le lt
  let x : PrimeSpectrum S := ⟨P,hp⟩
  let y : PrimeSpectrum S := ⟨Q,hq⟩
  have xx := bound P hp le
  have yy := bound Q hq (le.trans lt.le)
  have strict := Order.coheight_add_one_le ((PrimeSpectrum.asIdeal_lt_asIdeal x y).mp lt)
  have a := ENat.toNat_le_toNat strict (ne_of_lt (xx.trans_lt (ENat.natCast_lt_top 5)))
  rw [ENat.toNat_add (ne_of_lt (yy.trans_lt (ENat.natCast_lt_top 5))) (by simp)] at a
  have b := ENat.toNat_le_toNat xx (ENat.natCast_lt_top 5).ne
  simp only [rank,dite_eq_left hp,dite_eq_left hq]
  simp only [x,ENat.toNat_one,ENat.toNat_natCast] at a b
  omega

theorem legal : Five J ∧ (∃ P : Ideal S, P.IsPrime ∧ J ≤ P) ∧
    axes.length = 6 ∧ Avoid J axes ∧ R31Seven70.Freeze.Legal := by
  refine ⟨rankFive,⟨point (e 5),RingHom.ker_isPrime _,normalizedPoint _ 5 (by simp [e])⟩,
    by simp [axes],?_,R31Seven70.Apply.legal⟩
  intro P hp le
  obtain ⟨_,bound,_⟩ := rankFive
  obtain ⟨i,out⟩ := (bound P hp le).1
  exact ⟨e i,List.mem_map.mpr ⟨i,by simp,rfl⟩,by simpa [R31Seven70.form,lin,e,apply_ite C,ite_mul] using out⟩

theorem near : (point 0).IsPrime ∧ (∀ i, X i ∈ point 0) ∧
    ¬ Five (point 0) ∧ ∀ U : List V, ¬ Avoid (point 0) U := by
  have hp : (point 0).IsPrime := RingHom.ker_isPrime _
  have all (i) : X i ∈ point 0 := by simp [point,RingHom.mem_ker]
  refine ⟨hp,all,?_,?_⟩
  · rintro ⟨_,bound,_⟩
    obtain ⟨i,hi⟩ := (bound _ hp le_rfl).1
    exact hi (all i)
  intro U av
  obtain ⟨u,_,hu⟩ := av _ hp le_rfl
  exact hu ((atPoint _ _).mpr (by simp [lin]))

theorem lower (U : List V) (av : Avoid J U) : 6 ≤ U.length := by
  let L : V →ₗ[ℚ] (Fin U.length → ℚ) := {
    toFun := fun v j => lin (RingHom.id ℚ) v (U.get j)
    map_add' := by intros; ext; simp [lin,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro a v; ext
      simp [lin,Finset.mul_sum,mul_left_comm] }
  have inj : Function.Injective L := by
    intro x y eq
    by_contra ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    let z := x i - y i
    have nz : z ≠ 0 := sub_ne_zero.mpr hi
    let v : V := fun j => (x j - y j) / z
    have hp : (point v).IsPrime := RingHom.ker_isPrime _
    obtain ⟨u,hu,out⟩ := av _ hp (normalizedPoint v i (div_self nz))
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
    have val : lin (RingHom.id ℚ) x (U.get j) = lin (RingHom.id ℚ) y (U.get j) := congrFun eq j
    apply out
    rw [atPoint]
    simp only [v,lin,← mul_div_assoc,mul_sub,← Finset.sum_div,Finset.sum_sub_distrib,
      show (∑ a, (RingHom.id ℚ) (U.get j a) * x a) = ∑ a, (RingHom.id ℚ) (U.get j a) * y a from val,
      sub_self,zero_div]
  have b := LinearMap.finrank_le_finrank_of_injective inj
  simpa [V,Module.finrank_pi] using b

theorem boundary : (∀ U : List V, U.length < 6 → ¬ Avoid J U) ∧
    miss.length = 6 ∧ ¬ Avoid J miss ∧ Avoid J axes := by
  refine ⟨fun U lt av => (lower U av).not_gt lt,rfl,?_,legal.2.2.2.1⟩
  intro av
  have hp : (point (e 5)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨u,hu,out⟩ := av _ hp (normalizedPoint (e 5) 5 (by simp [e]))
  apply out
  rw [atPoint]
  simp only [miss,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [lin,e,Fin.sum_univ_succ]

theorem cusp :
    (∃ (L : Type) (_ : Field L) (β : L) (u : Bool → Request),
      ∀ c, Actual β (u c) ∧ dimQ (u c) = 3 ∧ readP β (graphP (u c)) = cuspPoly L c ∧
      Prepared β (u c) c ∧
      (pointRows L (u c) c)[3]? =
        some (X 0 * X ⟨min 1 (dimQ (u c)),by omega⟩ * X ⟨min 2 (dimQ (u c)),by omega⟩)) ∧
    R31Plane69Private.Arcs ∧
    (∀ c : Bool, ∀ n : ℕ,
      let h : ℚ := 0
      let l := if c then n+1 else n+2
      let N := fun j : ℕ => [1,h^l * up c h (h^(j+2)),h^(n+2)*(1-h),h^j]
      let P := fun j : ℕ => [h^(n+3),h^(n+2)*h^(j+2),h^(n+2),1]
      N 0 = [1,0,0,1] ∧ N 1 = [1,0,0,0] ∧ N 0 ≠ N 1 ∧
        P 0 = [0,0,0,1] ∧ P 1 = P 0) := by
  obtain ⟨L,fld,β,u,h⟩ := R31PlaneDriver69.examples
  exact ⟨⟨L,fld,β,u,fun c =>
    ⟨(h c).1,(h c).2.1,(h c).2.2.1,(h c).2.2.2.1,rfl⟩⟩,
    R31PlaneDriver69.arcs,fun c n => (R31PlaneDriver69.arcs c n 0).2 rfl⟩
/-- The graph of (u², uv, v²) in affine six-space, with a third free
coordinate transverse to its boundary. The last column vanishes identically
on the boundary. Its derivative in that extra direction is one. -/
abbrev patch : Frame ℚ 7 where
  R := Small ℚ 2
  dim := (R31Dim62.poly_dimension ℚ 2).le
  x := ![1,X 0,X 1,X 0 ^ 2,X 0 * X 1,X 1 ^ 2,0]
  d := ![![0,1,0,2 * X 0,X 1,0,0],![0,0,1,0,X 0,2 * X 1,0],![0,0,0,0,0,0,1]]

def liftAt (a : ℚ) : Fin 7 → ℚ := fun i =>
  MvPolynomial.eval ![a,(0:ℚ)] (patch.x i : Small ℚ 2)
def normal : Fin 7 → ℚ := fun i => if i = 6 then 1 else 0
def flat : List (Fin 7 → ℚ) := (List.finRange 6).map
  fun i => fun j => if j = i.castSucc then (1:ℚ) else 0

theorem patchCases :
    Ray [patch] (RingHom.id ℚ) (liftAt 0) ∧ Ray [patch] (RingHom.id ℚ) (liftAt 1) ∧
    liftAt 0 - liftAt 1 ≠ 0 ∧
    Jet [patch] (RingHom.id ℚ) normal ∧ normal ≠ 0 ∧
    flat.length = 6 ∧ (∀ u ∈ flat, lin (RingHom.id ℚ) normal u = 0) ∧
    (∀ v, Ray [patch] (RingHom.id ℚ) v → v 6 = 0) := by
  have ray (a) : Ray [patch] (RingHom.id ℚ) (liftAt a) := by
    refine ⟨patch,by simp,MvPolynomial.eval ![a,(0:ℚ)],?_,1,fun i => (one_mul _).symm⟩
    intro b
    exact MvPolynomial.eval_C _
  refine ⟨ray 0,ray 1,?_,?_,?_,by simp [flat],?_,?_⟩
  · intro h
    have eq := congrFun h 1
    change MvPolynomial.eval ![(0:ℚ),0] (X 0) - MvPolynomial.eval ![(1:ℚ),0] (X 0) = 0 at eq
    norm_num at eq
  · refine ⟨patch,by simp,MvPolynomial.eval (0 : Fin 2 → ℚ),?_,0,![0,0,1],?_⟩
    · intro b
      exact MvPolynomial.eval_C _
    intro i
    have val : patch.d 2 i = if i = 6 then 1 else 0 := by fin_cases i <;> rfl
    simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,zero_mul,zero_add,one_mul,add_zero]
    change normal i = (MvPolynomial.eval (0 : Fin 2 → ℚ)) (patch.d 2 i)
    rw [val,normal]
    split <;> simp only [map_one,map_zero]
  · intro h
    have eq := congrFun h 6
    norm_num [normal] at eq
  · intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    have h : (6:Fin 7) ≠ i.castSucc := by intro he; have h := congrArg Fin.val he; simp at h; omega
    simp [lin,normal,mul_ite,h]
  rintro v ⟨p,hp,s,_,b,eq⟩
  obtain rfl := List.mem_singleton.mp hp
  rw [eq,show patch.x 6 = 0 from rfl,map_zero,mul_zero]

end Controls
end R31Incidence71
end
