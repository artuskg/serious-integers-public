import R31Incidence71Apply
import R31Resolve71Apply
import R31Bridge71Apply
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Supply72
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 hiding Frame
open R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69
open R31Repair67 (Sq)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
open R31Model69 (Strict scalar column poly)
open R31Seven70
open R31Incidence71 (Frame LocalData LocalRatio Jet Ray Supply Denom)
variable {K F A k : Type} [Field K] [Field F] [CommRing A] [Field k]
  {q : Request} {α : K} {n l : ℕ}

namespace Verbatim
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


end Verbatim

def Target : Prop := Guarded @R31Incidence71.Supply

theorem identical : Guarded @Verbatim.Supply ↔ Target := Iff.rfl

theorem consume (s : Guarded @R31Incidence71.Supply) :
    Guarded @Incidence ∧ Bounded ∧ Need ∧ SurfaceInput ∧ Outside :=
  ⟨R31Incidence71.Apply.original s,R31Incidence71.Apply.outside s⟩

theorem endpoint (s : Guarded @R31Incidence71.Supply)
    (roots : R31Image68.OnRoots @R31Model69.AtModification)
    (children : R31Image68.OnChildren @R31Model69.AtModification)
    (tail : R31Tail69.Supply) (hs : solveSpec) :
    Bounded ∧ Need ∧ SurfaceInput ∧ Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Incidence71.Apply.fullUse s roots children tail hs

theorem strongest (roots : R31Image68.OnRoots @R31Resolve71.Elsewhere)
    (children : R31Image68.OnChildren @R31Resolve71.Elsewhere)
    (s : Guarded @R31Incidence71.Supply) (frames : R31Bridge71.Frames) (hs : solveSpec) :
    Bounded ∧ Need ∧ SurfaceInput ∧ Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Resolve71.Apply.strongest roots children (consume s).1 (R31Bridge71.toBridge frames) hs

/-- The radial summand permits an arbitrary change of lift. This test refers
only to the given coordinate open, before any linear denominator is chosen. -/
def Cone [Algebra K A] (D : List (Frame K n)) (i₀ : Fin n) (Z : Fin n → A) : Prop :=
  ∀ (k : Type) [Field k] (s : A →+* k), s (Z i₀) = 0 →
    ∀ δ : A → k, R31Model69.DerivAt (K := K) s δ → ∀ a b : k,
      Jet D (s.comp (algebraMap K A)) (fun i => a * s (Z i) + b * δ (Z i))

namespace Controls
/-- A live observation with a unit and a nonconstant two-term form in its
own torus algebra. Repeating the variable tests cancellation independently. -/
def Live (α : K) (q : Request) : Prop :=
  ∃ Y : Fin 3 → Laurent α q, IsUnit (Y 0) ∧ Y 0 ≠ Y 1 ∧ Y 1 ≠ 0 ∧
    lin (scalar α q) Y ![1,1,0] = Y 0 + Y 1 ∧
    Denom Y 0 (Y 0 + Y 1) ∧ Y 0 + Y 1 ≠ 0 ∧
    lin (scalar α q) Y ![0,1,-1] = 0 ∧ Denom Y 0 0 ∧
    ¬ (Denom Y 0 (lin (scalar α q) Y ![0,1,-1]) ∧ lin (scalar α q) Y ![0,1,-1] ≠ 0)

theorem slots {σ : K →+* ℂ} (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3) :
    Live α q := by
  let Y : Fin 3 → Laurent α q := ![1,column α q 1,column α q 1]
  obtain ⟨u,_,ux⟩ := R31Histories70.secondary hc 0
  let s := algebraMap (Small K (dimQ q)) (FractionRing (Small K (dimQ q)))
  let i : Fin (dimQ q) := ⟨0,by omega⟩
  have inj : Function.Injective s := IsFractionRing.injective _ _
  have v : u (Y 1) = s (X i) := by
    change u (column α q 1) = _
    rw [ux 1 (by omega)]
    simp only [Equiv.swap_self,Equiv.refl_apply,R31Histories70.affineZero,map_one,div_one]
    exact congrArg s (R31Histories70.affineSucc K i)
  have one : u (Y 0) = 1 := map_one u
  have ne : Y 0 ≠ Y 1 := by
    intro h
    have e : (1 : Small K (dimQ q)) = X i := inj (by rw [map_one,← one,h,v])
    have eq := congrArg (MvPolynomial.eval (0 : Fin (dimQ q) → K)) e
    simp at eq
  have nz : Y 1 ≠ 0 := fun h => (X_ne_zero i : (X i : Small K (dimQ q)) ≠ 0)
    (inj (by rw [← v,h,map_zero,map_zero]))
  have sum : Y 0 + Y 1 ≠ 0 := by
    intro h
    have e : (1 : Small K (dimQ q)) + X i = 0 := inj (by
      rw [map_add,map_one,← one,← v,← map_add,h,map_zero,map_zero])
    have eq := congrArg (MvPolynomial.eval (0 : Fin (dimQ q) → K)) e
    simp at eq
  have ok : lin (scalar α q) Y ![1,1,0] = Y 0 + Y 1 := by simp [lin,Fin.sum_univ_three]
  have cancel : lin (scalar α q) Y ![0,1,-1] = 0 := by simp [lin,Fin.sum_univ_three,Y]; ring
  exact ⟨Y,isUnit_one,ne,nz,ok,Or.inr ⟨_,ok.symm⟩,sum,cancel,Or.inr ⟨_,cancel.symm⟩,
    fun h => h.2 cancel⟩

theorem legal :
    ∃ d : Datum, live d = true ∧ 0 < period56 d ∧
      let a := seedState d 0
      Away a ∧ (¬ ∃ j, j ∈ execute silent (serve service) discriminant a) ∧
      ∃ req : Required silent a, Bad req ∧ dimQ (ask a) = 3 ∧ ¬ Sq req ∧ ¬ SmallBox req ∧
        let o := observed req
        letI := o.fld
        Actual o.α (ask a) ∧ readP o.α (ask a).2.2.2.1.1 ≠ 0 ∧ Live o.α (ask a) := by
  obtain ⟨d,live,per,away,st,req,bad,dim,ns,nb,act,nz⟩ := R31Seven70.Apply.legal
  let o := observed req
  let := o.fld
  let := o.nf
  exact ⟨d,live,per,away,st,req,bad,dim,ns,nb,act,nz,slots o.input.isolated dim⟩

theorem near :
    ∃ Y : Fin 3 → ℚ, IsUnit (Y 0) ∧ Y 1 ≠ 0 ∧ Y 2 ≠ 0 ∧
      (![0,1,-1] : Fin 3 → ℚ) ≠ 0 ∧
      lin (RingHom.id ℚ) Y ![0,1,-1] = 0 ∧
      ¬ ∃ r : ℚ, r * lin (RingHom.id ℚ) Y ![0,1,-1] = Y 0 := by
  refine ⟨![1,2,2],isUnit_one,by norm_num,by norm_num,?_,?_,?_⟩
  · intro e
    have h := congrFun e 1
    norm_num at h
  · norm_num [lin,Fin.sum_univ_three]
  norm_num [lin,Fin.sum_univ_three]

theorem zeroSlots :
    (∃ C' : Fin 2 → ℚ, C' 0 = 0 ∧ C' 1 = 1 ∧
      (∀ i, (C' i / C' 1) * C' 1 = C' i) ∧
      ¬ ∃ b : Fin 2 → ℚ, ∀ i, b i * C' 0 = C' i) ∧
    (∃ H : List ℚ, (0:ℚ) ∈ H ∧ (1:ℚ) ∈ H ∧
      ¬ ∃ T : ℚ → ℚ, ∀ g ∈ H, T g * 0 = g) := by
  refine ⟨⟨![0,1],rfl,rfl,by intro i; simp,?_⟩,⟨[0,1],by simp,by simp,?_⟩⟩
  · rintro ⟨b,h⟩
    have e := h 1
    simp at e
  rintro ⟨T,h⟩
  have e := h 1 (by simp)
  simp at e

theorem cusps :
    ∃ (L : Type) (_ : Field L) (β : L) (u : Bool → Request), ∀ c,
      Actual β (u c) ∧ dimQ (u c) = 3 ∧ readP β (graphP (u c)) = cuspPoly L c ∧
      Prepared β (u c) c ∧ (pointRows L (u c) c).length = 4 :=
  R31PlaneDriver69.examples

/-- On the threefold take [xyz,1,1]. A boundary-only differential
kills xyz. At (0,1,1) the x-direction differentiates xyz to 1. -/
abbrev face (K : Type) [Field K] (full : Bool) : Frame K 3 where
  R := Small K 2
  dim := (R31Dim62.poly_dimension K 2).le
  x := ![0,1,1]
  d := ![![0,0,0],![0,0,0],![if full then 1 else 0,0,0]]

theorem span (c : K →+* k) (a b : k) : Jet [face K true] c ![b,a,a] := by
  refine ⟨face K true,by simp,eval₂Hom c (0 : Fin 2 → k),fun u => eval₂Hom_C _ _ _,
    a,![0,0,b],?_⟩
  intro i
  have x : (face K true).x = (![0,1,1] : Fin 3 → Small K 2) := rfl
  have d : (face K true).d 2 = (![1,0,0] : Fin 3 → Small K 2) := rfl
  rw [x,Fin.sum_univ_three,d]
  fin_cases i <;> simp

abbrev Three (K : Type) [Field K] := Small K 3
def prod3 (K : Type) [Field K] : Three K := X 0 * X 1 * X 2
def orig (K : Type) [Field K] : Fin 3 → Three K := ![prod3 K,1,1]
def base (K : Type) [Field K] : ℕ → Three K := R31Histories70.affineCoord K 3

theorem boundary :
    [face ℚ true].length = 1 ∧
    Ray [face ℚ true] (RingHom.id ℚ) ![0,1,1] ∧
    Jet [face ℚ true] (RingHom.id ℚ) ![1,0,0] ∧
    ¬ Jet [face ℚ false] (RingHom.id ℚ) ![1,0,0] ∧
    MvPolynomial.eval (![0,1,1] : Fin 3 → ℚ) (prod3 ℚ) = 0 ∧
    MvPolynomial.eval (![0,1,1] : Fin 3 → ℚ) (pderiv 0 (prod3 ℚ)) = 1 ∧
    ∃ J : Ideal (Small ℚ 3), Five J ∧ R31Incidence71.Covered [face ℚ true] J ∧
      Hits J (RingHom.id ℚ) ![1,0,0] := by
  refine ⟨rfl,?_,span _ _ _,?_,by simp [prod3],by
    simp [prod3],?_⟩
  · refine ⟨face ℚ true,by simp,MvPolynomial.eval (0 : Fin 2 → ℚ),fun a => eval_C _,1,?_⟩
    intro i
    have x : (face ℚ true).x = (![0,1,1] : Fin 3 → Small ℚ 2) := rfl
    rw [x]
    fin_cases i <;> simp
  · rintro ⟨e,he,p,_,b,w,h⟩
    obtain rfl := List.mem_singleton.mp he
    have eq := h 0
    simp [Fin.sum_univ_three] at eq
  obtain ⟨J,dim,cov⟩ := R31Incidence71.family [face ℚ true]
  refine ⟨J,dim,cov,cov ℚ _ _ ?_ (Or.inr (Or.inr (span _ _ _)))⟩
  intro e
  have eq := congrFun e 0
  simp at eq

theorem graph (K : Type) [Field K] :
    LocalData [face K true] 0 (orig K) (base K) 4 [1,X 0] ∧
    Cone [face K true] 0 (orig K) ∧
    R31Histories70.Crosses K 3 (fun P : Ideal (Three K) => ∃ i < 4, base K i ∈ P) := by
  classical
  have gen (B : Subring (Three K)) (sc : ∀ a : K, algebraMap K (Three K) a ∈ B)
      (col : ∀ i < 4, base K i ∈ B) (x : Three K) : x ∈ B := by
    have vars (i : Fin 3) : (X i : Three K) ∈ B := by
      simpa only [base,R31Histories70.affineSucc] using col (i.val+1) (Nat.succ_lt_succ i.isLt)
    induction x using MvPolynomial.induction_on with
    | C a => exact sc a
    | add _ _ h g => exact B.add_mem h g
    | mul_X _ i h => exact B.mul_mem h (vars i)
  have cone : Cone [face K true] 0 (orig K) := by
    intro k fld s z δ d a b
    have one : δ 1 = 0 := by simpa using d.1 1
    have eq : (fun i => a * s (orig K i) + b * δ (orig K i)) = ![b * δ (orig K 0),a,a] := by
      funext i
      fin_cases i
      · change a * s (orig K 0) + _ = _
        rw [z,mul_zero,zero_add]
        rfl
      · simp [orig,one]
      simp [orig,one]
    rw [eq]
    exact span _ _ _
  refine ⟨⟨fun B sc col _ _ => gen B sc col,?_⟩,cone,⟨inferInstance,?_⟩⟩
  · intro k fld s
    refine ⟨?_,?_,?_⟩
    · change s (X 0 * X 1 * X 2) = 0 ↔ _
      rw [map_mul,map_mul,mul_eq_zero,mul_eq_zero]
      constructor
      · rintro ((h|h)|h)
        · exact ⟨1,by decide,h⟩
        · exact ⟨2,by decide,h⟩
        exact ⟨3,by decide,h⟩
      rintro ⟨i,hi,h⟩
      interval_cases i
      · exact (one_ne_zero ((map_one s).symm.trans h)).elim
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      exact Or.inr h
    · intro B sc col
      have all (x) : LocalRatio s B x :=
        ⟨1,B.one_mem,by simp,gen B sc col _⟩
      exact ⟨fun _ i => all _,fun _ x _ => all _⟩
    intro z
    constructor
    · let c := s.comp (algebraMap K (Three K))
      refine ⟨face K true,by simp,eval₂Hom c (0 : Fin 2 → k),fun u => eval₂Hom_C _ _ _,1,?_⟩
      intro i
      have x : (face K true).x = (![0,1,1] : Fin 3 → Small K 2) := rfl
      rw [x]
      fin_cases i
      · change s (orig K 0) = _
        simp [z]
      · simp [orig]
      simp [orig]
    intro δ add mul co
    simpa using cone k s z δ ⟨co,add,mul⟩ 0 1
  intro k fld s _
  let I := Finset.univ.filter fun i : Fin 3 => s (X i) = 0
  refine ⟨X,I,R31Histories70.affineParameters (AlgEquiv.refl (R := K) (A₁ := Three K)) s,?_,?_⟩
  · intro i hi
    refine ⟨(Finset.mem_filter.mp hi).2,?_⟩
    intro a b h
    rcases (X_prime (R := K) (i := i)).dvd_or_dvd h with h|h
    · exact Or.inl ⟨1,by simp,by simpa using h⟩
    exact Or.inr ⟨1,by simp,by simpa using h⟩
  intro P hp le
  constructor
  · rintro ⟨i,hi,h⟩
    cases i with
    | zero => exact ((P.ne_top_iff_one.mp hp.ne_top) (show 1 ∈ P from h)).elim
    | succ i =>
      let j : Fin 3 := ⟨i,by omega⟩
      have hj : X j ∈ P := by
        change R31Histories70.affineCoord K 3 (j.val+1) ∈ P at h
        rwa [R31Histories70.affineSucc] at h
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le hj⟩,hj⟩
  rintro ⟨i,_,h⟩
  exact ⟨i.val+1,Nat.succ_lt_succ i.isLt,by simpa only [base,R31Histories70.affineSucc] using h⟩

end Controls
end R31Supply72
end
