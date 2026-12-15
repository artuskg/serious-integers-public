import DirectArrow_Tier1_SkolemPositivity_Row31_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num


variable {P : Solvers.Problem} {p : Patch P.π} {α : P.K}

/-- Keep the geometry and counting model, select one nonempty patch
and specialize the solver degree to one. -/
def single (P : Solvers.Problem) (p : Patch P.π) (h : p ∈ P.patches)
    (hp : (p.U : Set P.X).Nonempty) : Solvers.Problem :=
  { P with
    patches := [p]
    iso_over := fun q hq => P.iso_over q ((List.mem_singleton.mp hq).symm ▸ h)
    nonempty := ⟨p, List.mem_singleton_self _,hp⟩
    b := 1
    degree_pos := le_rfl }

/-- Destructure a singleton encoding. No uniform choice of codes from
unencoded geometric objects occurs in the program. -/
theorem request_of_encoded {u : Input} (h : P.Encoded α u) (hp : P.patches = [p])
    (hb : P.b = 1) : ∃ q : Request, requestCode q = u ∧ Realization q P α p := by
  obtain ⟨⟨a,l⟩,b,r⟩ := u
  have he : b = 1 := h.2.1.trans hb
  subst b
  have hl : l.length = 1 := by
    have hl := h.2.2.2.length_eq
    rw [hp] at hl
    exact hl.symm
  obtain ⟨item,rfl⟩ := List.length_eq_one_iff.mp hl
  exact ⟨(a,item,r),rfl,(encoded_iff _ _ _ p hp).mp h⟩

/-- The once-only specialization of the frozen coverage theorem. -/
theorem fixed_request (h : p ∈ P.patches) (hp : (p.U : Set P.X).Nonempty) :
    ∃ (q : Request) (α : P.K), Realization q (single P p h hp) α p := by
  obtain ⟨a,u,hu⟩ := Solvers.coverage (single P p h hp)
  obtain ⟨q,_,hq⟩ := request_of_encoded (P := single P p h hp) (p := p) hu rfl rfl
  exact ⟨q,a,hq⟩

def tune (P : Solvers.Problem) (e : RatCode) (he : 0 < e.val) : Solvers.Problem :=
  { P with ε := e.val, eps_pos := he }

def retune (q : Request) (e : RatCode) : Request := (q.1,q.2.1,e)

theorem retune_realized {q : Request} (h : Realization q P α p) {e : RatCode}
    (he : 0 < e.val) : Realization (retune q e) (tune P e he) α p :=
  ⟨h.1,h.2.1,h.2.2.1,rfl,h.2.2.2.2⟩

theorem retune_comp : Computable₂ retune :=
  ((Computable.fst.comp Computable.fst).pair
    ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)).to₂

/-- An infinite datum-indexed family of tolerances on any one fixed patch. -/
theorem ask_fixed (h : p ∈ P.patches) (hp : (p.U : Set P.X).Nonempty)
    (e : ℕ → RatCode) (hc : Computable e) (he : ∀ n, 0 < (e n).val) :
    ∃ ask : ℕ →. Request, Partrec ask ∧
      ∃ a : P.K, ∀ n, ∃ q ∈ ask n, Realization q (tune (single P p h hp) (e n) (he n)) a p := by
  obtain ⟨q,a,hq⟩ := fixed_request h hp
  exact ⟨fun n => Part.some (retune q (e n)),
    (retune_comp.comp (Computable.const q) hc).partrec,a,
    fun n => ⟨_,Part.mem_some _,retune_realized hq (he n)⟩⟩

/-- The actual complement in X lies in the patch. In particular a lift
cannot be silently omitted in the strict comparison. -/
theorem unique_lift (hp : P.patches = [p]) {h : Poly} (x : AlgPt P.π)
    (hx : supp x.val ∉ P.exception α p h) :
    ∃! y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x.val := by
  have hu : supp x.val ∈ (p.outside α h : Set P.X) := Set.notMem_compl_iff.mp hx
  have hi := P.iso_over p (by rw [hp]; exact List.mem_singleton_self _)
  obtain ⟨y,hy,huniq⟩ := existsUnique_lift hi (⟨x.val⟩ : P.X.pt (AlgebraicClosure P.K)) hu.1
  exact ⟨y,congrArg Scheme.pt.hom hy,fun z hz => huniq z (Scheme.pt.ext hz)⟩

theorem correct_iff {q : Request} (hq : Realization q P α p) (h : Poly) (C : ℤ) :
    P.Correct (P.exception α p h) C ↔ ¬ Excess P (P.exception α p h) C := by
  refine ⟨no_excess,fun hn x hx hd F hf => ?_⟩
  have hl := unique_lift hq.1 x hx
  refine ⟨hl,fun y hy => le_of_not_gt fun hlt => hn ⟨x,hx,hd,F,hf.trans_eq hq.2.1,?_⟩⟩
  intro z hz
  rw [hl.unique hz hy]
  exact hlt

end Row31.Ladder
end
