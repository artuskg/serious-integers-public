import R31Arrangement68
import R31ArrangementFreeze68
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Arrangement68
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion)
open R31Centres67
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : R31Query57.Request}
  {H G : Rows K q} {v : Pivot} {f : Solver} {a : State}

theorem repeated : Repeated := by
  unfold Repeated
  intro p r
  let z : ℚ × (ℕ → ℚ) := (1,fun _ => 1)
  have hz : z ∈ locus 3 [p,r] := by
    simp [z,locus,lin,p,r]
  have hp : z ∈ locus 3 [p] := by simp [z,locus,lin,p]
  have ncoord (c : RingP ℚ) (h : c ∈ axes ℚ 3) : locus 3 [p] ≠ locus 3 [c] := by
    intro eq
    have hit : z ∈ locus 3 [c] := eq ▸ hp
    rcases List.mem_cons.mp h with rfl | h
    · simp [z,locus,lin] at hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [z,locus,lin] at hit
  have ne : locus 3 [p] ≠ locus 3 [r] := by
    let b : ℚ × (ℕ → ℚ) := (1,fun i => if i = 0 then 1 else 0)
    have hb : b ∈ locus 3 [p] := by simp [b,locus,lin,p]
    intro eq
    rw [eq] at hb
    norm_num [b,locus,lin,r] at hb
  refine ⟨⟨?_,?_,⟨z,hz⟩,p,by simp,ncoord,r,by simp,ne⟩,?_,?_⟩
  · intro zero
    have ev := congrArg (MvPolynomial.eval (fun _ => (0:ℚ))) zero
    norm_num [p,r] at ev
  · apply List.mem_sublists.mpr
    exact (show [p,r].Sublist [p,p,r] from List.Sublist.cons p (.refl _)).trans
      (List.sublist_append_right _ _)
  · intro e t u v; ring
  intro x y hx hy
  simp [hx,hy]

theorem coordinate : Coordinate := by
  let L := [(X 0 : RingP ℚ), X 0, X 1]
  have sub : L ⊆ axes ℚ 3 := by
    intro p h
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_range.mpr (by decide),rfl⟩)
  refine ⟨by simp,?_,by simp,by simp⟩
  intro A m
  obtain ⟨_,ha,_,p,hp,nc,_⟩ := m
  have h : p ∈ axes ℚ 3 := (List.mem_append.mp ((List.mem_sublists.mp ha).subset hp)).elim id
    (fun h => sub h)
  exact False.elim (nc p h rfl)

def diag (z : ℂ) : RingP ℚ →ₐ[ℚ] ℂ := aeval fun _ => z

theorem realPart (p : RingP ℚ) (small : p.totalDegree ≤ 1) :
    (diag Complex.I p).re = (diag 0 p).re := by
  rw [p.as_sum,map_sum,map_sum,Complex.re_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e he
  have h : (∑ i ∈ e.support, e i) ≤ 1 := (le_totalDegree he).trans small
  have alt : (∑ i ∈ e.support, e i) = 0 ∨ (∑ i ∈ e.support, e i) = 1 := by omega
  simp only [diag,aeval_monomial,Finsupp.prod,Finset.prod_pow_eq_pow_sum]
  rcases alt with a|a <;> simp [a]

theorem noConjugate : NearMiss := by
  rintro ⟨L,eq,deg⟩
  have hi : diag Complex.I L.prod = 0 := by
    rw [← eq]; simp [diag,Complex.I_sq]
  have hz : diag 0 L.prod = 1 := by rw [← eq]; simp [diag]
  have hit (T : List (RingP ℚ)) (h : diag Complex.I T.prod = 0) :
      ∃ p ∈ T, diag Complex.I p = 0 := by
    induction T with
    | nil => simp at h
    | cons p T ih =>
      rw [List.prod_cons,map_mul,mul_eq_zero] at h
      rcases h with hp|ht
      · exact ⟨p,List.mem_cons_self,hp⟩
      obtain ⟨x,hx,a⟩ := ih ht
      exact ⟨x,List.mem_cons_of_mem _ hx,a⟩
  obtain ⟨p,hp,ev⟩ := hit L hi
  have r := realPart p (deg p hp)
  have im : (diag 0 p).im = 0 := by
    clear hp ev r
    induction p using MvPolynomial.induction_on with
    | C a => simp [diag]
    | add x y hx hy => rw [map_add,Complex.add_im,hx,hy,add_zero]
    | mul_X x i _ => simp [diag]
  have e : diag 0 p = 0 := by
    apply Complex.ext
    · exact r.symm.trans (congrArg Complex.re ev)
    exact im
  have zero : diag 0 L.prod = 0 := by
    rw [map_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨p,hp,e⟩)
  exact one_ne_zero (hz.symm.trans zero)

theorem controls : Freeze.Controls := ⟨repeated,coordinate,noConjugate⟩

theorem evidence : Evidence :=
  ⟨prefixLaw,kernelLaw,factorLaw,inverseLaw,separation,lifted,padding,repeated,coordinate,
    noConjugate,ofTail,finalUse⟩

theorem consumer : Freeze.Consumer := finalUse

theorem withTail : Freeze.WithTail := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,bridge,_⟩
  exact bridge

theorem endpoint : Freeze.Endpoint := by
  intro proof tail
  exact consumer (withTail proof tail).2

theorem checkedUse : Remaining → PlaneFallback → Criterion → HighRoots → HighChildren →
    solveSpec → R31ShiftFreeze66.Full := endpoint evidence


end R31Arrangement68
end
