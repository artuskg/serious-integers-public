import R31Histories70
import R31HistoryFreeze70
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Histories70
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Image68 R31Model69

namespace Checks
variable {K A F k : Type} [Field K] [CommRing A] [Field F] [Field k] {d : ℕ}

/-- At d independent coordinate divisors no further component through the point
can have a prime which avoids all of the coordinates. -/
theorem crowded [Algebra K A] {Z : Ideal A → Prop} (ρ : A →+* k) (sur : Function.Surjective ρ)
    (y : Fin d → A) (van : ∀ i, ρ (y i) = 0) (pr : ∀ i, Prime (y i))
    (sep : ∀ i j, i ≠ j → ¬ y i ∣ y j)
    (axes : ∀ i, Z (Ideal.span {y i})) (P : Ideal A) [hp : P.IsPrime]
    (le : P ≤ RingHom.ker ρ) (miss : ∀ i, y i ∉ P) (other : Z P) :
    ¬ Crosses K d Z := by
  intro h
  obtain ⟨x,I,hx,_,cover⟩ := h.2 k ρ sur
  have hit (i) : ∃ l : Fin d, y i ∣ x l := by
    let J := Ideal.span {y i}
    have primeJ : J.IsPrime := (Ideal.span_singleton_prime (pr i).ne_zero).mpr (pr i)
    obtain ⟨l,_,hl⟩ := (cover J ((Ideal.span_singleton_le_iff_mem _).mpr (van i))).mp (axes i)
    exact ⟨l,Ideal.mem_span_singleton.mp hl⟩
  choose b hb using hit
  have nz (i a) (eq : x (b i) = y i * a) : ρ a ≠ 0 := by
    obtain ⟨δ,hd,test⟩ := hx.1 (b i)
    have one := test (b i)
    intro z
    rw [ite_eq_left rfl,eq,hd.2.2,van,z,zero_smul,zero_smul,zero_add] at one
    exact zero_ne_one one
  have inj : Function.Injective b := by
    intro i j e
    by_contra hne
    obtain ⟨a,eq⟩ := hb i
    have dv := hb j
    rw [← e,eq] at dv
    obtain ⟨u,hu⟩ := ((pr j).dvd_or_dvd dv).resolve_left (sep j i (Ne.symm hne))
    exact nz i a eq (by rw [hu,map_mul,van,zero_mul])
  obtain ⟨l,_,hl⟩ := (cover P le).mp other
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj l
  obtain ⟨a,eq⟩ := hb i
  rw [eq] at hl
  exact nz i a eq (le ((hp.mem_or_mem hl).resolve_left (miss i)))

/-- The archived unsplit word, with the field code set to isolate the chosen scalar. -/
def cornerQ (c : FieldCode) : Request := ((sampleQ.1.1,c,sampleQ.1.2.2),[],4,(sampleWord,atom 1),0)
def trace4 (i : Fin 4) : Polynomial ℚ :=
  ![Polynomial.X - Polynomial.X^2,Polynomial.X,-Polynomial.X,-Polynomial.X^2] i

theorem cornerGraph (c : FieldCode) :
    readP (0:ℚ) (graphHom (cornerQ c) (0,4)) =
    (X 1-X 0)^2 + X 0*(X 2+X 3+X 4) := by
  change readP (0:ℚ) ((sampleWord ++ atom 3).map fun t =>
    ((List.replicate (2 - t.1.length) 0 ++ t.1.map (fun i => i+1)).map
      (fun j => 0 * (4+1) + j),t.2)) = _
  simp [sampleWord,atom,R31Atlas59.readP,word_eval,Coeff.eval]
  rw [map_ofNat]
  ring

theorem cornerFailure [Algebra ℚ A] (c : FieldCode) (hc : Isolates c 0)
    (g : Small ℚ 4 ≃ₐ[ℚ] A) (U : ℕ → A)
    (ge : ∀ i < 5, g (affineCoord ℚ 4 i) = U (Equiv.swap 0 4 i)) :
    ¬ Crosses ℚ 4 (support (0:ℚ) (cornerQ c) (0,4) U) := by
  let q := cornerQ c
  let v : Pivot := (0,4)
  let π : RingP ℚ →+* A := eval₂Hom (algebraMap ℚ A) (fun i => U (i % 5))
  have iso : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [map_zero]; exact hc
  have law (P : Ideal A) [hp : P.IsPrime] :
      support (0:ℚ) q v U P ↔ π (readP (0:ℚ) (boundary q v)) ∈ P :=
    (true_support iso v (P.comap π) inferInstance).symm
  let y := fun i : Fin 4 => g (X i)
  let back := g.symm.toRingEquiv.toRingHom
  let ρ := (MvPolynomial.eval (fun _ : Fin 4 => (0:ℚ))).comp back
  let τ := (aeval trace4).toRingHom.comp back
  have ry (i) : ρ (y i) = 0 := by simp [ρ,back,y]
  have ty (i) : τ (y i) = trace4 i := by simp [τ,back,y]
  have onto : Function.Surjective ρ := fun a => ⟨g (C a),by simp [ρ,back]⟩
  have one : U 4 = 1 := by simpa [affineZero] using (ge 0 (by decide)).symm
  have u0 : U 0 = y 3 := by simpa [y,affineCoord] using (ge 4 (by decide)).symm
  have u1 : U 1 = y 0 := by simpa [y,affineCoord,Equiv.swap_apply_def] using (ge 1 (by decide)).symm
  have u2 : U 2 = y 1 := by simpa [y,affineCoord,Equiv.swap_apply_def] using (ge 2 (by decide)).symm
  have u3 : U 3 = y 2 := by simpa [y,affineCoord,Equiv.swap_apply_def] using (ge 3 (by decide)).symm
  have primeY (i) : Prime (y i) := (MulEquiv.prime_iff g).mpr X_prime
  have sep (i j : Fin 4) (ne : i ≠ j) : ¬ y i ∣ y j := by
    let ev := (MvPolynomial.eval (fun t => if t = i then (0:ℚ) else 1)).comp back
    rintro ⟨a,eq⟩
    have h := congrArg ev eq
    simp [ev,back,y,Ne.symm ne] at h
  have axes (i) : support (0:ℚ) q v U (Ideal.span {y i}) := by
    let J := Ideal.span {y i}
    have p : J.IsPrime := (Ideal.span_singleton_prime (primeY i).ne_zero).mpr (primeY i)
    apply (law J).mpr
    rw [boundary,read_mul iso,map_mul,rowProduct iso]
    apply J.mul_mem_right
    apply (primeProduct J _).mpr
    refine ⟨y i,List.mem_map.mpr ?_,Ideal.subset_span rfl⟩
    change ∃ j ∈ List.range 5, π (X (0 * (4+1) + j)) = y i
    fin_cases i
    · exact ⟨1,by decide,by simpa [π] using u1⟩
    · exact ⟨2,by decide,by simpa [π] using u2⟩
    · exact ⟨3,by decide,by simpa [π] using u3⟩
    exact ⟨0,by decide,by simpa [π] using u0⟩
  have pτ : (RingHom.ker τ).IsPrime := RingHom.ker_isPrime τ
  apply crowded ρ onto y ry primeY sep axes (RingHom.ker τ)
  · have eq : (Polynomial.evalRingHom (0:ℚ)).comp τ = ρ := by
      have h : (Polynomial.evalRingHom (0:ℚ)).comp (aeval trace4).toRingHom =
          MvPolynomial.eval (fun _ : Fin 4 => (0:ℚ)) := by
        apply MvPolynomial.ringHom_ext
        · intro b; simp
        intro l
        fin_cases l <;> simp [trace4]
      exact congrArg (fun f => f.comp back) h
    intro a ha
    rw [RingHom.mem_ker,← eq,RingHom.comp_apply,RingHom.mem_ker.mp ha,map_zero]
  · intro i hi
    have h := congrArg (Polynomial.eval (2:ℚ)) (RingHom.mem_ker.mp hi)
    rw [ty] at h
    fin_cases i <;> norm_num [trace4] at h
  apply (law _).mpr
  rw [boundary,read_mul iso,map_mul]
  apply Ideal.mul_mem_left
  change τ (π (readP (0:ℚ) (graphHom (cornerQ c) (0,4)))) = 0
  rw [cornerGraph]
  simp only [map_add,map_mul,map_sub,map_pow]
  have val (i) (hi : i < 5) : π (X i) = U i := by simp [π,Nat.mod_eq_of_lt hi]
  rw [val 1 (by decide),val 0 (by decide),val 2 (by decide),val 3 (by decide),val 4 (by decide),
      u0,u1,u2,u3,one,ty,ty,ty,ty,map_one]
  simp [trace4]

def Obstruction : Prop :=
  ∃ q : Request, dimQ q = 4 ∧ R31Centres67.Actual (0:ℚ) q ∧
    R31Faces66.Singular (readP (0:ℚ) (graphP q)) ∧ ¬ R31Centres67.Arrangement (0:ℚ) q ∧
    IsDomain (Laurent (0:ℚ) q) ∧
    ∀ (F : Type) [Field F] (t : Laurent (0:ℚ) q →+* F), Function.Injective t →
      ¬ ChartTest t 1 (fun _ => 1) (0,4)

theorem obstruction : Obstruction := by
  obtain ⟨c,hc⟩ := isolate (show IsAlgebraic ℤ (0:ℂ) from (isIntegral_zero : IsIntegral ℤ (0:ℂ)).isAlgebraic)
  let q := cornerQ c
  have iso : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [map_zero];exact hc
  have good : R31Query57.Good 2 sampleWord := by simp [R31Query57.Good,sampleWord]
  have ac : R31Centres67.Actual (0:ℚ) q :=
    ⟨by change 3 ≤ 4; decide,by change 1 ≤ 2; decide,R31Resolve60.true_degree _ _,
     by rw [graphP,shiftP,read_append,read_atom],R31Atlas59.transverse _ _ good,good⟩
  have eq : readP (0:ℚ) (graphP q) = testBase + X 3 := by
    change readP _ (sampleWord ++ atom 3) = _
    rw [read_append,Control.word,read_atom]
  have ns : ¬ R31Centres67.Arrangement (0:ℚ) q := by
    rintro ⟨L,hL,h⟩
    exact Control.noLines ⟨L,Control.word.symm.trans hL,fun p hp => (h p hp).1⟩
  refine ⟨q,rfl,ac,eq.symm ▸ Control.face,ns,domain iso,?_⟩
  intro F field t inj
  let alg : Algebra ℚ F := (t.comp (scalar (0:ℚ) q)).toAlgebra
  obtain ⟨g,ge⟩ := chartCoordinates iso t inj (fun _ => rfl) (0,4) (show 4 < 5 by decide)
  exact cornerFailure c hc g _ ge



section Diagonal
/-- Replace a coordinate by the negative diagonal. This operation is involutive. -/
theorem exchange (K : Type) [Field K] {d : ℕ} (i : Fin d) :
    ∃ e : Small K d ≃ₐ[K] Small K d,
      e (X i) = -(1 + ∑ j : Fin d, X j) ∧ ∀ j, j ≠ i → e (X j) = X j := by
  let S : Small K d := ∑ j : Fin d, X j
  let e : Small K d →ₐ[K] Small K d := aeval fun j => if j = i then -(1+S) else X j
  have ei : e (X i) = -(1+S) := by simp [e]
  have ej (j) (ne : j ≠ i) : e (X j) = X j := by simp [e,ne]
  have invol : e.comp e = AlgHom.id K (Small K d) := by
    apply MvPolynomial.algHom_ext
    intro j
    change e (e (X j)) = X j
    by_cases h : j = i
    · subst j
      let T : Small K d := ∑ j ∈ Finset.univ.erase i, X j
      have eq : T + X i = S := Finset.sum_erase_add _ _ (Finset.mem_univ _)
      have et : e T = T := by
        unfold T
        rw [map_sum]
        exact Finset.sum_congr rfl fun l hl => ej _ (Finset.mem_erase.mp hl).1
      rw [ei,map_neg,map_add,map_one,← eq,map_add,et,ei,← eq]
      ring
    rw [ej _ h,ej _ h]
  exact ⟨AlgEquiv.ofAlgHom e e invol invol,ei,ej⟩

theorem diagonalCrosses [Algebra K A] {Z : Ideal A → Prop} (g : Small K d ≃ₐ[K] A)
    (eq : ∀ (P : Ideal A) [P.IsPrime],
      Z P ↔ (∃ i : Fin d, g (X i) ∈ P) ∨ 1 + ∑ i : Fin d, g (X i) ∈ P) :
    Crosses K d Z := by
  classical
  refine ⟨Algebra.FormallySmooth.of_equiv g,?_⟩
  intro k fld ρ _
  let L := 1 + ∑ i : Fin d, g (X i)
  have adapted : ∃ f : Small K d ≃ₐ[K] A, ∀ (P : Ideal A) [P.IsPrime], P ≤ RingHom.ker ρ →
      (Z P ↔ ∃ j : Fin d, f (X j) ∈ P) := by
    by_cases h : ρ L = 0
    · have nonzero : ∃ i : Fin d, ρ (g (X i)) ≠ 0 := by
        by_contra! hz
        simp [L,hz] at h
      obtain ⟨i,ni⟩ := nonzero
      obtain ⟨e,ei,ej⟩ := exchange K i
      let f := e.trans g
      have fi : f (X i) = -L := by
        change g (e (X i)) = _
        rw [ei,map_neg,map_add,map_one,map_sum]
      have fj (j) (ne : j ≠ i) : f (X j) = g (X j) := congrArg g (ej j ne)
      refine ⟨f,?_⟩
      intro P hp le
      rw [eq]
      constructor
      · rintro (⟨j,hj⟩|hl)
        · have ne : j ≠ i := fun hji => ni (le (hji ▸ hj))
          exact ⟨j,by rw [fj j ne];exact hj⟩
        exact ⟨i,by rw [fi];exact P.neg_mem hl⟩
      rintro ⟨j,hj⟩
      by_cases he : j = i
      · rw [he,fi] at hj
        exact Or.inr (neg_mem_iff.mp hj)
      rw [fj j he] at hj
      exact Or.inl ⟨j,hj⟩
    refine ⟨g,?_⟩
    intro P hp le
    exact (eq P).trans (or_iff_left fun hL => h (le hL))
  obtain ⟨f,ef⟩ := adapted
  let I := Finset.univ.filter fun i => ρ (f (X i)) = 0
  refine ⟨fun i => f (X i),I,affineParameters f ρ,?_,?_⟩
  · intro i hi
    have pr : Prime (f (X i)) := (MulEquiv.prime_iff f).mpr X_prime
    refine ⟨(Finset.mem_filter.mp hi).2,?_⟩
    intro a b hab
    rcases pr.dvd_or_dvd hab with ha|hb
    · exact Or.inl ⟨1,by simp,by simpa using ha⟩
    exact Or.inr ⟨1,by simp,by simpa using hb⟩
  intro P hp le
  rw [ef P le]
  exact ⟨fun ⟨i,hi⟩ => ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le hi⟩,hi⟩,
    fun ⟨i,_,hi⟩ => ⟨i,hi⟩⟩

def Diagonal (α : K) (q : Request) : Prop :=
  ∀ v, readP α (graphHom q v) = ∑ i : Fin (dimQ q+1), X (slot q (v.1,i.val))

theorem diagonalTest {α : K} {σ : K →+* ℂ} {q : Request}
    (hc : Isolates (fieldQ q) (σ α)) (diag : Diagonal α q)
    (v : Pivot) (hj : v.2 < dimQ q+1)
    (t : Laurent α q →+* F) (inj : Function.Injective t) :
    ChartTest t 1 (fun _ => 1) v := by
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  let e := pairMap t 1 (fun _ => 1) v
  let c := fun i => e.rangeRestrict (colVar K 1 (dimQ q+1) i)
  obtain ⟨g,ge⟩ := chartCoordinates hc t inj (fun _ => rfl) v hj
  let π : RingP K →+* e.range := eval₂Hom (algebraMap K e.range) (fun i => c (i % (dimQ q+1)))
  let p := Equiv.swap (0 : Fin (dimQ q+1)) ⟨v.2,hj⟩
  have val (i : Fin (dimQ q+1)) :
      π (X (slot q (v.1,(p i).val))) = g (affineCoord K (dimQ q) i.val) := by
    have perm : (p i).val = Equiv.swap 0 v.2 i.val := by
      by_cases h : i = 0
      · subst i;simp [p]
      by_cases e : i = ⟨v.2,hj⟩
      · subst i;simp [p]
      unfold p
      rw [Equiv.swap_apply_of_ne_of_ne h e,
        Equiv.swap_apply_of_ne_of_ne (show i.val ≠ 0 from fun a => h (Fin.ext a))
          (show i.val ≠ v.2 from fun a => e (Fin.ext a))]
    have col : π (X (slot q (v.1,(p i).val))) = c (p i).val := by
      simp [π,slot,Nat.mod_eq_of_lt (p i).isLt]
    rw [col,perm]
    exact (ge i i.isLt).symm
  change Crosses K (dimQ q) (support α q v c)
  apply diagonalCrosses g
  intro P hp
  have law : support α q v c P ↔ π (readP α (boundary q v)) ∈ P :=
    (true_support hc v (P.comap π) inferInstance).symm
  rw [law,boundary,read_mul hc,map_mul,Ideal.IsPrime.mul_mem_iff_mem_or_mem hp,
    rowProduct hc,primeProduct,diag,map_sum]
  apply or_congr
  · constructor
    · rintro ⟨a,ha,mem⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,hi⟩ := p.surjective ⟨j,List.mem_range.mp hj⟩
      have h : g (affineCoord K (dimQ q) i.val) ∈ P := by rw [← val,hi]; exact mem
      cases i using Fin.cases with
      | zero =>
        rw [Fin.val_zero,affineZero,map_one] at h
        exact ((P.ne_top_iff_one.mp hp.ne_top) h).elim
      | succ i =>
        rw [Fin.val_succ,affineSucc] at h
        exact ⟨i,h⟩
    rintro ⟨i,hi⟩
    refine ⟨g (X i),List.mem_map.mpr ⟨(p i.succ).val,List.mem_range.mpr (p _).isLt,?_⟩,hi⟩
    rw [val,Fin.val_succ,affineSucc]
  rw [← Equiv.sum_comp p (fun i : Fin (dimQ q+1) => π (X (slot q (v.1,i.val)))),Fin.sum_univ_succ]
  simp only [val,Fin.val_zero,Fin.val_succ,affineZero,affineSucc,map_one]

def diagonalQ (c : FieldCode) (d : ℕ) : Request :=
  ((cornerQ c).1,[],d+1,(([],[(1,1)]) :: (List.range d).map (fun i => ([i],[(1,1)])),atom 1),0)

theorem diagonalRead (c : FieldCode) (d : ℕ) (α : K) : Diagonal α (diagonalQ c d) := by
  let q := diagonalQ c d
  let w : ℕ → Words × Coeff := fun i => ([i],[(1,1)])
  have shape : graphP q = ([],[(1,1)]) :: (List.range (d+1)).map w := by
    rw [List.range_succ,List.map_append]
    rfl
  have deg : degreeP (graphP q) = 1 := by
    have aux (l : List ℕ) (h : l ≠ []) : degreeP (l.map w) = 1 := by
      induction l with
      | nil => contradiction
      | cons i l ih =>
        change max 1 (degreeP (l.map w)) = 1
        by_cases e : l = []
        · subst l;rfl
        rw [ih e,max_self]
    rw [shape]
    change max 0 (degreeP ((List.range (d+1)).map w)) = 1
    rw [aux _ (by simp),max_eq_right (by decide : 0 ≤ 1)]
  intro v
  change readP α (graphHom q v) = _
  rw [graphHom,deg,shape]
  change _ = ∑ i : Fin (d+1+1), X (slot q (v.1,i.val))
  rw [Fin.sum_univ_succ]
  simp [w,R31Atlas59.readP,word_eval,Coeff.eval,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range,← Fin.sum_univ_eq_sum_range]

theorem diagonalFamily (c : FieldCode) (d : ℕ) (α : K) (σ : K →+* ℂ)
    (hc : Isolates c (σ α)) :
    Resolved α (diagonalQ c d) ∧ Modification α (diagonalQ c d) := by
  let q := diagonalQ c d
  have iso : Isolates (fieldQ q) (σ α) := hc
  have res : Resolved α q := by
    refine ⟨1,fun _ => 1,?_,?_⟩
    · intro M hm
      exact ⟨0,by decide,M.ne_top_iff_one.mp hm.ne_top⟩
    intro dom v _ hj _
    exact diagonalTest iso (diagonalRead c d α) v hj _ (IsFractionRing.injective _ _)
  have fit : Fits (dimQ q) (graphP q) := by
    change Fits (d+1) ((([],[(1,1)]) :: (List.range d).map
      (fun i => ([i],[(1,1)]))) ++ atom d)
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · rcases List.mem_cons.mp h with rfl|h
      · simp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp hi
      simp [this.le]
    rw [atom,List.mem_singleton] at h
    subst a
    simp
  exact ⟨res,construct iso fit res⟩
end Diagonal


section Descent
open R31Model69.Tests

/-- The doubled nonrational component passes the new scalar test over its actual residue. -/
theorem doubled : Crosses ℚ 1 (fun P : Ideal S => quad^2 ∈ P) := by
  refine ⟨inferInstance,?_⟩
  intro k fld ρ _
  by_cases z : ρ quad = 0
  · have nx : ρ (X 0) ≠ 0 := by
      intro h
      rw [quad,map_add,map_pow,map_one,h] at z
      simp at z
    have two : (2:k) ≠ 0 := by
      have e := (map_ne_zero_iff (ρ.comp C) (ρ.comp C).injective).mpr (show (2:ℚ) ≠ 0 by norm_num)
      simpa only [map_ofNat] using e
    let u := slope ρ quad 0
    have nu : u ≠ 0 := by simpa [u,Tests.slope,quad,pow_two,two_mul] using mul_ne_zero two nx
    refine ⟨fun _ => quad,Finset.univ,⟨?_,?_⟩,?_,?_⟩
    · intro i
      let D := fun p => slope ρ p 0 / u
      have der := (lineCotangent ρ).1
      refine ⟨D,⟨?_,?_,?_⟩,?_⟩
      · intro a
        simp [D,Tests.slope]
      · intro a b
        simp [D,der.2.1,add_div]
      · intro a b
        simp only [D,der.2.2,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      intro j
      rw [ite_eq_left (Subsingleton.elim i j)]
      exact div_self nu
    · intro δ der hz a
      obtain ⟨L,eq⟩ := (lineCotangent ρ).2.2 k δ der
      have scale : slope ρ a = (slope ρ a 0 / u) • slope ρ quad := by
        funext i
        obtain rfl := Subsingleton.elim i (0 : Fin 1)
        exact (div_mul_cancel₀ _ nu).symm
      rw [← eq,scale,L.map_smul,eq,hz 0,smul_zero]
    · intro i _
      refine ⟨z,?_⟩
      intro a b h
      rcases quadPrime.dvd_or_dvd h with h|h
      · exact Or.inl ⟨1,by simp,by simpa using h⟩
      exact Or.inr ⟨1,by simp,by simpa using h⟩
    intro P hp _
    exact ⟨fun h => ⟨0,Finset.mem_univ _,hp.mem_of_pow_mem 2 h⟩,by
      rintro ⟨_,_,h⟩;rw [pow_two];exact P.mul_mem_left _ h⟩
  refine ⟨fun i => X i,∅,affineParameters (K := ℚ) (AlgEquiv.ofAlgHom (AlgHom.id ℚ S) (AlgHom.id ℚ S) rfl rfl) ρ,by simp,?_⟩
  intro P hp le
  have miss : quad^2 ∉ P := fun h => z (le (hp.mem_of_pow_mem 2 h))
  simp [miss]

/-- A prime downstairs obtained as the kernel of one complex line.
It has no parameter with nonzero rational linear part at the origin. -/
def lineMap : P →+* Polynomial ℂ :=
  eval₂Hom (algebraMap ℚ (Polynomial ℂ))
    (fun i => Polynomial.C (if i = 0 then Complex.I else 1) * Polynomial.X)

theorem lineOrigin (p : P) : (lineMap p).coeff 0 = (atOrigin p : ℂ) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineMap,atOrigin]
  | add a b ha hb => simp [ha,hb]
  | mul_X p i _ => simp [lineMap,atOrigin]

theorem lineLinear (p : P) :
    (lineMap p).coeff 1 =
      (atOrigin (pderiv 0 p) : ℂ) * Complex.I + (atOrigin (pderiv 1 p) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineMap]
  | add a b ha hb =>
    rw [map_add,Polynomial.coeff_add,ha,hb]
    simp only [map_add,Rat.cast_add]
    ring
  | mul_X p i _ =>
    have xi : lineMap (X i) =
        Polynomial.C (if i = 0 then Complex.I else 1) * Polynomial.X := by simp [lineMap]
    rw [map_mul,xi,← mul_assoc,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,lineOrigin]
    fin_cases i <;> simp [atOrigin,pderiv_X_of_ne (show (1:Fin 2) ≠ 0 by decide),
      pderiv_X_of_ne (show (0:Fin 2) ≠ 1 by decide)]

theorem conjugateFails : ¬ Crosses ℚ 2 (fun J : Ideal P => cone ∈ J) := by
  intro h
  have sur : Function.Surjective atOrigin := fun a => ⟨C a,by simp [atOrigin]⟩
  obtain ⟨x,I,hx,_,cover⟩ := h.2 ℚ atOrigin sur
  have le : RingHom.ker lineMap ≤ RingHom.ker atOrigin := by
    intro p hp
    have e := lineOrigin p
    rw [RingHom.mem_ker.mp hp,Polynomial.coeff_zero] at e
    exact RingHom.mem_ker.mpr (by exact_mod_cast e.symm)
  have zero : lineMap cone = 0 := by
    simp [cone,lineMap,mul_pow,← map_pow,Complex.I_sq]
  have pl : (RingHom.ker lineMap).IsPrime := RingHom.ker_isPrime lineMap
  obtain ⟨i,_,hi⟩ := (cover (RingHom.ker lineMap) le).mp zero
  have e := lineLinear (x i)
  rw [RingHom.mem_ker.mp hi,Polynomial.coeff_zero] at e
  have z0 : atOrigin (pderiv 0 (x i)) = 0 := by simpa using congrArg Complex.im e.symm
  have z1 : atOrigin (pderiv 1 (x i)) = 0 := by simpa using congrArg Complex.re e.symm
  obtain ⟨δ,hd,val⟩ := hx.1 i
  have lin (p : P) : δ p =
      atOrigin (pderiv 0 p) * δ (X 0) + atOrigin (pderiv 1 p) * δ (X 1) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show δ (C a) = 0 from hd.1 a]
      simp
    | add a b ha hb =>
      rw [hd.2.1,ha,hb]
      simp only [map_add]
      ring
    | mul_X p j hp =>
      rw [hd.2.2,hp]
      fin_cases j <;> simp [atOrigin,pderiv_X_of_ne (show (1:Fin 2) ≠ 0 by decide),
        pderiv_X_of_ne (show (0:Fin 2) ≠ 1 by decide)]
  have no := val i
  rw [lin,z0,z1,zero_mul,zero_mul,zero_add,ite_eq_left rfl] at no
  exact zero_ne_one no
end Descent

theorem legal : Freeze.LegalCase := by
  refine ⟨R31Model69.Tests.legal,R31Image68.Control.escapes,?_⟩
  intro d hd
  obtain ⟨c,hc⟩ := isolate (show IsAlgebraic ℤ (0:ℂ) from (isIntegral_zero : IsIntegral ℤ (0:ℂ)).isAlgebraic)
  let q : Request := ((cornerQ c).1,[],d,([],atom 1),0)
  have iso : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [map_zero];exact hc
  have fit : Fits (dimQ q) (graphP q) := by
    change Fits d (atom (d-1))
    have h : d-1 < d := by omega
    simp [Fits,atom,h]
  have zero : readP (0:ℚ) q.2.2.2.1.1 = 0 := by change readP (0:ℚ) [] = 0; rfl
  exact ⟨ℚ,inferInstance,inferInstance,algebraMap ℚ ℂ,0,q,iso,rfl,zero,
    coordinateFamily iso hd fit zero⟩

theorem diagonalExamples (d : ℕ) :
    ∃ c, Resolved (0:ℚ) (diagonalQ c d) ∧ Modification (0:ℚ) (diagonalQ c d) := by
  obtain ⟨c,hc⟩ := isolate (show IsAlgebraic ℤ (0:ℂ) from
    (isIntegral_zero : IsIntegral ℤ (0:ℂ)).isAlgebraic)
  exact ⟨c,diagonalFamily c d 0 (algebraMap ℚ ℂ) (by rw [map_zero];exact hc)⟩

theorem near : Freeze.NearMiss := ⟨R31Model69.Tests.near,R31Model69.Tests.noDescent⟩

theorem target : Freeze.Target70 := ⟨geometry,histories,coordinateFamily,legal,near⟩
end Checks

namespace Apply
theorem join (roots : OnRoots @AtModification) (children : OnChildren @AtModification)
    (need : R31Rows69.Need) (supply : R31Tail69.Supply) (spec : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Model69.Apply.combined roots children (R31Rows69.assemble need).2
    (R31Tail69.remaining supply) spec

theorem strongest (r : OnRoots @AtResolution) (c : OnChildren @AtResolution)
    (need : R31Rows69.Need) (supply : R31Tail69.Supply) (spec : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  let joint := histories r c
  join joint.1 joint.2 need supply spec

theorem statement (r : OnRoots @AtResolution) (c : OnChildren @AtResolution)
    (need : R31Rows69.Need) (supply : R31Tail69.Supply) (spec : solveSpec) :
    SkolemPositivity.Statement := (strongest r c need supply spec).1

theorem full (r : OnRoots @AtResolution) (c : OnChildren @AtResolution)
    (need : R31Rows69.Need) (supply : R31Tail69.Supply) (spec : solveSpec) :
    R31ShiftFreeze66.Full := (strongest r c need supply spec).2

#check (strongest : Freeze.Strong)
#check (fun r c => Freeze.consume (Checks.target.2.1 r c) : Freeze.Strong)
#check (histories : R31Image68.Freeze.RootsLiteral @AtResolution →
  R31Image68.Freeze.ChildrenLiteral @AtResolution → Freeze.Literal)
end Apply
end R31Histories70
end
