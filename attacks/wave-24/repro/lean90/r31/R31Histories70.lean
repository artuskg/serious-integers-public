import R31GraphData70
import R31Model69

/-! Graph closure on the torus, with a scalar tangent test in its affine rings. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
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

variable {K A B F k : Type} [Field K] [CommRing A] [CommRing B] [Field F] [Field k]
  {d n : ℕ} {α : K} {σ : K →+* ℂ} {q : Request} {v : Pivot}

section Residues
variable [Algebra K A] {ρ : A →+* k} {x : Fin d → A}

/-- Scalar tests suffice even for derivations taking values in arbitrary vector spaces. -/
theorem basisFromScalars (par : Parameters K ρ x) :
    ∃ D : A → Fin d → k, Cotangent K ρ D ∧
      ∀ i j, D (x i) j = if j = i then 1 else 0 := by
  choose δ hd he using par.1
  let D := fun a i => δ i a
  have der : DerivAt (K := K) ρ D := by
    refine ⟨fun a => funext fun i => (hd i).1 a,fun a b => funext fun i => (hd i).2.1 a b,
      fun a b => funext fun i => (hd i).2.2 a b⟩
  refine ⟨D,⟨der,?_,?_⟩,fun i j => he j i⟩
  · apply top_unique
    intro w _
    have eq : (∑ i, w i • D (x i)) = w := by
      funext j
      simp [Finset.sum_apply,D,he]
    rw [← eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  intro V g m f hf
  let L : (Fin d → k) →ₗ[k] V := {
    toFun := fun y => ∑ i, y i • f (x i)
    map_add' := fun y z => by simp [add_smul,Finset.sum_add_distrib]
    map_smul' := fun c y => by simp [Finset.smul_sum,smul_smul] }
  have basis (i) : L (D (x i)) = f (x i) := by
    change (∑ j, δ j (x i) • f (x j)) = _
    simp [he,ite_smul]
  refine ⟨L,fun a => sub_eq_zero.mp ?_⟩
  let b := Module.Free.chooseBasis k V
  apply b.repr.injective
  ext i
  let l := b.coord i
  let Δ := fun b => l (L (D b) - f b)
  have test : DerivAt (K := K) ρ Δ := by
    refine ⟨fun c => ?_,fun b c => ?_,fun b c => ?_⟩ <;> dsimp only [Δ]
    · rw [der.1,hf.1,map_zero,sub_zero,map_zero]
    · rw [der.2.1,hf.2.1,map_add,add_sub_add_comm,map_add]
    rw [der.2.2,hf.2.2,map_add,L.map_smul,L.map_smul,add_sub_add_comm,
      ← smul_sub,← smul_sub,map_add,l.map_smul,l.map_smul,smul_eq_mul,smul_eq_mul]
  rw [map_zero]
  exact par.2 Δ test (fun i => by simp [Δ,basis]) a

/-- Clear all three local denominators before applying the affine primality test. -/
theorem localizePrime (j : A →+* B) (r : B →+* k)
    (inj : Function.Injective j) (res : ∀ a, r (j a) = ρ a)
    (unit : ∀ u, ρ u ≠ 0 → IsUnit (j u))
    (frac : ∀ y, ∃ a u, ρ u ≠ 0 ∧ y * j u = j a)
    {a : A} (p : PrimeHere ρ a) (ne : a ≠ 0) (ha : ρ a = 0) : Prime (j a) := by
  refine ⟨(map_ne_zero_iff j inj).mpr ne,fun h => (h.map r).ne_zero ((res a).trans ha),?_⟩
  rintro y z ⟨w,hw⟩
  obtain ⟨b,u,nu,eu⟩ := frac y
  obtain ⟨c,v,nv,ev⟩ := frac z
  obtain ⟨e,t,nt,et⟩ := frac w
  have eq : b * (c*t) = a * (e*(u*v)) := by
    apply inj
    simp only [map_mul,← eu,← ev,← et]
    linear_combination j u * j v * j t * hw
  rcases p b (c*t) ⟨_,eq⟩ with ⟨s,ns,h⟩|⟨s,ns,h⟩
  · left
    have hh := map_dvd j h
    rw [map_mul,← eu] at hh
    exact (unit u nu).dvd_mul_right.mp ((unit s ns).dvd_mul_left.mp hh)
  right
  have hh := map_dvd j h
  rw [map_mul,map_mul,← ev] at hh
  exact (unit v nv).dvd_mul_right.mp ((unit t nt).dvd_mul_right.mp ((unit s ns).dvd_mul_left.mp hh))

/-- Distinct parameters stay nonassociated and independent in every allowed local model. -/
theorem strictOfCrosses {b : A} {Z : Ideal A → Prop} (cross : Crosses K d Z)
    (eq : ∀ (P : Ideal A) [P.IsPrime], b ∈ P ↔ Z P) : Strict K d b := by
  classical
  refine ⟨cross.1,?_⟩
  intro k fld ρ sur
  obtain ⟨x,I,hx,hI,hs⟩ := cross.2 k ρ sur
  obtain ⟨D,hd,he⟩ := basisFromScalars hx
  refine ⟨D,hd,?_⟩
  intro B ring dom j r inj res unit frac
  let z := fun i => (j (x i),D (x i))
  have nz (i) : x i ≠ 0 := by
    intro h
    have e := he i i
    rw [h,← map_zero (algebraMap K A),hd.1.1,ite_eq_left rfl,Pi.zero_apply] at e
    exact zero_ne_one e
  have apart (i l) (hi : i ∈ I) (hl : l ∈ I) (ne : i ≠ l) : ¬ j (x l) ∣ j (x i) := by
    rintro ⟨w,hw⟩
    obtain ⟨a,u,nu,hu⟩ := frac w
    have e : x i * u = x l * a := inj (by rw [map_mul,map_mul,hw,mul_assoc,hu])
    have f := congrFun (congrArg D e) i
    rw [hd.1.2.2,hd.1.2.2,(hI i hi).1,(hI l hl).1,zero_smul,zero_smul,zero_add,zero_add,
      Pi.smul_apply,Pi.smul_apply,he,he,ite_eq_left rfl,ite_eq_right ne,smul_eq_mul,smul_eq_mul,
      mul_one,mul_zero] at f
    exact nu f
  have lists (L : List (Fin d)) (nd : L.Nodup) (sub : ∀ i ∈ L, i ∈ I) :
      (L.map z).Pairwise (fun a b => ¬ b.1 ∣ a.1) ∧ Free (L.map z) := by
    induction L with
    | nil => exact ⟨by simp,by trivial⟩
    | cons i L ih =>
      obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
      have sub' := fun l (hl : l ∈ L) => sub l (List.mem_cons_of_mem i hl)
      obtain ⟨pair,free⟩ := ih nd sub'
      rw [List.map_cons,List.pairwise_cons,Free]
      refine ⟨⟨?_,pair⟩,?_,free⟩
      · intro y hy
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hy
        exact apart i l (sub _ List.mem_cons_self) (sub' _ hl) (fun e => out (e.symm ▸ hl))
      intro mem
      have le : Submodule.span k (Prod.snd '' {a | a ∈ L.map z}) ≤
          LinearMap.ker (LinearMap.proj i : (Fin d → k) →ₗ[k] k) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a,ha,rfl⟩
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
        change D (x l) i = 0
        exact (he l i).trans (ite_eq_right (show i ≠ l from fun e => out (e.symm ▸ hl)))
      have bad : D (x i) i = 0 := le mem
      rw [he,ite_eq_left rfl] at bad
      exact one_ne_zero bad
  obtain ⟨pair,free⟩ := lists I.toList I.nodup_toList (fun _ h => Finset.mem_toList.mp h)
  refine ⟨I.toList.map z,?_,pair,free,?_⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    obtain ⟨zero,pr⟩ := hI i (Finset.mem_toList.mp hi)
    exact ⟨localizePrime j r inj res unit frac pr (nz i) zero,x i,1,by simp,
      by simp [z],zero,by simp [z]⟩
  intro P hp
  have le : P.comap j ≤ RingHom.ker ρ := by
    intro a ha
    apply RingHom.mem_ker.mpr
    by_contra na
    exact (P.ne_top_iff_one.mp hp.ne_top) (P.mem_of_dvd (unit _ na).dvd (show j a ∈ P from ha))
  change b ∈ P.comap j ↔ _
  rw [eq,hs _ le]
  simp [z,Ideal.mem_comap]
end Residues


section Torus

theorem domain (hc : Isolates (fieldQ q) (σ α)) : IsDomain (Laurent α q) := by
  obtain ⟨F,f,τ,ht⟩ := torus_field hc
  obtain ⟨t,inj,_⟩ := torusEmbed ht
  exact Function.Injective.isDomain t inj

/-- The spare variable is the inverse of a polynomial in the finite head. -/
theorem inverseHead (hc : Isolates (fieldQ q) (σ α)) :
    ∃ p, poly α q p * Ideal.Quotient.mk (R31Image68.rel α q) (X (Fin.last (dimQ q))) = 1 := by
  let p := trim K (dimQ q) (productX K (dimQ q))
  have eq : inc (rename Fin.castSucc p) = productX K (dimQ q) := by
    unfold p inc productX
    rw [map_list_prod,List.map_map,map_list_prod,List.map_map,map_list_prod,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i hi
    simp [trim,List.mem_range.mp hi]
  refine ⟨p,sub_eq_zero.mp ?_⟩
  let j := Ideal.Quotient.mk (R31Image68.rel α q)
  change j (rename Fin.castSucc p) * j (X _) - 1 = 0
  rw [← map_mul,← map_one j,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
  change inc (rename Fin.castSucc p * X (Fin.last (dimQ q)) - 1) ∈ ideal α [torusEq q]
  have h := gen α (ps := [torusEq q]) List.mem_cons_self
  rw [torus_read hc] at h
  unfold inc at eq ⊢
  rw [map_sub,map_mul,map_one,eq,rename_X]
  exact h

theorem clearOne (hc : Isolates (fieldQ q) (σ α)) (z : Laurent α q) :
    ∃ a u, IsUnit (poly α q u) ∧ poly α q a = poly α q u * z := by
  obtain ⟨p,hp⟩ := inverseHead hc
  let j := Ideal.Quotient.mk (R31Image68.rel α q)
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  change ∃ a u, IsUnit (poly α q u) ∧ poly α q a = poly α q u * j y
  induction y using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a,1,by simp,?_⟩
    simp [poly,j]
  | add a b ha hb =>
    obtain ⟨x,u,hu,ex⟩ := ha
    obtain ⟨y,w,hw,ey⟩ := hb
    exact ⟨x*w+y*u,u*w,by rw [map_mul]; exact hu.mul hw,by
      rw [map_add,map_mul,map_mul,map_mul,map_add,ex,ey]; ring⟩
  | mul_X a i ha =>
    obtain ⟨x,u,hu,ex⟩ := ha
    cases i using Fin.lastCases with
    | last =>
      have h : IsUnit (poly α q p) := isUnit_of_dvd_one ⟨_,hp.symm⟩
      refine ⟨x,u*p,by rw [map_mul]; exact hu.mul h,?_⟩
      rw [map_mul,map_mul,ex]
      have hprod : poly α q p * j (X (Fin.last (dimQ q))) = 1 := hp
      rw [mul_mul_mul_comm (poly α q u) (poly α q p),hprod,mul_one]
    | cast l =>
      refine ⟨x*X l,u,hu,?_⟩
      rw [map_mul,map_mul,ex,mul_assoc]
      simp [poly,j]

/-- Multiply the witness for the prefix by the denominator for the last entry. -/
theorem clearTuple (hc : Isolates (fieldQ q) (σ α)) (H : ℕ → Laurent α q) (n : ℕ) :
    ∃ (G : ℕ → Small K (dimQ q)) (u : Small K (dimQ q)), IsUnit (poly α q u) ∧
      ∀ i < n, poly α q (G i) = poly α q u * H i := by
  induction n with
  | zero => exact ⟨fun _ => 0,1,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨G,u,hu,e⟩ := ih
    obtain ⟨a,w,hw,f⟩ := clearOne hc (H n)
    refine ⟨fun i => if i = n then u*a else w*G i,u*w,by rw [map_mul]; exact hu.mul hw,?_⟩
    intro i hi
    dsimp only
    by_cases h : i = n
    · subst i; rw [ite_eq_left rfl,map_mul,map_mul,f,mul_assoc]
    rw [ite_eq_right h,map_mul,map_mul,e _ (by omega),mul_left_comm,mul_assoc]

theorem regular (hc : Isolates (fieldQ q) (σ α)) {H : ℕ → Laurent α q}
    (cover : Cover n H) :
    ∃ (G : ℕ → Small K (dimQ q)) (w : Laurent α q), IsUnit w ∧
      (∀ i < n, poly α q (G i) = w * H i) ∧ RegularTuple (poly α q) n G := by
  let := domain hc
  obtain ⟨G,u,hu,eq⟩ := clearTuple hc H n
  have avoid (M : Ideal (Laurent α q)) [hm : M.IsMaximal] :
      ∃ i < n, poly α q (G i) ∉ M := by
    obtain ⟨i,hi,miss⟩ := cover M
    refine ⟨i,hi,?_⟩
    rw [eq i hi]
    intro h
    exact (M.ne_top_iff_one.mp hm.ne_top) (M.mem_of_dvd hu.dvd ((hm.isPrime.mem_or_mem h).resolve_right miss))
  refine ⟨G,_,hu,eq,?_,?_⟩
  · obtain ⟨M,hm⟩ := Ideal.exists_maximal (Laurent α q)
    obtain ⟨i,hi,miss⟩ := avoid M
    exact ⟨i,hi,fun h => miss (h.symm ▸ M.zero_mem)⟩
  intro M hm
  obtain ⟨i,hi,miss⟩ := avoid M
  refine ⟨i,hi,fun h => miss (by rw [h,map_zero];exact M.zero_mem),?_⟩
  exact fun j _ => ⟨G i,miss,dvd_mul_right _ _⟩
end Torus

section Chart
theorem rowProduct (hc : Isolates (fieldQ q) (σ α)) (v : Pivot) (r : RingP K →+* A) :
    r (readP α (divisorP q v)) =
      ((List.range (dimQ q+1)).map fun j => r (X (slot q (v.1,j)))).prod := by
  rw [divisorP,read_prod hc,List.range_succ_eq_map]
  simp only [y0,tailY,List.map_cons,List.prod_cons,List.map_map,Function.comp_def,
    read_atom,map_mul,map_list_prod]

/-- Only the normalized pivot row is read, including the zero slot used for padding. -/
theorem rowBoundary (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (v : Pivot) (r s : RingP K →+* A) (co : ∀ a, r (C a) = s (C a))
    (row : ∀ j < dimQ q+1, r (X (slot q (v.1,j))) = s (X (slot q (v.1,j)))) :
    r (readP α (boundary q v)) = s (readP α (boundary q v)) := by
  rw [boundary,read_mul hc,map_mul,map_mul,rowProduct hc,rowProduct hc]
  congr 1
  · exact congrArg List.prod (List.map_congr_left fun j hj => row j (List.mem_range.mp hj))
  simp only [graphHom,R31Atlas59.readP,List.map_map,Function.comp_def,word_eval,
    map_list_sum,map_mul,map_list_prod]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [co]
  apply congrArg (_ * ·)
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  apply row
  rcases List.mem_append.mp hj with h|h
  · rw [(List.mem_replicate.mp h).2];omega
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := (fit _ ht).1 i hi
  omega

theorem exactBoundary [Algebra K A] (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (ha : v.1 < n) {R c : ℕ → A} (hr : R v.1 = 1)
    (cross : Crosses K (dimQ q) (support α q v c)) :
    Strict K (dimQ q) (segre K n (dimQ q+1) R c
      (trim K (n*(dimQ q+1)) (readP α (boundary q v)))) := by
  let r := (segre K n (dimQ q+1) R c).toRingHom.comp (trim K (n*(dimQ q+1)))
  let s : RingP K →+* A := eval₂Hom (algebraMap K A) (fun i => c (i % (dimQ q+1)))
  have co (a) : r (C a) = s (C a) := by simp [r,s,trim]
  have row (j) (hj : j < dimQ q+1) : r (X (slot q (v.1,j))) = s (X (slot q (v.1,j))) := by
    have bound : slot q (v.1,j) < n * (dimQ q+1) := by
      have := Nat.mul_le_mul_right (dimQ q+1) (show v.1 + 1 ≤ n from ha)
      unfold slot
      dsimp only
      rw [Nat.add_mul,one_mul] at this
      omega
    have div : slot q (v.1,j) / (dimQ q+1) = v.1 := by
      rw [slot,Nat.mul_comm _ (dimQ q+1),Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt hj,add_zero]
    simp [r,s,trim,bound,R31Model69.segre,div,hr]
  apply strictOfCrosses cross
  intro P hp
  change r (readP α (boundary q v)) ∈ P ↔ _
  rw [rowBoundary hc fit v r s co row]
  exact true_support hc v (P.comap s) inferInstance
end Chart

section Build
variable {H : ℕ → Laurent α q}

theorem generated {l : ℕ} [Algebra K F] (e : MvPolynomial (Coord n l) K →ₐ[K] F) :
    Function.Surjective (aeval (R := K) (Sum.elim
      (fun i : Fin n => e.rangeRestrict (rowVar K n l i))
      (fun j : Fin l => e.rangeRestrict (colVar K n l j))) :
      MvPolynomial (Coord n l) K →ₐ[K] e.range) := by
  have eq : (aeval (R := K) (Sum.elim
      (fun i : Fin n => e.rangeRestrict (rowVar K n l i))
      (fun j : Fin l => e.rangeRestrict (colVar K n l j))) :
      MvPolynomial (Coord n l) K →ₐ[K] e.range) = e.rangeRestrict := by
    apply MvPolynomial.algHom_ext
    rintro (i|j) <;> simp [rowVar,colVar]
  rw [eq]
  rintro ⟨_,a,rfl⟩
  exact ⟨a,rfl⟩

/-- The construction does not use termination, positivity, or an extension of K. -/
theorem construct (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (resolved : Resolved α q) : Modification α q := by
  let := domain hc
  obtain ⟨n,H,cover,test⟩ := resolved
  obtain ⟨G,w,uw,eq,reg⟩ := regular hc cover
  let F := FractionRing (Laurent α q)
  let t := algebraMap (Laurent α q) F
  have inj : Function.Injective t := IsFractionRing.injective _ _
  refine ⟨n,G,reg,F,inferInstance,t,inj,?_⟩
  intro v ha hj h
  have nh : H v.1 ≠ 0 := fun h0 => h (by rw [eq _ ha,h0,mul_zero,zero_mul])
  have nz := (map_ne_zero_iff t inj).mpr nh
  have cn := (map_ne_zero_iff t inj).mpr (right_ne_zero_of_mul h)
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  let e := pairMap t n H v
  let R := fun i => e.rangeRestrict (rowVar K n (dimQ q+1) i)
  let c := fun i => e.rangeRestrict (colVar K n (dimQ q+1) i)
  let ι := e.range.val.toRingHom
  have er (i) (hi : i < n) : ι (R i) = t (H i) / t (H v.1) := by
    change e (rowVar K n _ i) = _
    simp [e,pairMap,rowVar,hi]
  have ec (i) (hi : i < dimQ q+1) : ι (c i) = t (column α q i) / t (column α q v.2) := by
    change e (colVar K n _ i) = _
    simp [e,pairMap,colVar,hi]
  have faithful : Function.Injective ι := fun _ _ e => Subtype.ext e
  have hr : R v.1 = 1 := faithful (by rw [er _ ha,div_self nz,map_one])
  have hv : c v.2 = 1 := faithful (by rw [ec _ hj,div_self cn,map_one])
  refine ⟨e.range,inferInstance,inferInstance,inferInstance,R,c,ι,⟨hr,hv,generated e⟩,
    faithful,fun _ => rfl,?_,?_,exactBoundary hc fit ha hr (test v ha hj nh)⟩
  · intro i hi
    rw [er _ hi,eq _ hi,eq _ ha,map_mul,map_mul,mul_left_comm,div_mul_cancel₀ _ nz]
  intro i hi
  rw [ec _ hi,div_mul_cancel₀ _ cn]

theorem geometry : Geometry := fun hi => construct hi.isolated hi.boundedGraph

theorem atRequest {f : Solver} {a : State} (req : Required f a)
    (res : AtResolution req) : AtModification req := by
  let o := observed req
  let := o.fld
  let := o.nf
  exact geometry o.input res

theorem roots (h : OnRoots @AtResolution) : OnRoots @AtModification := by
  intro f hr hp d k hl hk aw st req bad sq dim ns
  exact atRequest req (h f hr hp d k hl hk aw st req bad sq dim ns)

theorem children (h : OnChildren @AtResolution) : OnChildren @AtModification := by
  intro f hr hp t path j job i mem b op aw st req bad sq dim ns
  exact atRequest req (h f hr hp t path j job i mem b op aw st req bad sq dim ns)

theorem histories : Histories := fun r c => ⟨roots r,children c⟩
end Build


section Family
/-- A simultaneous clearing numerator for two systems with proportional coordinates. -/
theorem independentChart {T E : Type} [CommRing T] [Field E]
    (t : T →+* F) (u : T →+* E) (inj : Function.Injective t)
    (c : K →+* T) (z : Fin d → T) (w : T) (nw : u w ≠ 0)
    (r : Small K d →+* F) (s : Small K d →+* E) (si : Function.Injective s)
    (rc : ∀ a, r (C a) = t (c a)) (sc : ∀ a, s (C a) = u (c a))
    (rx : ∀ i, r (X i) * t w = t (z i)) (sx : ∀ i, s (X i) * u w = u (z i)) :
    Function.Injective r := by
  have clear (p : Small K d) :
      ∃ (n : ℕ) (a : T), t a = r p * t w ^ n ∧ u a = s p * u w ^ n := by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨0,c a,by simp [rc,sc]⟩
    | add p q hp hq =>
      obtain ⟨i,a,ha,hb⟩ := hp
      obtain ⟨j,b,hc,hd⟩ := hq
      exact ⟨i+j,a*w^j+b*w^i,by
        simp only [map_add,map_mul,map_pow,ha,hb,hc,hd,pow_add]
        constructor <;> ring⟩
    | mul_X p i hp =>
      obtain ⟨n,a,ha,hb⟩ := hp
      refine ⟨n+1,a*z i,?_,?_⟩
      · rw [map_mul,map_mul,ha,← rx,pow_succ];ring
      rw [map_mul,map_mul,hb,← sx,pow_succ];ring
  apply (injective_iff_map_eq_zero r).mpr
  intro p hp
  obtain ⟨n,a,ha,hb⟩ := clear p
  have az : a = 0 := inj (by rw [ha,hp,zero_mul,map_zero])
  rw [az,map_zero] at hb
  exact si (by rw [map_zero]; exact (mul_eq_zero.mp hb.symm).resolve_right (pow_ne_zero n nw))

def affineCoord (K : Type) [Field K] (d : ℕ) (i : ℕ) : Small K d :=
  if h : 0 < i ∧ i ≤ d then X ⟨i-1,by omega⟩ else 1

theorem affineSucc (K : Type) [Field K] (i : Fin d) :
    affineCoord K d (i.val+1) = X i := by simp [affineCoord,i.isLt]
theorem affineZero (K : Type) [Field K] (d : ℕ) : affineCoord K d 0 = 1 := by
  simp [affineCoord]
theorem affineNe (K : Type) [Field K] (d i : ℕ) : affineCoord K d i ≠ 0 := by
  unfold affineCoord
  split
  · exact X_ne_zero _
  exact one_ne_zero

/-- Exchanging the pivot and slot zero preserves the whole projective index set. -/
theorem swapBound {j i : ℕ} (hj : j < d+1) (hi : i < d+1) :
    Equiv.swap 0 j i < d+1 := by
  by_cases hz : i = 0
  · subst i;simpa using hj
  by_cases he : i = j
  · subst i;simp
  rw [Equiv.swap_apply_of_ne_of_ne hz he]
  exact hi

/-- Evaluate the torus in independent affine coordinates for the given pivot. -/
theorem secondary (hc : Isolates (fieldQ q) (σ α)) (j : ℕ) :
    let s := algebraMap (Small K (dimQ q)) (FractionRing (Small K (dimQ q)))
    let y := fun i => s (affineCoord K (dimQ q) (Equiv.swap 0 j i))
    ∃ u : Laurent α q →+* FractionRing (Small K (dimQ q)),
      (∀ a, u (scalar α q a) = s (C a)) ∧
      ∀ i < dimQ q+1, u (column α q i) = y i / y 0 := by
  intro s y
  have inj : Function.Injective s := IsFractionRing.injective _ _
  have ny (i) : y i ≠ 0 := (map_ne_zero_iff s inj).mpr (affineNe K _ _)
  let r : RingP K →+* FractionRing (Small K (dimQ q)) :=
    eval₂Hom (s.comp C) fun i => y (i+1) / y 0
  let D := productX K (dimQ q)
  let τ := ins r (dimQ q) D
  have nz : r D ≠ 0 := by
    unfold D productX
    rw [map_list_prod,List.map_map]
    apply List.prod_ne_zero
    intro ha
    obtain ⟨i,_,hh⟩ := List.mem_map.mp ha
    apply (show r (X i) ≠ 0 from ?_) hh
    simpa [r] using div_ne_zero (ny (i+1)) (ny 0)
  have hD : τ D = r D := by
    unfold D productX
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i hi => by
      simp only [Function.comp_apply,τ,ins_X,ite_eq_right (List.mem_range.mp hi).ne])
  have le : ideal α [torusEq q] ≤ RingHom.ker τ := by
    apply (below_ideal _ _ _).mpr
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [RingHom.mem_ker,torus_read hc]
    change τ (D * X (dimQ q) - 1) = 0
    rw [map_sub,map_mul,map_one,hD]
    unfold τ
    rw [ins_X,ite_eq_left rfl,mul_inv_cancel₀ nz,sub_self]
  let u := Ideal.Quotient.lift (R31Image68.rel α q) (finiteMap τ (dimQ q+1))
    (fun _ h => RingHom.mem_ker.mp (le h))
  refine ⟨u,?_,?_⟩
  · intro a
    change τ (inc (C a : Small K (dimQ q+1))) = _
    simp [inc,τ,r]
  intro i hi
  change τ (inc (trim K (dimQ q+1) (coordP K i))) = _
  cases i with
  | zero => simp [inc,coordP,div_self (ny 0)]
  | succ i =>
    have lt : i < dimQ q := by omega
    simp [coordP,inc,trim,lt.le,τ,ins_X,lt.ne,r]


theorem chartCoordinates (hc : Isolates (fieldQ q) (σ α))
    (t : Laurent α q →+* F) (inj : Function.Injective t) [Algebra K F]
    (co : ∀ a, algebraMap K F a = t (scalar α q a))
    (v : Pivot) (hj : v.2 < dimQ q+1) :
    let e := pairMap t 1 (fun _ => 1) v
    let c := fun j => e.rangeRestrict (colVar K 1 (dimQ q+1) j)
    ∃ g : Small K (dimQ q) ≃ₐ[K] e.range,
      ∀ i < dimQ q+1, g (affineCoord K (dimQ q) i) = c (Equiv.swap 0 v.2 i) := by
  intro e c
  let p := Equiv.swap 0 v.2
  let s := algebraMap (Small K (dimQ q)) (FractionRing (Small K (dimQ q)))
  let y := fun i => s (affineCoord K (dimQ q) (p i))
  have si : Function.Injective s := IsFractionRing.injective _ _
  have ny (i) : y i ≠ 0 := (map_ne_zero_iff s si).mpr (affineNe K _ _)
  obtain ⟨u,uc,ux⟩ := secondary hc v.2
  have uj : u (column α q v.2) ≠ 0 := by
    rw [ux _ hj]
    exact div_ne_zero (ny _) (ny _)
  have tj : t (column α q v.2) ≠ 0 :=
    (map_ne_zero_iff t inj).mpr (fun h => uj (by rw [h,map_zero]))
  let ι := e.range.val.toRingHom
  have ec (i) (hi : i < dimQ q+1) : ι (c i) = t (column α q i) / t (column α q v.2) := by
    change e (colVar K 1 _ i) = _
    simp [e,pairMap,colVar,hi]
  have cj : c v.2 = 1 := by
    apply Subtype.ext
    change ι (c v.2) = ι 1
    rw [ec _ hj,div_self tj,map_one]
  let g : Small K (dimQ q) →ₐ[K] e.range := aeval fun i => c (p (i.val+1))
  have ge (i) (hi : i < dimQ q+1) : g (affineCoord K (dimQ q) i) = c (p i) := by
    cases i with
    | zero => simp [p,affineZero,cj]
    | succ i =>
      let l : Fin (dimQ q) := ⟨i,by omega⟩
      rw [show i+1 = l.val+1 from rfl,affineSucc]
      exact aeval_X _ _
  have gi : Function.Injective (ι.comp g.toRingHom) := by
    refine independentChart t u inj (scalar α q) (fun i => column α q (p (i.val+1)))
      (column α q v.2) uj _ s si ?_ (fun a => (uc a).symm) ?_ ?_
    · intro a
      change ι (g (C a)) = _
      rw [show g (C a) = _ from g.commutes a]
      exact co a
    · intro i
      change ι (g (X i)) * _ = _
      have h : g (X i) = c (p (i.val+1)) := aeval_X _ _
      rw [h,ec _ (swapBound hj (Nat.succ_lt_succ i.isLt)),div_mul_cancel₀ _ tj]
    intro i
    rw [ux _ hj,ux _ (swapBound hj (Nat.succ_lt_succ i.isLt))]
    change s (X i) * (y v.2 / y 0) = y (p (i.val+1)) / y 0
    have e1 : y v.2 = 1 := by simp [y,p,affineZero]
    have e2 : y (p (i.val+1)) = s (X i) := by simp [y,p,affineSucc]
    rw [e1,e2,← mul_div_assoc,mul_one]
  have gs : Function.Surjective g := by
    rintro ⟨_,a,rfl⟩
    change ∃ b, g b = e.rangeRestrict a
    induction a using MvPolynomial.induction_on with
    | C a => exact ⟨C a,by simp⟩
    | add a b ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨z,hz⟩ := hb
      exact ⟨x+z,by rw [map_add,map_add,hx,hz]⟩
    | mul_X a i ha =>
      obtain ⟨x,hx⟩ := ha
      have slotPre : ∃ z, g z = e.rangeRestrict (X i) := by
        rcases i with i|i
        · refine ⟨1,?_⟩
          rw [map_one]
          apply Subtype.ext
          change (1 : F) = e (X (Sum.inl i))
          simp [e,pairMap]
        refine ⟨affineCoord K (dimQ q) (p i.val),?_⟩
        rw [ge _ (swapBound hj i.isLt)]
        simp [p,c,colVar,Nat.lt_succ_iff.mp i.isLt]
      obtain ⟨z,hz⟩ := slotPre
      exact ⟨x*z,by rw [map_mul,map_mul,hx,hz]⟩
  exact ⟨AlgEquiv.ofBijective g ⟨fun _ _ h => gi (congrArg ι h),gs⟩,ge⟩

/-- The polynomial parameters themselves give a scalar tangent frame. -/
theorem affineParameters [Algebra K A] (g : Small K d ≃ₐ[K] A) (ρ : A →+* k) :
    Parameters K ρ (fun i => g (X i)) := by
  constructor
  · intro i
    let δ := fun a => ρ (g (pderiv i (g.symm a)))
    refine ⟨δ,⟨?_,?_,?_⟩,?_⟩
    · intro a
      simp [δ]
    · intro a b; simp [δ]
    · intro a b; simp [δ]
    intro l
    by_cases h : i = l
    · subst l; simp [δ]
    simp [δ,pderiv_X_of_ne (Ne.symm h),h]
  intro δ hd zero a
  obtain ⟨p,rfl⟩ := g.surjective a
  induction p using MvPolynomial.induction_on with
  | C a => exact (congrArg δ (g.commutes a)).trans (hd.1 a)
  | add p q hp hq => rw [map_add,hd.2.1,hp,hq,zero_add]
  | mul_X p i hp => rw [map_mul,hd.2.2,hp,zero,smul_zero,smul_zero,zero_add]


theorem primeProduct (P : Ideal A) [hp : P.IsPrime] (L : List A) :
    L.prod ∈ P ↔ ∃ a ∈ L, a ∈ P := by
  induction L with
  | nil => simp [P.ne_top_iff_one.mp hp.ne_top]
  | cons a l ih =>
    rw [List.prod_cons,Ideal.IsPrime.mul_mem_iff_mem_or_mem hp,ih]
    simp

theorem shiftSupport [Algebra K A] (hc : Isolates (fieldQ q) (σ α)) (hd : 0 < dimQ q)
    (zero : readP α q.2.2.2.1.1 = 0) (v : Pivot) (c : ℕ → A) (P : Ideal A) [hp : P.IsPrime] :
    support α q v c P ↔ ∃ i < dimQ q+1, c i ∈ P := by
  let π : RingP K →+* A := eval₂Hom (algebraMap K A) (fun i => c (i % (dimQ q+1)))
  have col (i) (hi : i < dimQ q+1) : π (X (slot q (v.1,i))) = c i := by
    simp [π,slot,Nat.mod_eq_of_lt hi]
  have graph : readP α (graphHom q v) =
      X (slot q (v.1,0)) ^ (degreeP (graphP q) - 1) * X (slot q (v.1,dimQ q)) := by
    have h : readP α (graphP q) = readP α (atom (dimQ q-1)) := by
      rw [graphP,shiftP,read_append,zero,zero_add]
    rw [graphHom,padded,h,← padded]
    simp only [atom,List.map_singleton,R31Atlas59.readP,List.sum_singleton,word_eval,
      List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
      List.length_singleton,List.prod_singleton,Coeff.eval,Nat.sub_add_cancel hd]
    simp
  change π (readP α (divisorP q v)) ∈ P ∨ π (actualHom α q v) ∈ P ↔ _
  rw [← show π (readP α (boundary q v)) ∈ P ↔
      π (readP α (divisorP q v)) ∈ P ∨ π (actualHom α q v) ∈ P from true_support hc v (P.comap π) inferInstance,
    boundary,read_mul hc,map_mul,Ideal.IsPrime.mul_mem_iff_mem_or_mem hp,rowProduct hc,
    primeProduct,graph,map_mul,map_pow,col 0 (by omega),col _ (by omega)]
  constructor
  · rintro (⟨a,ha,mem⟩|h)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact ⟨i,List.mem_range.mp hi,(col i (List.mem_range.mp hi)) ▸ mem⟩
    rcases hp.mem_or_mem h with h|h
    · exact ⟨0,by omega,hp.mem_of_pow_mem _ h⟩
    exact ⟨dimQ q,by omega,h⟩
  rintro ⟨i,hi,h⟩
  exact Or.inl ⟨c i,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,col i hi⟩,h⟩

theorem coordinateTest (hc : Isolates (fieldQ q) (σ α)) (hd : 0 < dimQ q)
    (zero : readP α q.2.2.2.1.1 = 0) (v : Pivot) (hj : v.2 < dimQ q+1)
    (t : Laurent α q →+* F) (inj : Function.Injective t) :
    ChartTest t 1 (fun _ => 1) v := by
  classical
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  let e := pairMap t 1 (fun _ => 1) v
  let c := fun i => e.rangeRestrict (colVar K 1 (dimQ q+1) i)
  obtain ⟨g,ge⟩ := chartCoordinates hc t inj (fun _ => rfl) v hj
  change Crosses K (dimQ q) (support α q v c)
  refine ⟨Algebra.FormallySmooth.of_equiv g,?_⟩
  intro k fld ρ _
  let x := fun i : Fin (dimQ q) => g (X i)
  let I := Finset.univ.filter fun i => ρ (x i) = 0
  refine ⟨x,I,affineParameters g ρ,?_,?_⟩
  · intro i hi
    refine ⟨(Finset.mem_filter.mp hi).2,?_⟩
    have pr : Prime (x i) := (MulEquiv.prime_iff g).mpr X_prime
    intro a b h
    rcases pr.dvd_or_dvd h with h|h
    · exact Or.inl ⟨1,by simp,by simpa using h⟩
    exact Or.inr ⟨1,by simp,by simpa using h⟩
  intro P hp le
  rw [shiftSupport hc hd zero]
  constructor
  · rintro ⟨i,hi,mem⟩
    have h : ∃ j < dimQ q+1, g (affineCoord K (dimQ q) j) ∈ P := by
      refine ⟨Equiv.swap 0 v.2 i,swapBound hj hi,?_⟩
      rw [ge _ (swapBound hj hi),Equiv.swap_apply_self]
      exact mem
    obtain ⟨j,hj',h⟩ := h
    cases j with
    | zero =>
      rw [affineZero,map_one] at h
      exact ((P.ne_top_iff_one.mp hp.ne_top) h).elim
    | succ j =>
      let l : Fin (dimQ q) := ⟨j,by omega⟩
      rw [show j+1 = l.val+1 from rfl,affineSucc] at h
      exact ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le h⟩,h⟩
  rintro ⟨i,_,mem⟩
  refine ⟨_,swapBound hj (Nat.succ_lt_succ i.isLt),?_⟩
  have val : g (affineCoord K (dimQ q) (i.val+1)) = c (Equiv.swap 0 v.2 (i.val+1)) :=
    ge _ (Nat.succ_lt_succ i.isLt)
  rw [affineSucc] at val
  exact val ▸ (show g (X i) ∈ P from mem)

theorem coordinateFamily : CoordinateFamily := by
  intro K field σ α q hc hd fit zero
  have res : Resolved α q := by
    refine ⟨1,fun _ => 1,?_,?_⟩
    · intro M hm
      exact ⟨0,by decide,M.ne_top_iff_one.mp hm.ne_top⟩
    intro dom v _ hj _
    exact coordinateTest hc hd zero v hj _ (IsFractionRing.injective _ _)
  exact ⟨res,construct hc fit res⟩
end Family
end R31Histories70
end
