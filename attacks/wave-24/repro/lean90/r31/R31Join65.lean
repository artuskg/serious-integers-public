import R31General64
import R31Assembly64
import R31Transport64
import R31AssemblyDriver64
import R31JoinPlan65

/-! Recovery from verified equations, the exact observation join,
the twelve-slot controls, scaling, and the final application. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Join65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Assembly64 (Remaining MovingInputs OtherRequests Assembly AtEncoding Rest ServiceResult)
open R31Transport64 (NineProblem Strong)

open R31Model59
variable {K : Type} [Field K] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {l : Site} {u : Cert}

theorem fit_clean {p : Poly} {n : ℕ} (h : clean n p = true) : Fits n p := by
  simp only [clean,cleanC,Bool.not_eq_true',List.any_eq_false,Bool.or_eq_true,not_or,
    Bool.not_eq_false,same,below,decide_eq_true_eq] at h
  intro a ha
  obtain ⟨hi,hc⟩ := h a ha
  simp at hi
  simp at hc
  exact ⟨hi,fun d hd => Nat.pos_of_ne_zero (hc d.1 d.2 hd)⟩

theorem decode (α : K) (p : Poly) : ev α (fun i : ℕ => (X i : RingP K)) p = readP α p := by
  rw [← Ar.word_map]
  have h : aeval (fun i : ℕ => (X i : RingP K)) = AlgHom.id K (RingP K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  rw [h]
  rfl

theorem mem_task (hc : Isolates (fieldQ q) (σ α)) (hu : verify q u = true)
    {ps : Polys} {p : Poly} (ht : (ps,p) ∈ goalsFor q u) : readP α p ∈ ideal α ps := by
  rw [← decode]
  exact task_mem hc hu ht _ _ fun w hw => by rw [decode];exact gen α hw

theorem eval_mem {R : Type} [CommRing R] [Algebra K R] {ps : Polys} {p : Poly}
    (h : readP α p ∈ ideal α ps) (x : ℕ → R)
    (hz : ∀ w ∈ ps, ev α x w = 0) : ev α x p = 0 := by
  have sub : ideal α ps ≤ RingHom.ker (aeval x : RingP K →ₐ[K] R).toRingHom := by
    apply (below_ideal _ _ _).mpr
    intro w hw
    change aeval x (readP α w) = 0
    rw [Ar.word_map,hz w hw]
  rw [← Ar.word_map]
  exact sub h

theorem fit_base (hu : verify q u = true) (hv : v ∈ pivots q u.1.1) :
    ∀ w ∈ baseI q u.1.1 v, clean (widthQ q u.1.1) w = true := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl|h
  · have hs := R31Resolve60.at_slot hv
    rw [R31Resolve60.embed_len] at hs
    apply fits_clean
    simp [Fits,subP,atom,minusP,unitP,hs]
  exact ((shape_info hu).1 w h).1

/-- Vanishing in the ring on the divisor open descends to the unlocalized
finite quotient by injectivity. The tail is restored by the width bound. -/
theorem saturated_of_code [CharZero K] (hc : Isolates (fieldQ q) (σ α))
    (hu : verify q u = true) (hv : v ∈ pivots q u.1.1) {p : Poly}
    (h : relation α q u.1.1 p) : readP α p ∈ ideal α (baseI q u.1.1 v) := by
  let D := R31Model59.chart q u.1.1 v
  let x := D.point α
  obtain ⟨y,hy,hm⟩ := inverse_chart hc hu hv (D.generic α)
  let a := row α y (embedP q u.1.1) (slot q v)
  have he := eval_mem (Ideal.Quotient.eq_zero_iff_mem.mp h.2) y hy.2.1
  rw [ev_subst hc] at he
  have eq : row α y (embedP q u.1.1) = fun i => a * x i :=
    funext fun i => (hm i).trans (mul_comm _ _)
  have hp : homog p = true := by
    simp only [homog,Bool.not_eq_true',List.any_eq_false,Bool.not_eq_false,same,decide_eq_true_eq]
    exact h.1.2
  rw [eq,ev_homog hp] at he
  have hzero : ev α (D.point α) p = 0 :=
    ((show IsUnit a from hy.2.2).pow _).mul_right_eq_zero.mp he
  have hb : ev α (D.coord α) p = 0 := by
    rw [D.coord_eval] at hzero
    rw [D.base_eval]
    apply (pivot_dense hc hu hv).1
    rw [map_zero]
    exact hzero
  let I := ideal α (baseI q u.1.1 v)
  let π := Ideal.Quotient.mkₐ K I
  let z := fun i : ℕ => π (X i)
  let w := fun i : ℕ => if i < D.n then z i else 0
  have wz (i : ℕ) (hi : i < D.n) : w i = z i := ite_eq_left hi
  have hz : aeval z = π := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
  have kill : ∀ b ∈ D.eqs, ev α w b = 0 := by
    intro b hmem
    rw [ev_bound (fit_base hu hv b hmem) wz,← Ar.word_map,hz]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (gen α hmem)
  obtain ⟨g,hg⟩ := D.base_lift (fun i hi => ite_eq_right (Nat.not_lt.mpr hi)) kill
  have eq' := congrArg g hb
  rw [map_ev,hg,map_zero,ev_bound (fits_clean h.1.1) wz,← Ar.word_map,hz] at eq'
  exact Ideal.Quotient.eq_zero_iff_mem.mp eq'

theorem exact_base [CharZero K] (hc : Isolates (fieldQ q) (σ α))
    (hu : verify q u = true) (hv : v ∈ pivots q u.1.1)
    {e : Polys} (cl : Closure α q ((u.1.1.1.1,e),[],0)) :
    ideal α (baseI q u.1.1 v) = ideal α (baseI q ((u.1.1.1.1,e),[],0) v) := by
  apply le_antisymm
  · apply (below_ideal _ _ _).mpr
    intro b h
    rcases List.mem_cons.mp h with rfl|h
    · exact gen α List.mem_cons_self
    obtain ⟨hfit,hh⟩ := (shape_info hu).1 b h
    simp only [homog,Bool.not_eq_true',List.any_eq_false,Bool.not_eq_false,same,decide_eq_true_eq] at hh
    have hmem := mem_task hc hu (ps := [torusEq q]) (p := substP (fieldQ q) (embedP q u.1.1) b)
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_,List.mem_map_of_mem h,rfl⟩)))
    exact (cons_ideal _ _ _ _).mpr ⟨0,_,cl.2 b ⟨⟨fit_clean hfit,hh⟩,
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem⟩,by simp⟩
  apply (below_ideal _ _ _).mpr
  intro b h
  rcases List.mem_cons.mp h with rfl|h
  · exact gen α List.mem_cons_self
  exact saturated_of_code hc hu hv (cl.1 b h)

theorem coded_frame (hc : Isolates (fieldQ q) (σ α))
    (hu : verify q u = true) (hl : validSite q u v l) : Frame α q u.1.1 v l := by
  have h := hl.2.1
  simp only [siteOK,same,decide_eq_true_eq,Bool.and_eq_true,neat,Bool.not_eq_true',
    List.any_eq_false,Bool.not_eq_false] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,_⟩,h₃⟩,_⟩ := h
  have task {ps : Polys} {p : Poly} (ht : (ps,p) ∈ localTasks q u.1.1 v l u.2.2) :=
    mem_task hc hu (hl.2.2 _ ht)
  refine ⟨h₁,h₂,fun w hw => fit_clean (h₃ w hw),?_,?_,?_,?_,?_⟩
  · intro w hw
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (task (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,hw,rfl⟩)))))
  · intro w hw
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (task (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hw,rfl⟩)))))
  · intro J hj hj'
    refine ⟨_,List.mem_cons_self,fun hmem => ?_⟩
    have sub : ideal α (frameJ q u.1.1 l :: siteI q u.1.1 v l) ≤ J := by
      apply (below_ideal _ _ _).mpr
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hmem
      exact hj' (gen α hb)
    have h1 := sub (task (p := unitP) (by simp [localTasks]))
    rw [read_one] at h1
    exact (Ideal.ne_top_iff_one J).mp hj.ne_top h1
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (task (by simp [localTasks]))
  intro J hj sub
  have hpow := sub (task (p := power (fieldQ q) (reducedP q l) (u.2.2+1)) (by simp [localTasks]))
  rw [read_pow hc] at hpow
  exact hj.mem_of_pow_mem _ hpow

theorem aux_list {n : ℕ} (ws : Polys) (fit : ∀ p ∈ ws, Fits n p) (α : K) :
    ∃ H : List (Small K n), ws.map (readP α) = H.map inc := by
  induction ws with
  | nil => exact ⟨[],rfl⟩
  | cons p ps ih =>
    obtain ⟨x,hx⟩ := on_width (α := α) (fit p List.mem_cons_self)
    obtain ⟨xs,he⟩ := ih (fun b hb => fit _ (List.mem_cons_of_mem _ hb))
    exact ⟨x::xs,by rw [List.map_cons,List.map_cons,hx,he]⟩

theorem aux_span (hc : Isolates (fieldQ q) (σ α)) (hu : verify q u = true)
    (H : List (Small K (dimQ q+1))) (he : u.1.1.1.1.map (readP α) = H.map inc) :
    R31General64.spanOne α q H := by
  let I : Ideal (RingP K) := Ideal.span (insert (readP α (torusEq q))
    (Set.range (fun j : Fin H.length => inc (H.get j))))
  have h := mem_task hc hu (ps := torusEq q :: embedP q u.1.1)
    (p := unitP) (List.mem_append_left _ List.mem_cons_self)
  rw [read_one] at h
  suffices ideal α (torusEq q :: embedP q u.1.1) ≤ I from this h
  apply (below_ideal _ _ _).mpr
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact Ideal.subset_span (Set.mem_insert _ _)
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hp
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
  rw [read_mul hc]
  apply I.mul_mem_right
  have hm : readP α a ∈ H.map inc := he ▸ List.mem_map_of_mem ha
  obtain ⟨x,hx,hx'⟩ := List.mem_map.mp hm
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hx
  exact Ideal.subset_span (.inr ⟨j,(congrArg inc hj).trans hx'⟩)

theorem coded_cover (hc : Isolates (fieldQ q) (σ α)) (hu : verify q u = true)
    (hv : v ∈ pivots q u.1.1) :
    Avoid α (baseI q u.1.1 v) (validSite q u v) := by
  intro J hj sub
  obtain ⟨i,hi,hin⟩ := chart_exists hv
  have hl : u.1.2.length = (pivots q u.1.1).length := by
    simp only [R31Recipes58.verify,shaped,Bool.and_eq_true,same,decide_eq_true_eq] at hu
    exact hu.1.1.2.1.1.1.1.2
  let ls := atChart u.1.2 i
  have use : ∀ b ∈ ls, validSite q u v b := by
    intro b hb
    refine ⟨hv,(shape_info hu).2 ls ?_ b hb,fun t ht => hin t
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,hb,ht⟩))⟩
    simp [ls,atChart,show i < u.1.2.length by omega]
  by_contra! h
  have h1 := mem_task hc hu (ps := ls.map (fun a => a.1.1) ++ baseI q u.1.1 v)
    (p := unitP) (hin _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ List.mem_cons_self))))
  rw [read_one] at h1
  apply (Ideal.ne_top_iff_one J).mp hj.ne_top
  suffices ideal α (ls.map (fun a => a.1.1) ++ baseI q u.1.1 v) ≤ J from this h1
  apply (below_ideal _ _ _).mpr
  intro w hw
  rcases List.mem_append.mp hw with hw|hw
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
    exact h b (use b hb)
  exact sub (gen α hw)

/-- Pick the pure power of the very same pivot from the negative list.
This is what removes the certificate twist without adjoining a local inverse. -/
theorem untwist [NumberField K] {F : Type} [Field F] {τ : RingP K →+* F}
    (hi : InputData σ α q) (hu : verify q u = true) (hl : validSite q u v l)
    (fit : ∀ z ∈ u.1.1.1.1, Fits (dimQ q+1) z)
    {e : Polys} (hb : ideal α (baseI q u.1.1 v) = ideal α (baseI q ((u.1.1.1.1,e),[],0) v))
    {i : Patch F} (a : LocalRows τ α q ((u.1.1.1.1,e),[],0) v l i) :
    Test α q ((u.1.1.1.1,e),[],0) v l := by
  let s := u.1.1
  let s' : Spec := ((s.1.1,e),[],0)
  let k := slot q v
  let t := getP (embedP q s) k
  let n := s.2.2
  let w := prodP (fieldQ q) (List.replicate n t)
  have hc := hi.isolated
  have hv : v ∈ pivots q s := hl.1
  have hk : k < (embedP q s).length := R31Resolve60.at_slot hv
  have hw : w ∈ negatives q s := by
    have hr := R31Packet59.repeated (m := widthQ q s) (i := k)
      (by rwa [← R31Resolve60.embed_len]) n
    exact List.mem_map.mpr ⟨_,hr,by simp [w,t]⟩
  have hm : ideal α (both q s v l) = RingHom.ker a.ρ := by
    rw [a.kernel]
    exact same_cons (same_cons hb _) _
  have hs := hl.2.1
  simp only [siteOK,same,decide_eq_true_eq,Bool.and_eq_true,neat,Bool.not_eq_true',
    List.any_eq_false,Bool.not_eq_false] at hs
  refine ⟨a.frame,?_⟩
  intro p hp
  let b := mulP (fieldQ q) p w
  have hpos : b ∈ positives q s :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨w,hw,rfl⟩⟩)
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem hpos
  have he' : getP (positives q s) j = b := by simp [getP,hj,he]
  have hm' : getP l.2.2 j ∈ l.2.2 := by
    have hj' : j < l.2.2.length := by rw [hs.1.1.2]; exact hj
    simp [getP,hj']
  obtain ⟨z,hz⟩ := on_width (m := widthQ q ((u.1.1.1.1,e),[],0)+1) (α := α) (fit_clean (hs.2 _ hm'))
  have eq := mem_task hc hu (ps := both q s v l) (p := divisionEq q s v l j)
    (hl.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_map.mpr
      ⟨j,List.mem_range.mpr hj,rfl⟩,rfl⟩)))
  have hf : Fits (dimQ q+1) b := prod_fits hc (basic_fit hi _ hp) (neg_fit hc (s := s) fit _ hw)
  have hk' : k < widthQ q s' := by rw [R31Resolve60.embed_len] at hk; exact hk
  have ht : a.ρ (readP α (getP (forward q s v) k)) = U τ α q s k :=
    forward_eval a.point hc fit hk'
  have right : a.ρ (readP α (factorRight q s v l)) =
      a.ρ (readP α (denom q s v l)) * U τ α q s k ^ n := by
    rw [factorRight,denom,read_prod hc,read_prod hc]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,map_mul,
      read_pow hc,map_pow,ht,k,n,mul_assoc]
  have val : atT τ α b = atT τ α p * U τ α q s k ^ n := by
    simp only [b,w,t,atT,read_mul hc,read_prod hc,List.map_replicate,List.prod_replicate,U,
      map_mul,map_pow]
  rw [hm,RingHom.mem_ker,divisionEq,read_sub,read_mul hc,read_mul hc,he',
    map_sub,map_mul,map_mul,sub_eq_zero,right,
    read_back (s := s) (v := v) hc hf a.point.co (a.point.backEq hc),val] at eq
  refine ⟨z,?_⟩
  rw [← a.kernel,RingHom.mem_ker,hz,map_sub,map_mul,map_mul,sub_eq_zero,
    read_back hc (basic_fit hi _ hp) a.point.co (a.point.backEq hc)]
  apply mul_right_cancel₀ (pow_ne_zero n (show U τ α q s k ≠ 0 from a.point.hu))
  rw [mul_assoc,mul_right_comm (a.ρ (readP α (denom q _ _ _)))]
  exact eq

theorem recover [NumberField K] (hi : InputData σ α q) (hu : verify q u = true) :
    LocalProblem α q := by
  have hs := hu
  simp only [R31Recipes58.verify,shaped,Bool.and_eq_true,neat,Bool.not_eq_true',
    List.any_eq_false,Bool.not_eq_false] at hs
  have fit : ∀ p ∈ u.1.1.1.1, Fits (dimQ q+1) p :=
    fun p hp => fit_clean (hs.1.1.2.1.1.1.2 p (List.mem_append_left _ hp))
  have nh : u.1.1.1.1 ≠ [] := by
    intro h
    have hn := hs.1.1.2.1.1.1.1.1
    simp [h] at hn
  obtain ⟨H,enc⟩ := aux_list _ fit α
  have hn : H ≠ [] := fun h => nh (List.map_eq_nil_iff.mp (enc.trans (by simp [h])))
  obtain ⟨e,cl⟩ := finite_closure α q u.1.1.1.1
  let s' : Spec := ((u.1.1.1.1,e),[],0)
  obtain ⟨F,k,τ,kt,av⟩ := pivot_fields hi
  refine ⟨H,hn,aux_span hi.isolated hu H enc,_,fit,enc,e,cl,?_⟩
  intro v hv J hj sub
  have hvo : v ∈ pivots q u.1.1 := hv
  have hb := exact_base hi.isolated hu hvo cl
  obtain ⟨l,hl,ne⟩ := coded_cover hi.isolated hu hvo J hj (hb.symm ▸ sub)
  have fr : Frame α q s' v l := transport_frame (s := u.1.1) (s' := s') rfl hb (coded_frame hi.isolated hu hl)
  obtain ⟨i,⟨a⟩⟩ := R31General64.lift_rows hi kt cl (av s' fit cl _ hv) fr hj sub ne
  exact ⟨l,untwist hi hu hl fit hb a,ne⟩

theorem equivalence : Equivalence := by
  intro f a req
  let r := observed req
  let := r.fld
  let := r.nf
  constructor
  · intro h
    obtain ⟨s,hp⟩ := to_projected r.input (reduce_one req h)
    exact (certification_iff req).mpr (R31Atlas59.compile r.input hp)
  rintro ⟨u,hu⟩
  exact recover r.input hu

theorem completed : Recovered := by
  rintro f a req ⟨j,hj⟩
  simp only [R31Walk57.execute,req.2.1,Bool.cond_false] at hj
  obtain ⟨_,hret,_⟩ := Part.mem_bind_iff.mp hj
  obtain ⟨_,hdata,_⟩ := Part.mem_bind_iff.mp hret
  obtain ⟨dom,_⟩ := hdata
  exact (equivalence f a req).mpr ((exact_domain _).mp ⟨_,dom,rfl⟩)

end R31Join65
end

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Join65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Assembly64 (Remaining MovingInputs OtherRequests Assembly AtEncoding Rest ServiceResult)
open R31Transport64 (NineProblem Strong)

open R31Roots57 R31Disc57 R31Expand56.Ready
open R31Assembly64 (Common Family Worked keys piece)
open R31Transport64 (suffice)

/-- The same torus map works before the encoding is specified. -/
def AllAt (f : Solver) : Prop :=
  let r := observed (live_request f 1)
  letI := r.fld
  let q := movingQ 1
  ∃ (F : Type) (_ : Field F) (τ : RingP r.K →+* F),
    RingHom.ker τ = ideal r.α [torusEq q] ∧
    ∀ h : Polys, (∀ z ∈ h, Fits (dimQ q+1) z) →
      h.map (readP r.α) = (movingH r.K q).map inc →
      ∀ e : Polys, Closure r.α q ((h,e),[],0) →
        let s : Spec := ((h,e),[],0)
        AtEncoding τ r.α q h e (Moving.P : r.K) ∧
        (∀ v ∈ pivots q s, Avoid r.α (baseI q s v) (Strong r.α q s v)) ∧
        Rest r.α q s ∧
        ∃ t : Family τ r.α q s (Moving.P : r.K), Worked t ∧
          ∃ tail : List (Patch F), let L := keys.map (piece t) ++ tail
            (∀ v ∈ pivots q s, Covers τ r.α q s (· ∈ L) v) ∧ Common (reg τ (dimQ q+1)) L

theorem all_at (f : Solver) (n : One f) : AllAt f := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  let q := movingQ 1
  have hi : InputData r.σ r.α (movingQ 1) := r.input
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,hj⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg hj
  have hp : (Moving.P : r.K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  obtain ⟨_,hm,_⟩ := moving_span hi.isolated hd
  obtain ⟨F,k,τ,kt,_,_,_,_,all⟩ := R31Assembly64.assemble f
  refine ⟨F,k,τ,kt,?_⟩
  intro h fit eq e cl
  let s : Spec := ((h,e),[],0)
  have a := all h fit eq e cl
  have av := a.1.1
  have d : R31Transport64.Data r.σ r.α (Moving.P : r.K) q s :=
    ⟨hi,hd,eq.trans hm,cl,hl,hg⟩
  have strong := suffice d hp hj kt av (n s fit d.ha cl)
  have rest : Rest r.α q s := by
    intro v hv _ Q hQ sub
    obtain ⟨l,hs,hn⟩ := strong v hv Q hQ sub
    exact ⟨l,hs.1,hn⟩
  obtain ⟨t,ok⟩ := a.1.2.2.2.2
  exact ⟨a,strong,rest,t,ok,(R31Assembly64.extend hi kt cl fit av t ok rest).2⟩

theorem remaining (f : Solver) (n : One f) : Remaining f := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  obtain ⟨_,_,_,_,all⟩ := all_at f n
  let q := movingQ 1
  have hi : InputData r.σ r.α q := r.input
  obtain ⟨h,fit,eq,e,cl⟩ := one_encoding hi (movingH r.K q)
  exact ⟨h,fit,eq,e,cl,(all h fit eq e cl).2.2.1⟩

theorem moving_inputs (n : NineInput) : MovingInputs :=
  fun f hf hp => remaining f (n f hf hp)

theorem join_exact : Consumer := by
  intro n other hs
  have un := R31Assembly64.complete_uniform (moving_inputs n) other
  exact ⟨un,R31Glue63.selected un,R31Glue63.strict un hs,R31General64.conditional un hs⟩

/-- Distinguish every shift using two graph identities in a single field. -/
theorem start_injective : Function.Injective Start := by
  intro M N e
  let f : Solver := fun _ => Part.none
  let r := observed (live_request f M)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ M) := r.input
  have eq : movingQ M = movingQ N := congrArg ask e
  have hg := (moving_graph hi).2.1
  have hn : InputData r.σ r.α (movingQ N) := eq ▸ hi
  rw [eq] at hg
  have h := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:r.K)))
    (hg.symm.trans (moving_graph hn).2.1)
  have hp : (Moving.P : r.K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  simp only [map_add,map_mul,map_sub,eval_C,eval_X,map_one,zero_sub,add_zero,mul_one] at h
  exact Nat.cast_injective (R := r.K) (neg_injective (mul_left_cancel₀ hp h))

theorem controls : Controls := by
  intro f
  let r := observed (live_request f 2)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ 2) := r.input
  have hg := (moving_graph hi).2.1
  rw [Nat.cast_ofNat] at hg
  refine ⟨live_request f 2,fun e => (by decide : (2:ℕ) ≠ 1) (start_injective e),hg,?_,?_⟩
  · intro he
    have hh := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:r.K))) (hg.symm.trans he)
    have hp : (Moving.P : r.K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
    simp only [map_add,map_mul,map_sub,eval_C,eval_X,map_one] at hh
    exact hp (by linear_combination -hh)
  simpa only [Nat.cast_ofNat] using (R31General64.family f 2 (by decide)).1

theorem execution_iff {f : Solver} (hr : Partrec f) (hp : Positive f) {a : State}
    (req : Required f a) : (∃ j, j ∈ execute f (serve service) discriminant a) ↔ Here req := by
  refine ⟨completed f a req,fun h => ?_⟩
  obtain ⟨b,hb,_⟩ := terminates ((equivalence f a req).mp h)
  obtain ⟨u,hu,he⟩ := before_answer hb
  obtain ⟨⟨t,ht,ha⟩,hn,K,hK,hN,σ,α,z,c,o,n,ambient,V,v,p,d,G,r,g,hfixed,hx,_⟩ := req
  have build := R31Differentials61.builders (R31Dim62.fields R31Finsect62.finiteSections)
  obtain ⟨M,hM⟩ := build f hr hp t ht a ha hn K hK hN σ α z c o n ambient V v p d G r g
    hfixed hx u hu
  rw [he] at hb
  have geom : Geometric (serve service) σ z V v a.1 a.2 p d g := by
    refine ⟨fill (ask a) (extract (ask a) u),Part.mem_map (fill (ask a)) hb,rfl,
      (ask_spec hfixed.1 hx hn).2.1,
      M.problem (R31Realize58.excluded K (R31Packet59.guard (ask a) u))
        a.1.2.2.1 (R31Realize58.quotaAt c o a.2) (R31Realize58.quota_pos c o a.2),α,?_⟩
    exact R31Packet59.invoiced hfixed hx hn hu hM
  obtain ⟨j,hj,_⟩ := paid (disc := discriminant) (enc := serve service) hfixed.1 hx hp
    (fun _ => by rw [hx.1];exact disc_spec hfixed.1.1 hfixed.1.2.1 (scene_dim hfixed.1))
    (fun _ => geom)
  exact ⟨j,hj⟩

theorem split_requests (mov : OtherMoving) (root : Roots) (child : Children) :
    OtherRequests := by
  intro f hr hp a ne req
  by_cases done : ∃ j, j ∈ execute f (serve service) discriminant a
  · exact completed f a req done
  by_cases away : Away a
  · obtain ⟨⟨t,ht,ha⟩,_⟩ := (R31General64.domain_iff hr hp a).mp req
    cases ht with
    | root d k hd hk =>
      have eq := Part.mem_unique ha (show seedState d k ∈ _ from by
        rw [(open_root d k).1];exact Part.mem_some _)
      subst a
      exact root f hr hp d k hd hk away done req
    | @edge t ht j hj i hi =>
      exact child f hr hp t ht j hj i hi a ha away done req
  unfold Away at away
  push Not at away
  obtain ⟨M,hm,h⟩ := away
  subst a
  have h1 : M ≠ 1 := fun e => ne (congrArg Start e)
  exact mov f hr hp M (by omega) req

theorem characterize : OtherRequests ↔ OtherMoving ∧ Roots ∧ Children := by
  refine ⟨fun other => ⟨?_,?_,?_⟩,fun h => split_requests h.1 h.2.1 h.2.2⟩
  · intro f hr hp M hm req
    exact other f hr hp _ (fun e => (show M ≠ 1 by omega) (start_injective e)) req
  · intro f hr hp d k _ _ away _ req
    exact other f hr hp _ (away 1 (by decide)) req
  intro f hr hp t _ j _ i _ a _ away _ req
  exact other f hr hp _ (away 1 (by decide)) req

theorem reduced : Reduced := fun n mov root child =>
  join_exact n (split_requests mov root child)

end R31Join65
end

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Join65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Assembly64 (Remaining MovingInputs OtherRequests Assembly AtEncoding Rest ServiceResult)
open R31Transport64 (NineProblem Strong)

open R31General64 (spanOne swing pr atRep contact_eq)
open R31Model59 (ev ev_subst ev_homog row tangent)
variable {K : Type} [Field K] {α p m : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec}

def rows (K : Type) [Field K] (m : K) (q : Request) : List (Small K (dimQ q+1)) :=
  Triple (C m) (X 0) (X ⟨min 1 (dimQ q),by omega⟩) (X ⟨min 2 (dimQ q),by omega⟩)

theorem three_span (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3) (m : K) :
    (rows K m q).length = 3 ∧ (rows K m q).map inc = Triple (C m) (X 0) (X 1) (X 2) ∧
    spanOne α q (rows K m q) := by
  refine ⟨rfl,by simp [rows,Triple,inc,hd,map_ofNat],?_⟩
  let H := rows K m q
  let I : Ideal (RingP K) := Ideal.span (insert (readP α (torusEq q))
    (Set.range (fun j : Fin H.length => inc (H.get j))))
  have ht : readP α (torusEq q) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hx : (X 0 * X 2 : RingP K) ∈ I := by
    apply Ideal.subset_span
    right
    exact ⟨⟨0,by change 0 < 3;decide⟩,by simp [H,rows,Triple,inc,hd]⟩
  rw [torus_read hc,hd] at ht
  have he : productX K 3 * X 3 = (X 1 * X 3) * (X 0 * X 2) := by
    simp [productX,show List.range 3 = [0,1,2] from rfl]
    ring
  rw [he] at ht
  change (1 : RingP K) ∈ I
  exact (sub_sub_cancel _ _ : (X 1 * X 3 * (X 0 * X 2) : RingP K) - (_ - 1) = 1) ▸ I.sub_mem (I.mul_mem_left (X 1 * X 3) hx) ht

def SetUp (α m : K) (q : Request) (s : Spec) :=
  dimQ q = 3 ∧ (∀ z ∈ s.1.1, Fits (dimQ q+1) z) ∧
  s.1.1.map (readP α) = Triple (C m) (X 0) (X 1) (X 2) ∧ Closure α q s

theorem SetUp.sizes (h : SetUp α m q s) :
    s.1.1.length = 3 ∧ widthQ q s = 12 ∧ (pivots q s).length = 12 ∧ (0,0) ∈ pivots q s := by
  have hl : s.1.1.length = 3 := by simpa [Triple] using congrArg List.length h.2.2.1
  rw [widthQ,pivots,h.1,hl]
  exact ⟨rfl,rfl,rfl,by decide⟩

theorem chosen [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3) (m : K) :
    ∃ h e : Polys, SetUp α m q ((h,e),[],0) := by
  obtain ⟨h,hf,eq,e,cl⟩ := one_encoding hi (rows K m q)
  exact ⟨h,e,hd,hf,eq.trans (three_span hi.isolated hd m).2.1,cl⟩

theorem of_twelve (f : Solver) (M : ℕ) (t : Twelve f M) :
    Here (live_request f M) := by
  obtain ⟨H,hl,_,hs,h,fit,enc,e,cl,_,_,sites⟩ := t
  exact ⟨H,fun h0 => by simp [h0] at hl,hs,h,fit,enc,e,cl,sites⟩

theorem scale_graph {A : Type} [CommRing A] (m p x y t : A) :
    p*(m*x-m)*(1+y)+m*t = m*(p*(x-1)*(1+y)+t) ∧
    p*(m*x-m)*y = m*(p*(x-1)*y) ∧
    (m*x)*(m*t) = m^2*(x*t) ∧
    (m*x-m)*(m*x)*(y-1) = m^2*((x-1)*x*(y-1)) ∧
    (m+1)*(m*t)+(m+1)*(m*x-m)^2*(y-1)+3*m*(m*x-m)*(m*x-m-1) =
      m*((m+1)*t+m*(m+1)*(x-1)^2*(y-1)+3*m*(x-1)*(m*(x-1)-1)) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

def seg {A : Type} [CommRing A] (m x y t : A) :=
  (Triple m x y t).flatMap fun a => [a,a*x,a*y,a*t]

def rhs {A : Type} [CommRing A] (m x y t : A) (j : ℕ) :=
  (seg m x y t)[j]?.getD 0

theorem natural {A B : Type} [CommRing A] [CommRing B] (r : A →+* B)
    (m x y t : A) (j : ℕ) : r (rhs m x y t j) = rhs (r m) (r x) (r y) (r t) j := by
  have e : (seg m x y t).map r = seg (r m) (r x) (r y) (r t) := by
    simp [seg,Triple,map_ofNat]
  rw [rhs,rhs,← e,List.getElem?_map]
  cases (seg m x y t)[j]? <;> simp

theorem segre (hc : Isolates (fieldQ q) (σ α)) (h : SetUp α m q s) (j : ℕ) :
    readP α (getP (embedP q s) j) = rhs (C m) (X 0) (X 1) (X 2) j := by
  have e : (embedP q s).map (readP α) = seg (C m) (X 0) (X 1) (X 2) := by
    rw [seg,← h.2.2.1,embedP,crossP,List.map_flatMap,List.flatMap_map]
    apply congrArg (fun g : Poly → List (RingP K) => s.1.1.flatMap g)
    funext a
    simp [errorPlus,h.1,show List.range 3 = [0,1,2] from rfl,read_mul hc,read_one,read_atom]
  rw [rhs,← e,List.getElem?_map,getP]
  cases (embedP q s)[j]? <;> simp [R31Atlas59.readP]

def deps : List ℕ := [4,5,6,7,8,9,10,11]

def relations {A : Type} [CommRing A] (m : A) (x : ℕ → A) : List A :=
  (x 0 - 1) :: deps.map (fun j => x j * (x 1 * x 3) - rhs m (x 1) (x 2) (x 3) j)

def cut {A : Type} [CommRing A] (m p : A) (x : ℕ → A) :=
  x 1 * x 2 * x 3 * (x 3 + p * (x 1 - m) * (1 + x 2))

def window (d : Poly) (rs : Polys) : Site := ((d,rs),([],[atom 1,atom 2,atom 3]),[])

theorem present [NumberField K] (hi : InputData σ α q) (m p : K) :
    ∃ (d : Poly) (rs : Polys), Fits 12 d ∧ readP α d = cut (C m) (C p) X ∧
      (∀ w ∈ rs, Fits 12 w) ∧ rs.map (readP α) = relations (C m) X := by
  let x : ℕ → Small K 12 := fun j => X ⟨min j 11,by omega⟩
  have hx (j : ℕ) (hj : j < 12) : inc (x j) = X j := by simp [x,inc,min_eq_left (by omega : j ≤ 11)]
  obtain ⟨d,hd,ed⟩ := write_small hi.isolated hi.primitive.2 (cut (C m) (C p) x)
  let L := relations (C m) x
  choose w fw ew using fun b : Small K 12 => write_small hi.isolated hi.primitive.2 b
  refine ⟨d,L.map w,hd,?_,?_,?_⟩
  · rw [ed]
    simp [cut,inc,x]
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact fw b
  rw [List.map_map,show (readP α ∘ w) = inc from funext ew]
  simp only [L,relations,List.map_cons,List.map_map]
  congr 1
  · simp [inc,x]
  apply List.map_congr_left
  intro j hj
  have hj' : j < 12 := (by decide : ∀ i ∈ deps, i < 12) j hj
  have he := hx j hj'
  unfold inc at he
  simp only [Function.comp_apply,inc,map_sub,map_mul,he]
  have en := natural (rename (fun i : Fin 12 => i.val) : Small K 12 →ₐ[K] RingP K).toRingHom (C m) (x 1) (x 2) (x 3) j
  simpa [x] using en

variable {d : Poly} {rs : Polys}

theorem eq_rel {A : Type} [CommRing A] (f : RingP K →+* A)
    (e : rs.map (readP α) = relations (C m) X) :
    (∀ w ∈ rs, f (readP α w) = 0) ↔
      f (X 0) = 1 ∧ ∀ j ∈ deps, f (X j) * (f (X 1) * f (X 3)) =
        rhs (f (C m)) (f (X 1)) (f (X 2)) (f (X 3)) j := by
  have a : (∀ w ∈ rs, f (readP α w) = 0) ↔ ∀ z ∈ rs.map (readP α), f z = 0 := by simp
  rw [a,e,relations]
  simp [natural,sub_eq_zero]

theorem rows_inside [NumberField K] (hi : InputData σ α q) (h : SetUp α m q s)
    (fit : ∀ w ∈ rs, Fits 12 w) (e : rs.map (readP α) = relations (C m) X) :
    ideal α rs ≤ ideal α (baseI q s (0,0)) := by
  obtain ⟨F,k,τ,ht,av⟩ := pivot_fields hi
  have hv := h.sizes.2.2.2
  have hw := h.sizes.2.1
  rcases av s h.2.1 h.2.2.2 _ hv with empty | ⟨r,pt,_⟩
  · rw [(Ideal.eq_top_iff_one _).mpr empty];exact le_top
  have slot0 : slot q (0,0) = 0 := by simp [slot]
  have a (j : ℕ) (hj : j < 12) :
      r (X j) * (τ (X 0) * τ (X 2)) = rhs (τ (C m)) (τ (X 0)) (τ (X 1)) (τ (X 2)) j := by
    have n := pt.norm j (hw.symm ▸ hj)
    rw [slot0,U,U,atT,atT,segre hi.isolated h,segre hi.isolated h,natural,natural] at n
    simpa [rhs,seg,Triple] using n
  have hn := pt.hu
  rw [slot0,U,atT,segre hi.isolated h,natural] at hn
  have hu : τ (X 0) * τ (X 2) ≠ 0 := by simpa [rhs,seg,Triple] using hn
  have e0 : r (X 0) = 1 := mul_right_cancel₀ hu (by simpa [rhs,seg,Triple] using a 0 (by decide))
  have e1 : r (X 1) = τ (X 0) := mul_right_cancel₀ hu (by
    rw [a 1 (by decide)];simp [rhs,seg,Triple,mul_comm])
  have e2 : r (X 2) = τ (X 1) := mul_right_cancel₀ hu (by
    rw [a 2 (by decide)];simp [rhs,seg,Triple,mul_comm])
  have e3 : r (X 3) = τ (X 2) := mul_right_cancel₀ hu (by
    rw [a 3 (by decide)];simp [rhs,seg,Triple,mul_comm])
  have kill : ∀ w ∈ rs, r (readP α w) = 0 := by
    rw [eq_rel r e,e1,e2,e3,pt.co]
    exact ⟨e0,fun j hj => a j ((by decide : ∀ i ∈ deps, i < 12) j hj)⟩
  apply (below_ideal _ _ _).mpr
  intro w hw'
  obtain ⟨x,hx⟩ := on_width (α := α) (m := widthQ q s) (hw.symm ▸ fit w hw')
  rw [← hx]
  apply (saturated hi ht h.2.2.2 hv pt.hu pt.co pt.norm).2
  change r (inc x) = 0
  rw [hx,kill w hw']

/-- Substitution in the localized equations works over arbitrary algebras. -/
theorem from_rows {A : Type} [CommRing A] [Algebra K A] (hi : Isolates (fieldQ q) (σ α))
    (h : SetUp α m q s) (x : ℕ → A) (x0 : x 0 = 1)
    (unit : IsUnit (x 1 * x 2 * x 3))
    (hr : ∀ j ∈ deps, x j * (x 1*x 3) =
      rhs (algebraMap K A m) (x 1) (x 2) (x 3) j) :
    ∀ b ∈ baseI q s (0,0), ev α x b = 0 := by
  obtain ⟨w,hw⟩ := unit.exists_right_inv
  let y := fun j : ℕ => if j = 0 then x 1 else if j = 1 then x 2 else if j = 2 then x 3 else w
  have u : IsUnit (x 1*x 3) := by
    have u' := IsUnit.mul_iff.mp unit
    exact (IsUnit.mul_iff.mp u'.1).1.mul u'.2
  have hy : ev α y (torusEq q) = 0 := by
    rw [R31Model59.tor_eq hi,h.1]
    simpa [y,show List.range 3 = [0,1,2] from rfl,mul_assoc] using hw
  have coord (j : ℕ) (hj : j < 12) :
      row α y (embedP q s) j = (x 1*x 3)*x j := by
    rw [R31Model59.row,← Ar.word_map,segre hi h]
    have en := natural (aeval y : RingP K →ₐ[K] A).toRingHom (C m) (X 0) (X 1) (X 2) j
    change aeval y (rhs (C m) (X 0) (X 1) (X 2) j) =
      rhs (aeval y (C m)) (aeval y (X 0)) (aeval y (X 1)) (aeval y (X 2)) j at en
    rw [aeval_C,aeval_X,aeval_X,aeval_X] at en
    rw [en]
    change rhs (algebraMap K A m) (x 1) (x 2) (x 3) j = _
    by_cases g : j ∈ deps
    · rw [← hr j g,mul_comm]
    have lo : j < 4 := by
      by_contra! he
      exact g ((by decide : ∀ i ∈ List.range 12, 4 ≤ i → i ∈ deps) j (List.mem_range.mpr hj) he)
    interval_cases j <;> simp [rhs,seg,Triple,x0]
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · simp [R31Model59.ev_sub,slot,x0]
  obtain ⟨⟨hb',deg⟩,van⟩ := h.2.2.2.1 _ hb
  have hz := eval_mem (Ideal.Quotient.eq_zero_iff_mem.mp van) y (by simpa using hy)
  have homog' : homog b = true := by
    simp only [homog,Bool.not_eq_true',List.any_eq_false,Bool.not_eq_false,same,decide_eq_true_eq]
    exact deg
  rw [ev_subst hi,R31Model59.ev_bound (fits_clean hb') (y := fun i => x 1 * x 3 * x i)
    (fun j hj => coord j (by rw [h.sizes.2.1] at hj;exact hj)),ev_homog homog'] at hz
  exact (u.pow _).mul_right_eq_zero.mp hz

theorem nondegenerate (hi : Isolates (fieldQ q) (σ α))
    (e : rs.map (readP α) = relations (C m) X)
    (J : Ideal (RingP K)) (hj : J.IsPrime) (hu : X 1 * X 3 ∉ J) :
    let L := rs ++ [atom 1,atom 2,atom 3]
    readP α (detP (fieldQ q) (L.map (jac 12))) ∉ J := by
  intro L hz
  have len : rs.length = 9 := by simpa [relations,deps] using congrArg List.length e
  let A := RingP K ⧸ J
  let π := Ideal.Quotient.mkₐ K J
  let x := fun i : ℕ => π (X i)
  have hπ : aeval x = π := by apply MvPolynomial.algHom_ext;intro i;rw [aeval_X]
  have zero : ev α x (detP (fieldQ q) (L.map (jac 12))) = 0 := by
    rw [← Ar.word_map,hπ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  obtain ⟨y,⟨i,lt,ne⟩,hy⟩ := Ar.jac_zero hi x L (by simp [L,len]) zero
  let f : RingP K →ₐ[K] DualNumber A := aeval (tangent x y)
  let g : RingP K →ₐ[K] DualNumber A := aeval (tangent x (fun _ => 0))
  have eq (z) (h : z ∈ L.map (readP α)) : f z = g z := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact hy b hb
  have E (j : ℕ) (hj' : j ∈ [1,2,3]) : f (X j) = g (X j) := by
    apply eq
    rw [List.map_append]
    apply List.mem_append_right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj'
    rcases hj' with rfl|rfl|rfl <;> simp [read_atom]
  have e1 := E 1 (by decide)
  have e2 := E 2 (by decide)
  have e3 := E 3 (by decide)
  have val : f (X i) = g (X i) := by
    by_cases dep : i ∈ deps
    · let w := rhs (C m) (X 1) (X 2) (X 3)
      have hz' := eq (X i * (X 1 * X 3) - w i) (by
        rw [List.map_append,e]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,dep,rfl⟩)))
      have ew : f (w i) = g (w i) := by
        change f.toRingHom (w i) = g.toRingHom (w i)
        unfold w
        have ef := natural (A := RingP K) (B := DualNumber A) f.toRingHom (C m) (X 1) (X 2) (X 3) i
        have eg := natural (A := RingP K) (B := DualNumber A) g.toRingHom (C m) (X 1) (X 2) (X 3) i
        refine ef.trans (Eq.trans ?_ eg.symm)
        change rhs (f (C m)) (f (X 1)) (f (X 2)) (f (X 3)) i =
          rhs (g (C m)) (g (X 1)) (g (X 2)) (g (X 3)) i
        rw [e1,e2,e3,show f (C m) = g (C m) by simp [f,g]]
      rw [map_sub,map_sub,ew,sub_left_inj,map_mul,map_mul f,map_mul g,map_mul g,e1,e3] at hz'
      have hn : x 1*x 3 ≠ 0 := by
        change π (X 1) * π (X 3) ≠ 0
        rw [← map_mul]
        exact fun h => hu (Ideal.Quotient.eq_zero_iff_mem.mp h)
      apply TrivSqZeroExt.ext
      · simp [f,g]
      have ex := congrArg TrivSqZeroExt.snd hz'
      apply mul_right_cancel₀ hn
      simpa [f,g] using ex
    have lo : i < 4 := by
      by_contra! ha
      exact dep ((by decide : ∀ j ∈ List.range 12, 4 ≤ j → j ∈ deps) i (List.mem_range.mpr lt) ha)
    interval_cases i
    · have he := eq (X 0-1) (by rw [List.map_append,e];exact List.mem_append_left _ List.mem_cons_self)
      rwa [map_sub,map_one,map_sub,map_one,sub_left_inj] at he
    · exact e1
    · exact e2
    · exact e3
  apply ne
  simpa [f,g] using congrArg TrivSqZeroExt.snd val

theorem frame12 [NumberField K] (hi : InputData σ α q) (h : SetUp α m q s)
    (B : pr K (readP α (boundary q (0,0))) = cut (C m) (C p) X)
    (fd : Fits 12 d) (ed : readP α d = cut (C m) (C p) X)
    (fit : ∀ w ∈ rs, Fits 12 w) (e : rs.map (readP α) = relations (C m) X) :
    Frame α q s (0,0) (window d rs) := by
  let l := window d rs
  have hw := h.sizes.2.1
  have len : rs.length = 9 := by simpa [relations,deps] using congrArg List.length e
  have hs : ideal α (baseI q s (0,0)) ≤ ideal α (siteI q s (0,0) l) :=
    fun x hx => (cons_ideal _ _ _ _).mpr ⟨0,x,hx,by simp⟩
  have er : readP α (reducedP q l) = 1 := read_one α
  have avoid (J : Ideal (RingP K)) (hj : J.IsPrime) (sub : ideal α (siteI q s (0,0) l) ≤ J) :
      readP α d ∉ J := by
    have inv := sub (gen α List.mem_cons_self)
    rw [inverseEq,read_sub,read_mul hi.isolated,read_one] at inv
    exact avoid_factor hj inv
  refine ⟨by simp [window,len,h.1,hw],h.1.symm,?_,?_,?_,?_,?_,?_⟩
  · rw [hw]
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact fd
    rcases List.mem_append.mp hb with hb|hb
    · exact fit b hb
    change b ∈ ([] ++ [atom 1,atom 2,atom 3]) at hb
    simp only [List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl <;> simp [Fits,atom]
  · intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hs (rows_inside hi h fit e (gen α hb)))
  · let I := ideal α (inverseEq (fieldQ q) d (widthQ q s) :: rs)
    let A := RingP K ⧸ I
    let π := Ideal.Quotient.mkₐ K I
    let x := fun j : ℕ => π (X j)
    have hπ : aeval x = π := by apply MvPolynomial.algHom_ext;intro i;rw [aeval_X]
    have rr := (eq_rel π.toRingHom e).mp (fun w hw' =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (gen α (List.mem_cons_of_mem _ hw')))
    have hu : π (readP α (inverseEq (fieldQ q) d (widthQ q s))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (gen α List.mem_cons_self)
    rw [inverseEq,read_sub,read_mul hi.isolated,read_one,ed,cut,map_sub,map_one,
      sub_eq_zero,map_mul,map_mul π,map_mul π,map_mul π] at hu
    have unit : IsUnit (x 1 * x 2 * x 3) :=
      (IsUnit.mul_iff.mp (IsUnit.of_mul_eq_one _ hu)).1
    intro b hb
    have hb' := from_rows hi.isolated h x rr.1 unit rr.2 b hb
    rw [← Ar.word_map,hπ] at hb'
    exact hb'
  · intro J hj sub
    have ne := avoid J hj sub
    rw [ed,cut] at ne
    have ht : X 1 * X 3 ∉ J := by
      intro hx
      apply ne
      rw [mul_right_comm (X 1 : RingP K) (X 2) (X 3)]
      exact J.mul_mem_right _ (J.mul_mem_right _ hx)
    refine ⟨_,List.mem_cons_self,?_⟩
    rw [frameJ,hw]
    simpa only [window,List.append_nil] using nondegenerate hi.isolated e J hj ht
  · apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (cons_ideal _ _ _ _).mpr ⟨readP α (boundary q (0,0)),0,zero_mem _,by rw [er,mul_one,add_zero]⟩
  intro J hj sub
  have sub' : ideal α (siteI q s (0,0) l) ≤ J :=
    fun x hx => sub ((cons_ideal _ _ _ _).mpr ⟨0,x,hx,by simp⟩)
  exfalso
  apply avoid J hj sub'
  let π := Ideal.Quotient.mk J
  have h0 : π (X 0) = π 1 := by
    have hh : π (readP α (subP (atom (slot q (0,0))) unitP)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (sub' (hs (gen α List.mem_cons_self)))
    simpa [read_sub,read_atom,read_one,slot,sub_eq_zero] using hh
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π _ = 0
  rw [ed,← B,pr,atRep π 0 1 h0]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (sub (gen α List.mem_cons_self))

theorem active [NumberField K] (hi : InputData σ α q) (h : SetUp α m q s)
    (hm : m ≠ 0) (B : pr K (readP α (boundary q (0,0))) = cut (C m) (C p) X) :
    ∃ l : Site, readP α l.1.1 = cut (C m) (C p) X ∧ Test α q s (0,0) l ∧
      ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (baseI q s (0,0)) ≤ J ∧ readP α l.1.1 ∉ J := by
  obtain ⟨d,rs,fd,ed,fit,e⟩ := present hi m p
  have frame := frame12 hi h B fd ed fit e
  let x : ℕ → K := fun j => if j = 0 then 1 else if j = 1 then m else
    if j = 2 then -1 else if j = 3 then 1 else rhs m m (-1) 1 j / m
  have x0 : x 0 = 1 := rfl
  have x1 : x 1 = m := rfl
  have x2 : x 2 = -1 := rfl
  have x3 : x 3 = 1 := rfl
  have unit : IsUnit (x 1 * x 2 * x 3) := by simp [x1,x2,x3,hm]
  have hr (j) (hj : j ∈ deps) :
      x j * (x 1*x 3) = rhs (algebraMap K K m) (x 1) (x 2) (x 3) j := by
    have lo := (by decide : ∀ i ∈ deps, 4 ≤ i) j hj
    rw [x1,x2,x3]
    simp [x,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,show j ≠ 3 by omega,hm]
  let J := RingHom.ker (MvPolynomial.eval x)
  have hj : J.IsPrime := RingHom.ker_isPrime _
  have sub : ideal α (baseI q s (0,0)) ≤ J := by
    apply (below_ideal _ _ _).mpr
    intro b hb
    have hz := from_rows hi.isolated h x x0 unit hr b hb
    rw [← Ar.word_map] at hz
    exact hz
  have hn : readP α d ∉ J := by simp [J,RingHom.mem_ker,ed,cut,x1,x2,x3,hm]
  obtain ⟨F,k,τ,kt,av⟩ := pivot_fields hi
  obtain ⟨i,⟨a⟩⟩ := R31General64.lift_rows hi kt h.2.2.2
    (av s h.2.1 h.2.2.2 _ h.sizes.2.2.2) frame hj sub hn
  refine ⟨window d rs,ed,R31General64.open_test hi h.2.2.2 a ?_,J,hj,sub,hn⟩
  rw [a.principal]
  change a.ρ (readP α (boundary q (0,0))) = a.ρ (readP α d)
  have h0 : a.ρ (X 0) = 1 := by
    simpa [LocalRows.y,slot,coordP] using a.y_unit hi.isolated
  rw [ed,← B,pr,atRep a.ρ 0 1 (by rw [h0,map_one])]

/-- No extra quantifier cost for a specified ordered family. The same sites
and witnesses work for every representative and every finite closure. -/
theorem change_words {s' : Spec} {v : Pivot} {l : Site}
    (hw : widthQ q s = widthQ q s')
    (hb : ideal α (baseI q s v) = ideal α (baseI q s' v)) (t : Test α q s v l) :
    Test α q s' v l := by
  refine ⟨transport_frame hw hb t.frame,?_⟩
  have bi : ideal α (both q s v l) = ideal α (both q s' v l) := by
    rw [both,both,torusI,torusI,hw]
    exact same_cons (same_cons hb _) _
  intro b hh
  rw [← bi]
  unfold factorLeft denom frameJ pullJ back
  rw [← hw]
  exact t.sections b hh

theorem all_representatives [NumberField K] (hi : InputData σ α q) {s' : Spec}
    (h : SetUp α m q s) (h' : SetUp α m q s')
    (closed : ∀ v ∈ pivots q s, Avoid α (baseI q s v) (Test α q s v)) :
    ∀ v ∈ pivots q s', Avoid α (baseI q s' v) (Test α q s' v) := by
  have eq := h.2.2.1.trans h'.2.2.1.symm
  have he := same_ideal hi.isolated eq h.2.2.2 h'.2.2.2
  have hw := h.sizes.2.1.trans h'.sizes.2.1.symm
  intro v hv J hj sub
  have eb : ideal α (baseI q s v) = ideal α (baseI q s' v) := same_cons he _
  have hv' : v ∈ pivots q s := by simpa only [pivots,h.sizes.1,h'.sizes.1] using hv
  obtain ⟨l,d,hn⟩ := closed v hv' J hj (eb.symm ▸ sub)
  exact ⟨l,change_words hw eb d,hn⟩

def BoundaryOnly (α m p : K) (q : Request) (s : Spec) : Prop :=
  ∀ v ∈ pivots q s, ∀ J : Ideal (RingP K), J.IsPrime → ideal α (baseI q s v) ≤ J →
    (v = (0,0) → cut (C m) (C p) X ∈ J) →
    ∃ l, Test α q s v l ∧ readP α l.1.1 ∉ J

def WindowResult (f : Solver) (M : ℕ) : Prop :=
  let r := observed (live_request f M)
  letI := r.fld
  let q := movingQ M
  let m := (M : r.K)
  let p := (Moving.P : r.K)
  ∃ h e : Polys, let s : Spec := ((h,e),[],0)
    SetUp r.α m q s ∧ widthQ q s = 12 ∧ (pivots q s).length = 12 ∧
    (∃ l : Site, readP r.α l.1.1 = cut (C m) (C p) X ∧ Test r.α q s (0,0) l ∧
      ∃ J : Ideal (RingP r.K), J.IsPrime ∧ ideal r.α (baseI q s (0,0)) ≤ J ∧ readP r.α l.1.1 ∉ J) ∧
    (BoundaryOnly r.α m p q s → Twelve f M)

theorem moving_window (f : Solver) (M : ℕ) (hM : 0 < M) : WindowResult f M := by
  let r := observed (live_request f M)
  let := r.fld
  let := r.nf
  let q := movingQ M
  let m := (M : r.K)
  let p := (Moving.P : r.K)
  have hi : InputData r.σ r.α (movingQ M) := r.input
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,_⟩ := moving_graph hi
  have B : pr r.K (readP r.α (boundary q (0,0))) = cut (C m) (C p) X := by
    simpa only [pr,cut,swing,sub_neg_eq_add] using contact_eq hi.isolated hd hl p m hg
  obtain ⟨h,e,H⟩ := chosen hi hd m
  obtain ⟨l,ed,ht,J,hj,hs,ne⟩ := active hi H (Nat.cast_ne_zero.mpr hM.ne') B
  refine ⟨h,e,H,H.sizes.2.1,H.sizes.2.2.1,⟨l,ed,ht,J,hj,hs,ne⟩,fun rem => ?_⟩
  obtain ⟨len,he,span⟩ := three_span hi.isolated hd m
  refine ⟨rows r.K m q,len,he,span,h,H.2.1,H.2.2.1.trans he.symm,e,H.2.2.2,
    H.sizes.2.1,H.sizes.2.2.1,?_⟩
  intro v hv Q hQ sub
  by_cases b : v = (0,0) → cut (C m) (C p) X ∈ Q
  · exact rem v hv Q hQ sub b
  push Not at b
  obtain ⟨rfl,hq⟩ := b
  exact ⟨l,ht,by rw [ed];exact hq⟩

end R31Join65
end

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Join65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Assembly64 (Remaining MovingInputs OtherRequests Assembly AtEncoding Rest ServiceResult)
open R31Transport64 (NineProblem Strong)

/-- The diagonal family uses the same rational template for every positive shift. -/
def diagonalRows {A : Type} [CommRing A] (m x y t : A) :=
  let b := x-m
  [x*t,b*x*(y-1),2*m*t+2*b^2*(y-1)+3*b*(b-m)]

theorem diagonal_rows {A : Type} [CommRing A] (m x y t : A) :
    diagonalRows m (m*x) y (m*t) = (Triple 1 x y t).map (m^2 * ·) := by
  simp only [diagonalRows,Triple,List.map_cons,List.map_nil,List.cons.injEq]
  refine ⟨?_,?_,?_,trivial⟩ <;> ring

theorem distinct_rows :
    (Triple (2:ℚ) 3 1 0)[2]? = some 0 ∧
    (diagonalRows (2:ℚ) 3 1 0)[2]? = some (-3 : ℚ) := by
  norm_num [diagonalRows,Triple]

def multipliers {K : Type} [Field K] (m : K) : Fin 4 → K := ![1,m,1,m]

theorem diagonal_units {K : Type} [Field K] {m : K} (hm : m ≠ 0) (j : Fin 4) :
    multipliers m j ≠ 0 ∧
    (∏ i : Fin 4, multipliers m i / multipliers m j) = m^2 / multipliers m j ^ 4 := by
  constructor
  · fin_cases j <;> simp [multipliers,hm]
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Fin.prod_univ_four]
  simp [multipliers,sq]

theorem diagonal_contact {A : Type} [CommRing A] (m p h x y t z : A) :
    let G := h^2 * (h*t+p*(x-h)*(h+y))
    let G' := (z*h)^2 * ((z*h)*(m*z*t)+p*(m*z*x-m*(z*h))*(z*h+z*y))
    G' = m*z^4 * G ∧
    (z*h)*(m*z*x)*(z*y)*(m*z*t)*G' = m^3*z^8*(h*x*y*t*G) := by
  dsimp only
  constructor <;> ring

open Matrix in
theorem jacobian_scale {K : Type} [Field K] (m z : K) (J P B : Matrix (Fin 12) (Fin 12) K) :
    let r : Fin 12 → K := fun i =>
      if i = 9 then m*z^2 else if i = 10 then z^2 else if i = 11 then m*z^2 else 1
    (J * B).det = J.det * B.det ∧
    (diagonal r * P * B).det = m^2*z^6 * P.det * B.det := by
  intro r
  rw [det_mul,det_mul,det_mul,det_diagonal]
  have prod : (∏ i : Fin 12, r i) = m^2*z^6 := by
    simp [Fin.prod_univ_succ,r]
    ring
  rw [prod]
  exact ⟨rfl,rfl⟩

/-- The signed comparison is covariant even at zeros of the graph.
B denotes the determinant of the inverse coordinate change. -/
theorem section_scale {K : Type} [Field K] (m z B E P J h x y t G b a : K)
    (hm : m ≠ 0) (hz : z ≠ 0) (hB : B ≠ 0) :
    E*(m^2*z^6*P*B)*(z*h)^4*(m*b) =
      (J*B)*(z*h)^3*(m*z*x)*(z*y)*(m*z*t)*(m*z^4*G)*a ↔
    E*P*h^4*b = J*h^3*x*y*t*G*a := by
  let D := m^3*z^10*B
  have hD : D ≠ 0 := by unfold D; positivity
  constructor
  · intro he
    apply mul_left_cancel₀ hD
    unfold D
    linear_combination he
  intro he
  linear_combination m^3*z^10*B*he

end R31Join65
end

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Join65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Assembly64 (Remaining MovingInputs OtherRequests Assembly AtEncoding Rest ServiceResult)
open R31Transport64 (NineProblem Strong)

open R31Roots57 R31Disc57 R31Expand56.Ready

/-- Use the witnesses at the selected closure and require new tests only off
the proved window. The chosen triple is in the target field of this request. -/
def Remainder12 :=
  ∀ f : Solver, Partrec f → Positive f → ∀ M : ℕ, 1 < M →
    let r := observed (live_request f M)
    letI := r.fld
    let q := movingQ M
    let m := (M : r.K)
    let p := (Moving.P : r.K)
    ∀ h e : Polys, let s : Spec := ((h,e),[],0)
      SetUp r.α m q s → BoundaryOnly r.α m p q s

theorem exact_width : Remainder12 ↔
    ∀ f : Solver, Partrec f → Positive f → ∀ M : ℕ, 1 < M → Twelve f M := by
  constructor
  · intro b f hr hp M hm
    obtain ⟨h,e,z,_,_,_,lift⟩ := moving_window f M (by omega)
    exact lift (b f hr hp M hm h e z)
  intro all f hr hp M hm
  let r := observed (live_request f M)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ M) := r.input
  obtain ⟨_,_,he,_,h,fit,eq,e,cl,_,_,sites⟩ := all f hr hp M hm
  have z : SetUp r.α (M : r.K) (movingQ M) ((h,e),[],0) :=
    ⟨(moving_rank hi).1,fit,eq.trans he,cl⟩
  dsimp only
  intro h' e' z' v hv J hj sub _
  exact all_representatives hi z z' sites v hv J hj sub

theorem moving_other (b : Remainder12) : OtherMoving := by
  intro f hr hp M hm req
  obtain ⟨h,e,z,_,_,_,lift⟩ := moving_window f M (by omega)
  exact of_twelve f M (lift (b f hr hp M hm h e z))

theorem apply_original (n : NineInput) (o : OtherRequests) (hs : solveSpec) :
    Result ∧ ∃ f : Solver, Partrec f ∧
      (∀ u (P : OAI.NumberTheory.EffectiveVojta.Solvers.Problem) (a : P.K), P.Encoded a u →
        ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C) ∧
      Assembly f ∧ AllAt f ∧ Remaining f ∧
      (let r := observed (live_request f 1)
       letI := r.fld
       LocalProblem r.α (movingQ 1) ∧ Relative r.α (movingQ 1)) ∧
      (∀ a, Required f a → ∃ r ∈ service (ask a), Equations (ask a) r) := by
  obtain ⟨_,_,_,_,f,hr,hp,assem,loc,app⟩ :=
    R31Assembly64.full_application (moving_inputs n) o hs
  exact ⟨join_exact n o hs,f,hr,hp,assem,all_at f (n f hr hp),remaining f (n f hr hp),loc,app⟩

theorem apply_reduced (n : NineInput) (m : OtherMoving) (r : Roots) (c : Children)
    (hs : solveSpec) : R31Glue63.Uniform ∧ ServiceResult ∧ Frozen.Statement ∧
    SkolemPositivity.Statement := (apply_original n (split_requests m r c) hs).1

theorem apply_window (n : NineInput) (b : Remainder12) (r : Roots) (c : Children)
    (hs : solveSpec) : SkolemPositivity.Statement :=
  (apply_reduced n (moving_other b) r c hs).2.2.2

theorem actual_two (f : Solver) :
    Required f (Start 2) ∧ Start 2 ≠ Start 1 ∧ WindowResult f 2 ∧ WindowResult f 1 :=
  ⟨(controls f).1,(controls f).2.1,moving_window f 2 (by decide),moving_window f 1 (by decide)⟩

#check (R31Join65.completed : Recovered)
#check (R31Join65.equivalence : Equivalence)
#check (R31Join65.controls : Controls)
#check (R31Join65.join_exact : Consumer)
#check (R31Join65.reduced : Reduced)
#check (R31Join65.remaining : ∀ f, One f → Remaining f)
#check (R31Join65.characterize : OtherRequests ↔ OtherMoving ∧ Roots ∧ Children)
#check (R31Join65.moving_window : ∀ f M, 0 < M → WindowResult f M)
#check (R31Join65.apply_reduced : NineInput → OtherMoving → Roots → Children → solveSpec → Result)
#check (R31Join65.apply_window : NineInput → Remainder12 → Roots → Children → solveSpec →
  SkolemPositivity.Statement)
#check (R31Glue63.endpoint : R31Glue63.Uniform → solveSpec → SkolemPositivity.Statement)
end R31Join65
end
