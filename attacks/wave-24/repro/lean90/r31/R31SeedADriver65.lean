import R31SeedA65
import R31SeedAFreeze65
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31SeedA65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63 R31Transport64
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ r : RingP K →+* F} {l : Site}

open R31Pivots63 (vars bounded get_map Uval tor_vals)
open Kind
variable {e : Kind}

theorem assigned : Assigned := seedsA

theorem joinNine (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    letI := r.nf
    let q := movingQ 1
    Restrict r.α q [29,46,45,27] → NineProblem r.α q := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  dsimp only
  intro h s fit read cl w hw hit
  have disj : ∀ z ∈ ([0,14,22,29,46,45,3,15,27] : List ℕ),
      z ∈ ([0,14,22,3,15] : List ℕ) ∨ z ∈ ([29,46,45,27] : List ℕ) := by decide
  rcases disj _ hit with a|b
  · exact seedsA f s fit read cl w hw a
  exact h s fit read cl w hw b

theorem consumer : ConsumerA := by
  intro f
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  dsimp only
  intro h
  exact observedNine f (joinNine f h)

theorem miss : Miss := by
  intro K _ p hp
  exact ⟨0,-p,0,by simp [hp]⟩

/-- The surviving source at 22 is lifted back to a legal seed on
the original chart 14 at a prime where the plain jk cut vanishes. -/
theorem trial [NumberField K] (h : Input σ α p q s τ) : Trial α p q s := by
  let r := MvPolynomial.eval (form s1 (0:K) (-p⁻¹) 0)
  have hr (n : ℕ) : r (X n) = form s1 (0:K) (-p⁻¹) 0 n := by simp [r]
  have sol : Sol s1 (fun z => r (X z)) :=
    (recover _ (0:K) (-p⁻¹) 0 (e := s1) (fun z _ => hr z)).2.2.2
  have hz : Z α r (baseI q s (3,2)) := (equations h.hi h.hd h.ha h.cl s1 r).mpr sol
  have out : Outside (RingHom.ker r) := by
    simp [Outside,RingHom.mem_ker,hr,form,seg,fac]
  have ev := width h.hi.isolated h.hd h.ha s1
  have ew := width h.hi.isolated h.hd h.ha (ar false false)
  have pv : slot q (3,2) = 14 := ev.2.2.2
  have pw : slot q (5,2) = 22 := ew.2.2.2
  have d : r (X 22) = -p⁻¹ := by norm_num [hr,form,seg,fac]
  have hn : r (X 22) ≠ 0 := by rw [d];simp [h.hp]
  have hx : r (X (slot q (5,2))) ≠ 0 := by rwa [pw]
  let t := norm r (r (X 22))⁻¹
  have bs : Z α t (baseI q s (5,2)) := by
    unfold t
    rw [← pw]
    exact (moveBase h.cl r _ (mul_inv_cancel₀ hx)).mpr ((splitBase r).mp hz).2
  have keep (k : ℕ) (m : X k ∈ RingHom.ker r) : X k ∈ RingHom.ker t := by
    rw [RingHom.mem_ker];simp [t,R31Transport64.norm,RingHom.mem_ker.mp m]
  have ot : Outside (RingHom.ker t) := ⟨keep _ out.1,keep _ out.2.1,keep _ out.2.2⟩
  obtain ⟨a,sd,hs⟩ := seed22 h _ (RingHom.ker_isPrime t) bs ot
    (by rw [pw];unfold Guard;omega)
  obtain ⟨b,sb,nb,head⟩ := liftAt h (v := (3,2)) (w := (5,2)) ev.2.1 ew.2.1 r hz hx sd
    (by rw [pw];exact hs)
  rw [pv] at head
  have value (n) : t (X n) = form s1 (0:K) (-p⁻¹) 0 n * (-p) := by
    simp [t,R31Transport64.norm,d,hr]
  have h46 : t (X 46) = 1 := by norm_num [value,form,seg,fac,h.hp]
  have h10 : t (X 10) = 0 := by norm_num [value,form,seg,fac]
  have h14 : t (X 14) = -p := by norm_num [value,form,seg,fac]
  refine ⟨r,RingHom.ker_isPrime _,ev.2.1,pv,hz,out,by rw [pv];unfold Guard;omega,
    hn,by simp [r],h46,h10,h14,?_,?_,⟨a,sd,hs⟩,b,sb,nb,head⟩
  · change t _ + _ * (1 + t _) = 0
    rw [h14,h10];ring
  · change t _ * t _ ≠ 0
    rw [h46,h14];simp [h.hp]

theorem legal : Legal := by
  intro f
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  let q := movingQ 1
  have hi : InputData r.σ r.α q := r.input
  obtain ⟨h,fit,eq,e,cl⟩ := one_encoding hi (movingH r.K q)
  let s : Spec := ((h,e),[],0)
  obtain ⟨_,hm,_⟩ := moving_span hi.isolated (moving_rank hi).1
  obtain ⟨F,k,t,d⟩ := input (s := s) hi fit (eq.trans hm) cl
  exact ⟨s,fit,eq.trans hm,cl,trial d⟩
end R31SeedA65
end
