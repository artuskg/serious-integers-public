import R31Query57

set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
noncomputable section
namespace R31Target57
open Polynomial IntermediateField NumberField
open R31Effective R31Expand56 R31Producer57 R31Relations57 R31Places57 R31Query57
open R31Finite57 R31Pullback57 R31Successors57 R31Walk57 R31Roots57 R31Disc57
open R31Expand56.Ready Row31 Row31.Machine Row31.Ladder Row31.Phase
open SkolemPositivity.Arithmetic.Roth.Positivity SkolemPositivity.Arithmetic.Roth.Subspace
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α : K} {z : ℂ} {c : FieldCode}
  {r : ℕ} {g : Fin r → Kˣ} {x : Node} {p : ℕ → K[X]} {b : ℕ → K} {N : ℕ}
  {l : List Fr} {n : ℕ} {V : ℕ → AbsoluteValue K ℝ} {v : AbsoluteValue K ℝ}

/- Normalize the finite representatives in the mathematical invariant.
The code only compares words and uses the same tolerance for every choice. -/
theorem below_prime (w : FinitePlace K) (hN : 0 < N) (hw : w (N : K) < 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ w (p : K) < 1 := by
  induction N using Nat.recOnMul with
  | zero => omega
  | one => simp at hw
  | prime p hp => exact ⟨p,hp,dvd_refl p,hw⟩
  | mul a b ha hb =>
    rw [Nat.cast_mul,map_mul] at hw
    have h1 : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hN)
    have h2 : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hN)
    by_cases h : w (a : K) < 1
    · obtain ⟨p,hp,hd,he⟩ := ha h1 h
      exact ⟨p,hp,dvd_mul_of_dvd_left hd b,he⟩
    · have h' := le_antisymm (below_one w a) (le_of_not_gt h)
      rw [h',one_mul] at hw
      obtain ⟨p,hp,hd,he⟩ := hb h2 hw
      exact ⟨p,hp,dvd_mul_of_dvd_right hd a,he⟩

theorem local_degree (w : FinitePlace K) {p : ℕ} (hp : p.Prime) (hw : w (p : K) < 1) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Module.finrank ℚ K ∧ w (p : K) * (p : ℝ)^d = 1 := by
  let I := w.maximalIdeal.asIdeal
  let J := Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))
  have hd := map_dvd Ideal.absNorm (pow_multiplicity_dvd I J)
  rw [map_pow,show J = Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) from rfl,
    Ideal.absNorm_span_singleton,Algebra.norm_natCast,RingOfIntegers.rank,
    Int.natAbs_pow,Int.natAbs_natCast] at hd
  obtain ⟨d,hD,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hh := w.apply_mul_absNorm_pow_eq_one (Nat.cast_ne_zero (R := 𝓞 K) |>.mpr hp.ne_zero)
  have ht : w (p : K) * (p : ℝ)^d = 1 := by
    rw [← Nat.cast_pow,← he,Nat.cast_pow]
    simpa [I,J] using hh
  refine ⟨d,?_,hD,ht⟩
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,pow_zero,mul_one] at ht
  exact hw.ne ht

theorem take_root (w : FinitePlace K) (d : ℕ) (hd : 0 < d) :
    ∃ v : AbsoluteValue K ℝ, ∀ x, v x ^ d = w x := by
  let e := (d : ℝ)⁻¹
  let f := fun x => w x ^ e
  have h (x) : 0 ≤ f x := Real.rpow_nonneg (w.val.nonneg _) _
  have hf (x) : f x ^ d = w x := Real.rpow_inv_natCast_pow (w.val.nonneg _) hd.ne'
  have hm (x y) : f (x*y) = f x * f y := by
    rw [show f (x*y) = w (x*y) ^ e from rfl,map_mul]
    exact Real.mul_rpow (w.val.nonneg x) (w.val.nonneg y)
  have hz (x) : f x = 0 ↔ x = 0 := by
    rw [← pow_eq_zero_iff hd.ne',hf]
    exact w.val.eq_zero
  have ha (x y) : f (x+y) ≤ f x + f y := by
    have he : 0 ≤ e := by unfold e; positivity
    rcases le_total (w x) (w y) with hxy | hyx
    · exact (Real.rpow_le_rpow (w.val.nonneg _) ((w.add_le x y).trans (max_le hxy le_rfl)) he).trans
        (le_add_of_nonneg_left (h x))
    · exact (Real.rpow_le_rpow (w.val.nonneg _) ((w.add_le x y).trans (max_le le_rfl hyx)) he).trans
        (le_add_of_nonneg_right (h y))
  exact ⟨⟨⟨f,hm⟩,h,hz,ha⟩,hf⟩

def Normal (N : ℕ) (v : AbsoluteValue K ℝ) :=
  (∃ ρ : K →+* ℂ, ∀ y, v y = ‖ρ y‖) ∨
    ∃ (w : FinitePlace K) (p d : ℕ), p.Prime ∧ p ∣ N ∧ 0 < d ∧ d ≤ Module.finrank ℚ K ∧
      (∀ y, v y ^ d = w y) ∧ v (p : K) * (p : ℝ) = 1

theorem normalize (w : FinitePlace K) (hN : 0 < N) (hw : w (N : K) < 1) :
    ∃ (v : AbsoluteValue K ℝ) (d : ℕ), Normal N v ∧ 0 < d ∧ d ≤ Module.finrank ℚ K ∧
      ∀ y, v y ^ d = w y := by
  obtain ⟨p,hp,hp',hw'⟩ := below_prime w hN hw
  obtain ⟨d,hd,hD,he⟩ := local_degree w hp hw'
  obtain ⟨v,hv⟩ := take_root w d hd
  refine ⟨v,d,.inr ⟨w,p,d,hp,hp',hd,hD,hv,?_⟩,hd,hD,hv⟩
  apply (pow_left_inj₀ (mul_nonneg (v.nonneg _) (Nat.cast_nonneg _)) zero_le_one hd.ne').mp
  rw [mul_pow,hv,he,one_pow]

theorem normal_initial (hc : Isolates c z) (h : Based z l σ g) (hf : FreeWords g)
    (hs : σ α = z) (ha : ArchAccounts c α) (hD : dim c = Module.finrank ℚ K) :
    ∃ V : ℕ → AbsoluteValue K ℝ,
      (∀ i < (inventory c l (dim c)).length,
        Models α (separator c l) g (getDesc (inventory c l (dim c)) i) (V i)) ∧
      (∀ i, Normal (separator c l) (V i)) ∧
      Detect V (List.range (inventory c l (dim c)).length).toFinset (wordsGroup g) := by
  classical
  obtain ⟨W,hW⟩ := represented hc h hD ha
  have hS := (separated σ g hf hc h).1
  let s := inventory c l (dim c)
  have ex (i : ℕ) : ∃ v : AbsoluteValue K ℝ, Normal (separator c l) v ∧
      (i < s.length → Models α (separator c l) g (getDesc s i) v) := by
    by_cases hi : i < s.length
    · have hm : Models α (separator c l) g (getDesc s i) (W i) := hW i hi
      unfold Models at hm ⊢
      by_cases he : (getDesc s i).1 = true
      · rw [ite_eq_left he] at hm
        obtain ⟨ρ,hρ,hv⟩ := hm
        exact ⟨W i,.inl ⟨ρ,hv⟩,fun _ => by rw [ite_eq_left he]; exact ⟨ρ,hρ,hv⟩⟩
      · rw [ite_eq_right he] at hm
        obtain ⟨w,_,hw,_⟩ := hm
        obtain ⟨v,d,hv,hd,hD',hv'⟩ := normalize w hS hw.1
        exact ⟨v,hv,fun _ => by rw [ite_eq_right he]; exact ⟨w,d,hw,hd,hD',hv'⟩⟩
    · exact ⟨NumberField.place σ,.inl ⟨σ,fun _ => rfl⟩,fun h => (hi h).elim⟩
  choose V hv hm using ex
  exact ⟨V,hm,hv,by rw [List.toFinset_range]; exact detect_inventory hc h hf hs ha hD hm⟩

theorem shift (hN : 0 < N) (hv : Normal N v) :
    ∃ (p : ℕ) (y : K), 1 < p ∧ p ≤ N+2 ∧ (y = ((4 : K)⁻¹) ∨ y = (p : K)^2) ∧
      y ≠ 0 ∧ v y * 4 ≤ 1 := by
  rcases hv with ⟨ρ,hρ⟩|⟨w,p,d,hp,hd,_,_,_,he⟩
  · refine ⟨2,(4 : K)⁻¹,by decide,by omega,.inl rfl,by norm_num,?_⟩
    rw [hρ,map_inv₀,show ρ (4 : K) = 4 by simpa using map_natCast ρ 4]
    norm_num
  · refine ⟨p,(p : K)^2,hp.one_lt,(Nat.le_of_dvd hN hd).trans (by omega),.inr rfl,
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero),?_⟩
    rw [map_pow]
    have h : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    calc
      _ ≤ v (p : K)^2 * (p : ℝ)^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = 1 := by rw [← mul_pow,he,one_pow]

def Fixed (σ : K →+* ℂ) (α : K) (z : ℂ) (c : FieldCode) (o : List Fr)
    (ambient : Fin n → Kˣ) (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ) :=
  Scene σ α z c o ambient V ∧ 0 < separator c o ∧
    (∀ i, Normal (separator c o) (V i)) ∧ v = NumberField.place σ ∧ (minimal c).Represents α ∧ FreeWords ambient

theorem fixed_target {o : List Fr} {ambient : Fin n → Kˣ}
    (h : Fixed σ α z c o ambient V v) (a : Context) :
    Normal (separator c o) (target v V a) := by
  rw [target]
  cases a.2.2.1.1 with
  | true => exact .inl ⟨σ,fun y => by rw [Bool.cond_true,h.2.2.2.1]; rfl⟩
  | false => exact h.2.2.1 _

variable {d : Datum}

/- The field, places and original embedding persist through either child. -/
def Observed (a : State) (hit : Option ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → K[X]) (b : ℕ → K) (G : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Fixed σ α z c o ambient V v ∧ Local σ z c o ambient V v a.1 a.2 p b G g ∧
    ∀ m ∈ hit, small (target v V a.2) a.1 p b m

theorem root_fixed (hl : live d = true) (s : ℕ) (hit : Option ℕ)
    (hh : ∀ m ∈ hit, R31Expand56.hit (Encodable.encode (seed56 d s)) m) :
    Observed (seedState d s) hit := by
  obtain ⟨z,β,Q,hr⟩ := extracted hl
  obtain ⟨u,hu,he⟩ := live_pivot hl hr
  let _ : FiniteDimensional ℚ ℚ⟮z⟯ := (acceptedField hr.2.2.1).2
  let _ : NumberField ℚ⟮z⟯ := NumberField.mk
  let g := lifted (phaseUnit hr u hu) (findBasis d)
  let v := NumberField.place (R31Relations57.place z)
  let a := seedState d s
  have hc := hr.2.2.1
  have hd := (field_interface hc).2.2
  obtain ⟨hf,hg,hv,ht,hi,hr',hs⟩ := chart_spec hl hr u hu he s
  obtain ⟨p,b,hgrid,hmap⟩ := grid_image hr g _ _ ht s hi (chart d s).2 hr' a.1 rfl ⟨u,hu⟩
  have hD : dim (obtainTicket d).2.1 = Module.finrank ℚ ℚ⟮z⟯ := by
    rw [dim,hd,Nat.add_sub_cancel]
  obtain ⟨V,hV,hN,hdet⟩ := normal_initial hc hg hf (α := AdjoinSimple.gen ℚ z) rfl (selected_arch hc) hD
  refine ⟨ℚ⟮z⟯,inferInstance,inferInstance,R31Relations57.place z,AdjoinSimple.gen ℚ z,z,
    (obtainTicket d).2.1,(chart d s).1,_,g,V,v,p,b,wordsGroup g,_,g,
    ⟨⟨hc,rfl,hd,hg,hV⟩,(separated _ _ hf hc hg).1,hN,rfl,(field_interface hc).1,hf⟩,
    ⟨rfl,rfl,.inl ⟨R31Relations57.place z,fun _ => rfl⟩,
      fun _ hj => List.mem_range.mp hj,hf,hg,?_,hgrid,hdet,?_,hv⟩,?_⟩
  · intro j
    change g j = word g (matrix (eye (chart d s).1.length) _ _ j)
    rw [hg.1,eye_eq,axis_word]
  · exact fun i => ⟨axisRow i,axis_word g i⟩
  · intro m hm
    have hh' := hh m hm
    rw [R31Expand56.hit,seed_round,seed56] at hh'
    obtain ⟨hmod,z',β',Q',j,hr'',hj,_,hsmall⟩ := hh'
    obtain ⟨rfl,rfl,rfl⟩ := R31Expand56.unique hr hr''
    have heq : j = u := Fin.ext (hj.trans he.symm)
    subst j
    change ‖R31Relations57.place _ (expSum a.1.2.1.toFinset p b m)‖ * sep (scale d)^m ≤ 1
    rw [hmap m,hs m hmod]
    exact hsmall

/- This is a sufficient geometric condition on the actual decoded jobs.
It does not quantify over hits, proposed ranks, prices or child validity. -/
def Provides (f : Solver) (enc : Geometry) :=
  ∀ t, Path f enc discriminant t → ∀ a ∈ openState (install (payload t)),
    alone a.1.2.1 = false →
    ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
      (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
      (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
      (p : ℕ → K[X]) (b : ℕ → K) (G : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
      Fixed σ α z c o ambient V v → Local σ z c o ambient V v a.1 a.2 p b G g →
      Geometric enc σ z V v a.1 a.2 p b g

def StateAt (t : Tag) (hit : Option ℕ) :=
  ∃ a ∈ openState (install (payload t)), measureTag t = rank a.1 ∧ Observed a hit
def accepted (f : Solver) (enc : Geometry) (i : ℕ) :=
  Path f enc discriminant (false,i) ∧ StateAt (false,i) none
def transfer (i m : ℕ) := StateAt (false,i) (some m)

variable {f : Solver} {enc : Geometry}

theorem keep_fixed {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α : K}
    {o : List Fr} {n : ℕ} {ambient : Fin n → Kˣ} {V : ℕ → AbsoluteValue K ℝ}
    {v : AbsoluteValue K ℝ} {i : ℕ} {hit : Option ℕ}
    (h : Fixed σ α z c o ambient V v) (hs : Seen σ z c o ambient V v i hit) :
    StateAt (false,i) hit := by
  obtain ⟨y,rfl,a,ha,p,b,G,r,g,hx,hh⟩ := hs
  refine ⟨(y,a),?_,(open_child y).2,_,inferInstance,inferInstance,σ,α,z,c,o,n,ambient,
    V,v,p,b,G,r,g,h,hx,hh⟩
  rw [(open_child y).1]
  exact Part.mem_map _ ha

theorem root_event (hl : live d = true) (s : ℕ) (hit : Option ℕ)
    (hh : ∀ m ∈ hit, R31Expand56.hit (Encodable.encode (seed56 d s)) m) :
    StateAt (true,Encodable.encode (seed56 d s)) hit := by
  exact ⟨seedState d s,by rw [(open_root d s).1]; exact Part.mem_some _,
    (open_root d s).2,root_fixed hl s hit hh⟩

theorem initial_event (t : Tag) (ht : reachableTag (accepted f enc) t) :
    Path f enc discriminant t ∧ StateAt t none ∧ ∀ m, event transfer t m → StateAt t (some m) := by
  obtain ⟨b,i⟩ := t
  cases b with
  | false =>
    change accepted f enc i at ht
    exact ⟨ht.1,ht.2,fun _ h => h⟩
  | true =>
    change ∃ d s, live d = true ∧ s < period56 d ∧ i = Encodable.encode (seed56 d s) at ht
    obtain ⟨d,s,hd,hs,rfl⟩ := ht
    refine ⟨Path.root d s hd hs,root_event hd s none (by simp),?_⟩
    intro m hm
    simp only [event,↓reduceIte] at hm
    refine root_event hd s (some m) ?_
    intro i hi
    rw [← Option.mem_some_iff.mp hi]
    exact hm

theorem fixed_paid (hf : Positive f) (h : Provides f enc) (t : Tag) (ht : Path f enc discriminant t)
    (hit : Option ℕ) (hs : StateAt t hit) :
    ∃ j ∈ runOnce f enc discriminant (install (payload t)),
      let job := Ready.run (planOf j)
      (∀ i ∈ job.2, accepted f enc i ∧ Drop (measureTag (false,i)) (measureTag t)) ∧
      ∀ m ∈ hit, job.1 ≤ m → ∃ i ∈ job.2, transfer i m := by
  obtain ⟨a,ha,he,hm⟩ := hs
  obtain ⟨K,hK,hN,σ,α,z,c,o,n,ambient,V,v,p,b,G,r,g,hscene,hx,hh⟩ := hm
  obtain ⟨j,hj,hchildren,hcover⟩ := paid (disc := discriminant) (enc := enc) hscene.1 hx hf
    (fun _ => by rw [hx.1]; exact disc_spec hscene.1.1 hscene.1.2.1 (scene_dim hscene.1))
    (fun hn => h _ ht _ ha hn K hK hN σ α z c o n ambient V v p b G r g hscene hx)
  have hcall : j ∈ runOnce f enc discriminant (install (payload t)) := Part.mem_bind_iff.mpr ⟨a,ha,hj⟩
  refine ⟨j,hcall,?_,?_⟩
  · intro i hi
    obtain ⟨hy,hd⟩ := hchildren i hi
    rw [he]
    exact ⟨⟨Path.edge ht hcall hi,keep_fixed hscene hy⟩,hd⟩
  · intro m hm hprice
    obtain ⟨i,hi',hs⟩ := hcover m hprice (hh m hm)
    exact ⟨i,hi',keep_fixed hscene hs⟩

theorem fixed_ok (hf : Positive f) (h : Provides f enc) :
    ∀ t, reachableTag (accepted f enc) t →
      ∃ j ∈ runOnce f enc discriminant (install (payload t)),
        let job := Ready.run (planOf j)
        (∀ i ∈ job.2, accepted f enc i ∧ Drop (measureTag (false,i)) (measureTag t)) ∧
        ∀ m, job.1 ≤ m → event transfer t m → ∃ i ∈ job.2, transfer i m := by
  intro t ht
  obtain ⟨hpath,h0,hh⟩ := initial_event t ht
  obtain ⟨j,hj,hs,_⟩ := fixed_paid hf h t hpath none h0
  refine ⟨j,hj,hs,?_⟩
  intro m hm hit
  obtain ⟨k,hk,_,hc⟩ := fixed_paid hf h t hpath (some m) (hh m hit)
  have eq := Part.mem_unique hj hk
  subst k
  exact hc m rfl hm

theorem cutoff_normalized {service : Provider} (hf : Partrec f) (hs : Positive f)
    (he : Partrec service) (h : Provides f (serve service)) :
    ∃ B : Datum → ℕ, Computable B ∧
      (∀ d, B d ∈ PFun.fix (walkStep (prepared (runOnce f (serve service) discriminant)))
        (beginWork first d)) ∧
      ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false :=
  prepared_splice (once_partrec hf (serve_partrec he) disc_partrec)
    (accepted f (serve service)) transfer measureTag (fixed_ok hs h)

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers

/- A way of supplying the remaining geometric hypothesis directly from
the realization of the recipes. Patch and positivity guards are explicit. -/
theorem from_correct {o : List Fr} {ambient : Fin n → Kˣ} {a : Context} {G : Subgroup Kˣ}
    {service : Provider} {h : Recipes} {P : Problem} {β : P.K}
    (hx : Local σ z c o ambient V v x a p b G g)
    (hr : h ∈ service (ask (x,a)))
    (hp : P.Encoded β (R31Effective.Code.packet (fill (ask (x,a)) h)))
    (hi : ∀ (q : Poly) (C : ℤ), 0 < C → P.b = 1 →
      ∀ patch, P.patches = [patch] → (R31Effective.Code.equation (r+2)).Encodes β patch →
        (patch.outside β q : Set P.X).Nonempty → P.Correct (P.exception β patch q) C →
        Invoice σ z V v x a p b g q (NumberField.discr K).natAbs C.toNat) :
    Geometric (serve service) σ z V v x a p b g := by
  have hd : (fill (ask (x,a)) h).2.1 = r + 2 :=
    congrArg (· + 2) hx.2.2.2.2.2.1.1
  refine ⟨_,Part.mem_map (fill (ask (x,a))) hr,rfl,hd,P,β,hp,?_⟩
  intro e C hC he
  obtain ⟨_,hb,patch,hpatch,henc,hn,hcorrect⟩ := R31Effective.Code.selected hp he
  rw [hd] at henc
  exact hi e.2 C hC hb patch hpatch henc hn hcorrect

end R31Target57
