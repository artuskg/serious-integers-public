import R31Successors57

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
noncomputable section
namespace R31Walk57
open Polynomial R31Effective R31Expand56 R31Producer57 R31Relations57 R31Places57
open R31Finite57 R31Pullback57 R31Successors57 Row31 Row31.Machine
open OAI.NumberTheory.EffectiveVojta R31Expand56.Ready

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {α : K} {z : ℂ} {c : FieldCode}
  {l : List Fr} {r D : ℕ} {g : Fin r → Kˣ} {n : ℕ} {ambient : Fin n → Kˣ}
  {origin : List Fr} {M : Rows} {x : Node} {p : ℕ → K[X]} {b : ℕ → K}
  {G : Subgroup Kˣ} {v : AbsoluteValue K ℝ} {V : ℕ → AbsoluteValue K ℝ}
  {a : Context} {t : Grid}

def dim (c : FieldCode) := (minimal c).length - 1
def alone (s : List ℕ) := !(s.any fun i => !(same i (firstOf s)))
def haltJob (x : Node) (a : Context) : Job :=
  (true,leafPrice a.1 (dim a.1) (line a.2.2.2.2.2 (firstOf x.2.1)).2 x.2.2.1,
    (([],[],0,0),[],[],[],(0,0,0,0),(0,0,0,0)))
def billJob (x : Node) (a : Context) (cut : Poly) (Δ C₀ : ℕ) : Job :=
  let c := a.1
  let o := a.2.1
  let l := a.2.2.2.1
  let M := a.2.2.2.2.1
  let t := a.2.2.2.2.2
  let s := cleared l.length cut
  let D := dim c
  (false,0,cache x a cut,weights x.2.1 t l.length,labels c s,
    comparisons (inventory c o D) (linked c o l M s),R31Gaps57.packet c D (dataRows c l s),
    D,highest c s+2,Δ,C₀)

theorem jobs_prog : Prog dim ∧ Prog alone ∧ Prog haltJob ∧ Prog billJob := by
  obtain ⟨_,hl,hf,_,_,hw,_⟩ := grids_prog
  have : Prog minimal := fromComp minimal_comp
  have hd : Prog dim := by unfold dim; code_proof
  have ha : Prog alone := by unfold alone; code_proof
  have : Prog leafPrice := prices_prog.2.2.2
  have hh : Prog haltJob := by unfold haltJob; code_proof
  have : Prog cleared := clear_prog
  have : Prog cache := cache_prog
  have : Prog dataRows := rows_prog.1
  have : Prog linked := lift_prog.2
  obtain ⟨hi,hc⟩ := comparison_prog
  obtain ⟨_,_,ht,hb,_⟩ := collect_prog
  obtain ⟨hco,hr,_,_⟩ := prices_prog
  have : Prog R31Gaps57.rate := R31Gaps57.rate_prog
  have : Prog R31Gaps57.credit := by unfold R31Gaps57.credit; code_proof
  have : Prog R31Gaps57.major := by unfold R31Gaps57.major; code_proof
  have : Prog R31Gaps57.ids := by unfold R31Gaps57.ids; code_proof
  have : Prog R31Gaps57.vals := by unfold R31Gaps57.vals; code_proof
  have : Prog R31Gaps57.packet := by unfold R31Gaps57.packet; code_proof
  have hp : Prog billJob := by unfold billJob; dsimp only; code_proof
  exact ⟨hd,ha,hh,hp⟩

theorem plan_bill (x : Node) (a : Context) (cut : Poly) (Δ C₀ : ℕ) :
    planOf (billJob x a cut Δ C₀) =
      answer a.1 a.2.1 a.2.2.2.1 a.2.2.2.2.1 (dim a.1) (cache x a cut)
        (weights x.2.1 a.2.2.2.2.2 a.2.2.2.1.length) cut Δ C₀ := by
  simp only [billJob,planOf,Bool.cond_false,answer,R31Finite57.build,R31Gaps57.make]
  rw [(lists a.1 a.2.1 a.2.2.2.1 a.2.2.2.2.1 (cleared a.2.2.2.1.length cut)).2]

theorem singleton {s : List ℕ} (h : s.toFinset.Nonempty) :
    alone s = true ↔ s.toFinset = {firstOf s} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  simp only [alone,Bool.not_eq_true',Bool.eq_false_iff,same,List.mem_toFinset]
  simpa using (show (¬ ∃ i ∈ s, i ≠ firstOf s) ↔
    firstOf s ∈ s ∧ ∀ i ∈ s, i = firstOf s by simp [first_mem h])

theorem many {s : List ℕ} (h : s.toFinset.Nonempty) (ha : alone s = false) :
    1 < s.toFinset.card := by
  rw [Finset.one_lt_card]
  have ht : ¬ alone s = true := Bool.eq_false_iff.mp ha
  rw [singleton h,Finset.eq_singleton_iff_unique_mem] at ht
  push Not at ht
  obtain ⟨i,hi,hn⟩ := ht (List.mem_toFinset.mpr (first_mem h))
  exact ⟨_,hi,_,List.mem_toFinset.mpr (first_mem h),hn⟩

def target (v : AbsoluteValue K ℝ) (V : ℕ → AbsoluteValue K ℝ) (a : Context) :=
  bif a.2.2.1.1 then v else V a.2.2.1.2

def Scene (σ : K →+* ℂ) (α : K) (z : ℂ) (c : FieldCode)
    (origin : List Fr) (ambient : Fin n → Kˣ) (V : ℕ → AbsoluteValue K ℝ) :=
  Isolates c z ∧ σ α = z ∧ (minimal c).length = Module.finrank ℚ K + 1 ∧
  Based z origin σ ambient ∧
  ∀ j < (inventory c origin (dim c)).length,
    Models α (separator c origin) ambient (getDesc (inventory c origin (dim c)) j) (V j)

def Local (σ : K →+* ℂ) (z : ℂ) (c : FieldCode) (origin : List Fr)
    (ambient : Fin n → Kˣ) (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (x : Node) (a : Context) (p : ℕ → K[X]) (b : ℕ → K) (G : Subgroup Kˣ) (g : Fin r → Kˣ) :=
  a.1 = c ∧ a.2.1 = origin ∧ Supported (target v V a) ∧
  (∀ j ∈ x.1, j < (inventory c origin (dim c)).length) ∧
  FreeWords g ∧ Based z a.2.2.2.1 σ g ∧
  (∀ j, g j = word ambient (matrix a.2.2.2.2.1 r n j)) ∧
  Carries σ z g x a.2.2.2.2.2 p b ∧ Detect V x.1.toFinset G ∧
  (∀ j, g j ∈ G) ∧ (∀ j, target v V a (g j : K) = 1)

def Seen (σ : K →+* ℂ) (z : ℂ) (c : FieldCode) (origin : List Fr)
    (ambient : Fin n → Kˣ) (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (i : ℕ) (hit : Option ℕ) :=
  ∃ y : Node, i = Encodable.encode y ∧ ∃ a ∈ restore y,
    ∃ (p : ℕ → K[X]) (b : ℕ → K) (G : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Local σ z c origin ambient V v y a p b G g ∧
    ∀ m ∈ hit, small (target v V a) y p b m

theorem scene_dim (h : Scene σ α z c origin ambient V) : dim c = Module.finrank ℚ K := by
  rw [dim,h.2.2.1,Nat.add_sub_cancel]

theorem halt_spec (h : Scene σ α z c origin ambient V)
    (hx : Local σ z c origin ambient V v x a p b G g) (ha : alone x.2.1 = true) :
    let job := Ready.run (planOf (haltJob x a))
    job.2 = [] ∧ ∀ m : ℕ, job.1 ≤ m → ¬small (target v V a) x p b m := by
  intro job
  obtain ⟨hc,_,hv,_,_,_,_,ht,_,_,hu⟩ := hx
  obtain ⟨hb,hp,hr⟩ := ht.2.2 _ (List.mem_toFinset.mpr (first_mem ht.1))
  have he : target v V a (b (firstOf x.2.1)) = 1 := by
    rw [hb]
    change target v V a (Units.coeHom K (∏ i, g i ^ _)) = 1
    simp only [map_prod,Units.coeHom_apply,Units.val_zpow_eq_zpow_val,map_zpow₀,hu,one_zpow,
      Finset.prod_const_one]
  refine ⟨rfl,fun m hm => terminal_plan _ hv h.1 (scene_dim h) x p b _ ((singleton ht.1).mp ha)
    he hp hr m ?_⟩
  change leafPrice a.1 (dim a.1) _ _ ≤ m at hm
  rwa [hc] at hm

theorem euler_seen (hx : Local σ z c origin ambient V v x a p b G g)
    (ha : alone x.2.1 = false) (cut : Poly) (hit : Option ℕ) :
    let e := weights x.2.1 a.2.2.2.2.2 r
    let y := diff (cache x a cut) e
    let b' := translateBase g x a.2.2.2.2.2 b
    (∀ m ∈ hit, small (target v V a) y (weighted e p) b' m) →
    Seen σ z c origin ambient V v (Encodable.encode y) hit := by
  intro e y b' he
  obtain ⟨hc,ho,hv,hs,hf,hg,hm,ht,hd,hi,hu⟩ := hx
  have hh := (euler_child ht (many ht.1 ha)).1
  have hout := euler_restore x a cut e
  rw [hg.1] at hout
  have hy : (a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,
      derived x.2.1 a.2.2.2.2.2 r) ∈ restore y := by
    unfold y
    rw [hout]
    exact Part.mem_some _
  exact ⟨y,rfl,_,hy,weighted e p,b',G,r,g,
    ⟨hc,ho,hv,hs,hf,hg,hm,hh,hd,hi,hu⟩,he⟩

theorem face_seen (h : Scene σ α z c origin ambient V)
    (hx : Local σ z c origin ambient V v x a p b G g) (cut : Poly)
    (f : Fac) (hf' : SoundFace V (cache x a cut) G (labels c (cleared r cut)).toFinset (groupRow g) f)
    (hit : Option ℕ) :
    let s := cleared r cut
    let P := fieldRow s α (highest c s)
    let y := Ready.restrict (cache x a cut) f
    (∀ m ∈ hit, FaceEvent V (cache x a cut) (groupRow g) P f m) →
    Seen σ z c origin ambient V v (Encodable.encode y) hit := by
  intro s P y he
  obtain ⟨hc,ho,_,hs,hf,hg,hm,_,_,_,_⟩ := hx
  obtain ⟨out,hout,k,u,hfree,hbased,ht,hd,hi,hu,hmat,hsub,_,heq⟩ :=
    face_child h.1 h.2.1 hg hf hm h.2.2.1 hf'
  have hr := face_restore x a cut f hf'.1
  rw [hc,ho,h.2.2.2.1.1,hg.1] at hr
  have hx' : (c,origin,(false,f.1),out) ∈ restore y := by
    unfold y
    rw [hr]
    exact Part.mem_map _ hout
  have hv := R31Gaps57.standard_support (modeled_standard (scene_dim h) (h.2.2.2.2 _ (hs _ hf'.1)))
  exact ⟨y,rfl,_,hx',P,faceBase g f,G ⊓ kerPlace (V f.1),k,u,
    ⟨rfl,rfl,hv,fun j hj => hs j (hsub j hj),hfree,hbased,hmat,ht,hd,hi,hu⟩,
    fun m hm => (heq m).mp (he m hm)⟩

def Paid (σ : K →+* ℂ) (z : ℂ) (c : FieldCode) (origin : List Fr)
    (ambient : Fin n → Kˣ) (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (x : Node) (a : Context) (p : ℕ → K[X]) (b : ℕ → K) (j : Job) :=
  let job := Ready.run (planOf j)
  (∀ i ∈ job.2, Seen σ z c origin ambient V v i none ∧ Drop (rank (readNode i)) (rank x)) ∧
  ∀ m, job.1 ≤ m → small (target v V a) x p b m →
    ∃ i ∈ job.2, Seen σ z c origin ambient V v i (some m)

theorem halt_paid (h : Scene σ α z c origin ambient V)
    (hx : Local σ z c origin ambient V v x a p b G g) (ha : alone x.2.1 = true) :
    Paid σ z c origin ambient V v x a p b (haltJob x a) := by
  obtain ⟨he,ht⟩ := halt_spec h hx ha
  exact ⟨by rw [he]; simp,fun m hm hh => (ht m hm hh).elim⟩

def Invoice (σ : K →+* ℂ) (z : ℂ) (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (x : Node) (a : Context) (p : ℕ → K[X]) (b : ℕ → K) (g : Fin r → Kˣ)
    (cut : Poly) (Δ C₀ : ℕ) :=
  let N := highest a.1 (cleared r cut) + 2
  let e := weights x.2.1 a.2.2.2.2.2 r
  let b' := translateBase g x a.2.2.2.2.2 b
  let w := target v V a
  (∃ h : ℕ → ℂ, (∏ i ∈ Finset.range (r+2), h i) ≠ 0 ∧ cut.eval z (point (r+2) h) ≠ 0) ∧
  ∃ y : K, y ≠ 0 ∧ w y * 4 ≤ 1 ∧
    ∀ m : ℕ, (Ready.run (planOf (billJob x a cut Δ C₀))).1 ≤ m →
      ∀ i : ℕ, 1 ≤ i → i ≤ N →
      cut.eval z (point (r+2) (tuple σ g m (y^m*i))) ≠ 0 →
      expSum x.2.1.toFinset p b' m + y^m*i ≠ 0 →
      LocalBill (dim a.1) (slow x.2.2.1) N Δ C₀ m
        (Real.log (w (euler x.2.1.toFinset (weight e) p b' m /
          (expSum x.2.1.toFinset p b' m + y^m*i))))

theorem bill_paid (h : Scene σ α z c origin ambient V)
    (hx : Local σ z c origin ambient V v x a p b G g) (ha : alone x.2.1 = false)
    (cut : Poly) (Δ C₀ : ℕ) (geo : Invoice σ z V v x a p b g cut Δ C₀) :
    Paid σ z c origin ambient V v x a p b (billJob x a cut Δ C₀) := by
  have hx' := hx
  obtain ⟨hc,ho,_,hs,hf,hg,hm,ht,hd,hi,hu⟩ := hx'
  obtain ⟨_,_,⟨i,hi',hz⟩,j,hj,hn⟩ := weights_spec ht (many ht.1 ha)
  obtain ⟨hp,y,hy,hy',hb⟩ := geo
  let e := weights x.2.1 a.2.2.2.2.2 r
  let b' := translateBase g x a.2.2.2.2.2 b
  let x' := cache x a cut
  let s := cleared r cut
  let fs := picked x' (labels c s)
    (comparisons (inventory c origin (dim c)) (linked c origin a.2.2.2.1 a.2.2.2.2.1 s))
    (R31Gaps57.rate c (R31Gaps57.vals (dataRows c a.2.2.2.1 s)) (dim c))
  have ha' := advance h.1 h.2.1 (scene_dim h) hg hf h.2.2.2.1 hm h.2.2.2.2
    (x := x') hs hd hi (target v V a) y hy hy' e p b' hi' hj hz hn (fun i h => (ht.2.2 i h).2.1)
    cut Δ C₀ hp
  obtain ⟨hface,hdrop,_,_,hcover⟩ := ha'
  let job := Ready.run (answer c origin a.2.2.2.1 a.2.2.2.2.1 (dim c) x' e cut Δ C₀)
  have eq : Ready.run (planOf (billJob x a cut Δ C₀)) = job := by
    rw [plan_bill,hc,ho,hg.1]
  have kids : job.2 = Encodable.encode (diff x' e) ::
      fs.map (fun f => Encodable.encode (Ready.restrict x' f)) := by
    unfold job answer R31Finite57.build R31Gaps57.make
    dsimp only
    rw [hg.1,(lists c origin a.2.2.2.1 a.2.2.2.2.1 (cleared r cut)).2]
    rfl
  unfold Paid
  dsimp only
  rw [eq]
  constructor
  · intro i hi
    obtain ⟨u,he,hd⟩ := hdrop _ hi
    refine ⟨?_,by rw [he,readNode,Encodable.encodek,Option.getD_some]; exact hd⟩
    rw [kids] at hi
    rcases List.mem_cons.mp hi with h1|h1
    · rw [h1]
      exact euler_seen hx ha cut none (by simp)
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h1
    exact face_seen h hx cut f (hface f hf) none (by simp)
  · intro m hprice hit
    have he' := (translate_event _ hu x a.2.2.2.2.2 p b m).mpr hit
    rw [eq,hc] at hb
    obtain ⟨i,hi,hout⟩ := hcover m hprice (hb m hprice) he'
    refine ⟨i,hi,?_⟩
    rcases hout with ⟨rfl,hh⟩|⟨f,hm,rfl,hh⟩
    · apply euler_seen hx ha cut
      intro j hj
      cases Option.mem_some_iff.mp hj
      exact hh
    · apply face_seen h hx cut f (hface _ hm)
      intro j hj
      cases Option.mem_some_iff.mp hj
      exact hh

/- The only inputs to the code outside the verified transformation are
a discriminant routine, a pre-answer encoder, and the positive solver. -/
abbrev State := Node × Context
abbrev Solver := Input →. OAI.NumberTheory.EffectiveVojta.Cut × ℤ
abbrev Geometry := State →. R31Effective.Code.Data
abbrev Disc := FieldCode →. ℕ
abbrev Ret := OAI.NumberTheory.EffectiveVojta.Cut × ℤ
def readBill (x : State) (a : Ret) (Δ : ℕ) := billJob x.1 x.2 a.1.2 Δ a.2.toNat
def reply (f : Solver) (enc : Geometry) (x : State) : Part Ret :=
  (enc x).bind (fun u => f (R31Effective.Code.packet u))
def chargeAll (disc : Disc) (s : State × Ret) : Part Job :=
  Part.map (readBill s.1 s.2) (disc s.1.2.1)
def execute (f : Solver) (enc : Geometry) (disc : Disc) (x : State) : Part Job :=
  bif alone x.1.2.1 then Part.some (haltJob x.1 x.2)
    else (reply f enc x).bind (fun a => chargeAll disc (x,a))

theorem execute_partrec {f : Solver} {enc : Geometry} {disc : Disc}
    (hf : Partrec f) (he : Partrec enc) (hd : Partrec disc) : Partrec (execute f enc disc) := by
  have hr : Partrec (reply f enc) := he.bind ((hf.comp R31Effective.Code.packet_comp).comp Computable.snd)
  obtain ⟨_,ha,hh,hb⟩ := jobs_prog
  have : Prog Int.toNat := by
    have h : Prog (fun z : ℤ => bif negative z then (0 : ℕ) else z.natAbs) := by code_proof
    apply h.change
    funext z
    cases z <;> simp [negative]
  have hp : Prog readBill := by unfold readBill; code_proof
  have hu : Computable₂ (fun s : State × Ret => readBill s.1 s.2) := by
    apply toComp₂
    code_proof
  have hc : Partrec (chargeAll disc) :=
    (hd.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))).map hu
  have ht : Computable (fun x : State => alone x.1.2.1) := by apply toComp; code_proof
  have h0 : Computable (fun x : State => haltJob x.1 x.2) := by apply toComp; code_proof
  exact Partrec.cond ht h0.partrec (hr.bind hc)

open OAI.NumberTheory.EffectiveVojta.Solvers
def Positive (f : Solver) :=
  ∀ u (P : Problem) (a : P.K), P.Encoded a u →
    ∃ e C, (e,C) ∈ f u ∧ 0 < C ∧ P.Solved a e C

theorem positive_iff : solveSpec ↔ ∃ f : Solver, Partrec f ∧ Positive f := Iff.rfl

def Geometric (enc : Geometry) (σ : K →+* ℂ) (z : ℂ) (V : ℕ → AbsoluteValue K ℝ)
    (v : AbsoluteValue K ℝ) (x : Node) (a : Context) (p : ℕ → K[X]) (b : ℕ → K)
    (g : Fin r → Kˣ) :=
  ∃ u ∈ enc (x,a), u.1 = minimal a.1 ∧ u.2.1 = r+2 ∧
    ∃ (P : Problem) (β : P.K), P.Encoded β (R31Effective.Code.packet u) ∧
    ∀ e C, 0 < C → P.Solved β e C →
      Invoice σ z V v x a p b g e.2 (NumberField.discr K).natAbs C.toNat

theorem paid (h : Scene σ α z c origin ambient V)
    (hx : Local σ z c origin ambient V v x a p b G g)
    {f : Solver} {enc : Geometry} {disc : Disc} (hf : Positive f)
    (hd : alone x.2.1 = false → (NumberField.discr K).natAbs ∈ disc a.1)
    (he : alone x.2.1 = false → Geometric enc σ z V v x a p b g) :
    ∃ j ∈ execute f enc disc (x,a), Paid σ z c origin ambient V v x a p b j := by
  cases ha : alone x.2.1 with
  | true =>
    exact ⟨haltJob x a,by simp [execute,ha],halt_paid h hx ha⟩
  | false =>
    obtain ⟨u,hu,_,_,P,β,henc,hall⟩ := he ha
    obtain ⟨e,C,hsol,hpos,hs⟩ := hf _ _ _ henc
    have hu' : (e,C) ∈ reply f enc (x,a) := Part.mem_bind_iff.mpr ⟨u,hu,hsol⟩
    refine ⟨_,?_,bill_paid h hx ha e.2 (NumberField.discr K).natAbs C.toNat (hall e C hpos hs)⟩
    simp only [execute,ha,Bool.cond_false]
    exact Part.mem_bind_iff.mpr ⟨_,hu',Part.mem_map _ (hd ha)⟩

end R31Walk57
