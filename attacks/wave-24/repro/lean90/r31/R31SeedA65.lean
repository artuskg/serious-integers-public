import R31SeedATest65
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

/-- The two alternatives on the graph use j = -p. The forced product
also rules out i ≠ 0 and X ≠ 0 together in those alternatives. -/
theorem onGraph [IsDomain A] (p i j k : A) (hp : p ≠ 0) (hk : k^3=0)
    (hz : (1+i)*i*j=0) (hg : j+p*(1+k)=0) :
    j = -p ∧ j ≠ 0 ∧ (1+i=0 ∨ i=0) := by
  have k0 : k = 0 := eq_zero_of_pow_eq_zero hk
  rw [k0,add_zero,mul_one] at hg
  have hj : j = -p := eq_neg_of_add_eq_zero_left hg
  have hn : j ≠ 0 := hj.symm ▸ neg_ne_zero.mpr hp
  exact ⟨hj,hn,mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)⟩

theorem choose22 [IsDomain A] (p i j k : A) (hp : p ≠ 0) (hk : k^3=0)
    (hz : (1+i)*i*j=0) :
    ∃ a b, D (ar a b) p i j k ≠ 0 := by
  by_cases hx : 1+i = 0
  · have hi : i ≠ 0 := by intro z; simp [z] at hx
    by_cases hg : j+p*(1+k) = 0
    · exact ⟨true,true,mul_ne_zero hi (onGraph p i j k hp hk hz hg).2.1⟩
    exact ⟨true,false,mul_ne_zero hi hg⟩
  by_cases hg : j+p*(1+k) = 0
  · exact ⟨false,true,mul_ne_zero hx (onGraph p i j k hp hk hz hg).2.1⟩
  exact ⟨false,false,mul_ne_zero hx hg⟩

def At (α : K) (q : Request) (s : Spec) (v : Pivot) :=
  ∀ Q : Ideal (RingP K), Q.IsPrime → ideal α (baseI q s v) ≤ Q →
    Outside Q → Guard Q (slot q v) → Good α q s v Q

variable [NumberField K]

theorem seed22 (h : Input σ α p q s τ) : At α q s (5,2) := by
  intro Q hQ sub out _
  let r := Ideal.Quotient.mk Q
  let x := fun n => r (X n)
  let e := ar false false
  have sol : Sol e x := (equations h.hi h.hd h.ha h.cl e r).mp
    fun _ he => Ideal.Quotient.eq_zero_iff_mem.mpr (sub he)
  have k0 : T e x ^ 3 = 0 := by
    have he : x 4 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr out.1
    rw [solve sol 4 (by decide)] at he
    change T e x * T e x * T e x = 0 at he
    linear_combination he
  have hz : (1 + I e x) * I e x * J e x = 0 := by
    have he : x 47 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr out.2.2
    rw [solve sol 47 (by decide)] at he
    change (1+I e x)*1*1*(I e x*J e x) = 0 at he
    linear_combination he
  have hp : r (C p) ≠ 0 := (map_ne_zero_iff (r.comp C) (r.comp C).injective).mpr h.hp
  obtain ⟨a,b,hn⟩ := choose22 _ _ _ _ hp k0 hz
  exact direct h (ar a b) Q hQ sub hn

/-- A single lift with an explicit surviving source. The first row always
uses v, even when v and w are different. -/
theorem liftAt {G : Type} [Field G] (h : Input σ α p q s τ)
    (hv : v ∈ pivots q s) (hw : w ∈ pivots q s)
    (r : RingP K →+* G) (hz : Z α r (baseI q s v)) (hx : r (X (slot q w)) ≠ 0)
    (seed : Seed α q s w l) (hs : norm r (r (X (slot q w)))⁻¹ (readP α l.1.1) ≠ 0) :
    ∃ b, Seed α q s v b ∧ r (readP α b.1.1) ≠ 0 ∧
      b.1.2.head? = some (subP (atom (slot q v)) unitP) := by
  let t := norm r (r (X (slot q w)))⁻¹
  have bs : Z α t (baseI q s w) := (moveBase h.cl r _ (mul_inv_cancel₀ hx)).mpr ((splitBase r).mp hz).2
  obtain ⟨b,u,z,ne⟩ := prepare h.toData hv hw seed r hx hz hs
  obtain ⟨fr,pow6⟩ := frame h.toData h.ht (h.av v hv) hv hw seed.1 z
  obtain ⟨i,⟨src⟩⟩ := realize h.hi h.ht h.cl (h.av w hw) seed.1.1 (RingHom.ker_isPrime t) bs hs
  obtain ⟨j,⟨dst⟩⟩ := localRows h.hi h.ht h.cl (h.av v hv) fr _ (RingHom.ker_isPrime r) hz ne
  obtain ⟨rs,_,eq⟩ := z.rows
  refine ⟨b,⟨⟨sections h.hi h.ht h.cl src dst (inverseTag h.hi.isolated h.cl src dst z),pow6⟩,?_⟩,
    ne,by rw [eq];rfl⟩
  rw [eq,R31Transport64.rebase,List.map_cons,read_sub,read_atom,read_one]
  exact List.mem_cons_self

theorem redirect (h : Input σ α p q s τ) (hv : v ∈ pivots q s) (hw : w ∈ pivots q s)
    (small : slot q w < 24) (src : At α q s w)
    (Q : Ideal (RingP K)) (hQ : Q.IsPrime) (sub : ideal α (baseI q s v) ≤ Q)
    (out : Outside Q) (hn : X (slot q w) ∉ Q) : Good α q s v Q := by
  let G := FractionRing (RingP K ⧸ Q)
  let a := algebraMap (RingP K ⧸ Q) G
  let r := a.comp (Ideal.Quotient.mk Q)
  have ker : RingHom.ker r = Q := by
    ext x
    rw [RingHom.mem_ker,show r = _ from rfl,RingHom.comp_apply,
      map_eq_zero_iff a (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]
  have hx : r (X (slot q w)) ≠ 0 := by rw [Ne,← RingHom.mem_ker,ker];exact hn
  have hz : Z α r (baseI q s v) := by rw [Z,ker];exact sub
  let t := norm r (r (X (slot q w)))⁻¹
  have bs : Z α t (baseI q s w) := (moveBase h.cl r _ (mul_inv_cancel₀ hx)).mpr ((splitBase r).mp hz).2
  have keep (k : ℕ) (m : X k ∈ Q) : X k ∈ RingHom.ker t := by
    have z : r (X k) = 0 := RingHom.mem_ker.mp (ker.symm ▸ m)
    rw [RingHom.mem_ker];simp [t,R31Transport64.norm,z]
  obtain ⟨l,sd,hs⟩ := src _ (RingHom.ker_isPrime t) bs
    ⟨keep _ out.1,keep _ out.2.1,keep _ out.2.2⟩ ⟨by intro;omega,by intro;omega⟩
  obtain ⟨b,z,ne,_⟩ := liftAt h hv hw r hz hx sd hs
  exact ⟨b,z,by rw [← ker];exact ne⟩

theorem seed0 (h : Input σ α p q s τ) : At α q s (0,0) := by
  intro Q hQ sub out _
  apply direct h s0 Q hQ sub
  have hj : Ideal.Quotient.mk Q (X 4) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr out.1
  simp [siteP,D,G,J,jSlot,hj]

theorem seed14 (h : Input σ α p q s τ) : At α q s (3,2) := by
  intro Q hQ sub out _
  by_cases hit : X 22 ∈ Q
  · apply direct h s1 Q hQ sub
    have hj : Ideal.Quotient.mk Q (X 22) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hit
    simp [siteP,D,G,J,jSlot,hj]
  have ev := width h.hi.isolated h.hd h.ha s1
  have ew := width h.hi.isolated h.hd h.ha (ar false false)
  exact redirect h ev.2.1 ew.2.1 (by rw [ew.2.2.2];decide) (seed22 h)
    Q hQ sub out (by rw [ew.2.2.2];exact hit)

theorem seed3 (h : Input σ α p q s τ) : At α q s (0,3) := by
  intro Q hQ sub out _
  by_cases hit : X 0 ∈ Q
  · apply direct h u0 Q hQ sub
    have hj : Ideal.Quotient.mk Q (X 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hit
    simp [siteP,D,G,T,kSlot,hj]
  have ev := width h.hi.isolated h.hd h.ha u0
  have ew := width h.hi.isolated h.hd h.ha s0
  exact redirect h ev.2.1 ew.2.1 (by rw [ew.2.2.2];decide) (seed0 h)
    Q hQ sub out (by rw [ew.2.2.2];exact hit)

theorem seed15 (h : Input σ α p q s τ) : At α q s (3,3) := by
  intro Q hQ sub out _
  by_cases hit : X 14 ∈ Q
  · apply direct h u1 Q hQ sub
    have hj : Ideal.Quotient.mk Q (X 14) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hit
    simp [siteP,D,G,T,kSlot,hj]
  have ev := width h.hi.isolated h.hd h.ha u1
  have ew := width h.hi.isolated h.hd h.ha s1
  exact redirect h ev.2.1 ew.2.1 (by rw [ew.2.2.2];decide) (seed14 h)
    Q hQ sub out (by rw [ew.2.2.2];exact hit)

theorem five (h : Input σ α p q s τ) (w : Pivot) (hw : w ∈ pivots q s)
    (hl : slot q w ∈ ([0,14,22,3,15] : List ℕ)) : At α q s w := by
  obtain ⟨a,b⟩ := w
  have hb := (pivot_bound hw).2
  simp only [slot,h.hd,List.mem_cons,List.not_mem_nil,or_false] at hb hl
  rcases (show (a=0 ∧ b=0) ∨ (a=3 ∧ b=2) ∨ (a=5 ∧ b=2) ∨ (a=0 ∧ b=3) ∨
      (a=3 ∧ b=3) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact seed0 h
  · exact seed14 h
  · exact seed22 h
  · exact seed3 h
  · exact seed15 h

theorem input (hi : InputData σ α (movingQ 1))
    (fit : ∀ z ∈ s.1.1, Fits (dimQ (movingQ 1)+1) z)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α (movingQ 1) s) :
    ∃ (F : Type) (_ : Field F) (τ : RingP K →+* F),
      Input σ α (Moving.P : K) (movingQ 1) s τ := by
  have hp : (Moving.P : K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,hj⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg hj
  obtain ⟨F,k,t,ht,g⟩ := pivot_fields hi
  exact ⟨F,k,t,⟨⟨hi,hd,ha,cl,hl,hg⟩,hp,hj,ht,g s fit cl⟩⟩

theorem seedsA (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    letI := r.nf
    let q := movingQ 1
    ∀ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) →
      s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) → Closure r.α q s →
      ∀ w ∈ pivots q s, slot q w ∈ ([0,14,22,3,15] : List ℕ) →
        ∀ Q : Ideal (RingP r.K), Q.IsPrime → ideal r.α (baseI q s w) ≤ Q →
          Outside Q → Guard Q (slot q w) → ∃ l, Seed r.α q s w l ∧ readP r.α l.1.1 ∉ Q := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  dsimp only
  intro s fit ha cl
  obtain ⟨F,k,t,h⟩ := input (σ := r.σ) (s := s) r.input fit ha cl
  exact five h
end R31SeedA65
end
