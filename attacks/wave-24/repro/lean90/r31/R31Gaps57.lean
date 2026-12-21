import R31Places57

set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000
noncomputable section
namespace R31Gaps57
open R31Effective R31Expand56 R31Producer57 R31Relations57 R31Places57
open Row31 Row31.Phase Row31.Phase.Encode Row31.Hermite Row31.Machine
open Polynomial Filter NumberField
open scoped Topology

/- Uniform decisions on every complex root of the supplied nonzero
annihilator, including any extra roots not conjugate to the generator. -/
def cross (p q : Fr) (w : ℂ) := ‖valP p.1 w * valP q.2 w‖
def crossTerm (p q : Fr) (a : Z) := norm2 (mul (atP p.1 a) (atP q.2 a))
def gapClause (p q : Fr) (k : ℕ) (a : Z) :=
  implies (Encode.lt (crossTerm p q a) (crossTerm q p a))
    (Encode.le (times (crossTerm p q a) (number ((k+2)^4)))
      (times (crossTerm q p a) (number ((k+1)^4))))
def checkAll (c : FieldCode) (l : List Fr) (k : ℕ) :=
  evalBool (universal 2 (implies (equal (atP c.1 (pair 0)) (real (.lit 0)))
    (allOf l fun p => allOf l fun q => gapClause p q k (pair 0))))

theorem checkAll_prog : Prog checkAll := by
  have : Prog ((· ^ ·) : ℕ → ℕ → ℕ) := fromComp₂ Row31List.primrec_nat_pow.to_comp
  have : Prog atP := by unfold atP; code_proof
  have : Prog crossTerm := by unfold crossTerm; code_proof
  have : Prog gapClause := by unfold gapClause; code_proof
  have h : Prog checkAll := by unfold checkAll; code_proof
  exact h

theorem real_gap (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a^2 < b^2 → a^2 * (k+2 : ℝ)^4 ≤ b^2 * (k+1 : ℝ)^4) ↔
      (a < b → a * sep k ^ 2 ≤ b) := by
  rw [pow_lt_pow_iff_left₀ ha hb (by decide : (2 : ℕ) ≠ 0)]
  have he : sep k = (k+2 : ℝ) / (k+1 : ℝ) := by
    unfold sep
    field_simp
    ring
  rw [he,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [← pow_le_pow_iff_left₀ (show 0 ≤ a * (k+2 : ℝ)^2 by positivity)
    (show 0 ≤ b * (k+1 : ℝ)^2 by positivity) (by decide : (2 : ℕ) ≠ 0),
    mul_pow,mul_pow b,← pow_mul,← pow_mul]

theorem gap_spec (p q : Fr) (k : ℕ) (a : Z) (v : ℕ → ℝ) :
    evalFormula v (gapClause p q k a) ↔
      (cross p q (decode v a) < cross q p (decode v a) →
        cross p q (decode v a) * sep k ^ 2 ≤ cross q p (decode v a)) := by
  simp only [gapClause,implies_spec,lt_spec,le_spec,crossTerm,norm_val,mul_val,atP_spec,
    val_times,number,Term.val,Int.cast_pow,Int.cast_add,Int.cast_ofNat,Int.cast_one,Int.cast_natCast,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_one,cross]
  apply real_gap <;> exact norm_nonneg _

theorem checkAll_spec (c : FieldCode) (l : List Fr) (k : ℕ) :
    checkAll c l k = true ↔ ∀ w : ℂ, valP c.1 w = 0 → ∀ p ∈ l, ∀ q ∈ l,
      cross p q w < cross q p w → cross p q w * sep k ^ 2 ≤ cross q p w := by
  simp only [checkAll,← decide_formula Sym.kernels_proved,truth,universal_spec,implies_spec,
    equal_spec,atP_spec,real_val,Term.val,Int.cast_zero,Complex.ofReal_zero,all_spec,gap_spec]
  constructor
  · intro h w
    have hw : decode (pairs 1 (fun _ => w) (fun _ => 0)) (pair 0) = w :=
      pairs_pair _ _ (Nat.zero_lt_one)
    specialize h (pairs 1 (fun _ => w) (fun _ => 0)) (pairs_tail 1 _ _)
    rwa [hw] at h
  · exact fun h u _ => h _

theorem check_eventually {c : FieldCode} {z : ℂ} (hc : Isolates c z) (l : List Fr) :
    ∀ᶠ k in atTop, checkAll c l k = true := by
  have hp : outP c.1 ≠ 0 := by
    intro h
    exact hc.1 (by rw [readP,h,map_zero])
  have ht : Tendsto sep atTop (𝓝 1) := by
    unfold sep
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have h : ∀ᶠ k in atTop, ∀ w ∈ (outP c.1).rootSet ℂ, ∀ p ∈ l.toFinset, ∀ q ∈ l.toFinset,
      cross p q w < cross q p w → cross p q w * sep k ^ 2 ≤ cross q p w := by
    rw [eventually_all_finite ((outP c.1).rootSet_finite ℂ)]
    intro w _
    rw [eventually_all_finset]
    intro p _
    rw [eventually_all_finset]
    intro q _
    by_cases he : cross p q w < cross q p w
    · have hs := tendsto_const_nhds (x := cross p q w) |>.mul (ht.pow 2)
      rw [one_pow,mul_one] at hs
      exact (hs.eventually (gt_mem_nhds he)).mono (fun _ hx _ => hx.le)
    · exact Eventually.of_forall (fun _ hx => (he hx).elim)
  filter_upwards [h] with k hk
  apply (checkAll_spec _ _ _).mpr
  intro w hw p hp' q hq'
  exact hk w ((mem_rootSet_of_ne hp).mpr (by rwa [← readP])) p (List.mem_toFinset.mpr hp')
    q (List.mem_toFinset.mpr hq')

def askGap (p : FieldCode × List Fr) (k : ℕ) :=
  bif zeroTest p.1 [] then checkAll p.1 p.2 k else true

theorem ask_total (p : FieldCode × List Fr) : ∃ k, askGap p k = true := by
  cases he : zeroTest p.1 [] with
  | false => exact ⟨0,by simp [askGap,he]⟩
  | true =>
    have hs := he
    simp only [zeroTest,← decide_formula Sym.kernels_proved,truth,bind_spec,
      both_spec,fieldTest_spec] at hs
    obtain ⟨_,_,hc,_⟩ := hs
    simpa only [askGap,he,Bool.cond_true] using (check_eventually hc p.2).exists

def firstGap (p : FieldCode × List Fr) := Nat.find (ask_total p)

def rate (c : FieldCode) (l : List Fr) (D : ℕ) :=
  max (4 * D) (Nat.find (ask_total (c,l)))

theorem rate_prog : Prog rate := by
  have ht : Computable₂ askGap := by
    have : Prog zeroTest := fromComp₂ zero_comp
    have : Prog checkAll := checkAll_prog
    apply toComp₂
    unfold askGap
    code_proof
  have hr : Computable (fun p => Nat.find (ask_total p)) := by
    apply (Partrec.rfind ht.partrec₂).of_eq_tot
    intro p
    exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec (ask_total p)).symm,
      fun hm => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (ask_total p) hm)).symm⟩
  have : Prog firstGap := fromComp hr
  have hf : Prog (fun (c : FieldCode) (l : List Fr) (D : ℕ) =>
      max (4 * D) (firstGap (c,l))) := by code_proof
  exact hf

open Row31.Ladder
variable {K : Type} [Field K] [NumberField K] {c : FieldCode} {z : ℂ} {p q : Fr}
  {l : List Fr} {D : ℕ} {x y a : K} {σ : K →+* ℂ}

theorem transport (hs : σ a = z) (h : Reads z p (σ x)) (ρ : K →+* ℂ) :
    Reads (ρ a) p (ρ x) := by
  subst z
  simp only [Reads,readP,map_integer_eval] at h ⊢
  rw [← map_mul,σ.injective.eq_iff] at h
  rw [h.2,map_mul]
  exact ⟨(_root_.map_ne_zero ρ).mpr ((_root_.map_ne_zero σ).mp h.1),rfl⟩

theorem cross_eq {x y : ℂ} (h : Reads z p x) (_h' : Reads z q y) :
    cross p q z = ‖x‖ * (‖valP p.2 z‖ * ‖valP q.2 z‖) := by
  rw [cross,h.2,norm_mul,norm_mul,mul_assoc]

theorem read_gap {x y : ℂ} (h : Reads z p x) (h' : Reads z q y)
    (k : ℕ) (hk : cross p q z < cross q p z → cross p q z * sep k ^ 2 ≤ cross q p z)
    (hlt : ‖x‖ < ‖y‖) : ‖x‖ * sep k ^ 2 ≤ ‖y‖ := by
  have hd := mul_pos (norm_pos_iff.mpr h.1) (norm_pos_iff.mpr h'.1)
  rw [cross_eq h h',cross_eq h' h,mul_comm ‖valP q.2 z‖] at hk
  specialize hk (mul_lt_mul_of_pos_right hlt hd)
  rw [mul_right_comm] at hk
  exact le_of_mul_le_mul_right hk hd

theorem rate_check {c : FieldCode} (hc : Isolates c z) (l : List Fr) :
    checkAll c l (Nat.find (ask_total (c,l))) = true := by
  suffices ∀ k, askGap (c,l) k = true → checkAll c l k = true from
    this _ (Nat.find_spec (ask_total (c,l)))
  intro k ht
  have hz : zeroTest c [] = true := (zero_iff hc _).mpr (by simp [valP])
  simpa only [askGap,hz,Bool.cond_true] using ht

theorem arch_gap (hc : Isolates c z) (hs : σ a = z)
    (hp : p ∈ l) (hq : q ∈ l) (h : Reads z p (σ x)) (h' : Reads z q (σ y))
    (ρ : K →+* ℂ) (D : ℕ) (hlt : ‖ρ x‖ < ‖ρ y‖) :
    ‖ρ x‖ * sep (rate c l D) ^ 2 ≤ ‖ρ y‖ := by
  have hr : valP c.1 (ρ a) = 0 := by
    have hh := hc.2.1.1
    rw [← hs,readP,map_integer_eval,map_eq_zero_iff σ σ.injective] at hh
    rw [readP,map_integer_eval,hh,map_zero]
  have h1 := transport hs h ρ
  have h2 := transport hs h' ρ
  let k := Nat.find (ask_total (c,l))
  have hck : checkAll c l k = true := rate_check hc l
  have hh := (checkAll_spec c l k).mp hck (ρ a) hr p hp q hq
  have hm : k ≤ rate c l D := le_max_right (4*D) k
  have he : sep (rate c l D) ^ 2 ≤ sep k ^ 2 :=
    pow_le_pow_left₀ (sep_pos _).le (sep_anti hm) 2
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans (read_gap h1 h2 k hh hlt)

theorem rate_pow (k d : ℕ) (hk : 4*d ≤ k) : (sep k ^ 2)^d ≤ 2 := by
  have h : 0 < (k : ℝ)+2 := by positivity
  have hd : 4 * (d : ℝ) ≤ k := by exact_mod_cast hk
  have hn : -2 ≤ -(1 / ((k : ℝ)+2)) := by
    rw [le_neg,neg_neg,div_le_iff₀ h]
    linarith
  have he : (sep k)⁻¹ = 1 + -(1/((k : ℝ)+2)) := by
    unfold sep
    field_simp
    ring
  rw [← pow_mul,← inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (pow_pos (sep_pos _) _),← inv_pow,he]
  apply le_trans _ (one_add_mul_le_pow hn _)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

theorem finite_gap (v : AbsoluteValue K ℝ) (w : FinitePlace K) (d k : ℕ)
    (hd : 0 < d) (he : ∀ t, v t ^ d = w t) (hk : 4*d ≤ k) (hx : x ≠ 0)
    (hlt : v x < v y) : v x * sep k ^ 2 ≤ v y := by
  have hp := v.pos hx
  have hf : 1 < w (y/x) := by
    rw [← he,map_div₀]
    exact one_lt_pow₀ ((one_lt_div hp).mpr hlt) hd.ne'
  rw [← w.norm_embedding_eq] at hf
  have ht := FinitePlace.two_le_norm_of_one_lt_norm K _ hf
  rw [w.norm_embedding_eq,← he,map_div₀] at ht
  rw [mul_comm,← le_div_iff₀ hp]
  exact (pow_le_pow_iff_left₀ (by positivity) (div_nonneg (v.nonneg _) hp.le) hd.ne').mp
    ((rate_pow k d hk).trans ht)

def Standard (D : ℕ) (v : AbsoluteValue K ℝ) :=
  (∃ ρ : K →+* ℂ, ∀ x, v x = ‖ρ x‖) ∨
    (∃ (w : FinitePlace K) (d : ℕ), 0 < d ∧ d ≤ D ∧ ∀ t, v t ^ d = w t)

theorem standard_label (hD : 0 < D) (w : Label K) : Standard D (value w) := by
  cases w with
  | inl v => exact .inl ⟨v.embedding,fun x => (v.norm_embedding_eq x).symm⟩
  | inr v => exact .inr ⟨v,1,Nat.one_pos,hD,fun _ => pow_one _⟩

theorem standard_support {v : AbsoluteValue K ℝ} (h : Standard D v) : Supported v := by
  rcases h with h|⟨w,d,hd,_,he⟩
  · exact .inl h
  · exact supported_root v w d hd he

theorem gap (hc : Isolates c z) (hs : σ a = z) (hp : p ∈ l) (hq : q ∈ l)
    (h : Reads z p (σ x)) (h' : Reads z q (σ y)) (hx : x ≠ 0)
    (v : AbsoluteValue K ℝ) (hv : Standard D v) (hlt : v x < v y) :
    v x * sep (rate c l D) ^ 2 ≤ v y := by
  rcases hv with ⟨ρ,he⟩|⟨w,d,hd,hle,he⟩
  · rw [he,he] at hlt ⊢
    exact arch_gap hc hs hp hq h h' ρ D hlt
  · exact finite_gap v w d _ hd he ((Nat.mul_le_mul_left _ hle).trans (le_max_left _ _)) hx hlt

open R31Expand56.Ready
abbrev Table := List (ℕ × Fr × List Fr)
def ids (t : Table) := t.map Prod.fst
def vals (t : Table) := t.map (fun a => a.2.1)
def credit (c : FieldCode) (D : ℕ) (r : List Fr) :=
  max r.length (max (rootBound c D r) (coeffBound c D r))
def major (c : FieldCode) (D : ℕ) (t : Table) :=
  t.foldr (fun b n => max (credit c D b.2.2) n) 0
def packet (c : FieldCode) (D : ℕ) (t : Table) :=
  (rate c (vals t) D,major c D t,major c D t,(ids t).length * major c D t)
def make (c : FieldCode) (D : ℕ) (t : Table) (x : Node) (e : List ℤ)
    (cmp : Tests) (N Δ C₀ : ℕ) :=
  assemble (x,e,ids t,cmp,packet c D t,(D,N,Δ,C₀))

theorem make_prog : Prog make := by
  obtain ⟨hb,hr,_,_⟩ := prices_prog
  have : Prog rate := rate_prog
  have : Prog credit := by unfold credit; code_proof
  have : Prog major := by unfold major; code_proof
  have : Prog ids := by unfold ids; code_proof
  have : Prog vals := by unfold vals; code_proof
  have : Prog packet := by unfold packet; code_proof
  have : Prog assemble := fromComp assemble_comp
  have hh : Prog make := by unfold make; code_proof
  exact hh

theorem credit_le (c : FieldCode) (D : ℕ) (t : Table) (b : ℕ × Fr × List Fr) (hb : b ∈ t) :
    credit c D b.2.2 ≤ major c D t := by
  induction t with
  | nil => contradiction
  | cons a t ih =>
    rcases List.mem_cons.mp hb with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def Aligned (σ : K →+* ℂ) (z : ℂ) (t : Table) (u : ℕ → Kˣ) (P : ℕ → K[X]) :=
  ∀ b ∈ t, Reads z b.2.1 (σ (u b.1 : K)) ∧ Describes σ z b.2.2 (P b.1) ∧ P b.1 ≠ 0

variable {t : Table} {u : ℕ → Kˣ} {P : ℕ → K[X]} {V : ℕ → AbsoluteValue K ℝ}
    {x₀ : Node} {cmp : Tests} {G : Subgroup Kˣ}

omit [NumberField K] in
theorem row_info (ht : Aligned σ z t u P) (i : ℕ) (hi : i ∈ (ids t).toFinset) :
    ∃ b ∈ t, b.1 = i ∧ Reads z b.2.1 (σ (u i : K)) ∧ Describes σ z b.2.2 (P i) ∧ P i ≠ 0 := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact ⟨b,hb,rfl,ht b hb⟩

theorem bounds (hc : Isolates c z) (hs : σ a = z) (hD : D = Module.finrank ℚ K)
    (ht : Aligned σ z t u P) (hv : ∀ w ∈ x₀.1, Standard D (V w)) :
    (∀ i ∈ (ids t).toFinset, ∀ m : ℕ, major c D t ≤ m → (P i).eval (m : K) ≠ 0) ∧
    (∀ i ∈ (ids t).toFinset, (P i).natDegree ≤ major c D t) ∧
    (∀ w ∈ x₀.1, ∑ i ∈ (ids t).toFinset, mass (V w) (P i) ≤
      (((ids t).length * major c D t : ℕ) : ℝ)) ∧
    (∀ w ∈ x₀.1, ∀ i ∈ (ids t).toFinset, ∀ j ∈ (ids t).toFinset, V w (u i : K) < V w (u j : K) →
      V w (u i : K) * sep (rate c (vals t) D) ^ 2 ≤ V w (u j : K)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi m hm
    obtain ⟨b,hb,_,_,hp,hne⟩ := row_info ht i hi
    exact root_price hc hp hD hne m ((max_le_iff.mp (max_le_iff.mp
      (credit_le c D t b hb)).2).1.trans hm)
  · intro i hi
    obtain ⟨b,hb,_,_,hp,_⟩ := row_info ht i hi
    exact hp.1.le.trans (max_le_iff.mp (credit_le c D t b hb)).1
  · intro w hw
    have hu (i) (hi : i ∈ (ids t).toFinset) : mass (V w) (P i) ≤ (major c D t : ℝ) := by
      obtain ⟨b,hb,_,_,hp,_⟩ := row_info ht i hi
      exact (mass_bound _ (standard_support (hv w hw)) hc hp hD).trans
        (Nat.cast_le.mpr (max_le_iff.mp (max_le_iff.mp (credit_le c D t b hb)).2).2)
    apply le_trans (Finset.sum_le_card_nsmul _ _ _ hu)
    rw [nsmul_eq_mul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (List.toFinset_card_le _)) (Nat.cast_nonneg _)
  · intro w hw i hi j hj hlt
    obtain ⟨b,hb,_,h1,_⟩ := row_info ht i hi
    obtain ⟨d,hd,_,h2,_⟩ := row_info ht j hj
    exact gap hc hs (List.mem_map_of_mem (f := fun b : ℕ × Fr × List Fr => b.2.1) hb)
      (List.mem_map_of_mem (f := fun b : ℕ × Fr × List Fr => b.2.1) hd)
      h1 h2 (u i).ne_zero _ (hv w hw) hlt

theorem make_spec (hc : Isolates c z) (hs : σ a = z) (hD : D = Module.finrank ℚ K)
    (ht : Aligned σ z t u P) (hv : ∀ w ∈ x₀.1, Standard D (V w))
    (h : Accurate V u x₀ (ids t) cmp) (det : Detect V x₀.1.toFinset G)
    (hu : ∀ i ∈ (ids t).toFinset, u i ∈ G) (inj : Set.InjOn u ↑(ids t).toFinset)
    (ne : (ids t).toFinset.Nonempty)
    (v : AbsoluteValue K ℝ) (e : List ℤ) (p : ℕ → K[X]) (b : ℕ → K)
    {i j : ℕ} (hi : i ∈ x₀.2.1) (hj : j ∈ x₀.2.1)
    (hz : weight e i = 0) (hn : weight e j ≠ 0) (hp : ∀ s ∈ x₀.2.1.toFinset, p s ≠ 0)
    (N Δ C₀ : ℕ) {A : Type} [CommRing A]
    (H : A[X]) (hH : H ≠ 0) (hN : H.natDegree+2 ≤ N) :
    let fs := picked x₀ (ids t) cmp (rate c (vals t) D)
    let job := Ready.run (make c D t x₀ e cmp N Δ C₀)
    (∀ f ∈ fs, SoundFace V x₀ G (ids t).toFinset u f) ∧
    (∀ i ∈ job.2, ∃ y, i = Encodable.encode y ∧ Drop (rank y) (rank x₀)) ∧
    (diff x₀ e).2.1.toFinset.Nonempty ∧
    (∀ s ∈ (diff x₀ e).2.1.toFinset, weighted e p s ≠ 0) ∧
    ∀ m : ℕ, job.1 ≤ m → ∀ ρ : A →+* K,
      ρ (H.coeff H.natDegree) = expSum (ids t).toFinset P (fun r => (u r : K)) m →
      ∀ c₀ : K, c₀ ≠ 0 → v c₀ * (4:ℝ)^m ≤ 1 →
      (∀ r : ℕ, 1 ≤ r → r ≤ N → (H.map ρ).eval (c₀*r) ≠ 0 →
        expSum x₀.2.1.toFinset p b m+c₀*r ≠ 0 →
        LocalBill D (slow x₀.2.2.1) N Δ C₀ m (Real.log (v
          (euler x₀.2.1.toFinset (weight e) p b m / (expSum x₀.2.1.toFinset p b m+c₀*r))))) →
      small v x₀ p b m →
      ∃ z ∈ job.2, (z = Encodable.encode (diff x₀ e) ∧ small v (diff x₀ e) (weighted e p) b m) ∨
        ∃ f ∈ fs, z = Encodable.encode (Ready.restrict x₀ f) ∧ FaceEvent V x₀ u P f m := by
  obtain ⟨hr,hd,hm,hg⟩ := bounds hc hs hD ht hv
  have hpos : 0 < D := hD.symm ▸ Module.finrank_pos
  exact priced h det hu inj ne P _ _ _ _ hr hd hm hg v e p b hi hj hz hn hp D N Δ C₀ hpos H hH hN

def archLess (c : FieldCode) (p q : Fr) :=
  evalBool (Encode.bind 4 (both (fieldTest c)
    (Encode.lt (crossTerm p q (pair 2)) (crossTerm q p (pair 2)))))

theorem archLess_prog : Prog archLess := by
  have : Prog atP := by unfold atP; code_proof
  have : Prog bin := by unfold bin; code_proof
  have : Prog rootTest := by unfold rootTest; code_proof
  have : Prog fieldTest := by unfold fieldTest; code_proof
  have : Prog crossTerm := by unfold crossTerm; code_proof
  have hh : Prog archLess := by unfold archLess; code_proof
  exact hh

theorem archLess_spec (hs : σ a = z) (h : Reads z p (σ x)) (h' : Reads z q (σ y))
    (ρ : K →+* ℂ) (hr : Isolates c (ρ a)) :
    archLess c p q = true ↔ ‖ρ x‖ < ‖ρ y‖ := by
  have h1 := transport hs h ρ
  have h2 := transport hs h' ρ
  have hh : cross p q (ρ a) ^ 2 < cross q p (ρ a) ^ 2 ↔ ‖ρ x‖ < ‖ρ y‖ := by
    have hd := mul_pos (norm_pos_iff.mpr h1.1) (norm_pos_iff.mpr h2.1)
    rw [pow_lt_pow_iff_left₀ (show 0 ≤ cross p q (ρ a) from norm_nonneg _)
      (show 0 ≤ cross q p (ρ a) from norm_nonneg _) (by decide : (2:ℕ) ≠ 0),
      cross_eq h1 h2,cross_eq h2 h1,mul_comm ‖valP q.2 (ρ a)‖,mul_lt_mul_iff_left₀ hd]
  simp only [archLess,← decide_formula Sym.kernels_proved,truth,bind_spec,both_spec,
    fieldTest_spec,lt_spec,crossTerm,norm_val,mul_val,atP_spec]
  constructor
  · rintro ⟨u,_,hu,hlt⟩
    rw [hr.2.2 _ hu.2.1] at hlt
    exact hh.mp hlt
  · intro hlt
    let u := pairs 2 (fun _ => ρ a) (fun _ => 0)
    have he : decode u (pair 2) = ρ a := pairs_pair (fun _ => ρ a) _ (show 1 < 2 by decide)
    exact ⟨u,pairs_tail 2 _ _,by rw [he]; exact hr,by rw [he]; exact hh.mpr hlt⟩

/- Enumerate a finite covering list of genuine embeddings. Duplicate
labels are harmless and every candidate has an isolating certificate. -/
def vanishing (c : FieldCode) := dense (select c)
def covers (f : IP) (s : List FieldCode) :=
  evalBool (universal 2 (implies (equal (atP f (pair 0)) (real (.lit 0)))
    (someOf s fun d => rootTest d (pair 0))))
def admissible (f : IP) (s : List FieldCode) :=
  (!(s.any fun d => !(zeroTest d f))) && covers f s
def guesses (n : ℕ) := (Encodable.decode (α := List FieldCode) n).getD []
def search (c : FieldCode) (n : ℕ) :=
  bif zeroTest c [] then admissible (vanishing c) (guesses n) else true

theorem vanishing_prog : Prog vanishing := by
  have : Prog ((· ^ ·) : ℕ → ℕ → ℕ) := fromComp₂ Row31List.primrec_nat_pow.to_comp
  have : Prog ceilingDeg := by unfold ceilingDeg; code_proof
  have : Prog R31Producer57.entry := by unfold R31Producer57.entry; code_proof
  have : Prog size := by unfold size; code_proof
  have : Prog bound := by unfold bound; code_proof
  have : Prog digits := by unfold digits; code_proof
  have : Prog rows := by unfold rows; code_proof
  have : Prog R31Producer57.table := by unfold R31Producer57.table; code_proof
  have : Prog R31Producer57.top := by unfold R31Producer57.top; code_proof
  have : Prog dense := by unfold dense; code_proof
  have : Prog zeroTest := fromComp₂ zero_comp
  have : Prog R31Producer57.good := by unfold R31Producer57.good; code_proof
  have : Prog shorter := by unfold shorter; code_proof
  have : Prog select := by unfold select; code_proof
  have hv : Prog vanishing := by unfold vanishing; code_proof
  exact hv

theorem guesses_comp : Computable guesses :=
  Computable.option_getD Computable.decode (Computable.const [])

theorem search_comp : Computable₂ search := by
  have : Prog guesses := fromComp guesses_comp
  have : Prog atP := by unfold atP; code_proof
  have : Prog bin := by unfold bin; code_proof
  have : Prog rootTest := by unfold rootTest; code_proof
  have : Prog covers := by unfold covers; code_proof
  have : Prog vanishing := vanishing_prog
  have : Prog zeroTest := fromComp₂ zero_comp
  have : Prog admissible := by unfold admissible; code_proof
  apply toComp₂
  unfold search
  code_proof

theorem covers_iff (f : IP) (s : List FieldCode) :
    covers f s = true ↔ ∀ w, valP f w = 0 → ∃ d ∈ s, rootAt d w := by
  simp only [covers,← decide_formula Sym.kernels_proved,truth,universal_spec,implies_spec,
    equal_spec,atP_spec,real_val,Term.val,Int.cast_zero,Complex.ofReal_zero,some_spec,rootTest_spec]
  constructor
  · intro h w
    have hw : decode (pairs 1 (fun _ => w) (fun _ => 0)) (pair 0) = w :=
      pairs_pair _ _ (Nat.zero_lt_one)
    specialize h (pairs 1 (fun _ => w) (fun _ => 0)) (pairs_tail 1 _ _)
    rwa [hw] at h
  · exact fun h u _ => h _

theorem isolated_zero (c : FieldCode) (f : IP) :
    zeroTest c f = true ↔ ∃ w, Isolates c w ∧ valP f w = 0 := by
  constructor
  · intro h
    have he := h
    simp only [zeroTest,← decide_formula Sym.kernels_proved,truth,bind_spec,both_spec,
      fieldTest_spec] at he
    obtain ⟨_,_,hc,_⟩ := he
    exact ⟨_,hc,(zero_iff hc f).mp h⟩
  · rintro ⟨w,hc,hw⟩
    exact (zero_iff hc f).mpr hw

theorem admissible_iff (f : IP) (s : List FieldCode) :
    admissible f s = true ↔ (∀ d ∈ s, ∃ w, Isolates d w ∧ valP f w = 0) ∧
      ∀ w, valP f w = 0 → ∃ d ∈ s, rootAt d w := by
  rw [admissible,Bool.and_eq_true,covers_iff,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true]
  simp only [Bool.not_eq_true',← Bool.not_eq_true,not_exists,not_and,not_not]
  simp only [isolated_zero]

theorem finite_cover (f : IP) (hn : outP f ≠ 0) : ∃ s, admissible f s = true := by
  classical
  obtain ⟨S,hS⟩ := ((outP f).rootSet_finite ℂ).exists_finset
  have hs (w : ℂ) : w ∈ S ↔ valP f w = 0 := by rw [hS,mem_rootSet_of_ne hn,readP]
  have h (w : ↥S) : ∃ d, Isolates d w.val :=
    isolate ⟨outP f,hn,(mem_rootSet_of_ne hn).mp ((hS w).mp w.property)⟩
  choose d hd using h
  refine ⟨S.attach.toList.map d,(admissible_iff _ _).mpr ⟨?_,?_⟩⟩
  · intro b hb
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨w,hd w,(hs w).mp w.property⟩
  · intro w hw
    let a : ↥S := ⟨w,(hs w).mpr hw⟩
    exact ⟨d a,List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach S a)),(hd a).2.1⟩

theorem vanish_ne (hc : Isolates c z) : outP (vanishing c) ≠ 0 := by
  have ht := (chosen hc).1
  intro he
  apply ht
  rw [← top_eq]
  exact (congrArg (fun f : ℤ[X] => f.coeff ((select c).length - 1)) he).trans (coeff_zero _)

theorem search_total (c : FieldCode) : ∃ n, search c n = true := by
  cases he : zeroTest c [] with
  | false => exact ⟨0,by simp [search,he]⟩
  | true =>
    obtain ⟨z,hc,_⟩ := (isolated_zero _ _).mp he
    obtain ⟨s,hs⟩ := finite_cover _ (vanish_ne hc)
    exact ⟨Encodable.encode s,by simp only [search,he,Bool.cond_true,guesses,Encodable.encodek,
      Option.getD_some,hs]⟩

def archList (c : FieldCode) := guesses (Nat.find (search_total c))

theorem archList_comp : Computable archList := by
  apply guesses_comp.comp
  apply (Partrec.rfind search_comp.partrec₂).of_eq_tot
  intro c
  exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec (search_total c)).symm,
    fun hm => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (search_total c) hm)).symm⟩

theorem archList_ok (hc : Isolates c z) : admissible (vanishing c) (archList c) = true := by
  suffices ∀ n, search c n = true → admissible (vanishing c) (guesses n) = true from
    this _ (Nat.find_spec (search_total c))
  intro n hn
  have he : zeroTest c [] = true := (zero_iff hc _).mpr (by simp [valP])
  simpa only [search,he,Bool.cond_true] using hn

open IntermediateField

theorem genuine (hc : Isolates c z) {w : ℂ} (hw : valP (vanishing c) w = 0) :
    ∃ ρ : ℚ⟮z⟯ →+* ℂ, ρ (AdjoinSimple.gen ℚ z) = w := by
  let pb := adjoin.powerBasis (acceptedField hc).1.isIntegral
  have he : pb.gen = AdjoinSimple.gen ℚ z := adjoin.powerBasis_gen _
  have hp : aeval w (minpoly ℚ pb.gen) = 0 := by
    rw [← minpoly.algHom_eq ℚ⟮z⟯.val ℚ⟮z⟯.val.injective,he]
    change aeval w (minpoly ℚ z) = 0
    rw [← (minimal_spec hc).1,minimal,rationals_eq _ (chosen hc).1,map_mul,
      aeval_map_algebraMap,← readP]
    exact mul_eq_zero.mpr (.inl hw)
  exact ⟨(pb.lift w hp).toRingHom,by rw [← he]; exact pb.lift_gen w hp⟩

theorem all_arch (hc : Isolates c z) :
    (∀ d ∈ archList c, ∃ ρ : ℚ⟮z⟯ →+* ℂ, Isolates d (ρ (AdjoinSimple.gen ℚ z))) ∧
    ∀ ρ : ℚ⟮z⟯ →+* ℂ, ∃ d ∈ archList c, Isolates d (ρ (AdjoinSimple.gen ℚ z)) := by
  obtain ⟨hall,hcvr⟩ := (admissible_iff _ _).mp (archList_ok hc)
  constructor
  · intro d hd
    obtain ⟨w,hi,hw⟩ := hall _ hd
    obtain ⟨ρ,hρ⟩ := genuine hc hw
    exact ⟨ρ,by rwa [hρ]⟩
  · intro ρ
    let a := AdjoinSimple.gen ℚ z
    let _ : FiniteDimensional ℚ ℚ⟮z⟯ := (acceptedField hc).2
    let _ : NumberField ℚ⟮z⟯ := NumberField.mk
    have hh : aeval (ℚ⟮z⟯.val.toRingHom a) (outP (vanishing c)) = 0 := (chosen hc).2.1
    rw [map_integer_eval,map_eq_zero_iff _ ℚ⟮z⟯.val.injective] at hh
    have hv : valP (vanishing c) (ρ a) = 0 := by rw [readP,map_integer_eval,hh,map_zero]
    obtain ⟨d,hd,hw⟩ := hcvr _ hv
    obtain ⟨w,hi,_⟩ := hall _ hd
    exact ⟨d,hd,by rw [hi.2.2 _ hw]; exact hi⟩

def compareList (s : List (ℕ × FieldCode)) (t : Table) : Tests :=
  s.flatMap fun w => t.flatMap fun i =>
    (t.filter fun j => archLess w.2 i.2.1 j.2.1).map fun j => (w.1,i.1,j.1)
def archCodes (c : FieldCode) :=
  (List.range (archList c).length).map fun i => (i,(archList c)[i]?.getD default)

theorem compare_prog : Prog compareList ∧ Prog archCodes := by
  have : Prog archList := fromComp archList_comp
  have : Prog archLess := archLess_prog
  have hh : Prog compareList := by unfold compareList; code_proof
  have hd : Prog (default : FieldCode) := by
    change Prog (([] : IP),(0 : ℕ),(0 : ℕ),(0 : ℤ),(0 : ℤ))
    code_proof
  exact ⟨hh,by unfold archCodes; code_proof⟩

theorem code_at (c : FieldCode) (d : FieldCode) :
    d ∈ archList c ↔ ∃ i, (i,d) ∈ archCodes c := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    exact ⟨i,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,by simp [hi]⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hi
    have hh := List.mem_range.mp hj
    simp only [List.getElem?_eq_getElem hh,Option.getD_some,Prod.mk.injEq] at he
    rw [← he.2]
    exact List.getElem_mem _

theorem compare_spec (hs : σ a = z) (ht : Aligned σ z t u P)
    (s : List (ℕ × FieldCode)) (w : ℕ)
    (hw : ∃ d, (w,d) ∈ s)
    (ρ : K →+* ℂ) (hr : ∀ d, (w,d) ∈ s → Isolates d (ρ a))
    (i : ℕ) (hi : i ∈ ids t) (j : ℕ) (hj : j ∈ ids t) :
    ltAt (compareList s t) w i j = true ↔ ‖ρ (u i : K)‖ < ‖ρ (u j : K)‖ := by
  rw [ltAt,List.any_eq_true]
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨⟨v,d⟩,hd,hx⟩ := List.mem_flatMap.mp hk
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hx
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hy
    simp only [same,decide_eq_true_eq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    obtain ⟨hz,he⟩ := List.mem_filter.mp hb'
    exact (archLess_spec hs (ht _ hb).1 (ht _ hz).1 ρ (hr d hd)).mp he
  · intro hlt
    obtain ⟨d,hd⟩ := hw
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hj
    have he := (archLess_spec hs (ht _ hb).1 (ht _ hb').1 ρ (hr d hd)).mpr hlt
    exact ⟨_,List.mem_flatMap.mpr ⟨(w,d),hd,List.mem_flatMap.mpr ⟨b,hb,
      List.mem_map.mpr ⟨b',List.mem_filter.mpr ⟨hb',he⟩,rfl⟩⟩⟩,by simp [same]⟩

end R31Gaps57
