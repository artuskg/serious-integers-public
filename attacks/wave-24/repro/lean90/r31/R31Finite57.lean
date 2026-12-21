import R31Gaps57

set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000
noncomputable section
namespace R31Finite57
open NumberField Polynomial R31Effective R31Expand56 R31Producer57 R31Relations57 R31Places57
open Row31 Row31.Machine
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {c : FieldCode} {z : ℂ} {p : Fr}
  {σ : K →+* ℂ} {x : K} {D N : ℕ}

/- Integrality is decidable by bounded enumeration of monic divisors of
a known annihilator. No integral basis is hidden in the decoder. -/
def annihilator (c : FieldCode) (p : Fr) := dense (ann c (invF c p))
def monicTest (c : FieldCode) (p : Fr) (v : List ℤ) :=
  same (R31Producer57.top v) 1 && zeroTest c (evaluateP p (dense v)).1
def integral (c : FieldCode) (p : Fr) :=
  (table (annihilator c p)).any (monicTest c p)

theorem integral_prog : Prog integral := by
  have : Prog ((· ^ ·) : ℕ → ℕ → ℕ) := fromComp₂ Row31List.primrec_nat_pow.to_comp
  have : Prog ceilingDeg := by unfold ceilingDeg; code_proof
  have : Prog R31Producer57.entry := by unfold R31Producer57.entry; code_proof
  have : Prog size := by unfold size; code_proof
  have : Prog bound := by unfold bound; code_proof
  have : Prog digits := by unfold digits; code_proof
  have : Prog rows := by unfold rows; code_proof
  have : Prog table := by unfold table; code_proof
  have : Prog top := by unfold top; code_proof
  have : Prog dense := by unfold dense; code_proof
  have : Prog zeroTest := fromComp₂ zero_comp
  have : Prog evaluateP := powers_prog.2.2
  have : Prog invF := arithmetic_prog.2.2.2.2.1
  have hd : Computable draft :=
    Computable.option_getD Computable.decode (Computable.const [])
  have ht : Computable₂ checkPoly := by
    have : Prog wanted := by unfold wanted; code_proof
    have : Prog draft := fromComp hd
    apply toComp₂
    unfold checkPoly
    code_proof
  have hr : Computable (fun s => Nat.find (check_total s)) := by
    apply (Partrec.rfind ht.partrec₂).of_eq_tot
    intro s
    exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec (check_total s)).symm,
      fun hm => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (check_total s) hm)).symm⟩
  have : Prog ann := fromComp₂ (hd.comp hr).to₂
  have : Prog annihilator := by unfold annihilator; code_proof
  have : Prog monicTest := by unfold monicTest; code_proof
  have hh : Prog integral := by unfold integral; code_proof
  exact hh

theorem ann_spec (hc : Isolates c z) (h : Reads z p (σ x)) :
    outP (annihilator c p) ≠ 0 ∧ aeval x (outP (annihilator c p)) = 0 := by
  obtain ⟨ht,hg⟩ := (check_iff hc (readInv hc h) _).mp (Nat.find_spec (check_total (c,invF c p)))
  rw [inv_inv,map_integer_eval,map_eq_zero_iff σ σ.injective] at hg
  refine ⟨?_,hg⟩
  apply leadingCoeff_ne_zero.mp
  unfold annihilator
  rw [leadingCoeff,dense_degree (ann c (invF c p)) ht,top_eq]
  exact ht

theorem monic_iff (hc : Isolates c z) (h : Reads z p (σ x)) (v : List ℤ) :
    monicTest c p v = true ↔ top v = 1 ∧ aeval x (outP (dense v)) = 0 := by
  rw [monicTest,Bool.and_eq_true,readZero hc (evaluateP_val h _),readP,map_integer_eval,
    map_eq_zero_iff σ σ.injective]
  simp [same]

theorem integral_spec (hc : Isolates c z) (h : Reads z p (σ x)) :
    integral c p = true ↔ IsIntegral ℤ x := by
  rw [integral,List.any_eq_true]
  constructor
  · rintro ⟨v,_,hv⟩
    obtain ⟨ht,hv'⟩ := (monic_iff hc h v).mp hv
    refine ⟨outP (dense v),?_,hv'⟩
    rw [Monic,leadingCoeff,dense_degree v (by rw [ht]; exact one_ne_zero),top_eq,ht]
  intro hi
  let g := minpoly ℤ x
  obtain ⟨hn,he⟩ := ann_spec hc h
  have hd : g ∣ outP (annihilator c p) := minpoly.isIntegrallyClosed_dvd hi he
  let v := (List.range (g.natDegree+1)).map g.coeff
  have hv : v.length = g.natDegree+1 := by simp [v]
  have eq : outP (dense v) = g := by
    ext i
    rw [dense_coeff]
    by_cases hi : i < g.natDegree + 1
    · simp [v,List.getElem?_range hi]
    · rw [List.getElem?_eq_none (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
      rfl
  refine ⟨v,List.mem_flatMap.mpr ⟨v.length,List.mem_range.mpr ?_,rows_mem _ _ ?_⟩,
    (monic_iff hc h v).mpr ?_⟩
  · have := (natDegree_le_of_dvd hd hn).trans (deg_le (annihilator c p))
    omega
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact factor_bound _ hn g hd j
  · rw [← top_eq,eq,hv,Nat.add_sub_cancel]
    exact ⟨minpoly.monic hi,minpoly.aeval _ _⟩

theorem local_global (x : K) : IsIntegral ℤ x ↔ ∀ v : FinitePlace K, v x ≤ 1 := by
  refine ⟨fun hx v => finite_le v hx,?_⟩
  intro h
  have hv (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
      IsDedekindDomain.HeightOneSpectrum.valuation K v x ≤ 1 := by
    have he := h (FinitePlace.mk v)
    rw [FinitePlace.mk_apply,FinitePlace.norm_embedding',← NNReal.coe_one,NNReal.coe_le_coe] at he
    apply (WithZeroMulInt.toNNReal_le_one_iff _).mp he
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨a,ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x hv
  rw [← ha]
  exact a.property

def exponent (N D : ℕ) := N ^ D

theorem natural_lower (w : FinitePlace K) (hN : 0 < N) (hD : D = Module.finrank ℚ K) :
    1 < w (N : K) * 2 ^ exponent N D := by
  have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hn : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h : 1 ≤ w (N : K) * (N : ℝ) ^ D := by
    rw [hD]
    exact integral_lower (value (Sum.inr w)) (supported_value _) (isIntegral_natCast _) hn h1
      (by intro ρ; rw [map_natCast,Complex.norm_natCast])
  have hh : (N : ℝ) ^ D < 2 ^ exponent N D := by
    unfold exponent
    exact_mod_cast (Nat.lt_two_pow_self (n := N ^ D))
  exact h.trans_lt (mul_lt_mul_of_pos_left hh (FinitePlace.pos_iff.mpr hn))

theorem discrete (w : FinitePlace K) (h : 1 < w x) : 2 ≤ w x := by
  rw [← w.norm_embedding_eq] at h ⊢
  exact FinitePlace.two_le_norm_of_one_lt_norm K _ h

theorem local_div (w : FinitePlace K) (hN : 0 < N) (hD : D = Module.finrank ℚ K)
    (hx : w x < 1) : w (x ^ exponent N D / (N : K)) ≤ 1 := by
  have hn : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have he : 0 < exponent N D := pow_pos hN D
  rw [map_div₀,map_pow,div_le_one (FinitePlace.pos_iff.mpr hn)]
  by_cases hz : x = 0
  · rw [hz,map_zero,zero_pow he.ne']
    exact (FinitePlace.pos_iff.mpr hn).le
  have h : 1 < w x⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ (FinitePlace.pos_iff.mpr hz) |>.mpr hx
  have ht := discrete w h
  rw [map_inv₀] at ht
  have hh := (natural_lower w hN hD).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) ht _) (FinitePlace.pos_iff.mpr hn).le)
  rw [inv_pow,← div_eq_mul_inv,one_lt_div (pow_pos (FinitePlace.pos_iff.mpr hz) _)] at hh
  exact hh.le

theorem multiplier (N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    ∃ k, 0 < k ∧ k ≤ d ∧ ∃ i, d ∣ N^i * (N^k-1) := by
  let f : Fin (d+1) → Fin d := fun j => ⟨N^j.val%d,Nat.mod_lt _ hd⟩
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have h : ∃ i j : Fin (d+1), i.val < j.val ∧ f i = f j := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨x,y,h,he⟩
    · exact ⟨y,x,h,he.symm⟩
  obtain ⟨i,j,hij,hf⟩ := h
  have hh : N^i.val ≡ N^j.val [MOD d] := congrArg Fin.val hf
  refine ⟨j.val-i.val,by omega,by omega,i.val,?_⟩
  rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hij.le]
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hN hij.le)).mp hh

theorem below_one (w : FinitePlace K) (n : ℕ) : w (n : K) ≤ 1 :=
  finite_le w (isIntegral_natCast _)

theorem mul_unit (w : FinitePlace K) (hN : 0 < N) (hw : w (N : K) < 1)
    {k : ℕ} (hk : 0 < k) : w ((N^k-1 : ℕ) : K) = 1 := by
  have ht : w ((N : K)^k) < w (-1 : K) := by
    rw [map_pow,map_neg_eq_map,map_one]
    exact pow_lt_one₀ (w.val.nonneg _) hw hk.ne'
  rw [Nat.cast_sub (one_le_pow₀ hN),Nat.cast_pow,Nat.cast_one,sub_eq_add_neg,
    IsNonarchimedean.add_eq_right_of_lt (map_neg_eq_map w) ht (w.add_le),map_neg_eq_map,map_one]

theorem local_criterion (x : K) (hN : 0 < N) (hD : D = Module.finrank ℚ K)
    {d : ℕ} (hd : 0 < d) (h : IsIntegral ℤ ((d : K) * x)) :
    (∃ k, 0 < k ∧ k ≤ d ∧ IsIntegral ℤ (((((N^k-1 : ℕ) : K) * x) ^ exponent N D) / (N : K))) ↔
      ∀ w : FinitePlace K, w (N : K) < 1 → w x < 1 := by
  have hn : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · rintro ⟨k,hk,_,hi⟩ w hw
    have hh := finite_le w hi
    rw [map_div₀,map_pow,map_mul,mul_unit w hN hw hk,one_mul,div_le_one
      (FinitePlace.pos_iff.mpr hn)] at hh
    exact lt_of_not_ge fun hge => (one_le_pow₀ hge).not_gt (hh.trans_lt hw)
  · intro hall
    obtain ⟨k,hk,hkd,i,hi⟩ := multiplier N d hN hd
    refine ⟨k,hk,hkd,(local_global _).mpr ?_⟩
    intro w
    rcases (below_one w N).eq_or_lt with he|he
    · have hh := finite_le w (clear_dvd hi _ h)
      rw [Nat.cast_mul,Nat.cast_pow,map_mul,map_mul,map_pow,he,one_pow,one_mul] at hh
      rw [map_div₀,he,div_one,map_pow,map_mul]
      exact pow_le_one₀ (mul_nonneg (w.val.nonneg _) (w.val.nonneg _)) hh
    · apply local_div w hN hD
      rw [map_mul,mul_unit w hN he hk,one_mul]
      exact hall w he

def clear (c : FieldCode) (p : Fr) := den c (invF c p)
def natF (n : ℕ) := intF (Int.ofNat n)
def scaleF (c : FieldCode) (p : Fr) (N D k : ℕ) :=
  mulF (natPower (mulF (natF (N^k-1)) p) (exponent N D)) (invF c (natF N))
def locallySmall (c : FieldCode) (p : Fr) (N D : ℕ) :=
  (List.range (clear c p)).any fun i => integral c (scaleF c p N D (i+1))

theorem local_prog : Prog natF ∧ Prog exponent ∧ Prog locallySmall := by
  have : Prog ((· ^ ·) : ℕ → ℕ → ℕ) := fromComp₂ Row31List.primrec_nat_pow.to_comp
  have : Prog den := cap_prog.1
  obtain ⟨hi,_,_,hm,hv,_,_⟩ := arithmetic_prog
  have : Prog natPower := powers_prog.1
  have : Prog integral := integral_prog
  have : Prog clear := by unfold clear; code_proof
  have hn : Prog natF := by unfold natF; code_proof
  have he : Prog exponent := by unfold exponent; code_proof
  have : Prog scaleF := by unfold scaleF; code_proof
  exact ⟨hn,he,by unfold locallySmall; code_proof⟩

omit [NumberField K] in
theorem nat_read (z : ℂ) (σ : K →+* ℂ) (n : ℕ) :
    Reads z (natF n) (σ (n : K)) := by
  simpa only [map_natCast,Int.ofNat_eq_natCast,Int.cast_natCast,natF] using
    (readInt (z := z) (Int.ofNat n))

theorem local_spec (hc : Isolates c z) (h : Reads z p (σ x)) (hN : 0 < N)
    (hD : D = Module.finrank ℚ K) : locallySmall c p N D = true ↔
      ∀ w : FinitePlace K, w (N : K) < 1 → w x < 1 := by
  have hd : 0 < clear c p := den_positive hc (readInv hc h)
  have hi : IsIntegral ℤ ((clear c p : K) * x) := by
    by_cases hx : x = 0
    · rw [hx,mul_zero]; exact isIntegral_zero
    let y := Units.mk0 x hx
    have hh : Reads z (invF c p) (σ (((y⁻¹ : Kˣ) : K))) := by
      rw [Units.val_inv_eq_inv_val,map_inv₀]; exact readInv hc h
    have ha := (cap_one σ _ hc hh).2.2.1
    rw [Units.val_inv_eq_inv_val,inv_inv] at ha
    exact ha
  have hs (k : ℕ) : Reads z (scaleF c p N D k)
      (σ (((((N^k-1 : ℕ) : K) * x) ^ exponent N D) / (N : K))) := by
    rw [map_div₀,map_pow,map_mul,div_eq_mul_inv]
    exact readMul (natPower_val (readMul (nat_read _ _ _) h) _) (readInv hc (nat_read _ _ _))
  rw [locallySmall,List.any_eq_true,← local_criterion x hN hD hd hi]
  constructor
  · rintro ⟨i,hm,he⟩
    exact ⟨i+1,Nat.succ_pos _,List.mem_range.mp hm,(integral_spec hc (hs _)).mp he⟩
  · rintro ⟨k,hk,hm,he⟩
    refine ⟨k-1,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hk]
    exact (integral_spec hc (hs k)).mpr he

/- A local Boolean test is a field element of absolute value at most
one at every selected place. It is a unit exactly where the bit is right. -/
def mask (N D : ℕ) (b : Bool) (x : K) :=
  let y := (N : K) * x ^ exponent N D
  (bif b then y else 1) / (1+y)

theorem mask_spec (w : FinitePlace K) (hN : 0 < N) (hD : D = Module.finrank ℚ K)
    (hw : w (N : K) < 1) (b : Bool) (x : K) :
    w (mask N D b x) ≤ 1 ∧ (w (mask N D b x) = 1 ↔ (b = true ↔ 1 < w x)) := by
  let y := (N : K) * x ^ exponent N D
  change w ((bif b then y else 1) / (1+y)) ≤ 1 ∧
    (w ((bif b then y else 1) / (1+y)) = 1 ↔ _)
  rw [map_div₀]
  by_cases hx : 1 < w x
  · have hy : w (1 : K) < w y := by
      rw [map_one,show y = _ from rfl,map_mul,map_pow]
      exact (natural_lower w hN hD).trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (discrete w hx) _) (w.val.nonneg _))
    rw [IsNonarchimedean.add_eq_right_of_lt (map_neg_eq_map w) hy (w.add_le)]
    rw [map_one] at hy
    have hp : 0 < w y := zero_lt_one.trans hy
    cases b
    · rw [Bool.cond_false,map_one]
      have ht : 1 / w y < 1 := (div_lt_one hp).mpr hy
      exact ⟨ht.le,iff_of_false ht.ne (by simp [hx])⟩
    · simp [div_self hp.ne',hx]
  · have hy : w y < w (1 : K) := by
      rw [map_one,show y = _ from rfl,map_mul,map_pow]
      exact (mul_le_of_le_one_right (w.val.nonneg _)
        (pow_le_one₀ (w.val.nonneg _) (le_of_not_gt hx))).trans_lt hw
    rw [IsNonarchimedean.add_eq_left_of_lt (map_neg_eq_map w) hy (w.add_le),map_one,div_one]
    rw [map_one] at hy
    cases b <;> simp [hx,hy.le,hy.ne]

abbrev Tests := List (Bool × Fr)
def Bounded (σ : K →+* ℂ) (z : ℂ) (l : Tests) :=
  ∀ t ∈ l, ∃ y, Reads z t.2 (σ y)
def HoldsAt (σ : K →+* ℂ) (z : ℂ) (l : Tests) (w : FinitePlace K) :=
  ∀ t ∈ l, ∀ y, Reads z t.2 (σ y) → (t.1 = true ↔ 1 < w y)
def numerator (N D : ℕ) (p : Fr) := mulF (natF N) (natPower p (exponent N D))
def maskF (c : FieldCode) (N D : ℕ) (t : Bool × Fr) :=
  mulF (bif t.1 then numerator N D t.2 else intF 1)
    (invF c (addF (intF 1) (numerator N D t.2)))
def combine (c : FieldCode) (N D : ℕ) (l : Tests) :=
  l.foldr (fun t y => mulF (maskF c N D t) y) (intF 1)
def possible (c : FieldCode) (N D : ℕ) (l : Tests) :=
  !locallySmall c (combine c N D l) N D

theorem possible_prog : Prog possible := by
  obtain ⟨hi,ha,_,hm,hv,_,_⟩ := arithmetic_prog
  have : Prog natPower := powers_prog.1
  obtain ⟨hn,he,hs⟩ := local_prog
  have : Prog numerator := by unfold numerator; code_proof
  have : Prog maskF := by unfold maskF; code_proof
  have : Prog combine := by unfold combine; code_proof
  have hh : Prog possible := by unfold possible; code_proof
  exact hh

omit [NumberField K] in
theorem mask_read (hc : Isolates c z) (t : Bool × Fr) (h : Reads z t.2 (σ x)) (N D : ℕ) :
    Reads z (maskF c N D t) (σ (mask N D t.1 x)) := by
  have hn : Reads z (numerator N D t.2) (σ ((N : K) * x ^ exponent N D)) := by
    rw [map_mul,map_pow]
    exact readMul (nat_read z σ N) (natPower_val h _)
  have ho : Reads z (intF 1) (σ (1 : K)) := by simpa using readInt (z := z) 1
  rw [maskF,mask,map_div₀,div_eq_mul_inv,map_add]
  apply readMul _ (readInv hc (readAdd ho hn))
  cases t.1
  · exact ho
  · exact hn

theorem combine_spec (hc : Isolates c z) (hN : 0 < N) (hD : D = Module.finrank ℚ K)
    (l : Tests) (h : Bounded σ z l) :
    ∃ y, Reads z (combine c N D l) (σ y) ∧ ∀ w : FinitePlace K, w (N : K) < 1 →
      w y ≤ 1 ∧ (w y = 1 ↔ HoldsAt σ z l w) := by
  induction l with
  | nil =>
    refine ⟨1,?_,?_⟩
    · simpa [combine] using readInt (z := z) 1
    · intro w _
      simp [HoldsAt]
  | cons t l ih =>
    obtain ⟨x,hx⟩ := h t List.mem_cons_self
    obtain ⟨y,hy,hh⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨mask N D t.1 x * y,?_,?_⟩
    · rw [map_mul]
      exact readMul (mask_read hc t hx N D) hy
    intro w hw
    obtain ⟨hm,he⟩ := mask_spec w hN hD hw t.1 x
    obtain ⟨hn,hf⟩ := hh w hw
    rw [map_mul]
    have ha : w (mask N D t.1 x) * w y ≤ w (mask N D t.1 x) :=
      mul_le_of_le_one_right (w.val.nonneg _) hn
    have hb : w (mask N D t.1 x) * w y ≤ w y :=
      mul_le_of_le_one_left (w.val.nonneg _) hm
    refine ⟨ha.trans hm,?_⟩
    constructor
    · intro h1 a hat v hv
      rcases List.mem_cons.mp hat with rfl|ha'
      · have hvx := σ.injective (fr_unique hv hx)
        subst v
        exact he.mp (hm.antisymm (h1.ge.trans ha))
      · exact hf.mp (hn.antisymm (h1.ge.trans hb)) a ha' v hv
    · intro hs
      rw [he.mpr (hs t List.mem_cons_self x hx),
        hf.mpr (fun a ha => hs a (List.mem_cons_of_mem _ ha)),one_mul]

theorem possible_spec (hc : Isolates c z) (hN : 0 < N) (hD : D = Module.finrank ℚ K)
    (l : Tests) (h : Bounded σ z l) :
    possible c N D l = true ↔ ∃ w : FinitePlace K, w (N : K) < 1 ∧ HoldsAt σ z l w := by
  obtain ⟨y,hy,hh⟩ := combine_spec hc hN hD l h
  rw [possible,Bool.not_eq_true',← Bool.not_eq_true,local_spec hc hy hN hD]
  constructor
  · intro hn
    push Not at hn
    obtain ⟨w,hw,he⟩ := hn
    exact ⟨w,hw,(hh w hw).2.mp ((hh w hw).1.antisymm he)⟩
  · rintro ⟨w,hw,he⟩ hlt
    exact (hlt w hw).ne ((hh w hw).2.mpr he)

/- A finite label (d,b) describes a whole ray of valuations. Its defining
equations give comparisons on *all* integer words, not just the given rows. -/
variable {r : ℕ} {g : Fin r → Kˣ} {l : List Fr}
abbrev Ray := ℕ × List ℤ
def coord (b : List ℤ) (i : ℕ) := b[i]?.getD 0
def Realizes (w : FinitePlace K) (g : Fin r → Kˣ) (N : ℕ) (R : Ray) :=
  w (N : K) < 1 ∧ 0 < R.1 ∧ ∀ i, w (g i : K) ^ R.1 = w (N : K) ^ coord R.2 i.val
def normBase (w : FinitePlace K) : ℝ := w.maximalIdeal.asIdeal.absNorm
theorem normBase_ge (w : FinitePlace K) : 2 ≤ normBase w := by
  have hh : 2 ≤ w.maximalIdeal.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm _
  unfold normBase
  exact_mod_cast hh

theorem ord_int (w : FinitePlace K) (hx : IsIntegral ℤ x) (hn : x ≠ 0) :
    ∃ d : ℕ, w x * normBase w ^ d = 1 := by
  let a : 𝓞 K := ⟨x,hx⟩
  have ha : a ≠ 0 := fun h => hn (congrArg (algebraMap (𝓞 K) K) h)
  exact ⟨_,w.apply_mul_absNorm_pow_eq_one ha⟩

theorem denom (w : FinitePlace K) (hw : w (N : K) < 1) (hN : 0 < N)
    (hD : D = Module.finrank ℚ K) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exponent N D ∧ w (N : K) * normBase w ^ d = 1 := by
  obtain ⟨d,hd⟩ := ord_int w (isIntegral_natCast N) (Nat.cast_ne_zero.mpr hN.ne')
  have hp : 0 < d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,mul_one] at hd
    exact hw.ne hd
  have hs := natural_lower w hN hD
  rw [← hd] at hs
  have he := lt_of_mul_lt_mul_left hs (w.val.nonneg _)
  have h2 : (2:ℝ)^d ≤ normBase w ^ d := pow_le_pow_left₀ (by norm_num) (normBase_ge _) d
  exact ⟨d,hp,((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (h2.trans_lt he)).le,hd⟩

theorem coordinate_ord (w : FinitePlace K) (hN : 0 < N) (d : ℕ)
    (hd : w (N : K) * normBase w ^ d = 1) (y : Kˣ)
    (ha : IsIntegral ℤ ((N : K) * (y : K))) (hb : IsIntegral ℤ ((N : K) * (y : K)⁻¹)) :
    ∃ b : ℤ, b.natAbs ≤ d ∧ w (y : K) ^ d = w (N : K) ^ b := by
  have hn : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨j,hj⟩ := ord_int w ha (mul_ne_zero hn y.ne_zero)
  rw [map_mul] at hj
  have hp : 0 < w (N : K) := FinitePlace.pos_iff.mpr hn
  have hq : 0 < w (y : K) := FinitePlace.pos_iff.mpr y.ne_zero
  have hB : 1 < normBase w := lt_of_lt_of_le (by norm_num) (normBase_ge w)
  have he : w (N : K) ≤ w (y : K) := by
    have hh := finite_le w hb
    rwa [map_mul,map_inv₀,← div_eq_mul_inv,div_le_one hq] at hh
  have hj' : j ≤ d+d := by
    apply (pow_right_strictMono₀ hB).le_iff_le.mp
    apply le_of_mul_le_mul_left _ (mul_pos hp hp)
    rw [pow_add,mul_mul_mul_comm (w (N : K)) _ (normBase w ^ d),hd,one_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hp.le)
      (pow_nonneg (zero_le_one.trans hB.le) _)).trans hj.le
  refine ⟨(j : ℤ) - d,by omega,?_⟩
  have ht : w (y : K) = normBase w ^ d / normBase w ^ j := by
    rw [eq_div_iff (pow_pos (zero_lt_one.trans hB) _).ne']
    apply mul_left_cancel₀ hp.ne'
    rw [← mul_assoc,hj,hd]
  rw [ht,eq_inv_of_mul_eq_one_left hd,inv_zpow,zpow_sub₀
    (pow_pos (zero_lt_one.trans hB) _).ne',zpow_natCast,zpow_natCast,div_pow,inv_div,
    ← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm j d]

theorem generator_clear (hc : Isolates c z) (h : Based z l σ g) :
    0 < separator c l ∧
    ∀ i, IsIntegral ℤ ((separator c l : K) * (g i : K)) ∧
      IsIntegral ℤ ((separator c l : K) * (g i : K)⁻¹) := by
  obtain ⟨rfl,hg⟩ := h
  have h1 := fun i => Based.at_get σ g (z := z) ⟨rfl,hg⟩ i
  have h2 (i) : Reads z (invF c (l.get i)) (σ ((g i)⁻¹ : Kˣ)) := by
    rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact readInv hc (h1 i)
  have ha := fun i => cap_one σ _ hc (h2 i)
  have hb := fun i => cap_one σ _ hc (h1 i)
  rw [separator_prod]
  refine ⟨Finset.prod_pos fun i _ => Nat.mul_pos (ha i).1 (hb i).1,?_⟩
  intro i
  have hd := Finset.dvd_prod_of_mem (fun j => factor c (l.get j)) (Finset.mem_univ i)
  have hi := (ha i).2.2.1
  rw [Units.val_inv_eq_inv_val,inv_inv] at hi
  exact ⟨clear_dvd ((dvd_mul_right _ _).trans hd) _ hi,
    clear_dvd ((dvd_mul_left _ _).trans hd) _ (hb i).2.2.1⟩

def testsFor (c : FieldCode) (l : List Fr) (N : ℕ) (R : Ray) : Tests :=
  (List.range l.length).flatMap fun i =>
    let a := natPower (dataAt l i) R.1
    let b := intPower c (natF N) (coord R.2 i)
    [(false,mulF a (invF c b)),(false,mulF b (invF c a))]
def candidates (N D n : ℕ) :=
  (List.range (exponent N D)).flatMap fun i => (rows (i+1) n).map fun b => (i+1,b)
def rays (c : FieldCode) (l : List Fr) (D : ℕ) :=
  let N := separator c l
  (candidates N D l.length).filter fun R => possible c N D (testsFor c l N R)

theorem rays_prog : Prog rays := by
  obtain ⟨hi,_,_,hm,hv,_,_⟩ := arithmetic_prog
  obtain ⟨hn,he,_⟩ := local_prog
  obtain ⟨hp,hz,_⟩ := powers_prog
  have : Prog coord := by unfold coord; code_proof
  have : Prog dataAt := by unfold dataAt; code_proof
  have : Prog digits := by unfold digits; code_proof
  have : Prog rows := by unfold rows; code_proof
  have : Prog testsFor := by unfold testsFor; dsimp only; code_proof
  have : Prog candidates := by unfold candidates; code_proof
  have : Prog separator := separator_prog
  have : Prog possible := possible_prog
  have hh : Prog rays := by unfold rays; dsimp only; code_proof
  exact hh

omit [NumberField K] in
theorem tests_read (hc : Isolates c z) (h : Based z l σ g) (N : ℕ) (R : Ray) (i : Fin r) :
    let a := natPower (dataAt l i.val) R.1
    let b := intPower c (natF N) (coord R.2 i.val)
    let u := (g i : K) ^ R.1
    let v := (N : K) ^ coord R.2 i.val
    Reads z (mulF a (invF c b)) (σ (u/v)) ∧ Reads z (mulF b (invF c a)) (σ (v/u)) := by
  dsimp only
  rw [map_div₀,map_div₀,map_pow,map_zpow₀,div_eq_mul_inv,div_eq_mul_inv]
  have ha := natPower_val (h.2 i) R.1
  have hb := intPower_val hc (nat_read z σ N) (coord R.2 i.val)
  exact ⟨readMul ha (readInv hc hb), readMul hb (readInv hc ha)⟩

omit [NumberField K] in
theorem tests_bounded (hc : Isolates c z) (h : Based z l σ g) (N : ℕ) (R : Ray) :
    Bounded σ z (testsFor c l N R) := by
  intro t ht
  obtain ⟨j,hj,ht⟩ := List.mem_flatMap.mp ht
  let i : Fin r := ⟨j,(List.mem_range.mp hj).trans_eq h.1⟩
  obtain ⟨ha,hb⟩ := tests_read hc h N R i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact ⟨_,ha⟩
  · exact ⟨_,hb⟩

theorem tests_iff (hc : Isolates c z) (h : Based z l σ g) (hN : 0 < N)
    (R : Ray) (w : FinitePlace K) :
    HoldsAt σ z (testsFor c l N R) w ↔
      ∀ i, w (g i : K) ^ R.1 = w (N : K) ^ coord R.2 i.val := by
  have hx (i) : 0 < w (g i : K) ^ R.1 := pow_pos (FinitePlace.pos_iff.mpr (g i).ne_zero) _
  have hy (i : Fin r) : 0 < w (N : K) ^ coord R.2 i.val :=
    zpow_pos (FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hN.ne')) _
  constructor
  · intro ht i
    have hi : i.val ∈ List.range l.length := List.mem_range.mpr (i.isLt.trans_eq h.1.symm)
    obtain ⟨ha,hb⟩ := tests_read hc h N R i
    have h1 := ht _ (List.mem_flatMap.mpr ⟨i.val,hi,List.mem_cons_self⟩) _ ha
    have h2 := ht _ (List.mem_flatMap.mpr ⟨i.val,hi,List.mem_cons_of_mem _ List.mem_cons_self⟩) _ hb
    simp only [Bool.false_eq_true,false_iff,not_lt,map_div₀,map_pow,map_zpow₀] at h1 h2
    exact ((div_le_one (hy i)).mp h1).antisymm ((div_le_one (hx i)).mp h2)
  · intro he t ht x hr
    obtain ⟨j,hj,ht⟩ := List.mem_flatMap.mp ht
    let i : Fin r := ⟨j,(List.mem_range.mp hj).trans_eq h.1⟩
    obtain ⟨ha,hb⟩ := tests_read hc h N R i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · rw [σ.injective (fr_unique hr ha),map_div₀,map_pow,map_zpow₀,he i,div_self (hy i).ne']
      simp
    · rw [σ.injective (fr_unique hr hb),map_div₀,map_pow,map_zpow₀,← he i,div_self (hx i).ne']
      simp

theorem rays_spec (hc : Isolates c z) (h : Based z l σ g) (hD : D = Module.finrank ℚ K) :
    (∀ R ∈ rays c l D, ∃ w : FinitePlace K, Realizes w g (separator c l) R) ∧
    ∀ w : FinitePlace K, w (separator c l : K) < 1 →
      ∃ R ∈ rays c l D, Realizes w g (separator c l) R := by
  obtain ⟨hN,hg⟩ := generator_clear hc h
  let N := separator c l
  have ok (R : Ray) := possible_spec hc hN hD _ (tests_bounded hc h N R)
  constructor
  · intro R hR
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hR
    obtain ⟨w,hw,ht⟩ := (ok R).mp h2
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h1
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    exact ⟨w,hw,Nat.succ_pos _,(tests_iff hc h hN _ w).mp ht⟩
  intro w hw
  obtain ⟨d,hp,hd,he⟩ := denom w hw hN hD
  choose b hb heq using fun i => coordinate_ord w hN d he (g i) (hg i).1 (hg i).2
  let R : Ray := (d,List.ofFn b)
  have hr : Realizes w g N R := by
    refine ⟨hw,hp,?_⟩
    intro i
    simpa only [R,coord,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some] using heq i
  refine ⟨R,List.mem_filter.mpr ⟨?_,(ok R).mpr ⟨w,hw,(tests_iff hc h hN R w).mpr hr.2.2⟩⟩,hr⟩
  have hm := rows_mem d (List.ofFn b) (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hb i)
  rw [List.length_ofFn] at hm
  rw [h.1]
  refine List.mem_flatMap.mpr ⟨d-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hp]
  exact List.mem_map.mpr ⟨_,hm,rfl⟩

variable {w : FinitePlace K} {R : Ray}
def dot (R : Ray) (e : List ℤ) :=
  (List.range e.length).foldr (fun i a => coord R.2 i * coord e i + a) 0
def smaller (R : Ray) (e f : List ℤ) := negative (dot R f + -(dot R e))

theorem compare_prog : Prog dot ∧ Prog smaller := by
  have : Prog coord := by unfold coord; code_proof
  have hd : Prog dot := by unfold dot; code_proof
  exact ⟨hd,by unfold smaller; code_proof⟩

theorem dot_spec (R : Ray) (e : Fin r → ℤ) :
    dot R (List.ofFn e) = ∑ i, coord R.2 i.val * e i := by
  let f := fun i => coord R.2 i * coord (List.ofFn e) i
  have he : dot R (List.ofFn e) = ((List.range r).map f).sum := by
    unfold dot
    rw [List.length_ofFn]
    generalize List.range r = t
    induction t with
    | nil => rfl
    | cons i t ih => exact congrArg (f i + ·) ih
  rw [he,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [coord]

theorem word_value (hN : 0 < N) (hw : Realizes w g N R) (e : Fin r → ℤ) :
    w (word g e : K) ^ R.1 = w (N : K) ^ dot R (List.ofFn e) := by
  have hn : 0 < w (N : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hN.ne')
  rw [dot_spec]
  change w (Units.coeHom K (∏ i, g i ^ e i)) ^ R.1 = _
  rw [map_prod,map_prod,← Finset.prod_pow]
  have eq (i : Fin r) : w (Units.coeHom K (g i ^ e i)) ^ R.1 =
      w (N : K) ^ (coord R.2 i.val * e i) := by
    rw [Units.coeHom_apply,Units.val_zpow_eq_zpow_val,map_zpow₀,← zpow_natCast,← zpow_mul,
      mul_comm, zpow_mul,zpow_natCast,hw.2.2,zpow_mul]
  simp only [eq]
  generalize (Finset.univ : Finset (Fin r)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add₀ hn.ne',ih]

theorem smaller_spec (hN : 0 < N) (hw : Realizes w g N R) (e f : Fin r → ℤ) :
    smaller R (List.ofFn e) (List.ofFn f) = true ↔ w (word g e : K) < w (word g f : K) := by
  have hn : 0 < w (N : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hN.ne')
  rw [← pow_lt_pow_iff_left₀ (show 0 ≤ w (word g e : K) from w.val.nonneg _)
    (show 0 ≤ w (word g f : K) from w.val.nonneg _) hw.2.1.ne',
    word_value hN hw,word_value hN hw,zpow_lt_zpow_iff_right_of_lt_one₀ hn hw.1,
    smaller,negative,decide_eq_true_eq,← sub_eq_add_neg,sub_neg]

theorem unit_spec (hN : 0 < N) (hw : Realizes w g N R) (e : Fin r → ℤ) :
    w (word g e : K) = 1 ↔ dot R (List.ofFn e) = 0 := by
  have hn : 0 < w (N : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hN.ne')
  constructor
  · intro he
    apply (zpow_right_strictAnti₀ hn hw.1).injective
    change w (N : K) ^ dot R (List.ofFn e) = w (N : K) ^ (0 : ℤ)
    rw [← word_value hN hw,he,one_pow,zpow_zero]
  · intro he
    have ht := word_value hN hw e
    rw [he,zpow_zero] at ht
    exact (pow_left_inj₀ (w.val.nonneg _) zero_le_one hw.2.1.ne').mp (ht.trans (one_pow _).symm)

/- Index both lists, retaining every duplicate. No representative prime
or embedding is needed to execute a comparison. -/
abbrev Descriptor := Bool × FieldCode × Ray
abbrev Entry := ℕ × Fr × List ℤ
def inventory (c : FieldCode) (l : List Fr) (D : ℕ) : List Descriptor :=
  ((R31Gaps57.archList c).map fun d => (true,d,(0,[]))) ++
    ((rays c l D).map fun R => (false,c,R))
def getDesc (s : List Descriptor) (w : ℕ) := s[w]?.getD default
def compareAt (d : Descriptor) (a b : Entry) :=
  bif d.1 then R31Gaps57.archLess d.2.1 a.2.1 b.2.1 else smaller d.2.2 a.2.2 b.2.2
def comparisons (s : List Descriptor) (t : List Entry) : R31Producer57.Tests :=
  (List.range s.length).flatMap fun w => t.flatMap fun a =>
    (t.filter fun b => compareAt (getDesc s w) a b).map fun b => (w,a.1,b.1)

theorem comparison_prog : Prog inventory ∧ Prog comparisons := by
  have : Prog R31Gaps57.archList := fromComp R31Gaps57.archList_comp
  have : Prog R31Gaps57.archLess := R31Gaps57.archLess_prog
  have : Prog rays := rays_prog
  have : Prog smaller := compare_prog.2
  have hi : Prog inventory := by unfold inventory; code_proof
  have : Prog (default : Descriptor) := by
    change Prog (false,(([] : IP),(0 : ℕ),(0 : ℕ),(0 : ℤ),(0 : ℤ)),(0 : ℕ),([] : List ℤ))
    code_proof
  have : Prog getDesc := by unfold getDesc; code_proof
  have : Prog compareAt := by unfold compareAt; code_proof
  exact ⟨hi,by unfold comparisons; code_proof⟩

def Models (a : K) (N : ℕ) (g : Fin r → Kˣ) (d : Descriptor) (v : AbsoluteValue K ℝ) :=
  if d.1 then ∃ ρ : K →+* ℂ, Isolates d.2.1 (ρ a) ∧ ∀ y, v y = ‖ρ y‖
  else ∃ (w : FinitePlace K) (e : ℕ), Realizes w g N d.2.2 ∧ 0 < e ∧
    e ≤ Module.finrank ℚ K ∧ ∀ y, v y ^ e = w y

def CorrectRows (σ : K →+* ℂ) (z : ℂ) (g : Fin r → Kˣ) (u : ℕ → Kˣ) (t : List Entry) :=
  ∀ b ∈ t, Reads z b.2.1 (σ (u b.1 : K)) ∧
    ∃ e : Fin r → ℤ, b.2.2 = List.ofFn e ∧ u b.1 = word g e

variable {α : K} {u : ℕ → Kˣ} {t : List Entry} {s : List Descriptor}
    {V : ℕ → AbsoluteValue K ℝ}

theorem modeled_standard (hD : D = Module.finrank ℚ K) {v : AbsoluteValue K ℝ} {d : Descriptor}
    (h : Models α N g d v) : R31Gaps57.Standard D v := by
  unfold Models at h
  split at h
  · obtain ⟨ρ,_,he⟩ := h
    exact .inl ⟨ρ,he⟩
  · obtain ⟨w,e,_,hp,hd,he⟩ := h
    exact .inr ⟨w,e,hp,hd.trans hD.ge,he⟩

theorem compareAt_spec (hN : 0 < N) (hs : σ α = z) (ht : CorrectRows σ z g u t)
    {v : AbsoluteValue K ℝ} {d : Descriptor} (h : Models α N g d v)
    {a b : Entry} (ha : a ∈ t) (hb : b ∈ t) :
    compareAt d a b = true ↔ v (u a.1 : K) < v (u b.1 : K) := by
  unfold Models at h
  cases he : d.1 with
  | true =>
    rw [he,ite_eq_left rfl] at h
    obtain ⟨ρ,hr,hv⟩ := h
    rw [compareAt,he,Bool.cond_true,hv,hv]
    exact R31Gaps57.archLess_spec hs (ht _ ha).1 (ht _ hb).1 ρ hr
  | false =>
    rw [he,ite_eq_right (by decide)] at h
    obtain ⟨w,d',hr,hp,_,hv⟩ := h
    obtain ⟨_,e,he',hu⟩ := ht _ ha
    obtain ⟨_,f,hf,hu'⟩ := ht _ hb
    rw [compareAt,he,Bool.cond_false,he',hf,← pow_lt_pow_iff_left₀
      (v.nonneg _) (v.nonneg _) hp.ne',hv,hv,hu,hu']
    exact smaller_spec hN hr e f

theorem accurate (hN : 0 < N) (hs : σ α = z) (ht : CorrectRows σ z g u t)
    (hV : ∀ j < s.length, Models α N g (getDesc s j) (V j))
    (x : Ready.Node) (sub : ∀ w ∈ x.1, w < s.length) :
    Accurate V u x (t.map Prod.fst) (comparisons s t) := by
  intro w hw i hi j hj
  rw [ltAt,List.any_eq_true]
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨v,hv,hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨a,ha,hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
    simp only [same,decide_eq_true_eq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    obtain ⟨hb,he⟩ := List.mem_filter.mp hb
    exact (compareAt_spec hN hs ht (hV v (List.mem_range.mp hv)) ha hb).mp he
  · intro hlt
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    have he := (compareAt_spec hN hs ht (hV w (sub w hw)) ha hb).mpr hlt
    exact ⟨_,List.mem_flatMap.mpr ⟨w,List.mem_range.mpr (sub w hw),List.mem_flatMap.mpr ⟨a,ha,
      List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,he⟩,rfl⟩⟩⟩,by simp [same]⟩

def ArchAccounts (c : FieldCode) (α : K) :=
  (∀ d ∈ R31Gaps57.archList c, ∃ ρ : K →+* ℂ, Isolates d (ρ α)) ∧
  ∀ ρ : K →+* ℂ, ∃ d ∈ R31Gaps57.archList c, Isolates d (ρ α)

theorem represented (hc : Isolates c z) (h : Based z l σ g) (hD : D = Module.finrank ℚ K)
    (ha : ArchAccounts c α) :
    ∃ V : ℕ → AbsoluteValue K ℝ, ∀ i < (inventory c l D).length,
      Models α (separator c l) g (getDesc (inventory c l D) i) (V i) := by
  classical
  have ex (i : ℕ) : ∃ v : AbsoluteValue K ℝ, i < (inventory c l D).length →
      Models α (separator c l) g (getDesc (inventory c l D) i) v := by
    by_cases hi : i < (inventory c l D).length
    · have hx : getDesc (inventory c l D) i ∈ inventory c l D := by
        rw [getDesc,List.getElem?_eq_getElem hi,Option.getD_some]
        exact List.getElem_mem _
      generalize getDesc (inventory c l D) i = d at hx ⊢
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
        obtain ⟨ρ,hρ⟩ := ha.1 _ he
        exact ⟨NumberField.place ρ,fun _ => ⟨ρ,hρ,fun _ => rfl⟩⟩
      · obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hx
        obtain ⟨w,hw⟩ := (rays_spec hc h hD).1 _ hR
        exact ⟨w.val,fun _ => ⟨w,1,hw,Nat.one_pos,Module.finrank_pos,fun _ => pow_one _⟩⟩
    · exact ⟨NumberField.place σ,fun hi' => (hi hi').elim⟩
  choose V hV using ex
  exact ⟨V,hV⟩

theorem in_inventory {d : Descriptor} (hd : d ∈ s) : ∃ i < s.length, getDesc s i = d := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
  exact ⟨i,hi,by rw [getDesc,List.getElem?_eq_getElem hi,Option.getD_some]⟩

theorem detect_inventory (hc : Isolates c z) (h : Based z l σ g) (hf : FreeWords g)
    (hs : σ α = z) (ha : ArchAccounts c α) (hD : D = Module.finrank ℚ K)
    (hV : ∀ i < (inventory c l D).length,
      Models α (separator c l) g (getDesc (inventory c l D) i) (V i)) :
    Detect V (Finset.range (inventory c l D).length) (wordsGroup g) := by
  rintro _ ⟨e,rfl⟩ hx
  obtain ⟨hN,hd⟩ := separated σ g hf hc h
  apply hd _ ⟨e,rfl⟩
  rintro (w|w) hw
  · obtain ⟨d,hm,hi⟩ := ha.2 w.embedding
    have ht : (true,d,((0:ℕ),([] : List ℤ))) ∈ inventory c l D :=
      List.mem_append.mpr (.inl (List.mem_map.mpr ⟨d,hm,rfl⟩))
    obtain ⟨i,hj,he⟩ := in_inventory ht
    have hv := hV i hj
    rw [he] at hv
    change (∃ ρ : K →+* ℂ, Isolates d (ρ α) ∧ ∀ y, V i y = ‖ρ y‖) at hv
    obtain ⟨ρ,hρ,hv⟩ := hv
    have heq : ρ α = w.embedding α := hi.2.2 _ hρ.2.1
    have hval := hx i (Finset.mem_range.mpr hj)
    rw [hv,map_word] at hval
    have hsame (j) : ρ (g j : K) = w.embedding (g j : K) := by
      have h1 := R31Gaps57.transport hs (h.2 j) ρ
      rw [heq] at h1
      exact fr_unique h1 (R31Gaps57.transport hs (h.2 j) w.embedding)
    change w (word g e : K) = 1
    rw [← w.norm_embedding_eq,map_word]
    simpa only [hsame] using hval
  · have hm := (finite_mem _ hN w).mp hw
    obtain ⟨R,hR,hw'⟩ := (rays_spec hc h hD).2 w ((below_one w _).lt_of_ne hm)
    have ht : (false,c,R) ∈ inventory c l D :=
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨R,hR,rfl⟩))
    obtain ⟨i,hj,he⟩ := in_inventory ht
    have hv := hV i hj
    rw [he] at hv
    change (∃ (t : FinitePlace K) (e : ℕ), Realizes t g (separator c l) R ∧ 0 < e ∧
      e ≤ Module.finrank ℚ K ∧ ∀ y, V i y ^ e = t y) at hv
    obtain ⟨t,f,ht',_,_,hv⟩ := hv
    have hval : t (word g e : K) = 1 := (hv _).symm.trans (by
      rw [hx i (Finset.mem_range.mpr hj),one_pow])
    exact (unit_spec hN hw' e).mpr ((unit_spec hN ht' e).mp hval)

open IntermediateField
theorem selected_arch (hc : Isolates c z) : ArchAccounts c (AdjoinSimple.gen ℚ z) :=
  R31Gaps57.all_arch hc

open R31Expand56.Ready
variable {input : R31Gaps57.Table} {x₀ : Node} {G : Subgroup Kˣ} {P : ℕ → K[X]}

def build (c : FieldCode) (l : List Fr) (D : ℕ) (t : List Entry) (input : R31Gaps57.Table)
    (x : Node) (e : List ℤ) (N Δ C₀ : ℕ) :=
  R31Gaps57.make c D input x e (comparisons (inventory c l D) t) N Δ C₀

theorem build_prog : Prog build := by
  obtain ⟨hi,hc⟩ := comparison_prog
  have : Prog R31Gaps57.make := R31Gaps57.make_prog
  have hh : Prog build := by unfold build; code_proof
  exact hh

theorem concrete (hc : Isolates c z) (hs : σ α = z) (hD : D = Module.finrank ℚ K)
    (hg : Based z l σ g) (ht : R31Gaps57.Aligned σ z input u P)
    (hr : CorrectRows σ z g u t) (heq : t.map Prod.fst = R31Gaps57.ids input)
    (hV : ∀ j < (inventory c l D).length,
      Models α (separator c l) g (getDesc (inventory c l D) j) (V j))
    (sub : ∀ w ∈ x₀.1, w < (inventory c l D).length)
    (det : Detect V x₀.1.toFinset G)
    (hu : ∀ i ∈ (R31Gaps57.ids input).toFinset, u i ∈ G) (inj : Set.InjOn u ↑(R31Gaps57.ids input).toFinset)
    (ne : (R31Gaps57.ids input).toFinset.Nonempty)
    (v : AbsoluteValue K ℝ) (e : List ℤ) (p : ℕ → K[X]) (b : ℕ → K)
    {i j : ℕ} (hi : i ∈ x₀.2.1) (hj : j ∈ x₀.2.1)
    (hz : weight e i = 0) (hn : weight e j ≠ 0) (hp : ∀ s ∈ x₀.2.1.toFinset, p s ≠ 0)
    (N Δ C₀ : ℕ) {A : Type} [CommRing A]
    (H : A[X]) (hH : H ≠ 0) (hN : H.natDegree+2 ≤ N) :
    let fs := picked x₀ (R31Gaps57.ids input) (comparisons (inventory c l D) t) (R31Gaps57.rate c (R31Gaps57.vals input) D)
    let job := Ready.run (build c l D t input x₀ e N Δ C₀)
    (∀ f ∈ fs, SoundFace V x₀ G (R31Gaps57.ids input).toFinset u f) ∧
    (∀ i ∈ job.2, ∃ y, i = Encodable.encode y ∧ Drop (rank y) (rank x₀)) ∧
    (diff x₀ e).2.1.toFinset.Nonempty ∧
    (∀ s ∈ (diff x₀ e).2.1.toFinset, weighted e p s ≠ 0) ∧
    ∀ m : ℕ, job.1 ≤ m → ∀ ρ : A →+* K,
      ρ (H.coeff H.natDegree) = expSum (R31Gaps57.ids input).toFinset P (fun r => (u r : K)) m →
      ∀ c₀ : K, c₀ ≠ 0 → v c₀ * (4:ℝ)^m ≤ 1 →
      (∀ r : ℕ, 1 ≤ r → r ≤ N → (H.map ρ).eval (c₀*r) ≠ 0 →
        expSum x₀.2.1.toFinset p b m+c₀*r ≠ 0 →
        LocalBill D (slow x₀.2.2.1) N Δ C₀ m (Real.log (v
          (euler x₀.2.1.toFinset (weight e) p b m / (expSum x₀.2.1.toFinset p b m+c₀*r))))) →
      small v x₀ p b m →
      ∃ z ∈ job.2, (z = Encodable.encode (diff x₀ e) ∧ small v (diff x₀ e) (weighted e p) b m) ∨
        ∃ f ∈ fs, z = Encodable.encode (Ready.restrict x₀ f) ∧ FaceEvent V x₀ u P f m := by
  have hcmp := accurate (generator_clear hc hg).1 hs hr hV x₀ sub
  rw [heq] at hcmp
  exact R31Gaps57.make_spec hc hs hD ht (fun w hw => modeled_standard hD (hV w (sub w hw)))
    hcmp det hu inj ne v e p b hi hj hz hn hp N Δ C₀ H hH hN

theorem initial (hc : Isolates c z) (h : Based z l σ g) (hf : FreeWords g)
    (hs : σ α = z) (ha : ArchAccounts c α) (hD : D = Module.finrank ℚ K) :
    ∃ V : ℕ → AbsoluteValue K ℝ,
      (∀ i < (inventory c l D).length,
        Models α (separator c l) g (getDesc (inventory c l D) i) (V i)) ∧
      Detect V (List.range (inventory c l D).length).toFinset (wordsGroup g) := by
  obtain ⟨V,hV⟩ := represented hc h hD ha
  exact ⟨V,hV,by rw [List.toFinset_range]; exact detect_inventory hc h hf hs ha hD hV⟩

end R31Finite57
