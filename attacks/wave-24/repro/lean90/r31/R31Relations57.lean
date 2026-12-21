import R31Producer57

set_option maxHeartbeats 800000
set_option maxRecDepth 5000
noncomputable section
namespace R31Relations57
open NumberField
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

theorem tiny (x : K) (hx : IsIntegral ℤ x) (h : ∀ σ : K →+* ℂ, ‖σ x‖ < 1) :
    x = 0 := by
  let S := {y : K | IsIntegral ℤ y ∧ ∀ σ : K →+* ℂ, ‖σ y‖ ≤ 1}
  let : Finite S := (NumberField.Embeddings.finite_of_norm_le K ℂ 1).to_subtype
  let f : ℕ → S := fun i => ⟨x^i,hx.pow i,fun σ => by
    rw [map_pow,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (h σ).le⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  let σ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
  by_contra hn
  have hh : 0 < ‖σ x‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hn)
  apply hne
  apply (pow_right_strictAnti₀ hh (h σ)).injective
  have he' : x^i = x^j := congrArg Subtype.val he
  change ‖σ x‖ ^ i = ‖σ x‖ ^ j
  rw [← norm_pow,← norm_pow,← map_pow,← map_pow,he']

def modulus (U : ℕ) := 2*U+1
def limit (D U : ℕ) := modulus U ^ D
def residueIdeal (K : Type) [Field K] [NumberField K] (U : ℕ) : Ideal (𝓞 K) :=
  Ideal.span {(modulus U : 𝓞 K)}

theorem finite_size (U : ℕ) :
    Nat.card ((𝓞 K) ⧸ residueIdeal K U) = limit (Module.finrank ℚ K) U := by
  change Submodule.cardQuot (residueIdeal K U) = _
  rw [← Ideal.absNorm_apply,residueIdeal,Ideal.absNorm_span_singleton,
    Algebra.norm_natCast,RingOfIntegers.rank,Int.natAbs_pow,Int.natAbs_natCast]
  rfl

theorem residue_inj (U : ℕ) (x y : 𝓞 K)
    (hx : ∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ U) (hy : ∀ σ : K →+* ℂ, ‖σ (y : K)‖ ≤ U)
    (h : Ideal.Quotient.mk (residueIdeal K U) x = Ideal.Quotient.mk (residueIdeal K U) y) :
    (x : K) = (y : K) := by
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have e : (x : K) - (y : K) = (modulus U : K) * (z : K) := by
    have e := congrArg (algebraMap (𝓞 K) K) hz
    rw [map_sub,map_mul,map_natCast] at e
    exact e
  have zero : (z : K) = 0 := by
    apply tiny _ z.property
    intro σ
    have hh := norm_sub_le (σ (x : K)) (σ (y : K))
    rw [← map_sub,e,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at hh
    have ht : (modulus U : ℝ) * ‖σ (z : K)‖ < (modulus U : ℝ) * 1 := by
      apply lt_of_le_of_lt (hh.trans (add_le_add (hx σ) (hy σ)))
      simp only [modulus,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      linarith
    exact lt_of_mul_lt_mul_left ht (Nat.cast_nonneg _)
  rw [zero,mul_zero] at e
  exact sub_eq_zero.mp e

theorem collision (U : ℕ) (a : ℕ → K) (hi : ∀ j, IsIntegral ℤ (a j))
    (h : ∀ j, ∀ σ : K →+* ℂ, ‖σ (a j)‖ ≤ U) :
    ∃ i ≤ limit (Module.finrank ℚ K) U, ∃ j ≤ limit (Module.finrank ℚ K) U,
      i ≠ j ∧ a i = a j := by
  let n := limit (Module.finrank ℚ K) U
  have hn : 0 < Nat.card ((𝓞 K) ⧸ residueIdeal K U) := by
    rw [finite_size,limit,modulus]; positivity
  let : Finite ((𝓞 K) ⧸ residueIdeal K U) := (Nat.card_pos_iff.mp hn).2
  let y : ℕ → 𝓞 K := fun j => ⟨a j,hi j⟩
  let f : Fin (n+1) → (𝓞 K) ⧸ residueIdeal K U :=
    fun j => Ideal.Quotient.mk _ (y j.val)
  have bad : ¬ Function.Injective f := by
    intro hf
    have hh := Nat.card_le_card_of_injective f hf
    rw [Nat.card_fin,finite_size] at hh
    exact (Nat.not_succ_le_self n) hh
  rw [Function.Injective] at bad
  push Not at bad
  obtain ⟨i,j,he,hne⟩ := bad
  exact ⟨i.val,Nat.le_of_lt_succ i.isLt,j.val,Nat.le_of_lt_succ j.isLt,
    fun he => hne (Fin.ext he),residue_inj U (y i) (y j) (h _) (h _) he⟩

variable {r : ℕ}

def word (g : Fin r → Kˣ) (a : Fin r → ℤ) := ∏ i, (g i)^a i
def sample (b : Fin r → ℤ) (q j : ℕ) (i : Fin r) : ℤ := (j : ℤ)*b i / q
def rest (b : Fin r → ℤ) (q j : ℕ) (i : Fin r) : ℕ := ((j : ℤ)*b i % q).toNat

theorem rest_spec (b : Fin r → ℤ) {q : ℕ} (hq : 0 < q) (j : ℕ) (i : Fin r) :
    rest b q j i ≤ q ∧
    sample b q j i * (q : ℤ) = (j : ℤ)*b i - (rest b q j i : ℤ) := by
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  have h := Int.emod_nonneg ((j : ℤ)*b i) hq'.ne'
  constructor
  · have := Int.emod_lt_of_pos ((j : ℤ)*b i) hq'
    unfold rest
    omega
  · rw [sample,rest,Int.toNat_of_nonneg h,mul_comm _ (q : ℤ)]
    exact (eq_sub_iff_add_eq.mpr (by rw [add_comm,Int.emod_add_mul_ediv]))

theorem small_coords (b : Fin r → ℤ) {q : ℕ} (hq : 0 < q)
    (h : ∀ i, (b i).natAbs ≤ q) (j : ℕ) (i : Fin r) :
    (sample b q j i).natAbs ≤ j := by
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  have hl : -(q : ℤ) ≤ b i := by have := h i; omega
  have hr : b i ≤ (q : ℤ) := by have := h i; omega
  have h1 : -(j : ℤ) ≤ sample b q j i := by
    apply (Int.le_ediv_iff_mul_le hq').mpr
    rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have h2 : sample b q j i ≤ (j : ℤ) := Int.ediv_le_of_le_mul hq'
    (mul_le_mul_of_nonneg_left hr (by positivity))
  omega

theorem axis (b : Fin r → ℤ) {q : ℕ} (hq : 0 < q) (s : Fin r) (hs : (b s).natAbs = q)
    {j k : ℕ} (hne : j ≠ k) : sample b q j s ≠ sample b q k s := by
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  rcases Int.natAbs_eq_iff.mp hs with h|h
  · simp [sample,h,Int.mul_ediv_cancel _ hq',hne]
  · simp [sample,h,mul_neg,← neg_mul,Int.mul_ediv_cancel _ hq',hne]

omit [NumberField K] in
theorem power_formula (g : Fin r → Kˣ) (L : Fin r → ℕ) (b : Fin r → ℤ)
    (hb : word g b = 1) {q : ℕ} (hq : 0 < q) (j : ℕ) :
    (((∏ i, L i : ℕ) : K) * (word g (sample b q j) : K))^q =
      ∏ i, (L i : K)^(q-rest b q j i) * ((L i : K) * (g i : K)⁻¹)^rest b q j i := by
  have e : word g (sample b q j) ^ q =
      ∏ i, (g i)⁻¹ ^ rest b q j i := by
    rw [word,← Finset.prod_pow]
    have hh (i : Fin r) : (g i ^ sample b q j i)^q =
        (g i ^ b i)^j * (g i)⁻¹ ^ rest b q j i := by
      rw [← zpow_natCast,← zpow_mul,(rest_spec b hq j i).2,zpow_sub,mul_comm (j : ℤ),
        zpow_mul,zpow_natCast,zpow_natCast,inv_pow]
    simp only [hh,Finset.prod_mul_distrib,Finset.prod_pow]
    change word g b ^ j * _ = _
    rw [hb,one_pow,one_mul]
  rw [mul_pow,← Units.val_pow_eq_pow_val,e,Nat.cast_prod,← Finset.prod_pow]
  change _ * Units.coeHom K (∏ i, (g i)⁻¹ ^ rest b q j i) = _
  rw [map_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow,mul_pow (L i : K),← mul_assoc,← pow_add,
    Nat.sub_add_cancel (rest_spec b hq j i).1]
  rw [Units.coeHom_apply,Units.val_inv_eq_inv_val]

def Capped (g : Fin r → Kˣ) (L U : Fin r → ℕ) :=
  ∀ i, 0 < L i ∧ L i ≤ U i ∧ IsIntegral ℤ ((L i : K) * (g i : K)⁻¹) ∧
    ∀ σ : K →+* ℂ, ‖σ ((L i : K) * (g i : K)⁻¹)‖ ≤ U i

omit [NumberField K] in
theorem box (g : Fin r → Kˣ) (L U : Fin r → ℕ) (hc : Capped g L U)
    (b : Fin r → ℤ) (hb : word g b = 1) {q : ℕ} (hq : 0 < q) (j : ℕ) :
    let x := ((∏ i, L i : ℕ) : K) * (word g (sample b q j) : K)
    IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ ((∏ i, U i : ℕ) : ℝ) := by
  dsimp only
  constructor
  · apply IsIntegral.of_pow hq
    rw [power_formula g L b hb hq j]
    exact IsIntegral.prod _ (fun i _ => ((isIntegral_natCast _).pow _).mul
      ((hc i).2.2.1.pow _))
  intro σ
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) hq.ne').mp
  rw [← norm_pow,← map_pow,power_formula g L b hb hq j,map_prod,norm_prod,
    Nat.cast_prod,← Finset.prod_pow]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [map_mul,map_pow,map_natCast,map_pow,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
  have h1 : (L i : ℝ) ≤ (U i : ℝ) := by exact_mod_cast (hc i).2.1
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _)
    (pow_le_pow_left₀ (norm_nonneg _) ((hc i).2.2.2 σ) _) (by positivity) (by positivity))
  rw [← pow_add,Nat.sub_add_cancel (rest_spec b hq j i).1]

theorem short_relation (g : Fin r → Kˣ) (L U : Fin r → ℕ) (hc : Capped g L U)
    (b : Fin r → ℤ) (hne : b ≠ 0) (hb : word g b = 1) :
    ∃ e : Fin r → ℤ, e ≠ 0 ∧ word g e = 1 ∧
      ∀ i, (e i).natAbs ≤ 2 * limit (Module.finrank ℚ K) (∏ i, U i) := by
  obtain ⟨a,ha⟩ : ∃ a, b a ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨s,_,hs⟩ := Finset.univ.exists_max_image (fun i => (b i).natAbs)
    ⟨a,Finset.mem_univ a⟩
  let q := (b s).natAbs
  have hq : 0 < q := (Int.natAbs_pos.mpr ha).trans_le (hs _ (Finset.mem_univ _))
  have hx := box g L U hc b hb hq
  obtain ⟨j,hj,k,hk,hjk,he⟩ := collision (∏ i, U i)
    (fun m => ((∏ i, L i : ℕ) : K) * (word g (sample b q m) : K))
    (fun m => (hx m).1) (fun m => (hx m).2)
  have hl : 0 < ∏ i, L i := Finset.prod_pos fun i _ => (hc i).1
  have he' : word g (sample b q j) = word g (sample b q k) :=
    Units.ext (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hl.ne') he)
  refine ⟨fun i => sample b q j i - sample b q k i,?_,?_,?_⟩
  · intro heq
    exact axis b hq s rfl hjk (sub_eq_zero.mp (congrFun heq s))
  · simp only [word,zpow_sub,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
    change word g (sample b q j) * (word g (sample b q k))⁻¹ = 1
    rw [he',mul_inv_cancel]
  · intro i
    have h := fun m => small_coords b hq (fun t => hs t (Finset.mem_univ _)) m i
    exact (Int.natAbs_sub_le _ _).trans ((add_le_add ((h j).trans hj) ((h k).trans hk)).trans
      (by rw [two_mul]))

open IntermediateField Polynomial R31Producer57 R31Expand56 Row31 Row31.Machine
open scoped nonZeroDivisors

variable {c : FieldCode} {p : Fr} {x z : ℂ}

def natPower (p : Fr) (n : ℕ) := Nat.repeat (mulF p) n (intF 1)
def intPower (c : FieldCode) (p : Fr) (n : ℤ) :=
  bif negative n then natPower (invF c p) n.natAbs else natPower p n.natAbs
def evaluateP (p : Fr) (v : IP) :=
  v.foldr (fun t y => addF (mulF (intF t.2) (natPower p t.1)) y) (intF 0)

theorem natPower_val (h : Reads z p x) (n : ℕ) : Reads z (natPower p n) (x^n) := by
  induction n with
  | zero => simpa [natPower,Nat.repeat] using (readInt (z := z) 1)
  | succ n ih => rw [pow_succ']; exact readMul h ih

theorem intPower_val (hc : Isolates c z) (h : Reads z p x) (n : ℤ) :
    Reads z (intPower c p n) (x^n) := by
  rw [intPower,negative,Bool.cond_decide]
  split
  next hn =>
    have he : (n.natAbs : ℤ) = -n := by omega
    simpa only [← zpow_natCast,he,zpow_neg,inv_inv,map_inv₀,inv_zpow] using
      natPower_val (readInv hc h) n.natAbs
  next hn =>
    have he : (n.natAbs : ℤ) = n := by omega
    simpa only [← zpow_natCast,he] using natPower_val h n.natAbs

theorem evaluateP_val (h : Reads z p x) (v : IP) :
    Reads z (evaluateP p v) (valP v x) := by
  induction v with
  | nil => simpa [evaluateP,valP] using readInt (z := z) 0
  | cons a l ih => exact readAdd (readMul (readInt a.2) (natPower_val h a.1)) ih

def draft (n : ℕ) := (Encodable.decode (α := List ℤ) n).getD []
def checkPoly (s : FieldCode × Fr) (n : ℕ) :=
  bif wanted s then !same (top (draft n)) 0 &&
    zeroTest s.1 (evaluateP (invF s.1 s.2) (dense (draft n))).1 else true

theorem algebraic_inv (hc : Isolates c z) (hp : Reads z p x) : IsAlgebraic ℤ x⁻¹ := by
  let _ : FiniteDimensional ℚ ℚ⟮z⟯ := (acceptedField hc).2
  let a : ℚ⟮z⟯ := ⟨x⁻¹,fractionIn (readInv hc hp)⟩
  obtain ⟨g,hg,ha⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
  have he : aeval x⁻¹ g = 0 := by
    change aeval (ℚ⟮z⟯.val a) g = 0
    rw [aeval_algHom_apply,ha,map_zero]
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  refine ⟨_,?_,IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) g he⟩
  intro hz
  rw [hz,Polynomial.map_zero] at h
  exact (smul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hb) hg) h.symm

theorem check_iff (hc : Isolates c z) (hp : Reads z p x) (n : ℕ) :
    checkPoly (c,p) n = true ↔ top (draft n) ≠ 0 ∧ aeval x⁻¹ (outP (dense (draft n))) = 0 := by
  rw [checkPoly,(wanted_spec (c,p)).mpr ⟨z,x,hc,hp⟩,Bool.cond_true,Bool.and_eq_true,
    readZero hc (evaluateP_val (readInv hc hp) _),readP]
  simp [same]

theorem check_total (s : FieldCode × Fr) : ∃ n, checkPoly s n = true := by
  cases h : wanted s with
  | false => exact ⟨0,by simp [checkPoly,h]⟩
  | true =>
    obtain ⟨z,x,hc,hp⟩ := (wanted_spec s).mp h
    obtain ⟨g,hg,he⟩ := algebraic_inv hc hp
    let v := (List.range (g.natDegree+1)).map g.coeff
    have hv : v.length = g.natDegree+1 := by simp [v]
    have eq : outP (dense v) = g := by
      ext i
      rw [dense_coeff]
      by_cases hi : i < g.natDegree + 1
      · simp [v,List.getElem?_range hi]
      · rw [List.getElem?_eq_none (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
        rfl
    refine ⟨Encodable.encode v,(check_iff hc hp _).mpr ?_⟩
    rw [draft,Encodable.encodek,Option.getD_some,eq,← top_eq,eq,hv,Nat.add_sub_cancel]
    exact ⟨leadingCoeff_ne_zero.mpr hg,he⟩

def ann (c : FieldCode) (p : Fr) := draft (Nat.find (check_total (c,p)))
def den (c : FieldCode) (p : Fr) := (top (ann c p)).natAbs
def cap (c : FieldCode) (p : Fr) := den c p * (size (dense (ann c p)) + 1)

theorem powers_prog : Prog natPower ∧ Prog intPower ∧ Prog evaluateP := by
  obtain ⟨hi,ha,_,hm,hv,_,_⟩ := arithmetic_prog
  have hn : Prog natPower := by unfold natPower; code_proof
  exact ⟨hn,by unfold intPower; code_proof,by unfold evaluateP; code_proof⟩

theorem cap_prog : Prog den ∧ Prog cap := by
  have hd : Computable draft :=
    Computable.option_getD Computable.decode (Computable.const [])
  have htop : Prog top := by unfold top; code_proof
  have hden : Prog dense := by unfold dense; code_proof
  have ht : Computable₂ checkPoly := by
    have : Prog zeroTest := fromComp₂ zero_comp
    have : Prog wanted := by unfold wanted; code_proof
    have : Prog draft := fromComp hd
    have : Prog invF := arithmetic_prog.2.2.2.2.1
    have : Prog evaluateP := powers_prog.2.2
    apply toComp₂
    unfold checkPoly
    code_proof
  have hr : Computable (fun s => Nat.find (check_total s)) := by
    apply (Partrec.rfind ht.partrec₂).of_eq_tot
    intro s
    exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec (check_total s)).symm,
      fun hm => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (check_total s) hm)).symm⟩
  have : Prog ann := fromComp₂ (hd.comp hr).to₂
  have : Prog ceilingDeg := by unfold ceilingDeg; code_proof
  have : Prog R31Producer57.entry := by unfold R31Producer57.entry; code_proof
  have : Prog size := by unfold size; code_proof
  have hl : Prog den := by unfold den; code_proof
  exact ⟨hl,by unfold cap; code_proof⟩

theorem root_size (v : IP) (hne : outP v ≠ 0) (h : aeval x (outP v) = 0) :
    ‖x‖ ≤ (size v : ℝ) + 1 := by
  let g := (outP v).map (Int.castRingHom ℂ)
  have hg : g ≠ 0 := (Polynomial.map_ne_zero_iff
    (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr hne
  have hr : g.IsRoot x := by
    rw [IsRoot.def,show g = _ from rfl,eval_map]
    exact h
  have hl : 1 ≤ ‖g.leadingCoeff‖₊ := by
    have hn : (1 : ℕ) ≤ (outP v).leadingCoeff.natAbs :=
      Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hne)
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm,show g = (outP v).map (Int.castRingHom ℂ) from rfl,
      leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective),
      Int.coe_castRingHom,R31Producer57.norm_eq]
    exact_mod_cast hn
  have hh : g.cauchyBound ≤ (size v : NNReal) + 1 := by
    rw [Polynomial.cauchyBound]
    apply add_le_add_left
    apply le_trans (div_le_self zero_le hl)
    apply Finset.sup_le
    intro j hj
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm,NNReal.coe_natCast,size_eq]
    apply Finset.single_le_sum (f := fun i => ‖g.coeff i‖) (fun _ _ => norm_nonneg _)
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le
      ((natDegree_map_le.trans (deg_le v)).trans (Nat.le_succ _)))
  exact_mod_cast (NNReal.coe_le_coe.mpr ((hr.norm_lt_cauchyBound hg).le.trans hh))

theorem map_integer_eval (σ : K →+* ℂ) (y : K) (f : ℤ[X]) :
    aeval (σ y) f = σ (aeval y f) := by
  rw [aeval_eq_sum_range,aeval_eq_sum_range,map_sum]
  simp only [map_zsmul,map_pow]

theorem cap_one (σ : K →+* ℂ) (y : Kˣ)
    (hc : Isolates c z) (hp : Reads z p (σ (y : K))) :
    0 < den c p ∧ den c p ≤ cap c p ∧ IsIntegral ℤ ((den c p : K) * (y : K)⁻¹) ∧
      ∀ ρ : K →+* ℂ, ‖ρ ((den c p : K) * (y : K)⁻¹)‖ ≤ cap c p := by
  let v := ann c p
  let g := outP (dense v)
  obtain ⟨ht,hg⟩ := (check_iff hc hp _).mp (Nat.find_spec (check_total (c,p)))
  change top v ≠ 0 at ht
  have hl : g.leadingCoeff = top v := by
    rw [show g = outP (dense v) from rfl,leadingCoeff,dense_degree _ ht,top_eq]
  have hn : g ≠ 0 := leadingCoeff_ne_zero.mp (hl ▸ ht)
  have hz : aeval (y : K)⁻¹ g = 0 := by
    apply σ.injective
    rw [← map_integer_eval,map_inv₀,map_zero]
    exact hg
  refine ⟨Int.natAbs_pos.mpr ht,Nat.le_mul_of_pos_right _ (Nat.succ_pos _),?_,?_⟩
  · have hi := isIntegral_leadingCoeff_smul g (y : K)⁻¹ hz
    rw [hl,zsmul_eq_mul] at hi
    change IsIntegral ℤ (((top v).natAbs : K) * (y : K)⁻¹)
    rcases (Int.natAbs_eq_iff (a := top v)).mp rfl with he|he
    · rw [he,Int.cast_natCast] at hi
      exact hi
    · rw [he,Int.cast_neg,Int.cast_natCast,neg_mul] at hi
      simpa only [neg_neg] using hi.neg
  · intro ρ
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,cap,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact root_size _ hn (by rw [map_integer_eval,hz,map_zero])

def wordCode (c : FieldCode) (l : List Fr) (v : List ℤ) :=
  (List.range l.length).foldr (fun i a =>
    mulF (intPower c (l[i]?.getD (intF 1)) (v[i]?.getD 0)) a) (intF 1)
def capTable (c : FieldCode) (l : List Fr) :=
  l.foldr (fun t a => cap c t * a) 1
def cand (c : FieldCode) (l : List Fr) (v : List ℤ) :=
  (v.any fun a => !same a 0) && equalF c (wordCode c l v) (intF 1)
def dependent (c : FieldCode) (l : List Fr) :=
  (rows (2 * limit ((minimal c).length-1) (capTable c l)) l.length).any (cand c l)

theorem decision_prog :
    Prog wordCode ∧ Prog capTable ∧ Prog cand ∧ Prog dependent := by
  obtain ⟨hi,_,_,hm,_,he,_⟩ := arithmetic_prog
  have : Prog intPower := powers_prog.2.1
  have : Prog cap := cap_prog.2
  have : Prog minimal := fromComp minimal_comp
  have : Prog ((· ^ ·) : ℕ → ℕ → ℕ) := fromComp₂ Row31List.primrec_nat_pow.to_comp
  have : Prog limit := by unfold limit modulus; code_proof
  have : Prog digits := by unfold digits; code_proof
  have : Prog rows := by unfold rows; code_proof
  have hw : Prog wordCode := by unfold wordCode; code_proof
  have hu : Prog capTable := by unfold capTable; code_proof
  have ht : Prog cand := by unfold cand; code_proof
  exact ⟨hw,hu,ht,by unfold dependent; code_proof⟩

theorem rows_length (b n : ℕ) (v : List ℤ) (h : v ∈ rows b n) : v.length = n := by
  induction n generalizing v with
  | zero =>
    change v ∈ [[]] at h
    rw [List.mem_singleton.mp h]
    rfl
  | succ n ih =>
    change v ∈ (digits b).flatMap (fun a => (rows b n).map fun r => a::r) at h
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    rw [List.length_cons,ih w hw]

theorem capTable_prod (c : FieldCode) (l : List Fr) :
    capTable c l = ∏ i : Fin l.length, cap c (l.get i) := by
  rw [← List.prod_ofFn,← Function.comp_def (f := cap c) (g := l.get),← List.map_ofFn,
    List.ofFn_get]
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (cap c a * ·) ih

theorem fold_val (l : List ℕ) (f : ℕ → Fr) (y : ℕ → ℂ)
    (h : ∀ i ∈ l, Reads z (f i) (y i)) :
    Reads z (l.foldr (fun i a => mulF (f i) a) (intF 1)) (l.map y).prod := by
  induction l with
  | nil => simpa using readInt (z := z) 1
  | cons a l ih =>
    exact readMul (h _ List.mem_cons_self) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

variable {l : List Fr}
omit [NumberField K] in
theorem wordCode_val (σ : K →+* ℂ) (g : Fin l.length → Kˣ)
    (hc : Isolates c z) (h : ∀ i, Reads z (l.get i) (σ (g i : K))) (e : Fin l.length → ℤ) :
    Reads z (wordCode c l (List.ofFn e)) (σ (word g e : K)) := by
  let y : ℕ → ℂ := fun i => if hi : i < l.length then
    σ (g ⟨i,hi⟩ : K) ^ e ⟨i,hi⟩ else 1
  have eq : σ (word g e : K) = ((List.range l.length).map y).prod := by
    rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range,
      ← Fin.prod_univ_eq_prod_range]
    change σ (Units.coeHom K (∏ i, g i ^ e i)) = _
    rw [map_prod,map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [Units.val_zpow_eq_zpow_val,map_zpow₀]
  rw [eq,wordCode]
  apply fold_val
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [List.getElem?_eq_getElem hi',List.getElem?_ofFn,dite_eq_left hi',Option.getD_some,
    Option.getD_some,show y i = _ from dite_eq_left hi']
  exact intPower_val hc (h ⟨i,hi'⟩) _

omit [NumberField K] in
theorem cand_spec (σ : K →+* ℂ) (g : Fin l.length → Kˣ)
    (hc : Isolates c z) (h : ∀ i, Reads z (l.get i) (σ (g i : K))) (e : Fin l.length → ℤ) :
    cand c l (List.ofFn e) = true ↔ e ≠ 0 ∧ word g e = 1 := by
  rw [cand,Bool.and_eq_true,List.any_eq_true,equalF_spec hc (wordCode_val σ g hc h e) (readInt 1),
    Int.cast_one,← map_one σ,σ.injective.eq_iff,← Units.val_one (α := K),Units.val_inj]
  simp only [List.mem_ofFn,same,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨x,⟨i,rfl⟩,hne⟩,he⟩
    exact ⟨fun he => hne (congrFun he i),he⟩
  · rintro ⟨hne,he⟩
    obtain ⟨i,hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! hh
      exact hne (funext hh)
    exact ⟨⟨_,⟨i,rfl⟩,hi⟩,he⟩

theorem dependent_spec (σ : K →+* ℂ) (g : Fin l.length → Kˣ)
    (hc : Isolates c z) (h : ∀ i, Reads z (l.get i) (σ (g i : K)))
    (hD : (minimal c).length = Module.finrank ℚ K + 1) :
    dependent c l = true ↔ ∃ b, b ≠ 0 ∧ word g b = 1 := by
  rw [dependent,List.any_eq_true,hD,Nat.add_sub_cancel,capTable_prod]
  constructor
  · rintro ⟨v,hv,he⟩
    have hl := rows_length _ _ _ hv
    let e : Fin l.length → ℤ := fun i => v.get (Fin.cast hl.symm i)
    have eq : List.ofFn e = v := (List.ofFn_congr hl v.get).symm.trans (List.ofFn_get _)
    exact ⟨e,(cand_spec σ g hc h e).mp (by rw [eq]; exact he)⟩
  · rintro ⟨b,hb,he⟩
    obtain ⟨e,he',hw,hu⟩ := short_relation g (fun i => den c (l.get i))
      (fun i => cap c (l.get i)) (fun i => cap_one σ _ hc (h i)) b hb he
    refine ⟨List.ofFn e,?_,(cand_spec σ g hc h e).mpr ⟨he',hw⟩⟩
    have hm := rows_mem (2 * limit (Module.finrank ℚ K) (∏ i, cap c (l.get i))) (List.ofFn e)
      (by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact hu i)
    rwa [List.length_ofFn] at hm

/- The free group is computed by searching through integer witnesses.
The abstract basis in this proof only proves that this search halts. -/
def Powered (g : Fin r → Kˣ) (T : ℕ) : (Fin r → ℤ) →ₗ[ℤ] Additive Kˣ :=
  (AddMonoidHom.mk' (fun e => Additive.ofMul (word g e ^ T)) (by
    intro a b
    simp only [word,Pi.add_apply,zpow_add,Finset.prod_mul_distrib,mul_pow,ofMul_mul])).toIntLinearMap

def Kills (g : Fin r → Kˣ) (T : ℕ) :=
  ∀ e, IsOfFinOrder (word g e) → word g e ^ T = 1

omit [NumberField K] in
theorem free_image (g : Fin r → Kˣ) (T : ℕ) (hT : 0 < T) (hk : Kills g T) :
    Module.Free ℤ (Powered g T).range := by
  let f := Powered g T
  let _ : Module.Finite ℤ f.range := Module.Finite.range f
  apply Module.free_iff_isTorsionFree.mpr
  constructor
  intro n hn x y hxy
  apply sub_eq_zero.mp
  have hz : n • (x-y) = 0 := by rw [smul_sub,sub_eq_zero]; exact hxy
  obtain ⟨e,he⟩ := LinearMap.mem_range.mp (x-y).property
  have h : n • (Powered g T e) = 0 := by
    rw [he,← Submodule.coe_smul,hz,Submodule.coe_zero]
  change n • Additive.ofMul (word g e ^ T) = 0 at h
  rw [← ofMul_zpow,ofMul_eq_zero,← zpow_natCast,← zpow_mul] at h
  have ho : IsOfFinOrder (word g e) := isOfFinOrder_iff_zpow_eq_one.mpr
    ⟨_,mul_ne_zero (Int.natCast_ne_zero.mpr hT.ne') hn.ne_zero,h⟩
  apply Submodule.coe_eq_zero.mp
  rw [← he]
  change Additive.ofMul (word g e ^ T) = 0
  rw [ofMul_eq_zero,hk e ho]

def axisRow (i j : Fin r) : ℤ := if j = i then 1 else 0

omit [NumberField K] in
theorem axis_word (g : Fin r → Kˣ) (i : Fin r) : word g (axisRow i) = g i := by
  simp [word,axisRow]

def FreeWords (g : Fin r → Kˣ) := ∀ e, word g e = 1 → e = 0

omit [NumberField K] in
theorem basis_exists (g : Fin r → Kˣ) (T : ℕ) (hT : 0 < T) (hk : Kills g T) :
    ∃ (n : ℕ) (v : Fin n → Fin r → ℤ) (w : Fin r → Fin n → ℤ),
      FreeWords (fun j => word g (v j)) ∧
      ∀ i, g i ^ T = word (fun j => word g (v j)) (w i) ^ T := by
  let f := Powered g T
  let _ : Module.Finite ℤ f.range := Module.Finite.range f
  let _ : Module.Free ℤ f.range := free_image g T hT hk
  let n := Module.finrank ℤ f.range
  let B := Module.finBasis ℤ f.range
  choose v hv using fun i : Fin n => LinearMap.mem_range.mp (B i).property
  let y : Fin r → f.range := fun i => ⟨f (axisRow i),LinearMap.mem_range_self _ _⟩
  let a : Fin n → Kˣ := fun j => word g (v j)
  have hh (e : Fin n → ℤ) :
      (B.equivFun.symm e : Additive Kˣ) = Additive.ofMul (word a e ^ T) := by
    rw [Module.Basis.equivFun_symm_apply,Submodule.coe_sum,word,← Finset.prod_pow,ofMul_prod]
    apply Finset.sum_congr rfl
    intro i _
    rw [Submodule.coe_smul,← hv]
    change e i • Additive.ofMul (a i ^ T) = Additive.ofMul ((a i ^ e i)^T)
    rw [← ofMul_zpow,← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm (e i)]
  refine ⟨n,v,fun i => B.equivFun (y i),?_,?_⟩
  · intro e he
    apply B.equivFun.symm.injective
    rw [map_zero,← Submodule.coe_eq_zero,hh,ofMul_eq_zero]
    exact (congrArg (· ^ T) he).trans (one_pow T)
  · intro i
    apply Additive.ofMul.injective
    change Additive.ofMul (g i ^ T) = Additive.ofMul (word a (B.equivFun (y i)) ^ T)
    rw [← hh,LinearEquiv.symm_apply_apply]
    change Additive.ofMul (g i ^ T) = Additive.ofMul (word g (axisRow i) ^ T)
    rw [axis_word]

abbrev Witness := ℕ × List (List ℤ) × List (List ℤ)
def decodeW (n : ℕ) := (Encodable.decode (α := Witness) n).getD (0,[],[])
def matrixRow (a : List (List ℤ)) (i : ℕ) : List ℤ := a[i]?.getD []
def matrix (a : List (List ℤ)) (k m : ℕ) (i : Fin k) (j : Fin m) : ℤ :=
  (matrixRow a i.val)[j.val]?.getD 0
def encodeMatrix {n : ℕ} (v : Fin r → Fin n → ℤ) :=
  List.ofFn (fun i => List.ofFn (v i))

theorem matrix_io {n : ℕ} (v : Fin r → Fin n → ℤ) :
    matrix (encodeMatrix v) r n = v := by
  funext i j
  simp [matrix,matrixRow,encodeMatrix]

def dataAt (l : List Fr) (i : ℕ) := l[i]?.getD (intF 1)
def Based (z : ℂ) (l : List Fr) (σ : K →+* ℂ) (g : Fin r → Kˣ) :=
  l.length = r ∧ ∀ i, Reads z (dataAt l i.val) (σ (g i : K))

omit [NumberField K] in
theorem Based.at_get (σ : K →+* ℂ) (g : Fin l.length → Kˣ)
    (h : Based z l σ g) (i : Fin l.length) : Reads z (l.get i) (σ (g i : K)) := by
  simpa [dataAt,i.isLt] using h.2 i

omit [NumberField K] in
theorem eval_row (σ : K →+* ℂ) (g : Fin r → Kˣ) (hc : Isolates c z)
    (h : Based z l σ g) (v : List ℤ) :
    Reads z (wordCode c l v) (σ (word g (fun i => v[i.val]?.getD 0) : K)) := by
  obtain ⟨rfl,hg⟩ := h
  let e : Fin l.length → ℤ := fun i => v[i.val]?.getD 0
  have eq : wordCode c l v = wordCode c l (List.ofFn e) := by
    unfold wordCode
    have ht : ∀ i ∈ List.range l.length, i < l.length := fun _ hi => List.mem_range.mp hi
    generalize List.range l.length = t at *
    induction t with
    | nil => rfl
    | cons a t ih =>
      rw [List.foldr_cons,List.foldr_cons,ih (fun i hi => ht i (List.mem_cons_of_mem _ hi)),
        List.getElem?_ofFn,dite_eq_left (ht a List.mem_cons_self)]
      rfl
  rw [eq]
  exact wordCode_val σ g hc (Based.at_get σ g ⟨rfl,hg⟩) e

theorem independent_iff (σ : K →+* ℂ) (g : Fin r → Kˣ) (hc : Isolates c z)
    (h : Based z l σ g) (hD : (minimal c).length = Module.finrank ℚ K + 1) :
    (!dependent c l) = true ↔ FreeWords g := by
  obtain ⟨rfl,hg⟩ := h
  rw [Bool.not_eq_true',← Bool.not_eq_true,dependent_spec σ g hc (Based.at_get σ g ⟨rfl,hg⟩) hD]
  unfold FreeWords
  exact ⟨fun hf e he => by_contra fun hn => hf ⟨e,hn,he⟩,
    fun hf ⟨e,hn,he⟩ => hn (hf e he)⟩

def generators (c : FieldCode) (l : List Fr) (u : Witness) :=
  (List.range u.1).map fun i => wordCode c l (matrixRow u.2.1 i)
def lifted (g : Fin r → Kˣ) (u : Witness) (j : Fin u.1) :=
  word g (matrix u.2.1 u.1 r j)
def reconstructed (c : FieldCode) (l : List Fr) (u : Witness) (i : ℕ) :=
  wordCode c (generators c l u) (matrixRow u.2.2 i)
def rebuilt (g : Fin r → Kˣ) (u : Witness) (i : Fin r) :=
  word (lifted g u) (matrix u.2.2 r u.1 i)
def correction (c : FieldCode) (l : List Fr) (u : Witness) (i : ℕ) :=
  mulF (dataAt l i) (invF c (reconstructed c l u i))
def cert (c : FieldCode) (l : List Fr) (T : ℕ) (u : Witness) :=
  (!dependent c (generators c l u)) && (List.range l.length).all fun i =>
    equalF c (natPower (correction c l u i) T) (intF 1)

theorem cert_prog : Prog decodeW ∧ Prog generators ∧ Prog reconstructed ∧ Prog correction ∧ Prog cert := by
  have hd : Computable decodeW :=
    Computable.option_getD Computable.decode (Computable.const (0,[],[]))
  obtain ⟨hi,_,_,hm,hv,he,_⟩ := arithmetic_prog
  have : Prog natPower := powers_prog.1
  obtain ⟨hw,_,_,hdep⟩ := decision_prog
  have : Prog matrixRow := by unfold matrixRow; code_proof
  have : Prog dataAt := by unfold dataAt; code_proof
  have h1 : Prog generators := by unfold generators; code_proof
  have h2 : Prog reconstructed := by unfold reconstructed; code_proof
  have h3 : Prog correction := by unfold correction; code_proof
  have heq (a : List ℕ) (p : ℕ → Bool) : a.all p = !(a.any fun i => !(p i)) := by
    induction a <;> simp_all
  refine ⟨fromComp hd,h1,h2,h3,?_⟩
  unfold cert
  simp_rw [heq]
  code_proof

omit [NumberField K] in
theorem generators_val (σ : K →+* ℂ) (g : Fin r → Kˣ) (hc : Isolates c z)
    (h : Based z l σ g) (u : Witness) : Based z (generators c l u) σ (lifted g u) := by
  refine ⟨by simp [generators],?_⟩
  intro i
  rw [dataAt,generators,List.getElem?_map,List.getElem?_range i.isLt,Option.map_some,Option.getD_some]
  exact eval_row σ g hc h _

omit [NumberField K] in
theorem reconstructed_val (σ : K →+* ℂ) (g : Fin r → Kˣ) (hc : Isolates c z)
    (h : Based z l σ g) (u : Witness) (i : Fin r) :
    Reads z (reconstructed c l u i.val) (σ (rebuilt g u i : K)) :=
  eval_row σ (lifted g u) hc (generators_val σ g hc h u) _

omit [NumberField K] in
theorem correction_val (σ : K →+* ℂ) (g : Fin r → Kˣ) (hc : Isolates c z)
    (h : Based z l σ g) (u : Witness) (i : Fin r) :
    Reads z (correction c l u i.val) (σ ((g i / rebuilt g u i : Kˣ) : K)) := by
  rw [Units.val_div_eq_div_val,map_div₀,div_eq_mul_inv]
  exact readMul (h.2 i) (readInv hc (reconstructed_val σ g hc h u i))

theorem cert_iff (σ : K →+* ℂ) (g : Fin r → Kˣ) (hc : Isolates c z)
    (h : Based z l σ g) (hD : (minimal c).length = Module.finrank ℚ K + 1)
    (T : ℕ) (u : Witness) :
    cert c l T u = true ↔ FreeWords (lifted g u) ∧ ∀ i, g i ^ T = rebuilt g u i ^ T := by
  rw [cert,Bool.and_eq_true,independent_iff σ _ hc (generators_val σ g hc h u) hD,
    List.all_eq_true,h.1]
  have eq (i : Fin r) : equalF c (natPower (correction c l u i.val) T) (intF 1) = true ↔
      g i ^ T = rebuilt g u i ^ T := by
    rw [equalF_spec hc (natPower_val (correction_val σ g hc h u i) T) (readInt 1),
      Int.cast_one,← map_pow,← map_one σ,σ.injective.eq_iff,← Units.val_pow_eq_pow_val,
      ← Units.val_one (α := K),Units.val_inj,div_pow,div_eq_one]
  exact and_congr_right fun _ => ⟨fun ha i => (eq i).mp (ha _ (List.mem_range.mpr i.isLt)),
    fun hb i hi => (eq ⟨i,List.mem_range.mp hi⟩).mpr (hb _)⟩

theorem cert_exists (σ : K →+* ℂ) (g : Fin r → Kˣ) (hc : Isolates c z)
    (h : Based z l σ g) (hD : (minimal c).length = Module.finrank ℚ K + 1)
    (T : ℕ) (hT : 0 < T) (hk : Kills g T) : ∃ n, cert c l T (decodeW n) = true := by
  obtain ⟨n,v,w,hv,hw⟩ := basis_exists g T hT hk
  let u : Witness := (n,encodeMatrix v,encodeMatrix w)
  refine ⟨Encodable.encode u,?_⟩
  rw [decodeW,Encodable.encodek,Option.getD_some,cert_iff σ g hc h hD]
  have eq : lifted g u = fun j => word g (v j) := by
    funext j
    simp only [lifted,u,matrix_io]
  simp only [rebuilt,eq,u,matrix_io]
  exact ⟨hv,hw⟩

open Row31.Phase Row31.Ladder R31Effective
open SkolemPositivity.Arithmetic.Roth.Positivity SkolemPositivity.Arithmetic.Roth.Subspace

variable {d : Datum} {t : Ticket} {β : Fin r → ℂ} {Q : Fin r → ℂ[X]}

def ratios (t : Ticket) (b : ℕ) : List Fr :=
  (List.range t.1.length).map fun i =>
    mulF (row t.2.2 (bif (t.1[i]?.getD (0,false)).2 then i else b)).1
      (invF t.2.1 (row t.2.2 b).1)

theorem ratios_prog : Prog ratios := by
  have : Prog row := by unfold row; code_proof
  obtain ⟨_,_,_,hm,hv,_,_⟩ := arithmetic_prog
  have hu : Prog ratios := by unfold ratios; code_proof
  exact hu

theorem ratio_read (hr : Represents d t z β Q) (b i : Fin r) :
    Reads z (dataAt (ratios t b.val) i.val) (phases β b i) := by
  have he : t.1.length = r := by rw [hr.2.1,Encode.profile,List.length_ofFn]
  have hi : i.val < t.1.length := he.symm ▸ i.isLt
  rw [dataAt,ratios,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some,
    hr.2.1,Encode.profile,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some,phases,
    div_eq_mul_inv]
  by_cases h : i ∈ dominantIndices β
  · simp only [h,decide_true,Bool.cond_true,ite_true]
    exact readMul (hr.2.2.2 i).1 (readInv hr.2.2.1 (hr.2.2.2 b).1)
  · simp only [h,decide_false,Bool.cond_false,ite_false]
    exact readMul (hr.2.2.2 b).1 (readInv hr.2.2.1 (hr.2.2.2 b).1)

def place (z : ℂ) := ℚ⟮z⟯.val.toRingHom
def phaseUnit (hr : Represents d t z β Q) (b : Fin r)
    (hb : b ∈ dominantIndices β) (i : Fin r) : ℚ⟮z⟯ˣ :=
  Units.mk0 (⟨phases β b i,fractionIn (ratio_read hr b i)⟩ : ℚ⟮z⟯) (by
    intro eq
    have hz : phases β b i = 0 := congrArg (place z) eq
    have h := phase_unit hr.1 b hb i
    rw [hz,norm_zero] at h
    exact zero_ne_one h)

theorem ratio_based (hr : Represents d t z β Q) (b : Fin r)
    (hb : b ∈ dominantIndices β) :
    Based z (ratios t b.val) (place z) (phaseUnit hr b hb) :=
  ⟨by simp [ratios,hr.2.1,Encode.profile],ratio_read hr b⟩

omit [NumberField K] in
theorem map_word (σ : K →+* ℂ) (g : Fin r → Kˣ) (e : Fin r → ℤ) :
    σ (word g e : K) = ∏ i, σ (g i : K) ^ e i := by
  change σ (Units.coeHom K (∏ i, g i ^ e i)) = _
  rw [map_prod,map_prod]
  simp only [Units.coeHom_apply,Units.val_zpow_eq_zpow_val,map_zpow₀]

theorem phase_kills (hr : Represents d t z β Q) (b : Fin r)
    (hb : b ∈ dominantIndices β) : Kills (phaseUnit hr b hb) (period56 d) := by
  obtain ⟨F,_,hf,_,hk⟩ := clearsTorsion hr.1
  intro e ho
  let a := word (phaseUnit hr b hb) e
  have ha : place z (a : ℚ⟮z⟯) ∈ F := by
    rw [show a = _ from rfl,map_word]
    apply F.prod_mem
    intro i _
    have hi : place z (phaseUnit hr b hb i : ℚ⟮z⟯) ∈ F := F.div_mem (hf _) (hf _)
    exact F.pow_mem hi (e i)
  apply Units.ext
  apply (place z).injective
  rw [Units.val_pow_eq_pow_val,map_pow,Units.val_one,map_one]
  apply hk _ ha
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ho
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by
    rw [← map_pow,← Units.val_pow_eq_pow_val,he,Units.val_one,map_one]⟩

def trialBasis (d : Datum) (n : ℕ) :=
  let t := obtainTicket d
  bif live d then cert t.2.1 (ratios t (pivot t.1)) (period56 d) (decodeW n) else true

theorem trialBasis_comp : Computable₂ trialBasis := by
  have : Prog live := fromComp live_comp
  have : Prog obtainTicket := fromComp uniform.1
  have : Prog period56 := fromComp period_comp
  have : Prog ratios := ratios_prog
  have : Prog Encode.idx := by unfold Encode.idx; code_proof
  have : Prog Encode.dom := by unfold Encode.dom; code_proof
  have : Prog pivot := by unfold pivot; code_proof
  obtain ⟨hd,_,_,_,hcert⟩ := cert_prog
  apply toComp₂
  unfold trialBasis
  dsimp only
  code_proof

theorem live_pivot (hl : live d = true)
    {β : Fin (obtainTicket d).1.length → ℂ} {Q : Fin (obtainTicket d).1.length → ℂ[X]}
    (hr : Represents (s := (obtainTicket d).1.length) d (obtainTicket d) z β Q) :
    ∃ b ∈ dominantIndices β, b.val = pivot (obtainTicket d).1 := by
  have hp := pivot_mem (verifies.mp (selectedValid hl)).1.2
  refine ⟨⟨_,Encode.dom_bound hp⟩,?_,rfl⟩
  apply (Encode.profile_dom β Q _).mp
  rw [← hr.2.1]
  exact hp

theorem basis_total (d : Datum) : ∃ n, trialBasis d n = true := by
  cases hl : live d with
  | false => exact ⟨0,by simp [trialBasis,hl]⟩
  | true =>
    obtain ⟨z,β,Q,hr⟩ := extracted hl
    obtain ⟨b,hb,he⟩ := live_pivot hl hr
    let _ : FiniteDimensional ℚ ℚ⟮z⟯ := (acceptedField hr.2.2.1).2
    let _ : NumberField ℚ⟮z⟯ := NumberField.mk
    obtain ⟨n,hn⟩ := cert_exists (place z) _ hr.2.2.1 (ratio_based hr b hb)
      (field_interface hr.2.2.1).2.2 _ (period_pos d) (phase_kills hr b hb)
    exact ⟨n,by simpa only [trialBasis,hl,Bool.cond_true,he] using hn⟩

def findBasis (d : Datum) := decodeW (Nat.find (basis_total d))

theorem findBasis_comp : Computable findBasis := by
  have hd : Computable decodeW := toComp cert_prog.1
  exact hd.comp (least_comp trialBasis_comp basis_total)

def vectorAt (u : Witness) (i : ℕ) :=
  (List.range u.1).map fun j => (matrixRow u.2.2 i)[j]?.getD 0
def scaledAt (f : Fr) (t : Ticket) (i k : ℕ) :=
  (List.range k).map fun j => mulF f (R31Expand56.entry t.2.2 i j)
def rowsAt (t : Ticket) (b : ℕ) (u : Witness) (s k i : ℕ) : List ℤ × List Fr :=
  (vectorAt u i,scaledAt (natPower (correction t.2.1 (ratios t b) u i) s) t i k)
def chart (d : Datum) (s : ℕ) : List Fr × List (List ℤ × List Fr) :=
  let t := obtainTicket d
  let b := pivot t.1
  let u := findBasis d
  bif live d then
    (generators t.2.1 (ratios t b) u,
      (List.range t.1.length).map (rowsAt t b u s d.1.1.length))
  else ([],[])

theorem chart_comp : Computable₂ chart := by
  have : Prog live := fromComp live_comp
  have : Prog obtainTicket := fromComp uniform.1
  have : Prog findBasis := fromComp findBasis_comp
  have : Prog ratios := ratios_prog
  have : Prog Encode.idx := by unfold Encode.idx; code_proof
  have : Prog Encode.dom := by unfold Encode.dom; code_proof
  have : Prog pivot := by unfold pivot; code_proof
  have : Prog row := by unfold row; code_proof
  have : Prog R31Expand56.entry := by unfold R31Expand56.entry; code_proof
  have : Prog matrixRow := by unfold matrixRow; code_proof
  have : Prog natPower := powers_prog.1
  obtain ⟨_,_,_,hm,_,_,_⟩ := arithmetic_prog
  obtain ⟨_,hg,_,hc,_⟩ := cert_prog
  have : Prog vectorAt := by unfold vectorAt; code_proof
  have : Prog scaledAt := by unfold scaledAt; code_proof
  have : Prog rowsAt := by unfold rowsAt; code_proof
  apply toComp₂
  unfold chart
  dsimp only
  code_proof

theorem chart_false (hl : live d = false) (s : ℕ) : chart d s = ([],[]) := by
  simp [chart,hl]

theorem findBasis_cert (hl : live d = true) :
    cert (obtainTicket d).2.1 (ratios (obtainTicket d) (pivot (obtainTicket d).1))
      (period56 d) (findBasis d) = true := by
  simpa only [trialBasis,hl,Bool.cond_true,findBasis] using Nat.find_spec (basis_total d)

def imageWord (z : ℂ) (g : Fin r → ℚ⟮z⟯ˣ) (e : Fin r → ℤ) :=
  place z (word g e : ℚ⟮z⟯)

theorem norm_image (g : Fin r → ℚ⟮z⟯ˣ) (hu : ∀ i, ‖place z (g i : ℚ⟮z⟯)‖ = 1)
    (e : Fin r → ℤ) : ‖imageWord z g e‖ = 1 := by
  rw [imageWord,map_word,norm_prod]
  simp only [norm_zpow,hu,one_zpow,Finset.prod_const_one]

theorem chart_spec (hl : live d = true)
    {β : Fin (obtainTicket d).1.length → ℂ} {Q : Fin (obtainTicket d).1.length → ℂ[X]}
    (hr : Represents d (obtainTicket d) z β Q)
    (b : Fin (obtainTicket d).1.length) (hb : b ∈ dominantIndices β)
    (hp : b.val = pivot (obtainTicket d).1) (s : ℕ) :
    let u := findBasis d
    let g := phaseUnit hr b hb
    let a := lifted g u
    let w := matrix u.2.2 (obtainTicket d).1.length u.1
    let A := fun i => imageWord z a (w i)
    let τ := fun i => phases β b i / A i
    FreeWords a ∧ Based z (chart d s).1 (place z) a ∧
    (∀ j, ‖place z (a j : ℚ⟮z⟯)‖ = 1) ∧ (∀ i, τ i ^ period56 d = 1) ∧
    Set.InjOn A ↑(dominantIndices β) ∧
    (∀ i, ∃ p : List ℤ × List Fr, (chart d s).2[i.val]? = some p ∧
      p.1 = List.ofFn (w i) ∧ p.2.length = d.1.1.length ∧
      ∀ j < d.1.1.length, ∃ f, p.2[j]? = some f ∧ Reads z f ((C (τ i ^ s) * Q i).coeff j)) ∧
    ∀ m, m % period56 d = s →
      expSum (dominantIndices β) (fun i => C (τ i ^ s) * Q i) A m =
      expSum (dominantIndices β) Q (phases β b) m := by
  let _ : FiniteDimensional ℚ ℚ⟮z⟯ := (acceptedField hr.2.2.1).2
  let _ : NumberField ℚ⟮z⟯ := NumberField.mk
  intro u g a w A τ
  have hx := findBasis_cert hl
  rw [← hp] at hx
  obtain ⟨hf,he⟩ := (cert_iff (place z) g hr.2.2.1 (ratio_based hr b hb)
    (field_interface hr.2.2.1).2.2 (period56 d) u).mp hx
  have ha (i) : A i ≠ 0 := (map_ne_zero (place z)).mpr (rebuilt g u i).ne_zero
  have ht (i) : τ i ^ period56 d = 1 := by
    change (place z (g i : ℚ⟮z⟯) / place z (rebuilt g u i : ℚ⟮z⟯)) ^ period56 d = 1
    rw [div_pow,← map_pow,← map_pow,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,he,div_self]
    exact pow_ne_zero _ (ha i)
  have hmul (i) (_ : i ∈ dominantIndices β) : phases β b i = τ i * A i :=
    (div_mul_cancel₀ _ (ha i)).symm
  have hchart : chart d s = (generators (obtainTicket d).2.1 (ratios (obtainTicket d) b.val) u,
      (List.range (obtainTicket d).1.length).map (rowsAt (obtainTicket d) b.val u s d.1.1.length)) := by
    simp only [chart,hl,hp,Bool.cond_true,u]
  refine ⟨hf,by rw [hchart]; exact generators_val _ _ hr.2.2.1 (ratio_based hr b hb) _,
    fun j => norm_image g (phase_unit hr.1 b hb) _,ht,
    distinctAfter (period_pos d) hr.1 A τ (fun i _ => ht i) b hmul,?_,
    fun m hm => twist hm _ A τ (fun i _ => ht i) b hmul⟩
  intro i
  rw [hchart,List.getElem?_map,List.getElem?_range i.isLt,Option.map_some]
  refine ⟨_,rfl,?_,by simp [rowsAt,scaledAt],?_⟩
  · apply List.ext_getElem (by simp [rowsAt,vectorAt])
    intro j h1 h2
    simp [rowsAt,vectorAt,w,matrix]
  intro j hj
  simp only [rowsAt,scaledAt,List.getElem?_map,List.getElem?_range hj,Option.map_some,coeff_C_mul]
  have hcor : Reads z (correction (obtainTicket d).2.1 (ratios (obtainTicket d) b.val) u i.val)
      (τ i) := by
    have hv := correction_val _ _ hr.2.2.1 (ratio_based hr b hb) u i
    rw [Units.val_div_eq_div_val,map_div₀] at hv
    exact hv
  exact ⟨_,rfl,readMul (natPower_val hcor s) ((hr.2.2.2 i).2 j hj)⟩

/- Reuse the same verified witness search on *any* finite family of free
monomials, including the pivot ratios on a maximal face. Here T = 1. -/
def rebaseTrial (p : FieldCode × List Fr) (n : ℕ) :=
  cert p.1 p.2 1 (decodeW n)
def rebase (p : FieldCode × List Fr) : Part ℕ :=
  Nat.rfind fun n => Part.some (rebaseTrial p n)

theorem rebase_partrec : Partrec rebase := by
  have hf : Computable₂ rebaseTrial := by
    obtain ⟨hd,_,_,_,hc⟩ := cert_prog
    apply toComp₂
    unfold rebaseTrial
    code_proof
  exact Partrec.rfind hf.partrec₂

variable {n : ℕ}

omit [NumberField K] in
theorem expand_words (a : Fin n → Kˣ) (w : Fin r → Fin n → ℤ) (e : Fin r → ℤ) :
    word (fun j => word a (w j)) e = word a (fun i => ∑ j, w j i * e j) := by
  simp only [word,← Finset.prod_zpow,← zpow_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  generalize (Finset.univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.prod_insert hx,Finset.sum_insert hx,zpow_add,ih]

omit [NumberField K] in
theorem no_torsion (a : Fin n → Kˣ) (ha : FreeWords a) (w : Fin r → Fin n → ℤ) :
    Kills (fun i => word a (w i)) 1 := by
  intro e ho
  rw [expand_words] at ho ⊢
  obtain ⟨q,hq,he⟩ := isOfFinOrder_iff_zpow_eq_one.mp ho
  rw [word,← Finset.prod_zpow] at he
  simp only [← zpow_mul] at he
  have he' := ha (fun i => (∑ j, w j i * e j) * q) he
  have hh : (fun i => ∑ j, w j i * e j) = 0 := by
    funext i
    exact (mul_eq_zero.mp (congrFun he' i)).resolve_right hq
  rw [hh]
  simp [word]

omit [NumberField K] in
theorem word_mem (g : Fin r → Kˣ) (G : Subgroup Kˣ) (hg : ∀ i, g i ∈ G)
    (e : Fin r → ℤ) : word g e ∈ G :=
  G.prod_mem fun i _ => G.zpow_mem (hg i) _

theorem rebase_spec (σ : K →+* ℂ) (a : Fin n → Kˣ) (ha : FreeWords a)
    (w : Fin r → Fin n → ℤ) (hc : Isolates c z)
    (h : Based z l σ (fun i => word a (w i)))
    (hD : (minimal c).length = Module.finrank ℚ K + 1) :
    ∃ j ∈ rebase (c,l),
      let u := decodeW j
      let g := fun i => word a (w i)
      let b := lifted g u
      FreeWords b ∧ Based z (generators c l u) σ b ∧
      (∀ i, g i = word b (matrix u.2.2 r u.1 i)) ∧
      ∀ G : Subgroup Kˣ, (∀ i, g i ∈ G) → ∀ t, b t ∈ G := by
  let g := fun i => word a (w i)
  have hex := cert_exists σ g hc h hD 1 Nat.one_pos (no_torsion a ha w)
  have hmin := Nat.find_spec hex
  refine ⟨Nat.find hex,Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr hmin.symm,
    fun hm => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min hex hm)).symm⟩,?_⟩
  obtain ⟨hf,he⟩ := (cert_iff σ g hc h hD _ _).mp hmin
  intro u g' b
  refine ⟨hf,generators_val σ g hc h _,?_,fun G hg t => word_mem g G hg _⟩
  intro i
  exact (pow_one _).symm.trans ((he i).trans (pow_one _))

omit [NumberField K] in
theorem ratio_words (a : Fin n → Kˣ) (w : Fin r → Fin n → ℤ) (p i : Fin r) :
    word a (w i) / word a (w p) = word a (fun j => w i j - w p j) := by
  simp only [word,zpow_sub,Finset.prod_mul_distrib,Finset.prod_inv_distrib,div_eq_mul_inv]

abbrev Charts := List Fr × List (List ℤ × List Fr)
def install (p : Tag × Packed) : Tag × Packed × Charts :=
  let s := readSeed p.1.2
  (p.1,p.2,bif p.1.1 then chart s.1 s.2.2.2 else ([],[]))

theorem install_comp : Computable install := by
  have hs : Computable readSeed :=
    Computable.option_getD Computable.decode (Computable.const default)
  have : Prog readSeed := fromComp hs
  have : Prog chart := fromComp₂ chart_comp
  apply toComp
  unfold install
  dsimp only
  code_proof

theorem installed (d : Datum) (s : ℕ) :
    install (payload (true,Encodable.encode (seed56 d s))) =
      ((true,Encodable.encode (seed56 d s)),pack d,chart d s) := by
  simp only [install,payload,seed_round,Bool.cond_true]
  rfl

def prepared (next : Tag × Packed × Charts →. Job) := one (fun p => next (install p))

theorem prepared_partrec {next : Tag × Packed × Charts →. Job} (h : Partrec next) :
    Partrec (prepared next) := one_partrec (h.comp install_comp)

theorem root_transfer (hl : live d = true) (s m : ℕ)
    (hh : R31Expand56.hit (Encodable.encode (seed56 d s)) m) :
    ∃ (z : ℂ) (β : Fin (obtainTicket d).1.length → ℂ)
      (Q : Fin (obtainTicket d).1.length → ℂ[X])
      (a : Fin (findBasis d).1 → ℚ⟮z⟯ˣ) (τ : Fin (obtainTicket d).1.length → ℂ),
      let w := matrix (findBasis d).2.2 (obtainTicket d).1.length (findBasis d).1
      let A := fun i => imageWord z a (w i)
      Represents d (obtainTicket d) z β Q ∧ m % period56 d = s ∧
      FreeWords a ∧ Based z (chart d s).1 (place z) a ∧ (∀ i, τ i ^ period56 d = 1) ∧
      Set.InjOn A ↑(dominantIndices β) ∧
      ‖expSum (dominantIndices β) (fun i => C (τ i ^ s) * Q i) A m‖ * sep (scale d)^m ≤ 1 := by
  rw [R31Expand56.hit,seed_round,seed56] at hh
  obtain ⟨hm,z,β,Q,b,hr,hp,hb,he⟩ := hh
  obtain ⟨hf,ha,_,ht,hi,_,hw⟩ := chart_spec hl hr b hb hp s
  refine ⟨z,β,Q,lifted (phaseUnit hr b hb) (findBasis d),_,hr,hm,hf,ha,ht,hi,?_⟩
  rw [hw m hm]
  exact he

/- Only selected, tagged seeds are admitted here. In particular a valid
but nonselected presentation cannot be confused with the computed chart. -/
def reachableTag (child : ℕ → Prop) (p : Tag) :=
  if p.1 then ∃ d s, live d = true ∧ s < period56 d ∧
    p.2 = Encodable.encode (seed56 d s) else child p.2

theorem prepared_splice {next : Tag × Packed × Charts →. Job} (hn : Partrec next)
    (child : ℕ → Prop) (late : ℕ → ℕ → Prop) (height : Tag → ℕ × ℕ)
    (ok : ∀ s, reachableTag child s → ∃ j ∈ next (install (payload s)),
      let w := Ready.run (planOf j)
      (∀ y ∈ w.2, child y ∧ Drop (height (false,y)) (height s)) ∧
      ∀ m, w.1 ≤ m → event late s m → ∃ y ∈ w.2, late y m) :
    ∃ B : Datum → ℕ, Computable B ∧
      (∀ d, B d ∈ PFun.fix (walkStep (prepared next)) (beginWork first d)) ∧
      ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false := by
  apply cutoff (prepared_partrec hn) first_comp (fun i => reachableTag child (untag i))
    (fun i => event late (untag i)) (fun i => height (untag i))
  · intro d hd i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    rw [(tags r 0).1]
    rw [R31Expand56.roots,hd,Bool.cond_true] at hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact ⟨d,s,hd,List.mem_range.mp hs,rfl⟩
  · intro d hd m hm ht
    obtain ⟨r,hr,h⟩ := R31Expand56.coverage d hd m hm ht
    refine ⟨seedTag r,List.mem_map_of_mem hr,?_⟩
    rw [(tags r 0).1]
    exact h
  · intro i hi
    obtain ⟨j,hj,guard,cover⟩ := ok _ hi
    refine ⟨finish j,Part.mem_map finish hj,?_,?_⟩
    · intro z hz
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
      rw [(tags 0 r).2.1]
      exact guard r hr
    · intro m hm he
      obtain ⟨r,hr,hh⟩ := cover m hm he
      refine ⟨childTag r,List.mem_map_of_mem hr,?_⟩
      rw [(tags 0 r).2.1]
      exact hh

end R31Relations57
