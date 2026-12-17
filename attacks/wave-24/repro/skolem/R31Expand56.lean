import R31Effective

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 1500
noncomputable section
namespace R31Expand56

open Row31 Row31.Ladder Row31.Phase Row31.Phase.Encode Row31.Hermite Row31.Machine
open R31Effective Polynomial IntermediateField Filter
open SkolemPositivity.Arithmetic.Roth.Positivity SkolemPositivity.Arithmetic.Roth.Subspace
open scoped nonZeroDivisors

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {d : Datum}

/-- Project coefficients linearly. Match against the original presentation even if
some projected polynomials would have been zero. -/
theorem coeffField (h : Presented d β Q) (K : IntermediateField ℚ ℂ)
    (hb : ∀ i, β i ∈ K) : ∀ i j, (Q i).coeff j ∈ K := by
  let f := Algebra.linearMap K ℂ
  have hf : Function.Injective f := (algebraMap K ℂ).injective
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let π := f.comp g
  have fix (x : K) : π (x : ℂ) = (x : ℂ) :=
    congrArg f (LinearMap.congr_fun hg x)
  have pull (x y : ℂ) (hy : y ∈ K) : π (x*y) = π x * y := by
    let a : K := ⟨y,hy⟩
    rw [mul_comm, mul_comm (π x)]
    exact π.map_smul a x
  let R := fun i => ∑ j ∈ Finset.range ((Q i).natDegree+1), C (π ((Q i).coeff j)) * X^j
  have ev (i : Fin s) (n : ℕ) : (R i).eval (n : ℂ) = π ((Q i).eval (n : ℂ)) := by
    rw [eval_eq_sum_range (p := Q i),map_sum]
    simp only [R,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact Finset.sum_congr rfl (fun j _ => (pull _ _ (K.pow_mem (K.natCast_mem n) j)).symm)
  obtain ⟨k,H,a,u,r,hu,hr,hd,hc,hs⟩ := h
  have he : ∑ i, term (β i) (Q i) = ∑ i, term (β i) (R i) := by
    funext n
    simp only [Finset.sum_apply,term,ev]
    have eqn := hc.2.2.2 n
    unfold expPolySum at eqn
    rw [← eqn]
    have hi (z : ℤ) : π (z : ℂ) = z := by simpa using fix (z : K)
    rw [← hi (u _),eqn,map_sum]
    exact Finset.sum_congr rfl fun i _ => pull _ _ (K.pow_mem (hb i) n)
  intro i j
  obtain ⟨l,hl,heq⟩ := match_term hc.1 hc.1 he i (hc.2.1 i) (hc.2.2.1 i)
  rw [heq,show l = i from (hc.1 hl).symm]
  simp only [R,finsetSum_coeff,coeff_C_mul_X_pow]
  apply K.sum_mem
  intro b _
  split
  · exact (g _).property
  · exact K.zero_mem

/-- The field is obtained from the fixed recurrence, not supplied as an input. -/
theorem commonField (h : Presented d β Q) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ (∀ i, β i ∈ K) ∧
      ∀ i j, (Q i).coeff j ∈ K := by
  have h' := h
  obtain ⟨k,H,a,u,r,hu,hr,hd,hc,hs⟩ := h'
  let p := recurrenceCharPoly a
  let K := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  let _ : p.IsSplittingField ℚ K :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hp : p ≠ 0 := fun he => hu.2.1 (by change p.coeff 0 = 0; rw [he,coeff_zero])
  have hb (i : Fin s) : β i ∈ K := by
    obtain ⟨z,hz,hzi⟩ := lift_base hu hc i
    rw [← hzi]
    have hzK : z ∈ K := IntermediateField.mem_adjoin_of_mem ℚ ((mem_rootSet_of_ne hp).mpr hz)
    exact K.pow_mem hzK (skolemPeriod k)
  exact ⟨K,Polynomial.IsSplittingField.finiteDimensional K p,hb,coeffField h K hb⟩

abbrev IP := List (ℕ × ℤ)
abbrev Fr := IP × IP
def valP (l : IP) (z : ℂ) := (l.map fun t => (t.2 : ℂ) * z^t.1).sum
def outP (l : IP) : ℤ[X] := (l.map fun t => C t.2 * X^t.1).sum
def saveP (p : ℤ[X]) : IP := (List.range (p.natDegree+1)).map fun j => (j,p.coeff j)

theorem readP (l : IP) (z : ℂ) : valP l z = aeval z (outP l) := by
  simp [valP,outP,map_list_sum,List.map_map,Function.comp_def]

theorem roundP (p : ℤ[X]) (z : ℂ) : valP (saveP p) z = aeval z p := by
  rw [aeval_eq_sum_range]
  simp only [saveP,valP,List.map_map,Function.comp_def,Algebra.smul_def,algebraMap_int_eq]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rfl

theorem clearDen (p : ℚ[X]) (z : ℂ) :
    ∃ r : ℤ[X], ∃ b : ℤ, b ≠ 0 ∧ aeval z r = (b : ℂ) * aeval z p := by
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p,b,mem_nonZeroDivisors_iff_ne_zero.mp hb,?_⟩
  have eq := congrArg (aeval z) he
  rw [aeval_map_algebraMap] at eq
  simpa only [zsmul_eq_mul,map_mul,map_intCast] using eq

def Reads (z : ℂ) (r : Fr) (x : ℂ) : Prop :=
  valP r.2 z ≠ 0 ∧ valP r.1 z = x * valP r.2 z

theorem writeFr (K : IntermediateField ℚ ℂ) (a : K) (ha : ℚ⟮a⟯ = ⊤)
    {x : ℂ} (hx : x ∈ K) : ∃ r : Fr, Reads a r x := by
  by_cases hz : x = 0
  · exact ⟨([],[(0,1)]),by simp [Reads,valP,hz]⟩
  let y : K := ⟨x,hx⟩
  obtain ⟨p,q,he⟩ := (mem_adjoin_simple_iff ℚ y).mp (by rw [ha]; trivial)
  have ex : x = aeval (K.val a) p / aeval (K.val a) q := by
    rw [aeval_algHom_apply,aeval_algHom_apply,← map_div₀,← he]; rfl
  have hn : aeval (K.val a) q ≠ 0 := fun h => hz (by rw [ex,h,div_zero])
  obtain ⟨r,b,hb,hr⟩ := clearDen p (K.val a)
  obtain ⟨t,c,hc,ht⟩ := clearDen q (K.val a)
  refine ⟨(saveP (C c*r),saveP (C b*t)),?_⟩
  change Reads (K.val a) _ _
  simp only [Reads,roundP,map_mul,aeval_C,hr,ht]
  constructor
  · exact mul_ne_zero (Int.cast_ne_zero.mpr hb) (mul_ne_zero (Int.cast_ne_zero.mpr hc) hn)
  · rw [ex]
    field_simp
    change (c : ℂ) * b * _ = _ * (b : ℂ) * c
    ring


abbrev Box := ℕ × ℤ × ℤ
def inside (b : Box) (z : ℂ) : Prop :=
  ⌊(b.1 : ℝ)*z.re⌋ = b.2.1 ∧ ⌊(b.1 : ℝ)*z.im⌋ = b.2.2

lemma apart (x y : ℝ) (h : x ≠ y) :
    ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ)*x⌋ ≠ ⌊(n : ℝ)*y⌋ := by
  have aux (a b : ℝ) (hab : a < b) :
      ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ)*a⌋ ≠ ⌊(n : ℝ)*b⌋ := by
    have hp := sub_pos.mpr hab
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/(b-a)))]
      with n hn
    intro he
    have hl := Int.floor_le ((n : ℝ)*a)
    rw [he] at hl
    linarith only [hl,Int.lt_floor_add_one ((n : ℝ)*b),(div_lt_iff₀ hp).mp hn]
  rcases h.lt_or_gt with h' | h'
  · exact aux x y h'
  · exact (aux y x h').mono fun _ ht => Ne.symm ht

abbrev FieldCode := IP × ℕ × Box
def rootAt (c : FieldCode) (z : ℂ) := valP c.1 z = 0 ∧ inside c.2.2 z
def Isolates (c : FieldCode) (z : ℂ) :=
  valP c.1 (c.2.1 : ℂ) ≠ 0 ∧ rootAt c z ∧ ∀ w, rootAt c w → w = z

theorem isolate {z : ℂ} (hz : IsAlgebraic ℤ z) : ∃ c, Isolates c z := by
  obtain ⟨p,hp,hz⟩ := hz
  have finite := p.rootSet_finite ℂ
  have hn : ∃ n : ℕ, aeval (n : ℂ) p ≠ 0 := by
    by_contra! hh
    exact Set.infinite_univ (α := ℕ) ((finite.preimage (Nat.cast_injective.injOn)).subset
      fun i _ => (mem_rootSet_of_ne hp).mpr (hh i))
  obtain ⟨n,hn⟩ := hn
  have hev : ∀ᶠ m : ℕ in atTop, ∀ w ∈ p.rootSet ℂ,
      inside (m,⌊(m : ℝ)*z.re⌋,⌊(m : ℝ)*z.im⌋) w → w = z := by
    rw [eventually_all_finite finite]
    intro w _
    by_cases hr : w.re = z.re
    · by_cases hi : w.im = z.im
      · exact Eventually.of_forall fun _ _ => Complex.ext hr hi
      · exact (apart _ _ hi).mono fun _ he hw => False.elim (he hw.2)
    · exact (apart _ _ hr).mono fun _ he hw => False.elim (he hw.1)
  obtain ⟨m,hm⟩ := hev.exists
  exact ⟨(saveP p,n,m,⌊(m : ℝ)*z.re⌋,⌊(m : ℝ)*z.im⌋),
    by simpa only [roundP] using hn,
    ⟨(roundP _ _).trans hz,rfl,rfl⟩,
    fun w hw => hm w ((mem_rootSet_of_ne hp).mpr ((roundP p w).symm.trans hw.1)) hw.2⟩


def atP (l : IP) (x : Z) : Z :=
  Encode.sum (l.map fun t => mul (real (.lit t.2)) (power x t.1))

def fraction (r : Fr) (z x : Z) :=
  both (nz (atP r.2 z)) (equal (atP r.1 z) (mul x (atP r.2 z)))

def bin (n : ℕ) (a : ℤ) (x : Term) :=
  both (Encode.le (.lit a) (times (number n) x))
    (Encode.lt (times (number n) x) (.lit (a+1)))

def rootTest (c : FieldCode) (z : Z) :=
  both (equal (atP c.1 z) (real (.lit 0)))
    (both (bin c.2.2.1 c.2.2.2.1 z.1) (bin c.2.2.1 c.2.2.2.2 z.2))

def fieldTest (c : FieldCode) :=
  both (nz (atP c.1 (real (number c.2.1))))
    (both (rootTest c (pair 2))
      (universal 2 (implies (rootTest c (pair 0)) (equal (pair 0) (pair 4)))))

variable {v : ℕ → ℝ} {p : Pattern}

lemma atP_spec (l : IP) (x : Z) :
    decode v (atP l x) = valP l (decode v x) := by
  simp [atP,valP,sum_val,List.map_map,Function.comp_def,mul_val,power_val,real_val,Term.val]

lemma fraction_spec (r : Fr) (z x : Z) :
    evalFormula v (fraction r z x) ↔ Reads (decode v z) r (decode v x) := by
  simp only [fraction,Reads,both_spec,nz_spec,equal_spec,mul_val,atP_spec]

lemma bin_spec (n : ℕ) (a : ℤ) (x : Term) :
    evalFormula v (bin n a x) ↔ ⌊(n : ℝ) * x.val v⌋ = a := by
  simp [bin,both_spec,le_spec,lt_spec,number,Term.val,val_times,Int.floor_eq_iff]

lemma rootTest_spec (c : FieldCode) (z : Z) :
    evalFormula v (rootTest c z) ↔ rootAt c (decode v z) := by
  simp only [rootTest,rootAt,both_spec,equal_spec,atP_spec,bin_spec,real_val,Term.val,
    Int.cast_zero,Complex.ofReal_zero,inside]
  rfl

theorem fieldTest_spec (c : FieldCode) :
    evalFormula v (fieldTest c) ↔ Isolates c (decode v (pair 2)) := by
  simp only [fieldTest,Isolates,both_spec,nz_spec,atP_spec,real_val,number,Term.val,
    Int.cast_natCast,Complex.ofReal_natCast,rootTest_spec,universal_spec,implies_spec,equal_spec]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro hall w hw
    let u := pairs 1 (fun _ => w) v
    have h0 : decode u (pair 0) = w := pairs_pair (fun _ => w) v (Nat.zero_lt_one)
    have h2 : ∀ i, u (2+i) = v i := pairs_tail 1 _ v
    rw [← h0,← shift_pair h2 2]
    exact hall u h2 (h0.symm ▸ hw)
  · intro hall u hu hw
    rw [show 4 = 2+2 from rfl,shift_pair hu 2]
    exact hall _ hw

abbrev Table56 := List (Fr × List Fr)
abbrev Ticket := Pattern × FieldCode × Table56

def row (t : Table56) (i : ℕ) : Fr × List Fr := t[i]?.getD (([],[]),[])
def entry (t : Table56) (i j : ℕ) : Fr := (row t i).2[j]?.getD ([],[])

def tableTest (k : ℕ) (pat : Pattern) (t : Table56) : Formula :=
  allOf (idx pat) fun i => both (fraction (row t i).1 (pair 2) (base k 0 i))
    (allOf (List.range k) fun j => fraction (entry t i j) (pair 2) (coeff k 0 pat i j))

def TableOK (k : ℕ) (t : Table56) (z : ℂ) (b : Fin s → ℂ) (q : Fin s → ℂ[X]) :=
  ∀ i : Fin s, Reads z (row t i).1 (b i) ∧ ∀ j < k, Reads z (entry t i j) ((q i).coeff j)

theorem tableTest_spec (f : Frame v d p β Q) (t : Table56) :
    evalFormula v (tableTest d.1.1.length p t) ↔
      TableOK d.1.1.length t (decode v (pair 2)) β Q := by
  rw [tableTest,idx_all f.len]
  simp only [TableOK,both_spec,fraction_spec,f.bases,all_spec,List.mem_range,f.coeffs]

def query (d : Datum) (c : Ticket) :=
  let k := d.1.1.length
  Encode.bind (width k c.1) (both (presentation d c.1)
    (both (fieldTest c.2.1) (tableTest k c.1 c.2.2)))

def verify (d : Datum) (c : Ticket) :=
  let k := d.1.1.length
  (shapes k k).any (fun a => same a c.1) && !(dom c.1).isEmpty && evalBool (query d c)

theorem verify_comp : Computable₂ verify := by
  have : Prog atP := by unfold atP; code_proof
  have : Prog fraction := by unfold fraction; code_proof
  have : Prog bin := by unfold bin; code_proof
  have : Prog rootTest := by unfold rootTest; code_proof
  have : Prog fieldTest := by unfold fieldTest; code_proof
  have : Prog row := by unfold row; code_proof
  have : Prog entry := by unfold entry; code_proof
  have : Prog tableTest := by unfold tableTest; code_proof
  have : Prog query := by unfold query; code_proof
  apply toComp₂
  unfold verify
  code_proof


def Represents (d : Datum) (c : Ticket) (z : ℂ) (b : Fin s → ℂ) (q : Fin s → ℂ[X]) :=
  Presented d b q ∧ c.1 = profile b q ∧ Isolates c.2.1 z ∧ TableOK d.1.1.length c.2.2 z b q

theorem verifies {c : Ticket} : verify d c = true ↔ Shape d.1.1.length c.1 ∧
    ∃ u, (∀ i, u (width d.1.1.length c.1 + i) = 0) ∧
      evalFormula u (presentation d c.1) ∧ evalFormula u (fieldTest c.2.1) ∧
      evalFormula u (tableTest d.1.1.length c.1 c.2.2) := by
  simp only [verify,Bool.and_eq_true,List.any_eq_true,same,decide_eq_true_eq,exists_eq_right,
    shapes_spec,Bool.not_eq_true',List.isEmpty_eq_false_iff,← decide_formula Sym.kernels_proved,
    truth,query,bind_spec,both_spec,Shape]
  have hs := slots_ge c.1
  grind

theorem verify_iff (hg : CheckP5.guard d) (c : Ticket) :
    verify d c = true ↔ ∃ z b q, Represents (s := c.1.length) d c z b q := by
  rw [verifies]
  constructor
  · rintro ⟨hp,u,_,ha,hz,ht⟩
    have a := unpack_spec u d.1.1.length c.1
    have f := make_frame a hp ((checks_iff a).mp ha)
    exact ⟨_,_,_,presented_iff.mpr ⟨hg,f.sample⟩, f.shape, (fieldTest_spec _).mp hz,
      (tableTest_spec f _).mp ht⟩
  · rintro ⟨z,b,q,h,e,hi,ht⟩
    obtain ⟨u,hu,f,hz⟩ := pack (sampled h) z
    rw [e]
    exact ⟨sample_shape f.sample,u,hu,f.presentation,(fieldTest_spec _).mpr (hz.symm ▸ hi),
      (tableTest_spec f _).mpr (hz.symm ▸ ht)⟩

theorem writeTable (h : Presented d β Q) :
    ∃ c z, Represents d c z β Q := by
  obtain ⟨K,hK,hb,hq⟩ := commonField h
  let _ : FiniteDimensional ℚ K := hK
  obtain ⟨a,ha⟩ := Field.exists_primitive_element ℚ K
  have halg : IsAlgebraic ℚ (K.val a) := by
    obtain ⟨p,hp,he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
    exact ⟨p,hp,by rw [aeval_algHom_apply,he,map_zero]⟩
  have hi : IsAlgebraic ℤ (K.val a) := by
    obtain ⟨p,hp,he⟩ := halg
    obtain ⟨b,hb,eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
    refine ⟨_,?_,IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) p he⟩
    intro hz
    rw [hz,Polynomial.map_zero] at eq
    exact (smul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hb) hp) eq.symm
  obtain ⟨c,hc⟩ := isolate hi
  choose b hb' using fun i => writeFr K a ha (hb i)
  choose q hq' using fun i j => writeFr K a ha (hq i j)
  let t : Table56 := List.ofFn fun i => (b i, List.ofFn fun j : Fin d.1.1.length => q i j)
  refine ⟨(profile β Q,c,t),K.val a,h,rfl,hc,fun i => ?_⟩
  change Reads (K.val a) (row t i).1 _ ∧ ∀ j < _, Reads (K.val a) (entry t i j) _
  have er : row t i = (b i, List.ofFn fun j : Fin d.1.1.length => q i j) := by
    simp [row,t,i.isLt]
  rw [er]
  refine ⟨hb' i,fun j hj => ?_⟩
  simp only [entry,er,List.getElem?_ofFn,dite_eq_left hj,Option.getD_some]
  exact hq' i j

theorem complete (h : Presented d β Q) : ∃ c, verify d c = true := by
  obtain ⟨c,z,h',e,hi,ht⟩ := writeTable h
  obtain ⟨v,hv,f,hz⟩ := pack (sampled h') z
  refine ⟨c,verifies.mpr ?_⟩
  rw [e]
  exact ⟨sample_shape f.sample,v,hv,f.presentation,(fieldTest_spec _).mpr (hz.symm ▸ hi),
    (tableTest_spec f _).mpr (hz.symm ▸ ht)⟩

def unpackTicket (n : ℕ) := (Encodable.decode (α := Ticket) n).getD default
def trial56 (d : Datum) (n : ℕ) := bif live d then verify d (unpackTicket n) else true

theorem unpack_comp : Computable unpackTicket :=
  Computable.option_getD Computable.decode (Computable.const default)

theorem trial56_comp : Computable₂ trial56 :=
  Computable.cond (live_comp.comp Computable.fst)
    (verify_comp.comp Computable.fst (unpack_comp.comp Computable.snd)) (Computable.const true)

theorem trial56_total (d : Datum) : ∃ n, trial56 d n = true := by
  cases hl : live d with
  | false => exact ⟨0,by simp [trial56,hl]⟩
  | true =>
    obtain ⟨_,_,_,_,h,_,_⟩ := persistent hl
    obtain ⟨c,hc⟩ := complete h
    exact ⟨Encodable.encode c,by simp [trial56,hl,unpackTicket,hc]⟩

def index (d : Datum) := Nat.find (trial56_total d)
def obtainTicket (d : Datum) := unpackTicket (index d)
theorem index_comp : Computable index := least_comp trial56_comp trial56_total
theorem obtain_comp : Computable obtainTicket := unpack_comp.comp index_comp

theorem extracted (hl : live d = true) :
    ∃ z b q, Represents (s := (obtainTicket d).1.length) d (obtainTicket d) z b q := by
  have hg := (valid_iff d).mp (Bool.and_eq_true _ _ |>.mp hl).1
  apply (verify_iff hg _).mp
  simpa only [trial56,hl,Bool.cond_true,obtainTicket,index] using Nat.find_spec (trial56_total d)

theorem fr_unique {z x y : ℂ} {r : Fr} (a : Reads z r x) (b : Reads z r y) :
    x = y := mul_right_cancel₀ a.1 (a.2.symm.trans b.2)

theorem unique {c : Ticket} {z w : ℂ} {γ : Fin s → ℂ} {R : Fin s → ℂ[X]}
    (a : Represents d c z β Q) (b : Represents d c w γ R) :
    z = w ∧ β = γ ∧ Q = R := by
  have he := a.2.2.1.2.2 _ b.2.2.1.2.1
  subst w
  have ha := a.2.2.2
  have hb := b.2.2.2
  refine ⟨rfl,funext fun i => fr_unique (ha i).1 (hb i).1,funext fun i => ?_⟩
  ext j
  by_cases hj : j < d.1.1.length
  · exact fr_unique ((ha i).2 j hj) ((hb i).2 j hj)
  have bd {q : Fin s → ℂ[X]} {g : Fin s → ℂ} (h : Presented d g q) :
      (q i).coeff j = 0 := by
    have hle := (Finset.single_le_sum (f := fun k => (q k).natDegree+1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (sampled h).2.2.2.2.1
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  exact (bd a.1).trans (bd b.1).symm


/-- Both alternatives, including the actual subdominant witness. -/
def Risk (b : Fin s → ℂ) (q : Fin s → ℂ[X]) (k m : ℕ) : Prop :=
  dominantPart b q m m = 0 ∨
    ∃ i ∈ subIndices b, |dominantPart b q m m| ≤ (‖b i‖ * sep k)^m

theorem exactThreat (h : Presented d β Q) (k m : ℕ) :
    test d (k,m) = true ↔ Risk β Q k m := by
  rw [test_iff]
  refine ⟨?_,fun hv => ⟨_,_,_,h,hv⟩⟩
  rintro ⟨_,γ,R,g,hv⟩
  obtain ⟨e,he⟩ := same_form h g
  unfold Risk
  rw [part_eq h g]
  rcases hv with h0 | ⟨j,hj,hsmall⟩
  · exact .inl h0
  obtain ⟨i,rfl⟩ := e.surjective j
  right
  refine ⟨i,?_,by rw [(he i).1]; exact hsmall⟩
  simpa only [subIndices,dominantIndices,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,
    (he i).1,same_radius h g] using hj

theorem atScale (h : Presented d β Q) {b : Fin s} (hb : b ∈ dominantIndices β)
    {m : ℕ} (hm : floorCost d < m) (ht : test d (scale d,m) = true) :
    Risk β Q (scale d) m ∧ (∀ i, (Q i).eval (m : ℂ) ≠ 0) ∧
    ‖expSum (dominantIndices β) Q (phases β b) m‖ * sep (scale d)^m ≤ 1 := by
  have hrisk := (exactThreat h _ _).mp ht
  have hx := (max_lt_iff.mp (max_lt_iff.mp hm).2)
  refine ⟨hrisk,fun i => ?_,?_⟩
  · simpa only [Complex.ofReal_natCast] using after_regular h (Nat.cast_le.mpr hx.2.le) i
  have hs := (Threat.narrow (d := d) (k := scale d) (m := m)
    ⟨_,_,_,h,hrisk⟩ le_rfl hx.1).1.1
  obtain ⟨_,_,_,_,g,hg⟩ := hs
  rw [← part_eq h g,← same_radius h g,norm_identity h hb,div_pow] at hg
  have hp := pow_pos (rho_pos (sampled h).1 (sampled h).2.2.1) m
  rw [le_div_iff₀ (pow_pos (sep_pos _) _),mul_right_comm] at hg
  simpa only [form,powers,Complex.ofReal_natCast,expSum] using
    le_of_mul_le_mul_right (hg.trans (one_mul _).symm.le) hp

def period56 (d : Datum) := skolemPeriod d.1.1.length.factorial
theorem period_comp : Computable period56 :=
  Row31List.skolemPeriod_computable.comp (Row31List.primrec_factorial.to_comp.comp
    (Computable.list_length.comp (Computable.fst.comp Computable.fst)))
theorem period_pos (d : Datum) : 0 < period56 d := Nat.factorial_pos _

/-- An order bound for *all* torsion corrections in the original splitting field,
including relations of length greater than two. -/
theorem clearsTorsion (h : Presented d β Q) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ (∀ i, β i ∈ K) ∧
      (∀ i j, (Q i).coeff j ∈ K) ∧ ∀ x ∈ K, IsOfFinOrder x → x ^ period56 d = 1 := by
  have h' := h
  obtain ⟨k,H,a,u,r,hu,hr,hd,hc,hs⟩ := h'
  let p := recurrenceCharPoly a
  let K := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  let _ : p.IsSplittingField ℚ K :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let _ : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K p
  have hp : p ≠ 0 := fun he => hu.2.1 (by change p.coeff 0 = 0; rw [he,coeff_zero])
  have hb (i : Fin s) : β i ∈ K := by
    obtain ⟨z,hz,hzi⟩ := lift_base hu hc i
    rw [← hzi]
    have hzK : z ∈ K := IntermediateField.mem_adjoin_of_mem ℚ ((mem_rootSet_of_ne hp).mpr hz)
    exact K.pow_mem hzK (skolemPeriod k)
  refine ⟨K,inferInstance,hb,coeffField h K hb,?_⟩
  intro x hx ht
  have hk : Module.finrank ℚ K ≤ k.factorial := by
    rw [(Polynomial.IsSplittingField.algEquiv K p).toLinearEquiv.finrank_eq]
    exact (splitting_degree p).trans (Nat.factorial_le (recurrence_degree a))
  let inc := IntermediateField.inclusion (adjoin_simple_le_iff.mpr hx)
  have hi : Module.finrank ℚ ℚ⟮x⟯ ≤ Module.finrank ℚ K :=
    LinearMap.finrank_le_finrank_of_injective (f := inc.toLinearMap) inc.injective
  let _ : NeZero (orderOf x) := ⟨ht.orderOf_pos.ne'⟩
  have hm := (IsPrimitiveRoot.orderOf x).minpoly_eq_cyclotomic_of_irreducible
    (cyclotomic.irreducible_rat ht.orderOf_pos)
  have hx' : IsIntegral ℚ x :=
    ⟨cyclotomic (orderOf x) ℚ,cyclotomic.monic _ _,by rw [hm]; exact minpoly.aeval ℚ x⟩
  rw [adjoin.finrank hx',← hm,natDegree_cyclotomic] at hi
  have hdv := twice_order (k := k.factorial) ht.orderOf_pos
    ((hi.trans hk).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)))
  have he : period56 d = skolemPeriod k.factorial := by rw [period56,hd,dataOf,List.length_ofFn]
  rw [he]
  exact orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (dvd_mul_left _ 2) hdv)

theorem twist {T r m : ℕ} (hr : m % T = r)
    (I : Finset (Fin s)) (a τ : Fin s → ℂ)
    (ht : ∀ i ∈ I, τ i ^ T = 1) (b : Fin s)
    (he : ∀ i ∈ I, phases β b i = τ i * a i) :
    expSum I (fun i => C (τ i ^ r) * Q i) a m = expSum I Q (phases β b) m := by
  apply Finset.sum_congr rfl
  intro i hi
  have hp : τ i ^ m = τ i ^ r := by
    calc
      _ = τ i ^ (m % T + T*(m/T)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,ht i hi,hr,one_pow,mul_one]
  rw [he i hi,mul_pow,hp,eval_mul,eval_C]
  ring

theorem distinctAfter {T : ℕ} (hT : 0 < T) (h : Presented d β Q)
    (a τ : Fin s → ℂ) (ht : ∀ i ∈ dominantIndices β, τ i ^ T = 1) (b : Fin s)
    (he : ∀ i ∈ dominantIndices β, phases β b i = τ i * a i) :
    Set.InjOn a ↑(dominantIndices β) := by
  intro i hi j hj eq
  have hpow : phases β b i ^ T = phases β b j ^ T := by
    rw [he i hi,he j hj,mul_pow,mul_pow,ht i hi,ht j hj,eq]
  change i ∈ dominantIndices β at hi
  change j ∈ dominantIndices β at hj
  simp only [phases,ite_eq_left hi,ite_eq_left hj,div_pow] at hpow
  have hbase := (div_left_inj' (pow_ne_zero T ((sampled h).2.2.1 b))).mp hpow
  obtain ⟨_,_,_,_,_,hu,_,_,hf,_⟩ := h
  exact power_injective hu hf hT hbase


abbrev Seed56 := Datum × Ticket × ℕ × ℕ
def pivot (p : Pattern) := (dom p)[0]?.getD 0
def seed56 (d : Datum) (r : ℕ) : Seed56 :=
  (d,obtainTicket d,pivot (obtainTicket d).1,r)
def readSeed (n : ℕ) := (Encodable.decode (α := Seed56) n).getD default

def roots (d : Datum) : List ℕ :=
  bif live d then (List.range (period56 d)).map (fun r => Encodable.encode (seed56 d r))
  else []

theorem roots_comp : Computable roots := by
  have : Prog live := fromComp live_comp
  have : Prog obtainTicket := fromComp obtain_comp
  have : Prog period56 := fromComp period_comp
  have : Prog pivot := by unfold pivot; code_proof
  have : Prog seed56 := by unfold seed56; code_proof
  have : Prog (@Encodable.encode Seed56 _) := fromComp Computable.encode
  apply toComp
  unfold roots
  code_proof

def valid (n : ℕ) : Prop :=
  let a := readSeed n
  n = Encodable.encode a ∧ live a.1 = true ∧ verify a.1 a.2.1 = true ∧
    a.2.2.1 ∈ dom a.2.1.1 ∧ a.2.2.2 < period56 a.1

def hit (n m : ℕ) : Prop :=
  let a := readSeed n
  m % period56 a.1 = a.2.2.2 ∧
  ∃ (z : ℂ) (γ : Fin a.2.1.1.length → ℂ) (R : Fin a.2.1.1.length → ℂ[X])
      (b : Fin a.2.1.1.length),
    Represents a.1 a.2.1 z γ R ∧ b.val = a.2.2.1 ∧ b ∈ dominantIndices γ ∧
    ‖expSum (dominantIndices γ) R (phases γ b) m‖ * sep (scale a.1)^m ≤ 1

theorem selectedValid (hl : live d = true) : verify d (obtainTicket d) = true := by
  simpa only [trial56,hl,Bool.cond_true,obtainTicket,index] using Nat.find_spec (trial56_total d)

theorem pivot_mem {pat : Pattern} (h : dom pat ≠ []) : pivot pat ∈ dom pat := by
  unfold pivot
  cases he : dom pat with
  | nil => exact (h he).elim
  | cons a l => simp

theorem seed_round (a : Seed56) : readSeed (Encodable.encode a) = a := by
  simp only [readSeed,Encodable.encodek,Option.getD_some]

theorem roots_valid (d : Datum) (hl : live d = true) :
    ∀ n ∈ roots d, valid n := by
  intro n hn
  rw [roots,hl,Bool.cond_true] at hn
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  have hv := selectedValid hl
  rw [valid,seed_round]
  exact ⟨rfl,hl,hv,pivot_mem (verifies.mp hv).1.2,List.mem_range.mp hr⟩

set_option maxHeartbeats 250000 in
theorem coverage (d : Datum) (hl : live d = true) (m : ℕ) (hm : floorCost d < m)
    (ht : test d (scale d,m) = true) : ∃ n ∈ roots d, hit n m := by
  let r := m % period56 d
  refine ⟨Encodable.encode (seed56 d r),?_,?_⟩
  · rw [roots,hl,Bool.cond_true]
    exact List.mem_map_of_mem (List.mem_range.mpr (Nat.mod_lt m (period_pos d)))
  obtain ⟨z,γ,R,h⟩ := extracted hl
  have hp := pivot_mem (verifies.mp (selectedValid hl)).1.2
  let b : Fin (obtainTicket d).1.length := ⟨_,dom_bound hp⟩
  have hb : b ∈ dominantIndices γ := by
    apply (profile_dom γ R b).mp
    rw [← h.2.1]
    exact hp
  rw [hit,seed_round]
  exact ⟨rfl,z,γ,R,b,h,rfl,hb,(atScale h.1 hb hm ht).2.2⟩

theorem emptyJunk (d : Datum) (hl : live d = false) (e : ℕ →. Work) :
    index d = 0 ∧ roots d = [] ∧ floorCost d ∈ PFun.fix (walkStep e) (beginWork roots d) := by
  refine ⟨Nat.eq_zero_of_le_zero (Nat.find_min' (trial56_total d) ?_),by simp [roots,hl],
    R31Effective.junk roots d hl e⟩
  simp [trial56,hl]

theorem uniform :
    Computable obtainTicket ∧ Computable roots ∧
    (∀ d, live d = false → roots d = []) ∧
    (∀ d, live d = true → ∃! x : ℂ × (Fin (obtainTicket d).1.length → ℂ) ×
        (Fin (obtainTicket d).1.length → ℂ[X]),
      Represents d (obtainTicket d) x.1 x.2.1 x.2.2) ∧
    (∀ d, live d = true → ∀ n ∈ roots d, valid n) ∧
    (∀ d, live d = true → ∀ m, floorCost d < m → test d (scale d,m) = true →
      ∃ n ∈ roots d, hit n m) := by
  refine ⟨obtain_comp,roots_comp,fun d hl => by simp [roots,hl],?_,roots_valid,coverage⟩
  intro d hl
  obtain ⟨z,γ,R,h⟩ := extracted hl
  refine ⟨(z,γ,R),h,?_⟩
  rintro ⟨w,η,T⟩ hw
  obtain ⟨hz,hb,hq⟩ := unique hw h
  exact Prod.ext hz (Prod.ext hb hq)

theorem moving (M : ℕ) : roots (Moving.datum M) ≠ [] ∧
    test (Moving.datum M) (M,M) = true ∧
    ∀ k, (∀ m, k < m → test (Moving.datum M) (k,m) = false) ↔ M ≤ k := by
  obtain ⟨hl,ht,hk⟩ := movingSharp M
  exact ⟨by simp [roots,hl,(period_pos _).ne'],ht,hk⟩

theorem control : roots Frozen.bad = [] ∧ roots Frozen.good ≠ [] ∧
    test Frozen.good (1,1) = true ∧ ∀ m, 1 < m → test Frozen.good (1,m) = false := by
  have hl := Bool.eq_false_iff.mpr (show live Frozen.bad ≠ true from Frozen.excluded)
  exact ⟨by simp [roots,hl],(moving 1).1,Frozen.boundary.1,Frozen.boundary.2.1⟩


/- Post-answer arithmetic. Only the local geometric inequality is abstract. -/

def slow (k : ℕ) := 7*(k+1)
def cost (k D N Δ C₀ other : ℕ) :=
  max other (max N (max (tailPrice 0 (2,slow k))
    (charge (D*(slow k+2)) 1 (3*N+Δ+C₀) + 1)))

def triple (p : ℕ × ℕ × ℕ) := charge p.1 p.2.1 p.2.2

theorem cost_prog : Prog cost := by
  have : Prog slow := by unfold slow; code_proof
  have : Prog tailPrice := fromComp₂ price_comp
  have : Prog charge := by
    have : Prog triple := fromComp charge_comp
    change Prog (fun r e l => triple (r,e,l))
    code_proof
  have hh : Prog (fun (k D N Δ C₀ other : ℕ) =>
    max other (max N (max (tailPrice 0 (2,slow k))
      (charge (D*(slow k+2)) 1 (3*N+Δ+C₀)+1)))) := by code_proof
  exact hh

variable {K : Type} [Field K] (v₀ : AbsoluteValue K ℝ)

theorem smallShift {m k N n : ℕ} {c : K} (hc : v₀ c * (4 : ℝ)^m ≤ 1)
    (hn : n ≤ N) (hm : N ≤ m) : v₀ c * (n : ℝ) * sep k ^ m ≤ 1 := by
  have h2 : sep k ≤ 2 := (sep_anti (Nat.zero_le k)).trans (by norm_num [sep])
  have hle : (n : ℝ) ≤ 2^m := by exact_mod_cast ((hn.trans hm).trans Nat.lt_two_pow_self.le)
  rw [mul_assoc]
  apply le_trans _ hc
  apply mul_le_mul_of_nonneg_left _ (v₀.nonneg c)
  have ht := mul_le_mul hle (pow_le_pow_left₀ (sep_pos k).le h2 m)
    (pow_nonneg (sep_pos k).le m) (by positivity)
  rwa [← mul_pow,show (2 : ℝ)*2 = 4 by norm_num] at ht

/-- Geometric input in separated height and contact form. The shared finite
contribution A excludes the target even when the latter is finite. -/
def LocalBill (D q N Δ C₀ m : ℕ) (gainLog : ℝ) : Prop :=
  ∃ A kd count err ε : ℝ,
    A + gainLog / D ≤ kd ∧ count ≤ A + Real.log m + Real.log N ∧
    ε * err ≤ (m : ℝ) / (4 * (D*(q+2 : ℝ))) + Real.log N ∧
    kd ≤ count + Δ + ε*err + C₀

theorem rejectGain {D k N Δ C₀ other m : ℕ} (hD : 0 < D)
    (hm : cost k D N Δ C₀ other ≤ m) {y : ℝ} (hy : sep (slow k)^m < y)
    (bill : LocalBill D (slow k) N Δ C₀ m (Real.log y)) (hN : 0 < N) : False := by
  let R := D*(slow k+2)
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hcharge : charge R 1 (3*N+Δ+C₀) < m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hR : (R : ℝ) = D*((slow k : ℝ)+2) := by simp [R]
  have hbudget := budget (show 0 < R from Nat.mul_pos hD (by omega)) hcharge
  have hlog := Real.log_lt_log (pow_pos (sep_pos _) _) hy
  rw [Real.log_pow] at hlog
  have hgain : (m : ℝ)/R < Real.log y / D := by
    rw [hR,mul_comm (D : ℝ),← div_div]
    apply div_lt_div_of_pos_right _ hd
    convert lt_of_le_of_lt (mul_le_mul_of_nonneg_left (logRate (slow k))
      (Nat.cast_nonneg (α := ℝ) m)) hlog using 1
    ring
  obtain ⟨A,kd,cnt,err,ε,hlo,hct,he,hu⟩ := bill
  have hn := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) by exact_mod_cast hN)
  rw [← hR] at he
  push_cast at hbudget
  linarith only [hbudget,hgain,hlo,hct,he,hu,hn,Nat.cast_nonneg (α := ℝ) N]

/-- H can be the zero polynomial *after* substitution. N was bounded before
specialization. Every i is charged with the same C and the same price. -/
theorem fork [CharZero K] {k D N Δ C₀ other m : ℕ}
    (hD : 0 < D) (hm : cost k D N Δ C₀ other ≤ m)
    (H : K[X]) (hn : H.natDegree + 2 ≤ N) (f z c : K) (hc : c ≠ 0)
    (ht : v₀ c * (4:ℝ)^m ≤ 1)
    (geo : ∀ i : ℕ, 1 ≤ i → i ≤ N → H.eval (c*i) ≠ 0 → f+c*i ≠ 0 →
      LocalBill D (slow k) N Δ C₀ m (Real.log (v₀ (z/(f+c*i)))))
    (hf : v₀ f * sep k ^ m ≤ 1) :
    v₀ z * sep (slow k) ^ m ≤ 1 ∨ H = 0 := by
  by_cases hH : H = 0
  · exact .inr hH
  have ht' := (max_le_iff.mp (max_le_iff.mp hm).2)
  rcases alternative v₀ H hH hc hf (smallShift v₀ ht hn ht'.1)
      (max_le_iff.mp ht'.2).1 (z := z) with hz | ⟨i,hi,hi',he,hg,hy⟩
  · exact .inl hz
  exact (rejectGain hD hm hy (geo i hi (hi'.trans hn) he hg) (by omega)).elim

/-- A formal coefficient is selected independently of the future specialization. -/
def specialize (L : List (ℕ × K)) : K[X] :=
  (L.map (fun u => C u.2 * X^u.1)).sum

theorem combined (L : List (ℕ × K)) (j : ℕ) :
    (specialize L).coeff j = ((L.filter (fun u => u.1 == j)).map Prod.snd).sum := by
  induction L with
  | nil => simp [specialize]
  | cons a l ih =>
    rw [show specialize (a::l) = C a.2 * X^a.1 + specialize l from rfl,coeff_add,ih,
      coeff_C_mul_X_pow]
    by_cases h : j = a.1
    · simp [h]
    · simp [h,Ne.symm h]

theorem pickFormal {A : Type} [CommRing A] (H : A[X]) (hH : H ≠ 0) :
    H.coeff H.natDegree ≠ 0 ∧ ∀ σ : A →+* K, H.map σ = 0 → σ (H.coeff H.natDegree) = 0 := by
  refine ⟨leadingCoeff_ne_zero.mpr hH,fun σ h => ?_⟩
  rw [← coeff_map,h,coeff_zero]


section Minor
variable {W : Type} {r : ℕ}
def minor (V : W → AbsoluteValue K ℝ) (w : Fin r → W) (a : Fin r → Kˣ) :
    Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => Real.log (V (w i) (a j : K))

theorem separateLog {V : W → AbsoluteValue K ℝ} {w : Fin r → W} {a : Fin r → Kˣ}
    (h : (minor V w a).det ≠ 0) (e : Fin r → ℤ)
    (he : ∀ i, V (w i) ((∏ j, a j ^ e j : Kˣ) : K) = 1) :
    e = 0 := by
  have inj := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have hv : (fun j => (e j : ℝ)) = 0 := by
    apply inj
    rw [Matrix.mulVec_zero]
    funext i
    have eq := he i
    change V (w i) (Units.coeHom K (∏ j, a j ^ e j)) = 1 at eq
    rw [map_prod,map_prod] at eq
    have hn (j : Fin r) (_ : j ∈ Finset.univ) :
        V (w i) (Units.coeHom K (a j ^ e j)) ≠ 0 :=
      ((V (w i)).pos (a j ^ e j).ne_zero).ne'
    have HH := Real.log_prod hn
    rw [eq,Real.log_one] at HH
    change ∑ j, Real.log (V (w i) (a j : K)) * (e j : ℝ) = 0
    rw [HH]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = Real.log (V (w i) ((a j ^ e j : Kˣ) : K))
    rw [Units.val_zpow_eq_zpow_val,map_zpow₀,Real.log_zpow,mul_comm]
  funext j
  exact Int.cast_eq_zero.mp (congrFun hv j : (e j : ℝ) = 0)

theorem detectLog {V : W → AbsoluteValue K ℝ} {w : Fin r → W} {a : Fin r → Kˣ}
    (h : (minor V w a).det ≠ 0) (S : Finset W) (hw : ∀ i, w i ∈ S)
    (G : Subgroup Kˣ) (hg : ∀ x ∈ G, ∃ e : Fin r → ℤ, x = ∏ j, a j ^ e j) :
    Detect V S G := by
  intro x hx hh
  obtain ⟨e,rfl⟩ := hg x hx
  have he := separateLog h e fun i => hh _ (hw i)
  simp [he]
end Minor

/- A priced node uses finite place labels, support labels, k and a serialized
algebraic payload. An Euler child records its parent and the entire weight list
as a delayed coefficient multiplication. The face carries a new ratio table. -/
namespace Ready
abbrev Node := List ℕ × List ℕ × ℕ × ℕ
abbrev Fac := ℕ × List ℕ × ℕ × ℕ
abbrev Bill := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Reply := Node × List ℤ × Bill × List Fac
abbrev Plan := Bool × ℕ × Reply

def rank (x : Node) := (x.1.toFinset.card,x.2.1.toFinset.card)
def weight (e : List ℤ) (i : ℕ) := e[i]?.getD 0
def keep (e : List ℤ) (i : ℕ) := !(weight e i == 0)
def diff (x : Node) (e : List ℤ) : Node :=
  (x.1,x.2.1.filter (keep e),slow x.2.2.1,
    Encodable.encode (true,Encodable.encode x,Encodable.encode e))
def restrict (x : Node) (f : Fac) : Node :=
  (x.1.filter (fun j => !(j == f.1)),f.2.1,f.2.2.1,
    Encodable.encode (false,Encodable.encode x,f.2.2.2))
def pay (x : Node) (b : Bill) :=
  cost x.2.2.1 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2
def next (r : Reply) : Work :=
  (pay r.1 r.2.2.1, Encodable.encode (diff r.1 r.2.1) ::
    (r.2.2.2.map fun f => Encodable.encode (restrict r.1 f)))
def run (p : Plan) : Work := bif p.1 then (p.2.1,[]) else next p.2.2
def parse (n : ℕ) := (Encodable.decode (α := Plan) n).getD default
def expand : ℕ →. Work := fun n => Part.some (run (parse n))

theorem run_comp : Computable run := by
  have : Prog (@Encodable.encode Node _) := fromComp Computable.encode
  have : Prog (@Encodable.encode (List ℤ) _) := fromComp Computable.encode
  have : Prog (@Encodable.encode (Bool × ℕ × ℕ) _) := fromComp Computable.encode
  have : Prog weight := by unfold weight; code_proof
  have : Prog keep := by unfold keep; code_proof
  have : Prog slow := by unfold slow; code_proof
  have : Prog diff := by unfold diff; code_proof
  have : Prog restrict := by unfold restrict; code_proof
  have : Prog cost := cost_prog
  have : Prog pay := by unfold pay; code_proof
  have : Prog next := by unfold next; code_proof
  apply toComp
  unfold run
  code_proof

theorem expand_partrec : Partrec expand :=
  (run_comp.comp (show Computable parse from
    Computable.option_getD Computable.decode (Computable.const default))).partrec

theorem parsed (p : Plan) : run p ∈ expand (Encodable.encode p) := by
  simp [expand,parse]

theorem leaf (r : Reply) (m : ℕ) :
    (m,([] : List ℕ)) ∈ expand (Encodable.encode (true,m,r)) :=
  parsed (true,m,r)

theorem support (x : Node) (e : List ℤ) :
    (diff x e).2.1.toFinset = x.2.1.toFinset.filter (fun i => weight e i ≠ 0) := by
  ext i
  simp [diff,keep]

theorem erase (x : Node) (f : Fac) :
    (restrict x f).1.toFinset = x.1.toFinset.erase f.1 := by
  ext i
  simp [restrict,and_comm]

theorem down (x : Node) (e : List ℤ) {i : ℕ} (hi : i ∈ x.2.1) (hz : weight e i = 0)
    (l : List Fac) (hl : ∀ f ∈ l, f.1 ∈ x.1) (b : Bill) :
    ∀ j ∈ (next (x,e,b,l)).2, ∃ y, j = Encodable.encode y ∧ Drop (rank y) (rank x) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · refine ⟨diff x e,rfl,Prod.Lex.right _ ?_⟩
    rw [support]
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _,fun sub =>
      (Finset.mem_filter.mp (sub (List.mem_toFinset.mpr hi))).2 hz⟩
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hj
  refine ⟨restrict x f,rfl,Prod.Lex.left _ _ ?_⟩
  rw [erase]
  exact Finset.card_erase_lt_of_mem (List.mem_toFinset.mpr (hl f hf))


variable (x : Node) (e : List ℤ)
def weighted (p : ℕ → K[X]) (i : ℕ) := C (weight e i : K) * p i

theorem eulerStep [CharZero K] (p : ℕ → K[X]) (a : ℕ → K)
    {i j : ℕ} (hi : i ∈ x.2.1) (hj : j ∈ x.2.1)
    (hz : weight e i = 0) (hn : weight e j ≠ 0)
    (hp : ∀ t ∈ x.2.1.toFinset, p t ≠ 0) :
    (diff x e).2.1.toFinset.Nonempty ∧
      (diff x e).2.1.toFinset.card < x.2.1.toFinset.card ∧
      (∀ t ∈ (diff x e).2.1.toFinset, weighted e p t ≠ 0) ∧
      ∀ m, euler x.2.1.toFinset (weight e) p a m =
        expSum (diff x e).2.1.toFinset (weighted e p) a m := by
  rw [support]
  exact derivative _ _ p a (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj) hz hn hp

def small (n : Node) (p : ℕ → K[X]) (a : ℕ → K) (m : ℕ) :=
  v₀ (expSum n.2.1.toFinset p a m) * sep n.2.2.1^m ≤ 1

theorem post [CharZero K] (p : ℕ → K[X]) (a : ℕ → K)
    {i j : ℕ} (hi : i ∈ x.2.1) (hj : j ∈ x.2.1)
    (hz : weight e i = 0) (hn : weight e j ≠ 0)
    (hp : ∀ t ∈ x.2.1.toFinset, p t ≠ 0)
    (b : Bill) (hD : 0 < b.1) (l : List Fac)
    {A : Type} [CommRing A] (H : A[X]) (hH : H ≠ 0) (hN : H.natDegree+2 ≤ b.2.1)
    (m : ℕ) (hm : (next (x,e,b,l)).1 ≤ m)
    (σ : A →+* K) (c : K) (hc : c ≠ 0) (ht : v₀ c * (4:ℝ)^m ≤ 1)
    (geo : ∀ u : ℕ, 1 ≤ u → u ≤ b.2.1 → (H.map σ).eval (c*u) ≠ 0 →
      expSum x.2.1.toFinset p a m+c*u ≠ 0 →
        LocalBill b.1 (slow x.2.2.1) b.2.1 b.2.2.1 b.2.2.2.1 m
          (Real.log (v₀ (euler x.2.1.toFinset (weight e) p a m /
            (expSum x.2.1.toFinset p a m+c*u)))))
    (hf : small v₀ x p a m) :
    (Encodable.encode (diff x e) ∈ (next (x,e,b,l)).2 ∧
      small v₀ (diff x e) (weighted e p) a m) ∨ σ (H.coeff H.natDegree) = 0 := by
  have hdeg : (H.map σ).natDegree + 2 ≤ b.2.1 :=
    (Nat.add_le_add_right Polynomial.natDegree_map_le _).trans hN
  have elt := (eulerStep x e p a hi hj hz hn hp).2.2.2 m
  rcases fork v₀ hD (k := x.2.2.1) (N := b.2.1) (Δ := b.2.2.1)
      (C₀ := b.2.2.2.1) (other := b.2.2.2.2) hm (H.map σ) hdeg
      _ _ c hc ht geo hf with hd | he
  · rw [elt] at hd
    exact .inl ⟨List.mem_cons_self,hd⟩
  · exact .inr ((pickFormal H hH).2 σ he)

/-- The formal coefficient has already been collected by exponent. Its value
is zero here. No dependence on the old support size occurs in the conclusion. -/
theorem faceStep (V : ℕ → AbsoluteValue K ℝ) (G : Subgroup Kˣ)
    (det : Detect V x.1.toFinset G) (I : Finset ℕ) (a : ℕ → Kˣ)
    (ha : ∀ i ∈ I, a i ∈ G) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hne : a i ≠ a j)
    (p : ℕ → K[X]) (payload : ℕ) :
    ∃ w ∈ x.1, ∃ b ∈ I, ∃ J : Finset ℕ, b ∈ J ∧ J ⊂ I ∧
      (∀ u ∈ I \ J, V w (a u : K) < V w (a b : K)) ∧
      (∀ u ∈ J, a u / a b ∈ G ⊓ kerPlace (V w)) ∧
      ∀ k : ℕ, let y := restrict x (w,J.toList,k,payload)
               Drop (rank y) (rank x) ∧ Detect V y.1.toFinset (G ⊓ kerPlace (V w)) ∧
               ∀ A D m : ℕ, 1 ≤ m → tailPrice D (A,k) ≤ m →
                 (∀ u ∈ I, (p u).natDegree ≤ D) →
                 (∑ u ∈ I, mass (V w) (p u)) ≤ (A : ℝ) →
                 (∀ u ∈ I \ J, V w (a u : K)*sep k^2 ≤ V w (a b : K)) →
                 expSum I p (fun u => (a u : K)) m = 0 →
                 small (V w) y p (fun u => (a u : K)/(a b : K)) m := by
  obtain ⟨w,hw,b,hb,J,hj',hsub,hdrop,hd,hker,hlt⟩ :=
    R31Effective.split det a ha hi hj hne
  refine ⟨w,List.mem_toFinset.mp hw,b,hb,J,hj',hsub,hlt,hker,fun k => ?_⟩
  dsimp only
  refine ⟨Prod.Lex.left _ _ ?_,?_,?_⟩
  · rw [erase]; exact hdrop
  · rw [erase]; exact hd
  intro A D m hm ht hp hm' hg he
  have he' := face (V w) hsub.1 p (fun u => (a u : K)) (a b).ne_zero hm he ht hp hm' hg
  simpa only [small,restrict,Finset.toList_toFinset] using he'.le

theorem singleCut (p : ℕ → K[X]) (a : ℕ → Kˣ) (i L : ℕ)
    (hl : ∀ m : ℕ, L ≤ m → (p i).eval (m : K) ≠ 0) (m : ℕ) (hm : L ≤ m) :
    expSum {i} p (fun u => (a u : K)) m ≠ 0 := by
  rw [expSum,Finset.sum_singleton]
  exact mul_ne_zero (hl m hm) (pow_ne_zero _ (a i).ne_zero)

theorem terminalStep (p : ℕ → K[X]) (a : ℕ → K) (i : ℕ) (hs : x.2.1.toFinset = {i})
    (hu : v₀ (a i) = 1) (A D L : ℕ)
    (hl : ∀ m : ℕ, L ≤ m → 1 ≤ v₀ ((p i).eval (m : K)) * ((A : ℝ)*m^D))
    (m : ℕ) (hm : max L (tailPrice D (A,x.2.2.1)) ≤ m) :
    ¬ small v₀ x p a m := by
  rw [small,hs,expSum,Finset.sum_singleton]
  exact (terminal v₀ hu (hl m (max_le_iff.mp hm).1) (max_le_iff.mp hm).2).not_ge

end Ready
end R31Expand56


namespace R31Expand56.Cut
open OAI.NumberTheory.EffectiveVojta Polynomial R31Effective
variable {K A : Type} [Field K] [CommRing A]

/-- Clear the inverse product coordinate before specialization. Each of the
M slots either holds a scaled variable or an extra factor D. -/
def slots (p : Poly) : ℕ := (p.map fun z => z.1.length).sum

def liftPoly (p : Poly) (α : K) (ι : K →+* A) (D : A) (ys : List A) : A :=
  (p.map fun z => ι (z.2.eval α) * (z.1.map (fun i => ys[i]?.getD 0)).prod *
    D ^ (slots p - z.1.length)).sum

lemma enough (p : Poly) (z : List ℕ × Coeff) (hz : z ∈ p) : z.1.length ≤ slots p :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hz)

theorem scaleWord (σ : A →+* K) (D : A) (ys : List A) (xs : List K)
    (h : ∀ i : ℕ, σ (ys[i]?.getD 0) = xs[i]?.getD 0 * σ D) (l : List ℕ) :
    σ (l.map (fun i => ys[i]?.getD 0)).prod =
    (l.map (fun i => xs[i]?.getD 0)).prod * σ D ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,map_mul,h,ih,List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    ring

theorem clearSpec (p : Poly) (α : K) (ι : K →+* A) (σ : A →+* K)
    (hi : ∀ x, σ (ι x) = x) (D : A) (ys : List A) (xs : List K)
    (h : ∀ i : ℕ, σ (ys[i]?.getD 0) = xs[i]?.getD 0 * σ D) :
    σ (liftPoly p α ι D ys) = p.eval α xs * σ D ^ slots p := by
  have sm (l : List K) (y : K) : l.sum * y = (l.map (fun x => x*y)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.sum_cons,List.map_cons,add_mul,ih]
  rw [liftPoly,Poly.eval,map_list_sum,sm,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply,map_mul,map_pow,hi,scaleWord σ D ys xs h]
  rw [← mul_assoc _ _ (_ ^ z.1.length),mul_assoc _ (_ ^ z.1.length),← pow_add,
    Nat.add_sub_of_le (enough p z hz)]

theorem coords (σ : A →+* K) (D : A) (zs : List A) (hD : σ D ≠ 0) :
    ∀ i : ℕ, σ (((zs.map (fun z => z * D)) ++ [1])[i]?.getD 0) =
      ((zs.map σ ++ [(σ D)⁻¹])[i]?.getD 0) * σ D := by
  intro i
  by_cases h : i < zs.length
  · simp [List.getElem?_append,h]
  · rw [List.getElem?_append_right (by simpa using le_of_not_gt h),
      List.getElem?_append_right (by simpa using le_of_not_gt h)]
    simp only [List.length_map]
    cases i - zs.length with
    | zero => simp [hD]
    | succ n => simp

theorem nonzero (p : Poly) (α : K) (ι : K →+* A) (σ : A →+* K)
    (hi : ∀ x, σ (ι x) = x) (D : A) (zs : List A) (hD : σ D ≠ 0)
    (hp : p.eval α (zs.map σ ++ [(σ D)⁻¹]) ≠ 0) :
    liftPoly p α ι D (zs.map (fun z => z*D) ++ [1]) ≠ 0 := by
  intro he
  have hh := clearSpec p α ι σ hi D _ _ (coords σ D zs hD)
  rw [he,map_zero] at hh
  exact mul_ne_zero hp (pow_ne_zero _ hD) hh.symm

/-- Equal labels mean equal exponent vectors, even for nonadjacent rows.
Collect as polynomials in X. -/
def group (l : List (ℕ × K[X])) (i : ℕ) :=
  (l.map fun t => if i = t.1 then t.2 else 0).sum

def active (l : List (ℕ × K[X])) [DecidableEq K] :=
  (l.map Prod.fst).toFinset.filter fun i => group l i ≠ 0

lemma groupSum (l : List (ℕ × K[X])) (s : Finset ℕ)
    (hs : ∀ t ∈ l, t.1 ∈ s) (a : ℕ → K) (m : ℕ) :
    expSum s (group l) a m = (l.map fun t => t.2.eval (m : K) * a t.1 ^ m).sum := by
  induction l with
  | nil => simp [expSum,group]
  | cons t l ih =>
    have ht := hs t List.mem_cons_self
    have he (i : ℕ) : group (t::l) i = (if i = t.1 then t.2 else 0) + group l i := rfl
    rw [List.map_cons,List.sum_cons,← ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))]
    simp only [expSum,he,eval_add,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem t.1 ht]
    · simp
    · intro i _ hi; simp [hi]

theorem collect [DecidableEq K] (l : List (ℕ × K[X])) (a : ℕ → K) (m : ℕ) :
    expSum (active l) (group l) a m =
      (l.map fun t => t.2.eval (m : K) * a t.1 ^ m).sum := by
  rw [← groupSum l (l.map Prod.fst).toFinset (fun _ h =>
    List.mem_toFinset.mpr (List.mem_map_of_mem h)) a m]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  have h0 : group l i = 0 := by_contra fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
  simp [h0]
end R31Expand56.Cut


namespace R31Expand56
open Row31 Row31.Phase Row31.Phase.Encode Row31.Ladder R31Effective Polynomial IntermediateField

theorem acceptedField {z : ℂ} {c : FieldCode} (h : Isolates c z) :
    IsAlgebraic ℚ z ∧ FiniteDimensional ℚ ℚ⟮z⟯ := by
  have hne : outP c.1 ≠ 0 := by
    intro he
    apply h.1
    rw [readP,he,map_zero]
  have hp : IsAlgebraic ℚ z := by
    refine ⟨(outP c.1).map (algebraMap ℤ ℚ),
      (Polynomial.map_ne_zero_iff (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)).mpr hne,?_⟩
    rw [aeval_map_algebraMap,← readP]
    exact h.2.1.1
  exact ⟨hp,adjoin.finiteDimensional hp.isIntegral⟩

theorem fractionIn {z x : ℂ} {r : Fr} (h : Reads z r x) : x ∈ ℚ⟮z⟯ := by
  have all (l : IP) : valP l z ∈ ℚ⟮z⟯ := by
    induction l with
    | nil => simp [valP]
    | cons a l ih =>
      rw [valP,List.map_cons,List.sum_cons]
      exact add_mem (mul_mem (intCast_mem _ _) (pow_mem (mem_adjoin_simple_self ℚ z) _)) ih
  rw [← (div_eq_iff h.1).mpr h.2]
  exact IntermediateField.div_mem _ (all _) (all _)

theorem extractedField {d : Datum} {c : Ticket} {s : ℕ} {z : ℂ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} (h : Represents d c z β Q) :
    FiniteDimensional ℚ ℚ⟮z⟯ ∧ (∀ i, β i ∈ ℚ⟮z⟯) ∧ ∀ i j, (Q i).coeff j ∈ ℚ⟮z⟯ := by
  have hb := fun i => fractionIn (h.2.2.2 i).1
  exact ⟨(acceptedField h.2.2.1).2,hb,coeffField h.1 _ hb⟩

/-- Exact evaluation on any accepted field code, including rational functions
whose input polynomials were not reduced modulo a minimal polynomial. -/
def zeroTest (c : FieldCode) (r : IP) :=
  Hermite.evalBool (Encode.bind 4 (both (fieldTest c) (equal (atP r (pair 2)) (real (.lit 0)))))

theorem zero_comp : Computable₂ zeroTest := by
  open Machine in
    have : Prog atP := by unfold atP; code_proof
    have : Prog bin := by unfold bin; code_proof
    have : Prog rootTest := by unfold rootTest; code_proof
    have : Prog fieldTest := by unfold fieldTest; code_proof
    apply toComp₂
    unfold zeroTest
    code_proof

theorem zero_iff {z : ℂ} {c : FieldCode} (h : Isolates c z) (r : IP) :
    zeroTest c r = true ↔ valP r z = 0 := by
  simp only [zeroTest,← Hermite.decide_formula Hermite.Sym.kernels_proved,Hermite.truth,
    bind_spec,both_spec,fieldTest_spec,equal_spec,atP_spec,real_val,Hermite.Term.val,
    Int.cast_zero,Complex.ofReal_zero]
  constructor
  · rintro ⟨u,_,hi,he⟩
    rwa [h.2.2 _ hi.2.1] at he
  · intro he
    let u := pairs 2 (fun _ => z) (fun _ => 0)
    have hu : decode u (pair 2) = z := pairs_pair (fun _ => z) _ (show 1 < 2 by decide)
    exact ⟨u,pairs_tail 2 _ _,by rw [hu]; exact h,by rw [hu]; exact he⟩

end R31Expand56


namespace R31Expand56.Ready
open Polynomial Row31 R31Effective Filter
open scoped Topology
variable {K A : Type} [Field K] [CommRing A]
  (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
  (x : Node) (e : List ℤ)

def FaceEvent (a : ℕ → Kˣ) (p : ℕ → K[X]) (f : Fac) (m : ℕ) :=
  small (V f.1) (restrict x f) p (fun u => (a u : K) / (a f.2.2.2 : K)) m

def SoundFace (G : Subgroup Kˣ) (I : Finset ℕ) (a : ℕ → Kˣ) (f : Fac) :=
  f.1 ∈ x.1 ∧ f.2.2.2 ∈ f.2.1.toFinset ∧ f.2.1.toFinset ⊂ I ∧
  Detect V (restrict x f).1.toFinset (G ⊓ kerPlace (V f.1)) ∧
  ∀ u ∈ f.2.1.toFinset, a u / a f.2.2.2 ∈ G ⊓ kerPlace (V f.1)

/-- The face list and the threshold are chosen before m. In the one-term
case use the supplied root bound, avoiding any last-index search. -/
theorem faces (G : Subgroup Kˣ) (det : Detect V x.1.toFinset G) (I : Finset ℕ)
    (hi : I.Nonempty) (a : ℕ → Kˣ) (ha : ∀ i ∈ I, a i ∈ G) (hinj : Set.InjOn a ↑I)
    (p : ℕ → K[X]) (root : ℕ → ℕ)
    (hr : ∀ i ∈ I, ∀ m : ℕ, root i ≤ m → (p i).eval (m : K) ≠ 0) :
    ∃ L : ℕ, ∃ l : List Fac, l.length ≤ 1 ∧ (∀ f ∈ l, SoundFace V x G I a f) ∧
      ∀ m : ℕ, L ≤ m → expSum I p (fun u => (a u : K)) m = 0 →
        ∃ f ∈ l, FaceEvent V x a p f m := by
  obtain ⟨i,hi⟩ := hi
  by_cases hs : ∀ j ∈ I, j = i
  · refine ⟨root i,[],by decide,by simp,fun m hm hz => ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hi,hs⟩] at hz
    exact (singleCut p a i _ (hr i hi) m hm hz).elim
  push Not at hs
  obtain ⟨j,hj,hne⟩ := hs
  obtain ⟨w,hw,b,_,J,hb,hsub,hlt,hker,_⟩ :=
    faceStep x V G det I a ha hj hi (fun h => hne (hinj hj hi h)) p 0
  obtain ⟨B,hB⟩ := exists_nat_gt (∑ u ∈ I, mass (V w) (p u))
  have hlim : Tendsto sep atTop (𝓝 1) := by
    unfold sep
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have gap : ∀ᶠ k : ℕ in atTop, ∀ u ∈ I \ J, V w (a u : K) * sep k ^ 2 ≤ V w (a b : K) := by
    rw [eventually_all_finset]
    intro u hu
    have t := (tendsto_const_nhds (x := V w (a u : K))).mul (hlim.pow 2)
    simp only [one_pow,mul_one] at t
    exact (t.eventually (gt_mem_nhds (hlt u hu))).mono fun _ h => h.le
  obtain ⟨k,hk⟩ := gap.exists
  let D := I.sup fun u => (p u).natDegree
  let f : Fac := (w,J.toList,k,b)
  have hd : Detect V (restrict x f).1.toFinset (G ⊓ kerPlace (V w)) := by
    rw [erase]
    intro y hy hv
    apply det _ hy.1
    intro t ht
    by_cases h : t = w
    · subst t; exact hy.2
    exact hv _ (Finset.mem_erase.mpr ⟨h,ht⟩)
  refine ⟨max 1 (tailPrice D (B,k)),[f],by simp,?_,?_⟩
  · intro u hu
    rw [List.mem_singleton.mp hu]
    simp only [SoundFace,f,Finset.toList_toFinset]
    exact ⟨hw,hb,hsub,hd,hker⟩
  intro m hm h0
  have he := face (V w) hsub.1 p (fun u => (a u : K)) (a b).ne_zero
    (max_le_iff.mp hm).1 h0 (max_le_iff.mp hm).2
    (fun u hu => Finset.le_sup (f := fun u => (p u).natDegree) hu) hB.le hk
  exact ⟨f,List.mem_singleton_self _,by simpa only [FaceEvent,small,restrict,f,
    Finset.toList_toFinset] using he.le⟩

/-- A single compiled transition for every realized bill and cut. All children,
including the optional face with its own price, precede the future index.
The hypothesis on specialization concerns a formal coefficient, even when
the degree drops. -/
theorem turn [CharZero K] (G : Subgroup Kˣ) (det : Detect V x.1.toFinset G)
    (p : ℕ → K[X]) (a : ℕ → K) {i j : ℕ} (hi : i ∈ x.2.1) (hj : j ∈ x.2.1)
    (hz : weight e i = 0) (hn : weight e j ≠ 0)
    (hp : ∀ u ∈ x.2.1.toFinset, p u ≠ 0)
    (D N Δ C₀ : ℕ) (hD : 0 < D) (H : A[X]) (hH : H ≠ 0) (hN : H.natDegree+2 ≤ N)
    (I : Finset ℕ) (hI : I.Nonempty) (u : ℕ → Kˣ) (hu : ∀ j ∈ I, u j ∈ G)
    (hinj : Set.InjOn u ↑I) (P : ℕ → K[X]) (root : ℕ → ℕ)
    (hr : ∀ t ∈ I, ∀ m : ℕ, root t ≤ m → (P t).eval (m : K) ≠ 0) :
    ∃ L : ℕ, ∃ l : List Fac,
      let r : Reply := (x,e,(D,N,Δ,C₀,L),l)
      let t := next r
      t ∈ expand (Encodable.encode (false,(0 : ℕ),r)) ∧
      (∀ f ∈ l, SoundFace V x G I u f) ∧
      (∀ j ∈ t.2, ∃ y, j = Encodable.encode y ∧ Drop (rank y) (rank x)) ∧
      ∀ m : ℕ, t.1 ≤ m → ∀ σ : A →+* K,
        σ (H.coeff H.natDegree) = expSum I P (fun i => (u i : K)) m →
        ∀ c : K, c ≠ 0 → v c * (4:ℝ)^m ≤ 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ N → (H.map σ).eval (c*i) ≠ 0 →
          expSum x.2.1.toFinset p a m+c*i ≠ 0 →
          LocalBill D (slow x.2.2.1) N Δ C₀ m (Real.log (v
            (euler x.2.1.toFinset (weight e) p a m / (expSum x.2.1.toFinset p a m+c*i))))) →
        small v x p a m →
        ∃ z ∈ t.2, (z = Encodable.encode (diff x e) ∧ small v (diff x e) (weighted e p) a m) ∨
          ∃ f ∈ l, z = Encodable.encode (restrict x f) ∧ FaceEvent V x u P f m := by
  obtain ⟨L,l,_,hs,hc⟩ := faces V x G det I hI u hu hinj P root hr
  let b : Bill := (D,N,Δ,C₀,L)
  refine ⟨L,l,parsed (false,0,(x,e,b,l)),hs,down x e hi hz l (fun f h => (hs f h).1) b,?_⟩
  intro m hm σ hspec c hne ht hgeo hf
  rcases post v x e p a hi hj hz hn hp b hD l H hH hN m hm σ c hne ht hgeo hf with
    ⟨hj',hv⟩ | h0
  · exact ⟨_,hj',.inl ⟨rfl,hv⟩⟩
  have hL : L ≤ m := (le_max_left _ _).trans hm
  obtain ⟨f,hf',he⟩ := hc m hL (hspec.symm.trans h0)
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hf'),.inr ⟨f,hf',rfl,he⟩⟩

end R31Expand56.Ready
