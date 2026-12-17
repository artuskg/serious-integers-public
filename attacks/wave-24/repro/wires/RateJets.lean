import Frozen

-- Finite precision. The same polynomial variable names the input t and, after dilation, the output s.
open Polynomial Finset Frozen
noncomputable section
namespace Jets
variable {K : Type} [Field K] {L m : ℕ}

def J (L : ℕ) : K[X] →+* K[X] ⧸ Ideal.span ({X ^ L} : Set K[X]) :=
  Ideal.Quotient.mk _

theorem jet_dvd {p q : K[X]} : J L p = J L q ↔ X ^ L ∣ p - q :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem jet_eq {p q : K[X]} : J L p = J L q ↔ ∀ d < L, p.coeff d = q.coeff d := by
  simp only [jet_dvd, X_pow_dvd_iff, coeff_sub, sub_eq_zero]

def dil (z : K) : K[X] →+* K[X] := eval₂RingHom C (C z * X)

@[simp] theorem dil_C (z a : K) : dil z (C a) = C a := eval₂_C _ _
@[simp] theorem dil_X (z : K) : dil z X = C z * X := eval₂_X _ _

theorem dil_coeff (z : K) (p : K[X]) (n : ℕ) :
    (dil z p).coeff n = p.coeff n * z ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, dil_C, map_pow, dil_X, mul_pow, ← mul_assoc,
      ← map_pow, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp_all

theorem dil_at_zero (p : K[X]) : dil 0 p = C (p.coeff 0) := by
  ext n
  rw [dil_coeff, coeff_C]
  cases n <;> simp

theorem dil_jet (z : K) {p q : K[X]} (e : J L p = J L q) :
    J L (dil z p) = J L (dil z q) := by
  refine jet_eq.mpr fun n hn => ?_
  rw [dil_coeff, dil_coeff, jet_eq.mp e n hn]

theorem inverse_jet (p : K[X]) (hp : p.coeff 0 = 1) (L : ℕ) :
    ∃ v : K[X], J L (v * p) = J L 1 := by
  induction L with
  | zero => exact ⟨1, jet_dvd.mpr (by simp)⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    have h : X ∣ p - 1 := X_dvd_iff.mpr (by simp [hp])
    refine ⟨v - (v * p - 1), jet_dvd.mpr ?_⟩
    rw [pow_succ, show (v - (v*p-1))*p-1 = -((v*p-1)*(p-1)) by ring]
    exact dvd_neg.mpr (mul_dvd_mul (jet_dvd.mp hv) h)

variable [CharZero K]

theorem root_jet (K : Type) [Field K] [CharZero K] (L : ℕ) :
    ∃ R : K[X], R.coeff 0 = 1 ∧ J L (R ^ 2) = J L (X + 1) := by
  induction L with
  | zero => exact ⟨1, by simp, jet_dvd.mpr (by simp)⟩
  | succ n ih =>
    obtain ⟨R,hR,e⟩ := ih
    let D := R ^ 2 - (X + 1)
    let c : K[X] := C (2 : K)⁻¹
    have c2 : 2 * c = 1 := by
      change 2 * C (2 : K)⁻¹ = 1
      rw [← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
    have h0 : eval 0 R = 1 := by rwa [← coeff_zero_eq_eval_zero]
    have d0 : eval 0 D = 0 := by simp [D, h0]
    refine ⟨R - c * D, by rw [coeff_zero_eq_eval_zero]; simp [h0, d0], jet_dvd.mpr ?_⟩
    have h : X ∣ (1 - R + c ^ 2 * D) := X_dvd_iff.mpr (by
      rw [coeff_zero_eq_eval_zero]; simp [h0, d0])
    have id : (R - c * D)^2 - (X+1) = D * (1 - R + c^2 * D) := by
      calc
        _ = D - (2*c)*R*D + c^2*D^2 := by dsimp [D]; ring
        _ = _ := by rw [c2]; ring
    rw [pow_succ, id]
    exact mul_dvd_mul (jet_dvd.mp e) h

end Jets
end

-- Rank doubling. H is the old combination divided by its known monomial factor. The polynomial determinant uses no division by the parameter.
open Polynomial Finset Frozen
noncomputable section
namespace Jets
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N h : ℕ}

def lin (F : ι → K[X]) (v : ι → K) : K[X] := ∑ i, C (v i) * F i

theorem lin_coeff (F : ι → K[X]) (v : ι → K) (d : ℕ) :
    (lin F v).coeff d = ∑ i, v i * (F i).coeff d := by
  simp only [lin, finsetSum_coeff, coeff_C_mul]

def Spans (N : ℕ) (F : ι → K[X]) : Prop :=
  ∀ j : Fin N, ∃ v, J N (lin F v) = J N (X ^ (j : ℕ))

theorem generic [CharZero K] (e : ι ≃ Fin N) (H G : ι → K[X])
    (h0 : ∀ v, J N (lin (fun i => dil 0 (H i) * G i) v) = J N 0 → v = 0) :
    ∃ z : K, z ≠ 0 ∧ Spans N (fun i => dil z (H i) * G i) := by
  classical
  let M : Matrix ι ι K[X] := Matrix.of fun i j =>
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (e i).val,
      C ((H j).coeff a.1 * (G j).coeff a.2) * X ^ a.1
  let A (z : K) := (evalRingHom z).mapMatrix M
  have act (z : K) (v : ι → K) (i : ι) :
      Matrix.mulVec (A z) v i = (lin (fun j => dil z (H j) * G j) v).coeff (e i).val := by
    rw [lin_coeff]
    unfold Matrix.mulVec dotProduct
    apply sum_congr rfl
    intro j _
    change eval z (M i j) * v j = _
    simp only [M, Matrix.of_apply, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      coeff_mul, dil_coeff, sum_mul, mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  have nd : (A 0).det ≠ 0 := by
    intro hz
    obtain ⟨v,hn,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    apply hn
    apply h0
    refine jet_eq.mpr fun n hn => ?_
    obtain ⟨i,hi⟩ := e.surjective ⟨n,hn⟩
    have he := act 0 v i
    rw [hi, hv] at he
    exact he.symm.trans (coeff_zero n).symm
  have d : M.det ≠ 0 := by
    intro hz
    apply nd
    unfold A
    rw [← RingHom.map_det, hz, map_zero]
  have good : ∃ z : K, z ≠ 0 ∧ (A z).det ≠ 0 := by
    by_contra! bad
    apply (mul_ne_zero (X_ne_zero (R := K)) d)
    apply Polynomial.funext
    intro z
    rw [eval_mul, eval_X, eval_zero]
    by_cases hz : z = 0
    · rw [hz, zero_mul]
    · have he := bad z hz
      unfold A at he
      rw [← RingHom.map_det, coe_evalRingHom] at he
      rw [he, mul_zero]
  obtain ⟨z,hz,hdet⟩ := good
  refine ⟨z,hz,fun j => ?_⟩
  have unit : IsUnit (A z) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hdet
  obtain ⟨v,hv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr unit)
    (fun i => (X ^ j.val : K[X]).coeff (e i).val)
  refine ⟨v, jet_eq.mpr fun n hn => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨n,hn⟩
  have he := (act z v i).symm.trans (congrFun hv i)
  rw [hi] at he
  exact he

theorem independent_pair (R P Q : K[X]) (hr : J (2*h) (R^2) = J (2*h) (X+1))
    (hp : P.natDegree < h) (hq : Q.natDegree < h)
    (hs : J (2*h) (P + Q * R) = J (2*h) 0) : P = 0 ∧ Q = 0 := by
  have he : J (2*h) (P^2 - Q^2 * (X+1)) = J (2*h) 0 := by
    rw [map_add, map_mul, map_zero] at hs
    rw [map_sub, map_mul, ← hr, map_pow, map_pow, map_pow, map_zero,
      eq_neg_of_add_eq_zero_left hs]
    ring
  have dx : (X + 1 : K[X]).natDegree = 1 := by simp
  have bound : (P^2 - Q^2 * (X+1)).natDegree < (X^(2*h) : K[X]).natDegree := by
    rw [natDegree_X_pow]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt
    · rw [natDegree_pow]; omega
    · apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_pow, dx]; omega
  have id := jet_dvd.mp he
  rw [sub_zero] at id
  have sq := sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt id bound)
  by_cases q : Q = 0
  · rw [q, zero_pow (by decide : 2 ≠ 0), zero_mul] at sq
    exact ⟨by by_contra hne; exact pow_ne_zero 2 hne sq, q⟩
  have nx : (X + 1 : K[X]) ≠ 0 := by intro hz; simp [hz] at dx
  have de := congrArg natDegree sq
  rw [natDegree_mul (pow_ne_zero 2 q) nx, natDegree_pow, natDegree_pow, dx] at de
  omega

def bit (R : K[X]) (i : Fin 2) : K[X] := if i = 0 then 1 else R
def low (v : Fin h → K) : K[X] := ∑ j, C (v j) * X ^ j.val

theorem low_degree (hh : 0 < h) (v : Fin h → K) : (low v).natDegree < h := by
  have hl : (low v).natDegree ≤ h - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply le_trans (natDegree_C_mul_le _ _)
    rw [natDegree_X_pow]
    omega
  omega

theorem low_zero {v : Fin h → K} (hv : low v = 0) (j : Fin h) : v j = 0 := by
  have he := congrArg (fun p : K[X] => p.coeff j.val) hv
  simpa [low, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using he

theorem double_rank [CharZero K] (hh : 0 < h) (R : K[X])
    (hr : J (2*h) (R^2) = J (2*h) (X+1))
    (H : Fin h → K[X]) (hc : ∀ j, (H j).coeff 0 = 1) :
    ∃ z : K, z ≠ 0 ∧ Spans (2*h) (fun i : Fin 2 × Fin h =>
      dil z (H i.2) * (X ^ i.2.val * bit R i.1)) := by
  apply generic finProdFinEquiv (fun i => H i.2) (fun i => X ^ i.2.val * bit R i.1)
  intro v hv
  have hl : J (2*h) (low (fun j => v (0,j)) + low (fun j => v (1,j)) * R) = J (2*h) 0 := by
    simpa [lin, Fintype.sum_prod_type, Fin.sum_univ_two, dil_at_zero, hc, bit, low,
      sum_mul, mul_assoc] using hv
  obtain ⟨h₀,h₁⟩ := independent_pair _ _ _ hr (low_degree hh _) (low_degree hh _) hl
  funext ⟨i,j⟩
  fin_cases i
  · exact low_zero h₀ j
  · exact low_zero h₁ j
end Jets
end

-- Sign words. Every triple contributes one parity word and a polynomial of degree at most the number of bits.
open Polynomial Finset Frozen
noncomputable section
namespace Jets
variable {K : Type} [Field K] {m L N : ℕ}

def W (R : Fin m → K[X]) (u : Word m) := ∏ i, bit (R i) (u i)

def Valid (L : ℕ) (R : Fin m → K[X]) : Prop :=
  ∀ i, (R i).coeff 0 = 1 ∧ ∃ a : K, J L (R i ^ 2) = J L (C a * X + 1)

theorem W_zero {R : Fin m → K[X]} (hR : Valid L R) (u : Word m) :
    (W R u).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, W, map_prod]
  apply prod_eq_one
  intro i _
  unfold bit
  split
  · exact map_one _
  · exact (coeff_zero_eq_eval_zero _).symm.trans (hR i).1

theorem triple_bit (R : K[X]) (a : K) (e : J L (R^2) = J L (C a * X + 1))
    (i j k : Fin 2) :
    ∃ p : K[X], p.natDegree ≤ 1 ∧
      J L (bit R i * bit R j * bit R k) = J L (bit R (i+j+k) * p) := by
  have hd : (C a * X + 1).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  have ht : J L (R * R * R) = J L (R * (C a * X + 1)) := by
    rw [← sq, mul_comm (R^2), map_mul, e, ← map_mul]
  have hb : J L (R * R) = J L (C a * X + 1) := by rwa [← sq]
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact ⟨1, by simp, by norm_num [bit, Fin.add_def]⟩
  · exact ⟨1, by simp, by norm_num [bit, Fin.add_def]⟩
  · exact ⟨1, by simp, by norm_num [bit, Fin.add_def]⟩
  · exact ⟨C a * X + 1, hd, by simpa [bit, Fin.add_def] using hb⟩
  · exact ⟨1, by simp, by norm_num [bit, Fin.add_def]⟩
  · exact ⟨C a * X + 1, hd, by simpa [bit, Fin.add_def] using hb⟩
  · exact ⟨C a * X + 1, hd, by simpa [bit, Fin.add_def] using hb⟩
  · exact ⟨C a * X + 1, hd, by simpa [bit, Fin.add_def] using ht⟩

theorem triple {R : Fin m → K[X]} (hR : Valid L R) (u v w : Word m) :
    ∃ p : K[X], p.natDegree ≤ m ∧
      J L (W R u * W R v * W R w) = J L (W R (u + v + w) * p) := by
  choose a ha using fun i => (hR i).2
  choose p hp he using fun i => triple_bit (R i) (a i) (ha i) (u i) (v i) (w i)
  refine ⟨∏ i, p i, (natDegree_prod_le _ _).trans ?_, ?_⟩
  · exact (sum_le_sum (s := univ) (fun i _ => hp i)).trans (by simp)
  · unfold W
    simp only [← prod_mul_distrib, map_prod, Pi.add_apply]
    exact prod_congr rfl fun i _ => he i

theorem change_columns {α β : Type} [Fintype α] [Fintype β]
    (F : α → K[X]) (G : β → K[X]) (hf : Spans N F)
    (hg : ∀ i, ∃ c, F i = lin G c) : Spans N G := by
  choose c hc using hg
  intro j
  obtain ⟨v,hv⟩ := hf j
  refine ⟨fun k => ∑ i, v i * c i k, ?_⟩
  have eq : lin G (fun k => ∑ i, v i * c i k) = lin F v := by
    unfold lin
    simp only [hc, lin, map_sum, map_mul, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  rwa [eq]

theorem normalize {α : Type} [Fintype α] {F : α → K[X]} (hf : Spans N F)
    (j : Fin N) : ∃ H : K[X], H.coeff 0 = 1 ∧ ∃ v, lin F v = X ^ j.val * H := by
  obtain ⟨v,hv⟩ := hf j
  obtain ⟨p,hp⟩ := jet_dvd.mp hv
  refine ⟨1 + X ^ (N-j.val) * p, ?_, v, ?_⟩
  · rw [coeff_zero_eq_eval_zero]
    simp [zero_pow (show N-j.val ≠ 0 by omega)]
  · rw [mul_add, mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le j.isLt.le]
    exact (sub_eq_iff_eq_add.mp hp).trans (add_comm _ _)

def extend (B : K[X]) (z : K) (R : Fin m → K[X]) : Fin (m+1) → K[X] :=
  Fin.cons B (fun i => dil z (R i))

theorem valid_extend {B : K[X]} {R : Fin m → K[X]} (hR : Valid L R)
    (hb : B.coeff 0 = 1) (e : J L (B^2) = J L (X+1)) (z : K) :
    Valid L (extend B z R) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨hb, 1, by simpa [extend] using e⟩
  · simp only [extend, Fin.cons_succ]
    obtain ⟨h,a,ha⟩ := hR j
    refine ⟨by simp [dil_coeff, h], a*z, ?_⟩
    simpa only [map_pow, map_add, map_mul, dil_C, dil_X, map_one, mul_assoc] using dil_jet z ha

theorem extend_column {R : Fin m → K[X]} {B H : K[X]} {z : K} (hz : z ≠ 0)
    {j : ℕ} {v : Word m → K} (e : lin (W R) v = X ^ j * H) (i : Fin 2) :
    ∃ c, dil z H * (X ^ j * bit B i) = lin (W (extend B z R)) c := by
  let E : Fin 2 × Word m ≃ Word (m+1) := Fin.consEquiv (fun _ => Fin 2)
  have we (a : Fin 2) (u : Word m) : W (extend B z R) (E (a,u)) =
      bit B a * dil z (W R u) := by
    simp only [W, Fin.prod_univ_succ, extend, E, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ, map_prod, bit, apply_ite (dil z), map_one]
  refine ⟨fun w => if i = (E.symm w).1 then (z^j)⁻¹ * v (E.symm w).2 else 0, ?_⟩
  unfold lin
  rw [← E.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply, we, apply_ite C, map_zero,
    ite_mul, zero_mul, ← ite_sum_zero, Fintype.sum_ite_eq]
  calc
    _ = C (z^j)⁻¹ * bit B i * dil z (lin (W R) v) := by
      rw [e, map_mul, map_pow, dil_X, mul_pow, ← map_pow]
      have inv : C (z^j)⁻¹ * C (z^j) = (1 : K[X]) := by
        rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hz), map_one]
      linear_combination -bit B i * X^j * dil z H * inv
    _ = _ := by
      simp only [lin, map_sum, map_mul, dil_C, mul_sum]
      exact sum_congr rfl fun u _ => by ring

theorem basis (K : Type) [Field K] [CharZero K] (m L : ℕ) (hL : 2^m ≤ L) :
    ∃ R : Fin m → K[X], Valid L R ∧ Spans (2^m) (W R) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, fun i => Fin.elim0 i, fun j => ⟨fun _ => 1, ?_⟩⟩
    simp [lin, W, Word]
  | succ m ih =>
    rw [pow_succ'] at hL ⊢
    obtain ⟨R,hR,hf⟩ := ih (by omega)
    choose H hc v hv using fun j => normalize hf j
    obtain ⟨B,hb,e⟩ := root_jet K L
    have e' : J (2 * 2^m) (B^2) = J (2 * 2^m) (X+1) :=
      jet_eq.mpr fun d hd => jet_eq.mp e d (lt_of_lt_of_le hd hL)
    obtain ⟨z,hz,hs⟩ := double_rank (by positivity) B e' H hc
    refine ⟨extend B z R, valid_extend hR hb e z, change_columns _ _ hs ?_⟩
    exact fun i => extend_column hz (hv i.2) i.1
end Jets
end

-- Node interpolation. Use the first m+1 rows of the inverse of the full square Vandermonde matrix.
open Polynomial Finset Frozen
noncomputable section
namespace Jets
variable {K : Type} [Field K] {k m q : ℕ}

def code (k : ℕ) : Word k ≃ Fin (2^k) :=
  Fintype.equivFinOfCardEq (by simp [Word])

def Moments (m : ℕ) (z : Word k → K) (H : ℕ → Word k → K) : Prop :=
  ∀ d ≤ m, ∀ e ≤ m, ∑ g, H d g * z g ^ e = if d = e then 1 else 0

theorem nodes (K : Type) [Field K] [CharZero K] (hr : m < 2^k) :
    ∃ z : Word k → K, Function.Injective z ∧ ∃ H, Moments m z H := by
  let f : Fin (2^k) → K := fun i => (i.val : K)
  have hi : Function.Injective f := fun i j h => Fin.ext (Nat.cast_injective (R := K) h)
  let M := Matrix.vandermonde f
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hi)
  refine ⟨fun i => f (code k i), hi.comp (code k).injective,
    fun d g => if h : d < 2^k then M⁻¹ ⟨d,h⟩ (code k g) else 0, ?_⟩
  intro d hd e he
  have hd' := hd.trans_lt hr
  have he' := he.trans_lt hr
  have h := congrArg (fun A : Matrix (Fin (2^k)) (Fin (2^k)) K => A ⟨d,hd'⟩ ⟨e,he'⟩)
    (Matrix.nonsing_inv_mul M hu)
  change (M⁻¹ * M) ⟨d,hd'⟩ ⟨e,he'⟩ = (1 : Matrix (Fin (2^k)) (Fin (2^k)) K) ⟨d,hd'⟩ ⟨e,he'⟩ at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← (code k).sum_comp] at h
  simpa only [M, Matrix.vandermonde_apply, Fin.mk.injEq, dite_eq_left hd'] using h

def weight (m q : ℕ) (H : ℕ → Word k → K) (F : K[X]) (g : Word k) : K[X] :=
  ∑ d ∈ range (m+1), C (H d g * F.coeff (q-d)) * X ^ (m-d)

theorem extract_mono {z : Word k → K} {H : ℕ → Word k → K} (hh : Moments m z H)
    (hq : m ≤ q) (F : K[X]) (a : K) {e : ℕ} (he : e ≤ m) :
    ∑ g, weight m q H F g * dil (z g) (C a * X ^ e) =
      C ((F * (C a * X ^ e)).coeff q) * X ^ m := by
  have step (d : ℕ) (hd : d ∈ range (m+1)) :
      (∑ g, C (H d g * F.coeff (q-d)) * X ^ (m-d) * dil (z g) (C a * X ^ e)) =
        C ((if d = e then 1 else 0) * F.coeff (q-d) * a) * X ^ (m-d+e) := by
    rw [← hh d (by simp at hd; omega) e he, sum_mul, sum_mul, map_sum, sum_mul]
    apply sum_congr rfl
    intro g _
    simp only [map_mul, map_pow, dil_C, dil_X, mul_pow, pow_add]
    ring
  simp only [weight, sum_mul]
  rw [sum_comm]
  rw [sum_congr rfl step, sum_eq_single_of_mem e (by simp; omega)]
  · rw [← mul_assoc, coeff_mul_X_pow', ite_eq_left (he.trans hq), mul_comm F, coeff_C_mul,
        Nat.sub_add_cancel he, ite_eq_left rfl, one_mul, mul_comm a]
  · intro d _ h
    simp [h]

theorem extract {z : Word k → K} {H : ℕ → Word k → K} (hh : Moments m z H)
    (hq : m ≤ q) (F p : K[X]) (hp : p.natDegree ≤ m) :
    ∑ g, weight m q H F g * dil (z g) p = C ((F*p).coeff q) * X^m := by
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  simp only [map_sum, mul_sum, finsetSum_coeff, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun e he => extract_mono hh hq F _ (Nat.le_of_lt_succ (mem_range.mp he))
end Jets
end

-- Character orthogonality and extraction at precision L.
open Polynomial Finset Frozen
noncomputable section
namespace Jets
variable {K : Type} [Field K] {m k L q : ℕ}

def chi (K : Type) [Field K] (u i : Word m) : K := (-1) ^ (∑ a, (u a).val * (i a).val)

theorem chi_symm (K : Type) [Field K] (u i : Word m) : chi K u i = chi K i u := by
  simp only [chi, Nat.mul_comm]

theorem chi_add (K : Type) [Field K] (u i j : Word m) :
    chi K u i * chi K u j = chi K u (i+j) := by
  have h (a b c : Fin 2) :
      (-1 : K) ^ (a.val*b.val) * (-1) ^ (a.val*c.val) = (-1) ^ (a.val*(b+c).val) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [Fin.add_def]
  unfold chi
  rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  exact prod_congr rfl fun a _ => h _ _ _

theorem orth (K : Type) [Field K] (i j : Word m) :
    ∑ u : Word m, chi K u i * chi K u j = if i = j then (2:K)^m else 0 := by
  let f (a b c : Fin 2) := (-1 : K) ^ (a.val*b.val) * (-1) ^ (a.val*c.val)
  have h (b c : Fin 2) : ∑ a, f a b c = if b = c then 2 else 0 := by
    fin_cases b <;> fin_cases c <;> norm_num [f, Fin.sum_univ_two]
  calc
    _ = ∑ u : Word m, ∏ t, f (u t) (i t) (j t) := by
      simp only [f, prod_mul_distrib, prod_pow_eq_pow_sum, chi]
    _ = ∏ t, ∑ a, f a (i t) (j t) :=
      (Fintype.prod_sum (fun t a => f a (i t) (j t))).symm
    _ = _ := by simp only [h, Fintype.prod_ite_zero, prod_const, card_univ,
      Fintype.card_fin, ← funext_iff]

def dual (F : Word m → K[X]) (u : Word m) :=
  C ((2:K)^m)⁻¹ * ∑ i, C (chi K u i) * F i

theorem invert [CharZero K] (F : Word m → K[X]) (i : Word m) :
    ∑ u, C (chi K u i) * dual F u = F i := by
  have h (j : Word m) :
      ∑ u, C (chi K u i) * (C ((2:K)^m)⁻¹ * (C (chi K u j) * F j)) =
        if i = j then F j else 0 := by
    calc
      _ = C (∑ u, chi K u i * chi K u j) * C ((2:K)^m)⁻¹ * F j := by
        rw [map_sum, sum_mul, sum_mul]
        exact sum_congr rfl fun _ _ => by rw [map_mul]; ring
      _ = _ := by
        rw [orth]
        split
        · rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ (two_ne_zero : (2:K) ≠ 0)), map_one, one_mul]
        · simp
  simp only [dual, mul_sum]
  rw [sum_comm]
  simp only [h, Fintype.sum_ite_eq]

def signal (R : Fin m → K[X]) (z : Word k → K) (i u : Word m) (g : Word k) :=
  C (chi K u i) * dil (z g) (W R i)

theorem signal_mul (R : Fin m → K[X]) (z : Word k → K) (i j l u : Word m) (g : Word k) :
    signal R z i u g * signal R z j u g * signal R z l u g =
      C (chi K u (i+j+l)) * dil (z g) (W R i * W R j * W R l) := by
  simp only [signal, ← chi_add, map_mul]
  ring

theorem extractor [CharZero K] {R : Fin m → K[X]} (hR : Valid L R)
    {z : Word k → K} {H : ℕ → Word k → K} (hh : Moments m z H)
    (hq : m ≤ q) (hL : q < L) :
    ∃ rho : Word m → Word k → K[X], ∀ i j l,
      J L (∑ u, ∑ g, rho u g * (signal R z i u g * signal R z j u g * signal R z l u g)) =
        J L (C ((W R i * W R j * W R l).coeff q) * X^m) := by
  choose V hv using fun t => inverse_jet _ (W_zero hR t) L
  let A (g : Word k) (t : Word m) := dil (z g) (V t) * weight m q H (W R t) g
  refine ⟨fun u g => dual (A g) u, ?_⟩
  intro i j l
  obtain ⟨p,hp,he⟩ := triple hR i j l
  let t := i+j+l
  let F := W R i * W R j * W R l
  have red (g : Word k) : J L (∑ u, dual (A g) u *
      (signal R z i u g * signal R z j u g * signal R z l u g)) =
      J L (weight m q H (W R t) g * dil (z g) p) := by
    simp only [signal_mul, ← mul_assoc, ← sum_mul]
    simp only [mul_comm (dual (A g) _), invert]
    change J L (A g t * dil (z g) F) = _
    have inv := dil_jet (z g) (hv t)
    rw [map_mul, map_one, map_mul, map_one] at inv
    have rel : J L (dil (z g) F) = J L (dil (z g) (W R t * p)) := dil_jet _ he
    unfold A
    rw [map_mul, rel, map_mul (dil _), map_mul, map_mul, map_mul]
    linear_combination (J L (weight m q H (W R t) g)) * J L (dil (z g) p) * inv
  rw [sum_comm, map_sum]
  simp only [red]
  rw [← map_sum, extract hh hq _ p hp, jet_eq.mp he q hL]
end Jets
end

-- Bilinear extension and cancellation of the sole Laurent pole after summing.
open Polynomial Finset Frozen
open LaurentPolynomial (T T_add T_zero)
noncomputable section
namespace Jets
variable {K : Type} [Field K] {m k L b q : ℕ} {α β : Type} [Fintype α] [Fintype β]

theorem expand (F G : α → K[X]) (v w : α → K) :
    lin F v * lin G w = ∑ i, ∑ l, C (v i) * F i * (C (w l) * G l) :=
  sum_mul_sum _ _ _ _

theorem rotate (F : β → α → α → K[X]) :
    (∑ x, ∑ i, ∑ l, F x i l) = ∑ i, ∑ l, ∑ x, F x i l := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

set_option maxHeartbeats 500000 in
theorem lift_two (A : β → K[X]) (F : β → α → K[X]) (U : α → K[X]) (B : K[X])
    (h : ∀ i l, J L (∑ x, A x * (F x i * F x l)) =
      J L (C ((U i * B * U l).coeff q) * X^m)) (v w : α → K) :
    J L (∑ x, A x * (lin (F x) v * lin (F x) w)) =
      J L (C ((lin U v * B * lin U w).coeff q) * X^m) := by
  have term (i l : α) :
      J L (∑ x, A x * (C (v i) * F x i * (C (w l) * F x l))) =
        J L (C ((C (v i) * U i * B * (C (w l) * U l)).coeff q) * X^m) := by
    have e : (∑ x, A x * (C (v i) * F x i * (C (w l) * F x l))) =
        C (v i * w l) * (∑ x, A x * (F x i * F x l)) := by
      rw [mul_sum, map_mul]
      exact sum_congr rfl fun _ _ => by ring
    rw [e, map_mul, h, ← map_mul]
    rw [show C (v i) * U i * B * (C (w l) * U l) = C (v i * w l) * (U i * B * U l)
      by rw [map_mul]; ring, coeff_C_mul, map_mul C (v i * w l), mul_assoc (C (v i * w l))]
  have rhs : lin U v * B * lin U w =
      ∑ i, ∑ l, C (v i) * U i * B * (C (w l) * U l) := by
    unfold lin
    rw [sum_mul, sum_mul_sum]
  rw [rhs]
  simp only [expand, mul_sum]
  rw [rotate]
  simp only [finsetSum_coeff, map_sum C, sum_mul]
  rw [map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]
  exact sum_congr rfl fun l _ => term i l

theorem entry_jet [CharZero K] {R : Fin m → K[X]} (hR : Valid L R)
    {z : Word k → K} {H : ℕ → Word k → K} (hh : Moments m z H)
    (hq : m ≤ q) (hL : q < L) :
    ∃ rho : Word m → Word k → K[X], ∀ j v w,
      J L (∑ u, ∑ g, (rho u g * signal R z j u g) *
        (lin (fun i => signal R z i u g) v * lin (fun i => signal R z i u g) w)) =
      J L (C ((lin (W R) v * W R j * lin (W R) w).coeff q) * X^m) := by
  obtain ⟨rho,hr⟩ := extractor hR hh hq hL
  refine ⟨rho,fun j v w => ?_⟩
  let A (x : Word m × Word k) := rho x.1 x.2 * signal R z j x.1 x.2
  let F (x : Word m × Word k) (i : Word m) := signal R z i x.1 x.2
  rw [← Fintype.sum_prod_type (fun x => A x * (lin (F x) v * lin (F x) w))]
  refine lift_two A F _ _ ?_ v w
  intro i l
  rw [Fintype.sum_prod_type, ← hr i j l]
  apply congrArg (J L)
  refine sum_congr rfl fun u _ => sum_congr rfl fun g _ => ?_
  unfold A F
  ring

theorem triangular (i h : Fin b) (P Q B : K[X])
    (hp : J b P = J b (X^(b-1-i.val))) (hq : J b Q = J b (X^h.val))
    (hb : B.coeff 0 = 1) (hi : i ≤ h) :
    (P * B * Q).coeff (b-1) = if i = h then 1 else 0 := by
  have e : J b (P * B * Q) = J b (B * X ^ (b-1-i.val+h.val)) := by
    rw [pow_add, map_mul, map_mul, hp, hq, map_mul, map_mul]
    ring
  rw [jet_eq.mp e (b-1) (by omega), coeff_mul_X_pow']
  by_cases ih : i = h
  · subst h
    rw [show b-1-i.val+i.val = b-1 by omega, ite_eq_left le_rfl, Nat.sub_self,
      hb, ite_eq_left rfl]
  · rw [ite_eq_right (by omega : ¬ b-1-i.val+h.val ≤ b-1), ite_eq_right ih]

theorem cancel_pole (D : ℕ) (P : K[X]) (a : K)
    (hp : ∀ d ≤ D, P.coeff d = if d = D then a else 0) :
    Leading (T (-(D : ℤ)) * toLaurent P) a := by
  have hd : X^D ∣ P := X_pow_dvd_iff.mpr fun d h =>
    (hp d h.le).trans (ite_eq_right h.ne)
  obtain ⟨V,hv⟩ := hd
  refine (leading_iff _ _).mpr ⟨V, ?_, ?_⟩
  · rw [hv, map_mul, toLaurent_X_pow, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
  · have he := hp D le_rfl
    rw [hv, mul_comm, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, ite_eq_left rfl] at he
    exact (constantCoeff_apply V).trans he

theorem shifted (i h : Fin b) (P : K[X]) (a : K)
    (hp : J (b+m) P = J (b+m) (C a * X^m))
    (ha : i ≤ h → a = if i = h then 1 else 0) :
    Leading (T (-((m+h.val : ℕ) : ℤ)) * toLaurent (P * X^i.val))
      (if i = h then 1 else 0) := by
  apply cancel_pole
  intro d hd
  rw [coeff_mul_X_pow']
  by_cases e : i.val ≤ d
  · rw [ite_eq_left e, jet_eq.mp hp (d-i.val) (by omega), coeff_C_mul_X_pow]
    by_cases ed : d-i.val = m
    · rw [ite_eq_left ed]
      by_cases eq : i = h
      · subst h; simp [show d = m+i.val by omega, ha le_rfl]
      · simp [ha (by omega), eq]
    · split_ifs <;> first | rfl | omega
  · rw [ite_eq_right e]
    split_ifs <;> first | rfl | omega

end Jets
end

-- Four actual Laurent legs. Split each word with the equivalence used by Frozen.
open Polynomial Finset Frozen
open LaurentPolynomial (T)
noncomputable section
namespace Jets
variable {K : Type} [Field K] {m k b : ℕ}

def join (u : Word m) (g : Word k) : Word (m+k) := Fin.appendEquiv m k (u,g)

theorem split_sum {A : Type} [AddCommMonoid A] (f : Word (m+k) → A) :
    ∑ x, f x = ∑ u : Word m, ∑ g : Word k, f (join u g) := by
  rw [← (Fin.appendEquiv m k).sum_comp, Fintype.sum_prod_type]
  rfl

theorem phase_join (K : Type) [Field K] (u i : Word m) (g v : Word k) :
    phase K (join u g, join i v) = toLaurent (C (chi K u i) * C (chi K g v)) := by
  rw [phaseSplit]
  simp only [splitIn, join, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, Equiv.symm_apply_apply, Equiv.prodProdProdComm_apply]
  simp only [phase, chi, map_mul, map_pow, map_neg, map_one]

def leftA (U : Fin b → Word m → Word k → K[X]) : Leg K (m+k) b :=
  fun i x =>
    let p := (Fin.appendEquiv m k).symm x
    toLaurent (U i p.1 p.2 * X ^ i.val)

def leftC (V : Fin b → Word m → Word k → K[X]) : Leg K (m+k) b :=
  fun h x =>
    let p := (Fin.appendEquiv m k).symm x
    T (-((m + h.val : ℕ) : ℤ)) * toLaurent (V h p.1 p.2)

def rightB (K : Type) [Field K] (m k : ℕ) : Leg K (m+k) (2^m) :=
  fun j y => if (code m).symm j = ((Fin.appendEquiv m k).symm y).1 then 1 else 0

def rightD (R : Fin m → K[X]) (z : Word k → K) : Leg K (m+k) (2^m) :=
  fun j y =>
    let p := (Fin.appendEquiv m k).symm y
    if (code m).symm j = p.1 then
      toLaurent (dual (fun g => dil (z g) (W R p.1)) p.2) else 0

theorem right_sum [CharZero K] (R : Fin m → K[X]) (z : Word k → K)
    (u : Word m) (g : Word k) (j l : Fin (2^m)) :
    ∑ y, phase K (join u g,y) * rightB K m k j y * rightD R z l y =
      if j = l then toLaurent (signal R z ((code m).symm j) u g) else 0 := by
  classical
  rw [split_sum (m := m) (k := k)]
  rw [sum_eq_single_of_mem ((code m).symm j) (mem_univ _)]
  · by_cases e : j = l
    · subst l
      have h (v : Word k) : chi K g v = chi K v g := chi_symm K g v
      simp only [phase_join, h]
      simp only [rightB, rightD, join, Equiv.symm_apply_apply, ite_true, mul_one]
      simp only [← map_mul toLaurent, mul_assoc, ← map_sum toLaurent, ← mul_sum, invert, signal]
    · have ne : (code m).symm l ≠ (code m).symm j := (code m).symm.injective.ne (Ne.symm e)
      simp [rightD, join, ne, e]
  · intro i _ hi
    simp [rightB, join, Ne.symm hi]

def total (U V : Fin b → Word m → Word k → K[X]) (R : Fin m → K[X]) (z : Word k → K)
    (i h : Fin b) (j : Fin (2^m)) : K[X] :=
  ∑ u, ∑ g, U i u g * V h u g * signal R z ((code m).symm j) u g

theorem assembled [CharZero K] (U V : Fin b → Word m → Word k → K[X])
    (R : Fin m → K[X]) (z : Word k → K) (i h : Fin b) (j l : Fin (2^m)) :
    entry (leftA U) (rightB K m k) (leftC V) (rightD R z) (i,j) (h,l) =
      if j = l then T (-((m+h.val : ℕ) : ℤ)) * toLaurent (total U V R z i h j * X^i.val)
      else 0 := by
  unfold entry
  rw [Fintype.sum_prod_type, split_sum (m := m) (k := k)]
  have aux (u : Word m) (g : Word k) :
      (∑ y, term (leftA U) (rightB K m k) (leftC V) (rightD R z) (i,j) (h,l) (join u g,y)) =
        leftA U i (join u g) * leftC V h (join u g) *
          (if j = l then toLaurent (signal R z ((code m).symm j) u g) else 0) := by
    rw [← right_sum R z u g j l, mul_sum]
    apply sum_congr rfl
    intro y _
    unfold term
    dsimp only
    ac_rfl
  simp only [aux]
  split
  · simp only [leftA, leftC, join, Equiv.symm_apply_apply, total, sum_mul, map_sum,
      mul_sum, map_mul]
    exact sum_congr rfl fun u _ => sum_congr rfl fun g _ => by ac_rfl
  · simp
end Jets
end

-- Blocks over the ground field, the score sequence, and its sharp upper bound.
open Polynomial Finset Frozen
noncomputable section
namespace Jets

theorem blocks (K : Type) [Field K] [CharZero K] (m k : ℕ) (hn : 0 < m+k) (hr : m < 2^k) :
    Realizes K (m+k) (2^m) (2^m) := by
  let b := 2^m
  let q := b-1
  have hb : 0 < b := by unfold b; positivity
  have hq : m ≤ q := by
    have h : m < b := Nat.lt_two_pow_self
    omega
  obtain ⟨R,hR,hs⟩ := basis K m (b+m) (Nat.le_add_right _ _)
  obtain ⟨z,_,H,hh⟩ := nodes K hr
  obtain ⟨rho,hrho⟩ := entry_jet hR hh hq (by omega)
  unfold Spans at hs
  choose v hv using hs
  let rev (i : Fin b) : Fin b := ⟨q-i.val, by omega⟩
  let F (i : Fin b) (u : Word m) (g : Word k) :=
    lin (fun t => signal R z t u g) (v i)
  let U (i : Fin b) := F (rev i)
  let V (h : Fin b) (u : Word m) (g : Word k) := rho u g * F h u g
  refine ⟨hn, hb, hb, leftA U, rightB K m k, leftC V, rightD R z, ?_⟩
  rintro ⟨i,j⟩ ⟨h,l⟩
  rw [assembled]
  by_cases e : j = l
  · subst l
    simp only [Prod.mk.injEq, and_true, ite_true]
    let t := (code m).symm j
    let a := (lin (W R) (v (rev i)) * W R t * lin (W R) (v h)).coeff q
    have ht : J (b+m) (total U V R z i h j) = J (b+m) (C a * X^m) := by
      refine Eq.trans ?_ (hrho t (v (rev i)) (v h))
      apply congrArg (J (b+m))
      refine sum_congr rfl fun u _ => sum_congr rfl fun g _ => ?_
      unfold U V F t
      ac_rfl
    exact shifted i h _ a ht (triangular i h _ _ _ (hv (rev i)) (hv h) (W_zero hR t))
  · simp only [Prod.mk.injEq, e, and_false, ite_false]
    exact (leading_iff _ _).mpr ⟨0, map_zero _, map_zero _⟩

theorem cutoff (k : ℕ) (hk : 5 ≤ k) : k^2 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul_right k hk]

theorem attained (K : Type) [Field K] [CharZero K] (k : ℕ) (hk : 5 ≤ k) :
    (k : ℝ) / (k+1) ∈ Scores K := by
  refine ⟨k^2+k, 2^(k^2), 2^(k^2), blocks K _ _ (by omega) (cutoff k hk), ?_⟩
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold score logTwo
  push_cast
  rw [← pow_add, Real.log_pow]
  push_cast
  field_simp
  ring

theorem above (K : Type) [Field K] [CharZero K] (r : ℝ) (hr : r < 1) :
    ∃ s ∈ Scores K, r < s := by
  have hg : 0 < 1 - r := sub_pos.mpr hr
  obtain ⟨k,hk⟩ := exists_nat_gt (max (5:ℝ) (r / (1 - r)))
  obtain ⟨h5,hl⟩ := max_lt_iff.mp hk
  have h5' : 5 < k := by exact_mod_cast h5
  refine ⟨_, attained K k h5'.le, ?_⟩
  rw [lt_div_iff₀ (by positivity : 0 < (k:ℝ)+1)]
  linarith [(div_lt_iff₀ hg).mp hl]

end Jets

theorem rate_one_charZero (K : Type) [Field K] [CharZero K] : Frozen.rate K = 1 := by
  apply le_antisymm ((Frozen.rateIsLUB K).2 (Frozen.unitUpper K))
  by_contra! h
  obtain ⟨s,hs,gt⟩ := Jets.above K _ h
  exact (not_le_of_gt gt) ((Frozen.rateIsLUB K).1 hs)

theorem rate_one (K : Type) [Field K] [NumberField K] : Frozen.rate K = 1 :=
  rate_one_charZero K

theorem rate_rat : Frozen.rate ℚ = 1 := rate_one_charZero ℚ
end
