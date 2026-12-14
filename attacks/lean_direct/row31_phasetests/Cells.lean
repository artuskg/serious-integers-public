import row31_phasetests.Recover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace Row31.Hermite.Sym
open Polynomial
variable (v : ℕ → ℝ)

def joint (ps : Family) (a : Poly) :=
  ps.foldl (fun g p => if p.1.length ≤ 1 then g else mul g p.1) a

lemma mul_length {a b : Poly} (ha : a ≠ []) (hb : b ≠ []) :
    (mul a b).length = a.length + b.length - 1 := by
  have h : 0 < b.length := List.length_pos_iff.mpr hb
  induction a with
  | nil => contradiction
  | cons x a ih =>
    have he : (mul (x::a) b).length = max b.length ((mul a b).length+1) := by
      change (add (scale x b) (scalar 0 :: mul a b)).length = _
      simp [add,scale]
    rw [he,List.length_cons]
    by_cases hz : a = []
    · simp only [hz,mul,List.foldr_nil,List.length_nil]; omega
    · rw [ih hz]; omega

def Full (a : Poly) : Prop :=
  Plain v a ∧ read v a ≠ 0 ∧ (read v a).natDegree + 1 = a.length

lemma joint_spec (ps : Family) (hps : Good v ps) (a : Poly) (ha : Full v a) :
    Full v (joint ps a) ∧ read v a ∣ read v (joint ps a) ∧
    ∀ b ∈ ps, read v b.1 = 0 ∨ read v b.1 ∣ read v (joint ps a) := by
  induction ps generalizing a with
  | nil => exact ⟨ha,dvd_refl _,by simp⟩
  | cons b ps ih =>
    obtain ⟨p,s⟩ := b
    simp only [Good,List.forall_mem_cons] at hps
    simp only [joint,List.foldl_cons,List.forall_mem_cons]
    by_cases h : p.length ≤ 1
    · simp only [h,↓reduceIte]
      obtain ⟨ht,hd,hr⟩ := ih hps.2 a ha
      refine ⟨ht,hd,?_,hr⟩
      by_cases hn : read v p = 0
      · exact Or.inl hn
      apply Or.inr
      apply IsUnit.dvd
      rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree hn,degree v hps.1,Nat.sub_eq_zero_of_le h]
      rfl
    · simp only [h,↓reduceIte]
      have hn : p ≠ [] := by intro he; simp [he] at h
      have haz : a ≠ [] := by intro he; exact ha.2.1 (by simp [he,read])
      have hp := not_zero v hps.1 hn
      have he := read_mul v ha.1 hps.1.1
      have hf : Full v (mul a p) := by
        refine ⟨plain_mul v ha.1 hps.1.1,he.trans_ne (mul_ne_zero ha.2.1 hp),?_⟩
        rw [he,natDegree_mul ha.2.1 hp,degree v hps.1,mul_length haz hn,← ha.2.2]
        omega
      obtain ⟨ht,hd,hr⟩ := ih hps.2 _ hf
      rw [he] at hd
      exact ⟨ht,dvd_trans (dvd_mul_right _ _) hd,.inr (dvd_trans (dvd_mul_left _ _) hd),hr⟩

def P (ps : Family) (i : Fin ps.length) := read v (ps.get i).1
def target (ps : Family) (i : Fin ps.length) := (ps.get i).2
def jointOf (ps : Family) := joint ps [scalar 1]

theorem joint_full (ps : Family) (hps : Good v ps) :
    Full v (jointOf ps) ∧ ∀ i, P v ps i = 0 ∨ P v ps i ∣ read v (jointOf ps) := by
  have h : Full v [scalar 1] := by simp [Full,Plain,read]
  obtain ⟨h₁,_,h₃⟩ := joint_spec v ps hps _ h
  exact ⟨h₁,List.forall_mem_iff_get.mp h₃⟩

lemma accept_iff (ps : Family) (x : ℝ) :
    accepts v ps x ↔ target ps = pattern (P v ps) x := by
  rw [accepts,List.forall_mem_iff_get,funext_iff]
  exact forall_congr' fun _ => eq_comm

lemma end_iff (ps : Family) (neg : Bool) :
    endMatch v neg ps ↔ target ps = (if neg then leftSigns (P v ps) else rightSigns (P v ps)) := by
  rw [endMatch,List.forall_mem_iff_get,funext_iff]
  cases neg <;> exact forall_congr' fun _ => eq_comm

lemma affine_hit (p : ℝ[X]) (hd : p.natDegree = 1) (s : Fin 3) :
    ∃ x, signOf (p.eval x) = s := by
  have hn : p.coeff 1 ≠ 0 := by
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hd)
  refine ⟨((node s : ℝ) - p.coeff 0) / p.coeff 1,?_⟩
  have he : p.eval (((node s : ℝ) - p.coeff 0) / p.coeff 1) = (node s : ℝ) := by
    conv_lhs => arg 2; rw [eq_X_add_C_of_natDegree_le_one hd.le]
    rw [eval_add,eval_mul,eval_C,eval_C,eval_X,mul_div_cancel₀ _ hn,sub_add_cancel]
  rw [he]
  fin_cases s <;> norm_num [node,signOf]

lemma shortcut (ps : Family) (hps : Good v ps) (hlen : ps.length = 1)
    (hh : (jointOf ps).length = 2) : ∃ x, accepts v ps x := by
  obtain ⟨⟨p,s⟩,rfl⟩ := List.length_eq_one_iff.mp hlen
  simp only [jointOf,joint,List.foldl_cons,List.foldl_nil] at hh
  have h : 1 < p.length := by
    by_contra! he
    simp [he] at hh
  simp only [h.not_ge,↓reduceIte] at hh
  rw [mul_length (by simp) (by intro he; simp [he] at h),List.length_cons,List.length_nil] at hh
  have hd := degree v (p := p) (hps (p,s) (by simp))
  obtain ⟨x,hx⟩ := affine_hit (read v p) (by omega) s
  exact ⟨x,by simp [accepts,hx]⟩

def afterTails (ps : Family) : QF :=
  let h := jointOf ps
  if h.length ≤ 1 then .flag false
  else if ps.length = 1 ∧ h.length = 2 then .flag true
  else rootTest (mul h (deriv h)) ps

lemma decision (kernels : KernelSpec) (ps : Family) (hps : Good v ps) :
    (∃ x, accepts v ps x) ↔ endMatch v false ps ∨ endMatch v true ps ∨
      (afterTails ps).eval v = true := by
  let h := jointOf ps
  let H := read v h
  obtain ⟨⟨hp,hn,hdeg⟩,hd⟩ := joint_full v ps hps
  change H.natDegree + 1 = h.length at hdeg
  simp only [end_iff, Bool.false_eq_true, ↓reduceIte]
  unfold afterTails
  by_cases hc : h.length ≤ 1
  · have hH : H.natDegree = 0 := by omega
    have he (x : ℝ) : pattern (P v ps) x = rightSigns (P v ps) ∧
        pattern (P v ps) x = leftSigns (P v ps) := by
      have ht (i : Fin ps.length) : (P v ps i).natDegree = 0 := by
        rcases hd i with hi|hi
        · simp [hi]
        exact Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd hi hn).trans hH.le)
      constructor <;> funext i <;> simp only [pattern,rightSigns,leftSigns,leadingCoeff,ht,
        pow_zero,mul_one] <;> rw [show (P v ps i).eval x = (P v ps i).coeff 0 by
          conv_lhs => arg 2; rw [eq_C_of_natDegree_eq_zero (ht i)]
          exact eval_C]
    simp only [show (jointOf ps).length ≤ 1 from hc,↓reduceIte,QF.eval,Bool.false_eq_true,
      or_false,accept_iff,← (he 0).2,← (he 0).1]
    exact ⟨fun ⟨x,hx⟩ => .inl (hx.trans ((he x).1.trans (he 0).1.symm)),
      fun heq => ⟨0,heq.elim id id⟩⟩
  · simp only [show ¬(jointOf ps).length ≤ 1 from hc,↓reduceIte]
    by_cases ha : ps.length = 1 ∧ (jointOf ps).length = 2
    · exact ⟨fun _ => .inr (.inr (by simp [ha,QF.eval])),fun _ => shortcut v ps hps ha.1 ha.2⟩
    have hder : derivative H ≠ 0 := by
      intro hz
      have hn' : H.natDegree = 0 := by
        conv_lhs => rw [eq_C_of_derivative_eq_zero hz]
        simp
      omega
    have hmul : read v (mul h (deriv h)) = H * derivative H := by
      rw [read_mul v hp (plain_deriv v hp),read_deriv]
    have ht := root_spec v kernels (mul h (deriv h)) (plain_mul v hp (plain_deriv v hp))
      (hmul.trans_ne (mul_ne_zero hn hder)) ps hps
    rw [hmul] at ht
    change ¬(ps.length = 1 ∧ h.length = 2) at ha
    simp only [ha,↓reduceIte,show jointOf ps = h from rfl,ht,accept_iff]
    rw [or_left_comm]
    obtain ⟨T,hT⟩ := reduced_exists (mul_ne_zero hn hder)
    have he := hermite_decision hn hder hT (P v ps) hd (target ps)
    rw [realizes_iff _ _ _ (moment_eq (mul_ne_zero hn hder) hT (P v ps))] at he
    exact he

def testFamily (ps : Family) : QF :=
  tail false ps (fun b => if b then .flag true else
    tail true ps (fun a => if a then .flag true else afterTails ps))

lemma cell_eq (c : Clause) : cell c = ready c testFamily := by
  unfold cell realize
  apply congrArg (ready c)
  funext ps
  unfold testFamily
  apply congrArg (tail false ps)
  funext b
  cases b
  · dsimp only [Bool.false_eq_true,↓reduceIte]
    apply congrArg (tail true ps)
    funext a
    cases a
    · dsimp only [Bool.false_eq_true,↓reduceIte]
      unfold afterTails jointOf joint
      dsimp only
      split_ifs <;> rfl
    · rfl
  · rfl

theorem cells_of_kernels (h : KernelSpec) : CellSpec := by
  intro c v
  obtain ⟨ps,hps,he,hk⟩ := process_spec v c testFamily
  rw [cell_eq,hk,← show (∃ x, accepts v ps x) ↔ _ from exists_congr he,decision v h ps hps]
  unfold testFamily
  obtain ⟨b,hb,eb⟩ := tail_spec v false ps hps (fun b => if b then .flag true else
    tail true ps (fun a => if a then .flag true else afterTails ps))
  obtain ⟨a,ha,ea⟩ := tail_spec v true ps hps (fun a => if a then .flag true else afterTails ps)
  rw [eb,← hb,← ha]
  cases b <;> cases a <;> simp [ea,QF.eval]

end Row31.Hermite.Sym

namespace Row31.Hermite

theorem decide_formula (h : Sym.KernelSpec) (p : Formula) : truth p ↔ evalBool p = true :=
  evalBool_spec (Sym.cells_of_kernels h) p

end Row31.Hermite
end
