import R09Trace80Freeze

open scoped NumberField nonZeroDivisors Matrix
namespace R09Trace80

theorem bit_ext (a b : Bit) : (a = 0 ↔ b = 0) → a = b := by
  exact (by decide : ∀ a b : Bit, (a = 0 ↔ b = 0) → a = b) a b

theorem bit_double (a : Bit) : a + a = 0 :=
  (by decide : ∀ x : Bit, x + x = 0) a

namespace Place
variable (D : Place)

theorem high {n : ℕ} (h : D.e ≤ n) : D.π ^ n = 0 :=
  zero_dvd_iff.mp (D.nil ▸ pow_dvd_pow D.π h : (0 : D.R) ∣ D.π ^ n)

theorem top_kernel (x : D.R) (h : D.π ^ (D.e - 1) * x = 0) : D.π ∣ x := by
  rw [← D.ker]
  by_contra hx
  obtain ⟨b,hb⟩ := D.onto (D.res x)⁻¹
  obtain ⟨z,hz⟩ := (D.ker (1 - x*b)).mp (by rw [map_sub,map_one,map_mul,hb,mul_inv_cancel₀ hx,sub_self])
  apply D.last
  have he := D.pos
  calc
    _ = D.π ^ (D.e - 1) * (1 - x*b) := by rw [mul_sub,mul_one,← mul_assoc,h,zero_mul,sub_zero]
    _ = 0 := by rw [hz,← mul_assoc,← pow_succ,D.high (by omega),zero_mul]

theorem annihilate (n m : ℕ) (hm : n + m = D.e) (x : D.R) :
    D.π ^ n * x = 0 ↔ D.π ^ m ∣ x := by
  induction m generalizing n x with
  | zero => simp [show n = D.e by omega,D.nil]
  | succ m ih =>
    constructor
    · intro h
      have htop : D.π ^ (D.e - 1) * x = 0 := by
        rw [show D.e - 1 = m + n by omega, pow_add, mul_assoc,h,mul_zero]
      obtain ⟨a,ha⟩ := D.top_kernel x htop
      rw [ha,mul_left_comm] at h
      have ha' : D.π ^ (n+1) * a = 0 := by rw [pow_succ',mul_assoc,h]
      obtain ⟨b,hb⟩ := (ih (n+1) (by omega) a).mp ha'
      exact ⟨b,by rw [ha,hb,pow_succ',mul_assoc]⟩
    · rintro ⟨b,rfl⟩
      rw [← mul_assoc,← pow_add,hm,D.nil,zero_mul]

theorem orthogonal (n : ℕ) (hn : n ≤ D.e) (x : D.R) :
    (∀ y, D.T (x * (D.π ^ n * y)) = 0) ↔ D.π ^ (D.e - n) ∣ x := by
  rw [← D.annihilate n (D.e-n) (by omega)]
  constructor
  · intro h
    exact D.perfect _ (fun y => by rw [mul_comm _ x,mul_assoc]; exact h y)
  · intro h y
    rw [← mul_assoc,mul_comm x,h,zero_mul,map_zero]

variable {D} {w : D.R}

theorem lower (hw : characteristic D w) : D.π ^ (D.e / 2) ∣ w := by
  let n := D.e - D.e / 2
  have eq : D.e - n = D.e / 2 := by unfold n; omega
  rw [← eq]
  apply (D.orthogonal n (by unfold n; omega) w).mp
  intro y
  rw [mul_comm,← hw,mul_pow,← pow_mul,D.high (by unfold n; omega),zero_mul,map_zero]

theorem sharp (hw : characteristic D w) (ho : Odd D.e) :
    ¬ D.π ^ (D.e / 2 + 1) ∣ w := by
  obtain ⟨m,hm⟩ := ho
  have he : D.e = 2*m+1 := by omega
  rw [show D.e / 2 = m by omega]
  intro h
  have ort := (D.orthogonal m (by omega) w).mpr (by rwa [show D.e - m = m + 1 by omega])
  apply D.last
  apply D.perfect
  intro y
  obtain ⟨u,hu⟩ := (frobeniusEquiv D.K 2).surjective (D.res y)
  change u ^ 2 = D.res y at hu
  obtain ⟨z,hz⟩ := D.onto u
  obtain ⟨v,hv⟩ := (D.ker (y - z ^ 2)).mp (by rw [map_sub,map_pow,hz,hu,sub_self])
  have ht : D.π ^ (D.e - 1) * (y - z ^ 2) = 0 := by
    rw [hv,← mul_assoc,← pow_succ,D.high (by omega),zero_mul]
  rw [mul_sub] at ht
  rw [sub_eq_zero.mp ht,show D.e-1=m*2 by omega,pow_mul,← mul_pow,hw,mul_comm,ort]

theorem odd_nonzero (hw : characteristic D w) (ho : Odd D.e) :
    ∃ k, correction D w k ≠ 0 := by
  by_contra! hz
  have hz' := D.perfect (w ^ 2) (fun y => by rw [mul_comm]; exact hz y)
  apply sharp hw ho
  obtain ⟨a,ha⟩ := lower hw
  obtain ⟨m,hm⟩ := ho
  rw [ha,mul_pow,← pow_mul,show D.e/2 * 2 = D.e - 1 by omega] at hz'
  have hres := (D.ker _).mpr (D.top_kernel _ hz')
  rw [map_pow,pow_eq_zero_iff (by decide : 2 ≠ 0)] at hres
  obtain ⟨b,hb⟩ := (D.ker _).mp hres
  exact ⟨b,by rw [ha,hb,pow_succ,mul_assoc]⟩

theorem kill_AS (hw : characteristic D w) (b : D.R) :
    correction D w (b ^ 2 + b) = 0 := by
  have h := hw (b*w)
  rw [mul_pow,mul_assoc,← sq] at h
  unfold correction
  rw [add_mul,map_add,h,bit_double]

variable (D)
theorem trace_AS (b : D.K) : residueTrace D (b ^ 2 + b) = 0 := by
  have h := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquiv Bit D.K 2) b
  rw [FiniteField.frobeniusAlgEquiv_apply, show Fintype.card Bit = 2 from ZMod.card 2] at h
  unfold residueTrace
  rw [map_add,h,bit_double]

/-- Add a rank-one correction to the Artin-Schreier map to obtain a permutation. -/
theorem trace_kernel (a : D.K) :
    residueTrace D a = 0 ↔ ∃ b : D.K, b ^ 2 + b = a := by
  constructor
  · intro ha
    let t := Algebra.trace Bit D.K
    obtain ⟨c,hc⟩ := Algebra.trace_surjective Bit D.K 1
    change t c = 1 at hc
    let f := fun b : D.K => b ^ 2 + b + (if t (c*b) = 0 then 0 else c)
    have tf (b) : t (f b) = t (c*b) := by
      have hb : t (b^2+b) = 0 := D.trace_AS b
      unfold f
      rw [map_add,hb,zero_add]
      split
      · next h => rw [map_zero,h]
      · next h => rw [hc]; exact bit_ext _ _ (iff_of_false one_ne_zero h)
    have inj : Function.Injective f := by
      intro x y h
      have ht : t (c*x) = t (c*y) := by rw [← tf,h,tf]
      unfold f at h
      rw [ht,add_left_inj] at h
      have hf : (x-y)*(x+y+1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hf with hxy | hxy
      · exact sub_eq_zero.mp hxy
      · have ht' := congrArg (fun z => t (c*z)) hxy
        simp only [mul_add,mul_one,mul_zero,map_add,map_zero,ht,bit_double,zero_add,hc] at ht'
        exact False.elim (one_ne_zero ht')
    obtain ⟨b,hb⟩ := Finite.surjective_of_injective inj a
    have hz : t (c*b) = 0 := by rw [← tf,hb]; exact ha
    exact ⟨b,by simpa only [f,hz,ite_true,add_zero] using hb⟩
  · rintro ⟨b,rfl⟩
    exact D.trace_AS b

theorem AS_add (a b : D.R) :
    (a+b)^2 + (a+b) = (a^2+a)+(b^2+b) := by
  rw [add_sq, show (2 : D.R) = 0 by simpa using CharP.cast_eq_zero D.R 2]
  ring

theorem nil_AS (x : D.R) (n : ℕ) (h : x ^ n = 0) : ∃ a, a ^ 2 + a = x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at h
    have hk := congrArg D.res h
    rw [map_one,map_zero] at hk
    exact False.elim (one_ne_zero hk)
  | succ n ih =>
    by_cases hn : n = 0
    · rw [hn,pow_one] at h
      exact ⟨0,by simp [h]⟩
    have hx : (x ^ 2) ^ n = 0 := by
      rw [← pow_mul]
      exact zero_dvd_iff.mp (h ▸ pow_dvd_pow x (by omega : n+1 ≤ 2*n) : (0 : D.R) ∣ _)
    obtain ⟨b,hb⟩ := ih _ hx
    have hh : (2 : D.R) = 0 := by simpa using CharP.cast_eq_zero D.R 2
    refine ⟨b+x,?_⟩
    rw [D.AS_add,hb,← add_assoc,← two_mul,hh,zero_mul,zero_add]

theorem trace_kernel_lift (k : D.R) :
    residueTrace D (D.res k) = 0 ↔ ∃ a, a ^ 2 + a = k := by
  rw [D.trace_kernel]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨c,hc⟩ := D.onto b
    obtain ⟨d,hd⟩ := (D.ker (k-(c^2+c))).mp (by rw [map_sub,map_add,map_pow,hc,hb,sub_self])
    obtain ⟨a,ha⟩ := D.nil_AS (k-(c^2+c)) D.e (by rw [hd,mul_pow,D.nil,zero_mul])
    exact ⟨a+c,by rw [D.AS_add,ha,sub_add_cancel]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨D.res a,by rw [map_add,map_pow]⟩

variable {D}
theorem identify (hw : characteristic D w) (ho : Odd D.e) (k : D.R) :
    correction D w k = residueTrace D (D.res k) := by
  have hz (b) (hb : residueTrace D (D.res b) = 0) : correction D w b = 0 := by
    obtain ⟨z,rfl⟩ := (D.trace_kernel_lift b).mp hb
    exact kill_AS hw z
  apply bit_ext
  refine ⟨fun h => ?_,hz k⟩
  by_contra hk
  obtain ⟨y,hy⟩ := odd_nonzero hw ho
  have hy' : residueTrace D (D.res y) ≠ 0 := fun he => hy (hz y he)
  have eq := bit_ext _ _ (iff_of_false hy' hk)
  have ht := hz (y-k) (by unfold residueTrace at *; rw [map_sub,map_sub,eq,sub_self])
  unfold correction at *
  rw [sub_mul,map_sub,h,sub_zero] at ht
  exact hy ht

end Place

theorem localLaw : LocalLaw := by
  intro D w hw
  have hlow := Place.lower hw
  have evenCase (he : Even D.e) : w ^ 2 = 0 ∧ ∀ k, correction D w k = 0 := by
    obtain ⟨a,ha⟩ := hlow
    obtain ⟨m,hm⟩ := he
    have h : w ^ 2 = 0 := by
      rw [ha,mul_pow,← pow_mul,D.high (by omega),zero_mul]
    exact ⟨h,fun k => by simp [correction,h]⟩
  refine ⟨D.orthogonal,hlow,evenCase,fun ho => ⟨Place.sharp hw ho, Place.odd_nonzero hw ho⟩,
    Place.kill_AS hw,?_,D.trace_kernel⟩
  intro k
  rcases Nat.even_or_odd D.e with he | ho
  · rw [(evenCase he).2]
    obtain ⟨m,hm⟩ := he
    rw [hm,Nat.cast_add,bit_double,zero_mul]
  · rw [Place.identify hw ho]
    obtain ⟨m,hm⟩ := ho
    rw [hm,Nat.cast_add,Nat.cast_mul,Nat.cast_two,show (2 : Bit) = 0 by decide,zero_mul,
      zero_add,Nat.cast_one,one_mul]

section Norm

noncomputable def modFour : ℤ_[2] →+* ZMod 4 := PadicInt.toZModPow 2

theorem det_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ_[2]) :
    modFour (Matrix.det (1 + 4 • M)) = 1 := by
  have hz : 4 • modFour.mapMatrix M = 0 := by
    ext i j
    rw [Matrix.smul_apply, nsmul_eq_mul, Matrix.zero_apply]
    rw [show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul]
  rw [RingHom.map_det,map_add,map_one,map_nsmul,hz,add_zero,Matrix.det_one]

theorem negative_impossible (u : ℤ_[2]) (hu : modFour u = 1) (x : ℚ_[2]) :
    x ^ 2 ≠ -(u : ℚ_[2]) := by
  intro hx
  have hle : ‖x‖ ^ 2 ≤ 1 := by
    rw [← norm_pow,hx,norm_neg,← PadicInt.norm_def]
    exact PadicInt.norm_le_one u
  let z : ℤ_[2] := ⟨x, by nlinarith⟩
  have he : z ^ 2 = -u := by
    apply Subtype.ext
    rw [PadicInt.coe_pow,PadicInt.coe_neg]
    exact hx
  have hh := congrArg modFour he
  rw [map_pow,map_neg,hu] at hh
  exact (by decide : ∀ a : ZMod 4, a ^ 2 ≠ -1) _ hh

theorem normLaw : NormLaw := by
  intro N d
  suffices h : N = d.q ^ 2 from ⟨d.q,h.trans (sq _)⟩
  rcases d.signed with h | h
  · exact h
  by_cases hq : d.q = 0
  · simp [h,hq]
  have ha := d.localNorm
  conv_lhs at ha => rw [h,Rat.cast_neg,Rat.cast_pow]
  have hg : d.g ≠ 0 := by
    intro hg
    rw [hg,zero_pow (by decide : 2 ≠ 0),zero_mul,neg_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)] at ha
    exact hq (by exact_mod_cast ha)
  exfalso
  apply negative_impossible _ (det_one d.M) ((d.q : ℚ_[2]) / d.g)
  rw [div_pow,div_eq_iff (pow_ne_zero 2 hg)]
  linear_combination -ha

open NumberField FractionalIdeal
theorem norm_sign {F : Type} [Field F] [NumberField F] {σ : F} {B : FI F}
    (h : principal σ = B ^ 2) :
    Algebra.norm ℚ σ = absNorm B ^ 2 ∨ Algebra.norm ℚ σ = -(absNorm B ^ 2) := by
  have hn := congrArg absNorm h
  unfold principal at hn
  rw [absNorm_span_singleton,map_pow] at hn
  rcases le_total 0 (Algebra.norm ℚ σ) with hp | hn'
  · left; rwa [abs_of_nonneg hp] at hn
  · right; rw [abs_of_nonpos hn'] at hn; linarith

end Norm

section Lattices
open NumberField FractionalIdeal
variable {F : Type} [Field F] [NumberField F]

theorem dual_scaled {β : F} {I : FI F} (hb : β ≠ 0) (hi : principal β * delta F = I ^ 2) :
    SelfDual β I⁻¹ := by
  have hδ : delta F ≠ 0 := coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  have hp : principal β ≠ 0 := spanSingleton_ne_zero_iff.mpr hb
  have hI : I ≠ 0 := by
    intro hz
    exact (mul_ne_zero hp hδ) (by rw [hi,hz]; simp)
  have hdual : FractionalIdeal.dual ℤ ℚ I⁻¹ = principal β * I⁻¹ := by
    have hδ' : (delta F)⁻¹ = FractionalIdeal.dual ℤ ℚ (1 : FI F) := by
      unfold delta
      rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F),inv_inv]
    rw [dual_inv,← hδ']
    apply mul_right_cancel₀ (mul_ne_zero hI hδ)
    calc
      _ = I ^ 2 := by rw [mul_comm I (delta F)]; field_simp
      _ = _ := by rw [← hi]; field_simp
  intro x
  have scaled : x ∈ I⁻¹ ↔ β*x ∈ FractionalIdeal.dual ℤ ℚ I⁻¹ := by
    rw [hdual,principal,mem_singleton_mul]
    constructor
    · exact fun h => ⟨x,h,rfl⟩
    · rintro ⟨a,ha,he⟩
      rwa [mul_left_cancel₀ hb he]
  rw [scaled,mem_dual (inv_ne_zero hI)]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  change (∃ z : ℤ, (z : ℚ) = Algebra.trace ℚ F (β*x*y)) ↔ _
  exact exists_congr fun _ => eq_comm

theorem latticeLaw : LatticeLaw := by
  intro F _ _ σ β I B hs hb hi hB
  refine ⟨dual_scaled hb hi, dual_scaled (mul_ne_zero hb hs) ?_⟩
  have hm : principal (β * σ) = principal β * principal σ :=
    (spanSingleton_mul_spanSingleton β σ).symm
  rw [hm,mul_right_comm,hi,hB,mul_pow]

end Lattices

section Transport

theorem mask4 (a : Oct) : 4 * a = 0 ↔ parity a = 0 :=
  (by decide : ∀ x : Oct, 4 * x = 0 ↔ parity x = 0) a

theorem parity4 (a : Oct) : parity (4*a) = 0 :=
  (by decide : ∀ x : Oct, parity (4*x) = 0) a

namespace Packet
variable (P : Packet)

theorem times4 (x : P.O) : P.T (4*x) = 4 * P.T x := by
  simpa only [nsmul_eq_mul,Nat.cast_ofNat] using map_nsmul P.T 4 x

theorem change_form (x : P.O) :
    P.T ((1+4*P.κ) * x) = P.T x + 4 * P.T (P.κ * x) := by
  rw [add_mul,one_mul,mul_assoc,map_add,P.times4]

theorem char_v (x : P.O) : parity (P.T (x^2)) = parity (P.T (x*P.v)) := by
  simpa only [P.change_form,map_add,parity4,add_zero] using P.cv x

theorem factor_char (a : P.O) (h : ∀ x, parity (P.T (x^2)) = parity (P.T (x*a)))
    (i : Fin P.n) : characteristic (P.D i) (P.red a i) := by
  intro x
  obtain ⟨y,hy⟩ := P.onto (Pi.single i x)
  have hh := h y
  rw [P.trace,P.trace,map_pow,map_mul,hy,Fintype.sum_eq_single i,Fintype.sum_eq_single i] at hh
  · simpa only [Pi.pow_apply,Pi.mul_apply,Pi.single_eq_same] using hh
  · intro j hj
    rw [Pi.mul_apply,Pi.single_eq_of_ne hj,zero_mul,map_zero]
  · intro j hj
    rw [Pi.pow_apply,Pi.single_eq_of_ne hj,zero_pow (by decide : 2 ≠ 0),map_zero]

theorem same_class : (2 : P.O) ∣ P.v - P.w := by
  rw [← P.ker,map_sub,sub_eq_zero]
  funext i
  apply sub_eq_zero.mp
  apply (P.D i).perfect
  intro y
  rw [mul_comm,mul_sub,map_sub,← P.factor_char _ P.cw i,← P.factor_char _ P.char_v i,sub_self]

theorem lift_norm (z : P.O) : P.T ((P.w+2*z)^2) = P.base := by
  have h : parity (P.T (z*P.w+z^2)) = 0 := by
    rw [map_add,map_add,P.cw,bit_double]
  rw [show (P.w+2*z)^2 = P.w^2 + 4*(z*P.w+z^2) by ring,
    map_add,P.times4,(mask4 _).mpr h,add_zero]
  rfl

theorem transport :
    P.twist = P.base + 4 * P.T (P.κ * P.w ^ 2) := by
  obtain ⟨z,hz⟩ := P.same_class
  have hv : P.v = P.w + 2*z := by rw [← hz]; ring
  unfold twist
  rw [P.change_form,hv,P.lift_norm]
  have step : P.κ * (P.w + 2*z)^2 = P.κ * P.w^2 + 4*(P.κ*(z*P.w+z^2)) := by ring
  rw [step,map_add,P.times4,mul_add,← mul_assoc,show (4 : Oct) * 4 = 0 by decide,
    zero_mul,add_zero]

theorem local_bit (i : Fin P.n) :
    P.bit i = (P.D i).e • P.ψ (P.p i) := by
  have ht := (localLaw (P.D i) _ (P.factor_char _ P.cw i)).2.2.2.2.2
  have h := bit_ext _ _ ((ht.2 ((P.D i).res (P.red P.κ i))).trans (P.split i).symm)
  unfold bit
  rw [ht.1,h,nsmul_eq_mul]

theorem parity_sum : parity (P.T (P.κ * P.w ^ 2)) = ∑ i, P.bit i := by
  rw [P.trace,map_mul,map_pow]
  rfl

theorem cancellation : (∑ i, P.bit i) = 0 := by
  simp only [P.local_bit,← map_nsmul,← map_sum,P.two,map_zero]

end Packet

def signHom : Multiplicative Bit →* ℤ where
  toFun x := signOf x.toAdd
  map_one' := by decide
  map_mul' := by
    intro x y
    exact (by decide : ∀ a b : Bit, signOf (a+b) = signOf a * signOf b) x.toAdd y.toAdd

theorem sign_pow (b : Bit) (n : ℕ) : signOf (n • b) = signOf b ^ n :=
  map_pow signHom (Multiplicative.ofAdd b) n

theorem sign_product {ι : Type} [Fintype ι] (b : ι → Bit) :
    (∏ i, signOf (b i)) = signOf (∑ i, b i) := by
  have hm := map_prod signHom (fun i => Multiplicative.ofAdd (b i)) Finset.univ
  rw [← ofAdd_sum] at hm
  exact hm.symm

theorem transportLaw : TransportLaw := by
  intro P
  have hz := P.parity_sum.trans P.cancellation
  refine ⟨P.lift_norm,P.same_class,P.transport,?_,?_,hz,?_⟩
  · intro i
    rw [P.local_bit,sign_pow]
  · rw [sign_product,P.cancellation]; rfl
  · rw [P.transport,(mask4 _).mpr hz,add_zero]

end Transport

section Signatures

theorem signatureDifference {ι : Type} [Fintype ι] (b s : ι → Bool) :
    sig (twisted b s) - sig b = -2 * negativeSum b s := by
  unfold sig negativeSum twisted
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases b i <;> cases s i <;> decide

theorem signEquivalence {ι : Type} [Fintype ι] (b s : ι → Bool) :
    8 ∣ sig (twisted b s) - sig b ↔ 4 ∣ negativeSum b s := by
  rw [signatureDifference]
  omega

theorem signatureLaw : SignatureLaw := by
  intro ι _ b s P h
  have hd : 8 ∣ sig (twisted b s) - sig b := by
    have hh := (transportLaw P).2.2.2.2.2.2
    have he : ((sig (twisted b s) - sig b : ℤ) : Oct) = 0 := by
      rw [Int.cast_sub,h.base,h.twist,hh,sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp he
  exact ⟨signatureDifference b s,hd,(signEquivalence b s).mp hd⟩

theorem component : Component := ⟨localLaw,normLaw,transportLaw,signatureLaw⟩

theorem signs_mul {F : Type} [Field F] [NumberField F] {σ β : F}
    (hb : β ≠ 0) (hs : σ ≠ 0) :
    negatives (β*σ) = twisted (negatives β) (negatives σ) := by
  funext τ
  have hb' := (map_ne_zero_iff τ τ.injective).mpr hb
  have hs' := (map_ne_zero_iff τ τ.injective).mpr hs
  unfold negatives twisted
  rw [map_mul]
  rcases lt_or_gt_of_ne hb' with h | h <;> rcases lt_or_gt_of_ne hs' with k | k
  · simp [h,k,not_lt.mpr (mul_pos_of_neg_of_neg h k).le]
  · simp [h,not_lt.mpr k.le,mul_neg_of_neg_of_pos h k]
  · simp [not_lt.mpr h.le,k,mul_neg_of_pos_of_neg h k]
  · simp [not_lt.mpr h.le,not_lt.mpr k.le,not_lt.mpr (mul_pos h k).le]

theorem fieldFromBridges (H : Bridges) : FieldGoal := by
  intro F _ _ σ hs
  obtain ⟨u⟩ := H.norm F σ hs
  refine ⟨normLaw _ u,?_⟩
  intro β I hb hi
  obtain ⟨B,hB⟩ := H.ideals F σ hs
  have dl := latticeLaw F σ β I B hs.1 hb hi hB
  obtain ⟨P,hw⟩ := H.completion F σ β I B hs hb hi hB dl.1 dl.2
  rw [signs_mul hb hs.1]
  exact (signatureLaw _ _ _ P hw).2

theorem target : Target := ⟨component,latticeLaw,fieldFromBridges⟩

end Signatures

section Descent

open NumberField IsDedekindDomain

theorem unramified_multiplicity {R S : Type} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S] [Module.IsTorsionFree R S]
    [Module.Finite R S] [CharZero R]
    (hd : differentIdeal R S = ⊤) (I : Ideal R) (hI : I ≠ 0)
    (p : HeightOneSpectrum R) :
    ∃ Q : Ideal S, Prime Q ∧ Ideal.under R Q = p.asIdeal ∧
      multiplicity Q (I.map (algebraMap R S)) = multiplicity p.asIdeal I := by
  have hb : Ideal.under R (⊥ : Ideal S) ≤ p.asIdeal := by rw [Ideal.under_bot]; exact bot_le
  obtain ⟨Q,_,hQ,hp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal ⊥ hb
  have hq : Prime Q := Ideal.prime_of_isPrime (by
    intro h
    rw [h,Ideal.under_bot] at hp
    exact p.ne_bot hp.symm) hQ
  refine ⟨Q,hq,hp,?_⟩
  have dvdMap (J : Ideal R) : Q ∣ J.map (algebraMap R S) ↔ p.asIdeal ∣ J := by
    rw [Ideal.dvd_iff_le,Ideal.map_le_iff_le_comap,Ideal.dvd_iff_le,← hp]
  have he : multiplicity Q (p.asIdeal.map (algebraMap R S)) = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · rw [pow_one,dvdMap]
    · intro h
      have h' := pow_sub_one_dvd_differentIdeal R Q 2 p.ne_bot h
      rw [hd,show 2-1=1 by decide,pow_one,Ideal.dvd_iff_le,top_le_iff] at h'
      exact hQ.ne_top h'
  let n := multiplicity p.asIdeal I
  obtain ⟨J,hJ⟩ := pow_multiplicity_dvd p.asIdeal I
  have hnd : ¬ Q ∣ J.map (algebraMap R S) := by
    rw [dvdMap]
    rintro ⟨x,hx⟩
    apply (FiniteMultiplicity.of_prime_left p.prime hI).not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self n)
    exact ⟨x, by rw [hJ,hx,pow_succ,mul_assoc]⟩
  have h0 : I.map (algebraMap R S) ≠ 0 := Ideal.map_ne_bot_of_ne_bot hI
  have hp0 : p.asIdeal.map (algebraMap R S) ≠ 0 := Ideal.map_ne_bot_of_ne_bot p.ne_bot
  conv_lhs => rw [hJ,Ideal.map_mul,Ideal.map_pow]
  rw [hJ,Ideal.map_mul,Ideal.map_pow] at h0
  rw [multiplicity_mul hq (FiniteMultiplicity.of_prime_left hq h0),
    FiniteMultiplicity.multiplicity_pow hq (FiniteMultiplicity.of_prime_left hq hp0),he,
    multiplicity_eq_zero_of_not_dvd hnd,mul_one,add_zero]

theorem descend_square_ideal {R S : Type} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S] [Module.IsTorsionFree R S]
    [Module.Finite R S] [CharZero R]
    (hd : differentIdeal R S = ⊤) (I : Ideal R) (hI : I ≠ 0)
    (J : Ideal S) (hJ : I.map (algebraMap R S) = J ^ 2) :
    ∃ B : Ideal R, I = B ^ 2 := by
  have hj : J ≠ 0 := by
    intro hz
    exact (Ideal.map_ne_bot_of_ne_bot hI : I.map (algebraMap R S) ≠ ⊥) (by rw [hJ,hz]; simp)
  have even (p : HeightOneSpectrum R) :
      (multiplicity p.asIdeal I / 2) * 2 = multiplicity p.asIdeal I := by
    obtain ⟨Q,hq,_,hm⟩ := unramified_multiplicity hd I hI p
    rw [hJ,FiniteMultiplicity.multiplicity_pow hq (FiniteMultiplicity.of_prime_left hq hj)] at hm
    omega
  let f := fun p : HeightOneSpectrum R => p.asIdeal ^ (multiplicity p.asIdeal I / 2)
  have hs : Function.HasFiniteMulSupport f := by
    by_cases h : Function.HasFiniteMulSupport (fun p : HeightOneSpectrum R =>
        p.asIdeal ^ multiplicity p.asIdeal I)
    · apply Set.Finite.subset h
      intro p hp
      change p.asIdeal ^ multiplicity p.asIdeal I ≠ 1
      intro he
      have hz : multiplicity p.asIdeal I = 0 := by
        by_contra hn
        exact p.prime.not_isUnit (isUnit_of_dvd_one (he ▸ dvd_pow_self _ hn))
      exact hp (by simp [f,hz])
    · have ht := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
      rw [finprod_of_not_hasFiniteMulSupport h] at ht
      have hf : f = 1 := by
        funext p
        have hn : ¬ p.asIdeal ∣ I := by rw [← ht]; exact fun d => p.prime.not_isUnit (isUnit_of_dvd_one d)
        simp [f,multiplicity_eq_zero_of_not_dvd hn]
      rw [hf]; simp [Function.HasFiniteMulSupport]
  refine ⟨∏ᶠ p, f p,?_⟩
  rw [finprod_pow hs]
  simp only [f,← pow_mul,even]
  exact (Ideal.finprod_heightOneSpectrum_pow_multiplicity hI).symm

open FractionalIdeal
variable {F : Type} [Field F] [NumberField F]

theorem square_of_integral {E : Type} [Field E] [NumberField E] [Algebra F E]
    (hd : differentIdeal (𝓞 F) (𝓞 E) = ⊤) (x : 𝓞 F) (hx : x ≠ 0)
    (s : IsSquare (algebraMap F E (algebraMap (𝓞 F) F x))) :
    ∃ B : FI F, principal (algebraMap (𝓞 F) F x) = B ^ 2 := by
  obtain ⟨y,hy⟩ := s
  have hy' : algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) x) = y^2 := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 F) F E,hy,sq]
  have hint : IsIntegral (𝓞 E) y :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [← hy']; exact isIntegral_algebraMap)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have he : algebraMap (𝓞 F) (𝓞 E) x = z ^ 2 := by
    apply IsFractionRing.injective (𝓞 E) E
    rw [hy',map_pow,hz]
  have hm : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (Ideal.span {x}) = Ideal.span {z} ^ 2 := by
    rw [Ideal.map_span,Set.image_singleton,he,Ideal.span_singleton_pow]
  obtain ⟨B,hB⟩ := descend_square_ideal hd _ (mt Ideal.span_singleton_eq_bot.mp hx) _ hm
  exact ⟨B, by rw [principal,← coeIdeal_span_singleton,hB,coeIdeal_pow]⟩

/-- Clearing by a square maintains the square class at every finite prime. -/
theorem idealSquare (σ : F) (hs : FiniteUnramified σ) :
    ∃ B : FI F, principal σ = B ^ 2 := by
  rcases hs with ⟨hs,⟨y,hy⟩|⟨E,_,_,_,_,hd,he⟩⟩
  · exact ⟨principal y,by rw [hy,sq,principal,principal,spanSingleton_mul_spanSingleton]⟩
  obtain ⟨a,d,hd',had⟩ := IsFractionRing.div_surjective (𝓞 F) σ
  let f := algebraMap (𝓞 F) F
  have hd0 : f d ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective (𝓞 F) F)).mpr (nonZeroDivisors.ne_zero hd')
  have hc : f (a*d) = σ * (f d)^2 := by
    rw [map_mul,(div_eq_iff hd0).mp had]; ring
  have hx : a*d ≠ 0 := fun h => mul_ne_zero hs (pow_ne_zero 2 hd0) (hc.symm.trans (by rw [h,map_zero]))
  have hh : IsSquare (algebraMap F E (f (a*d))) := by
    obtain ⟨y,hy⟩ := he
    exact ⟨y * algebraMap F E (f d),by rw [hc,map_mul,map_pow,hy]; ring⟩
  obtain ⟨B,hB⟩ := square_of_integral hd _ hx hh
  have eq : σ = f (a*d) / (f d)^2 := (eq_div_iff (pow_ne_zero 2 hd0)).mpr hc.symm
  refine ⟨B / principal (f d),?_⟩
  change principal (f (a*d)) = B^2 at hB
  rw [eq,div_pow,← hB,principal,principal,principal,spanSingleton_pow,spanSingleton_div_spanSingleton]

end Descent

section GlobalGenerator
open NumberField FractionalIdeal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem relativeIntegral {x : F} (h : algebraMap F E x ∈ (1 : FI E)) :
    x ∈ (1 : FI F) := by
  obtain ⟨y,hy⟩ := (mem_one_iff _).mp h
  have hi : IsIntegral (𝓞 F) (algebraMap F E x) := by
    rw [← hy]
    exact (IsIntegral.of_finite (𝓞 F) y).algebraMap
  exact (mem_one_iff _).mpr (IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_bot (algebraMap F E).injective hi))

theorem relativeTraceOne (hd : differentIdeal (𝓞 F) (𝓞 E) = ⊤)
    (hn : Module.finrank F E = 2) :
    ∃ y ∈ (1 : FI E), Algebra.trace F E y = 1 := by
  let t := Algebra.trace F E
  let f := algebraMap (𝓞 F) F
  let J : Ideal (𝓞 F) := {
    carrier := {a | ∃ y ∈ (1 : FI E), t y = f a}
    zero_mem' := ⟨0,zero_mem _,by rw [map_zero,map_zero]⟩
    add_mem' := by
      rintro a b ⟨y,hy,ha⟩ ⟨z,hz,hb⟩
      refine ⟨y+z,?_,by rw [map_add,ha,hb,map_add]⟩
      obtain ⟨u,hu⟩ := (mem_one_iff _).mp hy
      obtain ⟨v,hv⟩ := (mem_one_iff _).mp hz
      exact (mem_one_iff _).mpr ⟨u+v,by rw [map_add,hu,hv]⟩
    smul_mem' := by
      rintro a b ⟨y,hy,hb⟩
      refine ⟨f a • y,?_,by rw [map_smul,hb,smul_eq_mul,smul_eq_mul,map_mul]⟩
      obtain ⟨z,hz⟩ := (mem_one_iff _).mp hy
      apply (mem_one_iff _).mpr
      refine ⟨algebraMap (𝓞 F) (𝓞 E) a * z,?_⟩
      rw [map_mul,hz,← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply (𝓞 F) F E,
        Algebra.smul_def]
  }
  have tr1 : t 1 = 2 := by
    have := Algebra.trace_algebraMap (S := E) (1 : F)
    rw [map_one,hn,two_smul,one_add_one_eq_two] at this
    exact this
  have h2 : (2 : 𝓞 F) ∈ J := ⟨1,one_mem_one _,tr1.trans (map_ofNat f 2).symm⟩
  have hj : (J : FI F) ≠ 0 := coeIdeal_ne_zero.mpr (by
    intro h; rw [h,Ideal.mem_bot] at h2; exact two_ne_zero h2)
  have hd' : FractionalIdeal.dual (𝓞 F) F (1 : FI E) = 1 := by
    have hh := coeIdeal_differentIdeal (𝓞 F) F E (𝓞 E)
    rw [hd,← Ideal.one_eq_top,coeIdeal_eq_one.mpr rfl,eq_comm,inv_eq_one] at hh
    exact hh
  have trmem (y : E) (hy : y ∈ (1 : FI E)) : t y ∈ (J : FI F) := by
    have h := (mem_dual (A := 𝓞 F) (K := F) (one_ne_zero : (1 : FI E) ≠ 0)).mp
      (hd'.symm ▸ hy) 1 (one_mem_one _)
    rw [Algebra.traceForm_apply,mul_one] at h
    obtain ⟨a,ha⟩ := h
    exact (mem_coeIdeal _).mpr ⟨a,⟨y,hy,ha.symm⟩,ha⟩
  have he : (1 : F) ∈ (J : FI F) := by
    rw [← inv_inv (J : FI F),mem_inv_iff (inv_ne_zero hj)]
    intro x hx
    rw [one_mul]
    apply relativeIntegral (E := E)
    rw [← hd',mem_dual one_ne_zero]
    intro y hy
    rw [Algebra.traceForm_apply,← Algebra.smul_def,map_smul,smul_eq_mul]
    exact (mem_one_iff _).mp ((mem_inv_iff hj).mp hx _ (trmem y hy))
  obtain ⟨a,ha,ha'⟩ := (mem_coeIdeal _).mp he
  obtain ⟨y,hy,ht⟩ := ha
  exact ⟨y,hy,ht.trans ha'⟩

omit [NumberField F] in
theorem root_basis {σ : F} (ns : ¬ IsSquare σ)
    (hn : Module.finrank F E = 2) {x : E} (hx : algebraMap F E σ = x*x) :
    Algebra.trace F E x = 0 ∧ ∀ y : E, ∃ a b : F, y = algebraMap F E a + algebraMap F E b * x := by
  have hl : LinearIndependent F ![(1 : E),x] := by
    apply (LinearIndependent.pair_iff' one_ne_zero).mpr
    intro a ha
    rw [Algebra.smul_def,mul_one] at ha
    apply ns
    exact ⟨a,(algebraMap F E).injective (by rw [map_mul,ha,hx])⟩
  have he : Fintype.card (Fin 2) = Module.finrank F E := by rw [hn,Fintype.card_fin]
  let B := basisOfLinearIndependentOfCardEqFinrank hl he
  have h0 : B 0 = 1 := by unfold B; rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have h1 : B 1 = x := by unfold B; rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  constructor
  · rw [Algebra.trace_eq_matrix_trace B,Matrix.trace_fin_two,Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
    change B.repr (x * B 0) 0 + B.repr (x * B 1) 1 = 0
    have e0 : x * B 0 = B 1 := by rw [h0,h1,mul_one]
    have e1 : x * B 1 = σ • B 0 := by rw [h0,h1,Algebra.smul_def,mul_one,hx]
    simp [e0,e1,Module.Basis.repr_self]
  · intro y
    refine ⟨B.repr y 0,B.repr y 1,?_⟩
    have hy := B.sum_repr y
    rw [Fin.sum_univ_two,h0,h1,Algebra.smul_def,Algebra.smul_def,mul_one] at hy
    exact hy.symm

/-- A single integral representative works at all finite places, including split ones. -/
theorem integralModel (σ : F) (hs : FiniteUnramified σ) :
    ∃ (c : F) (k : 𝓞 F), σ*c^2 = algebraMap (𝓞 F) F (1+4*k) := by
  by_cases ns : IsSquare σ
  · obtain ⟨u,hu⟩ := ns
    have hne : u ≠ 0 := by intro hz; exact hs.1 (by rw [hu,hz,zero_mul])
    exact ⟨u⁻¹,0,by simp [hu,← sq,hne]⟩
  obtain ⟨L,_,_,_,hn,hd,x,hx⟩ := hs.2.resolve_left ns
  obtain ⟨y,hy,ht⟩ := relativeTraceOne hd hn
  obtain ⟨htr,hb⟩ := root_basis ns hn hx
  obtain ⟨a,b,h⟩ := hb y
  have ha : 2*a = 1 := by
    rw [h,map_add,Algebra.trace_algebraMap,hn,← Algebra.smul_def,map_smul,htr,smul_zero,
      add_zero,two_smul,← two_mul] at ht
    exact ht
  let k := a^2-a+b^2*σ
  have hk : algebraMap F L k = y^2-y := by
    unfold k
    rw [h,map_add,map_sub,map_mul,map_pow,map_pow,hx]
    have ha' := congrArg (algebraMap F L) ha
    rw [map_mul,map_ofNat,map_one] at ha'
    linear_combination -(algebraMap F L b * x) * ha'
  have hmem : algebraMap F L k ∈ (1 : FI L) := by
    rw [hk,sq]
    obtain ⟨z,hz⟩ := (mem_one_iff _).mp hy
    exact (mem_one_iff _).mpr ⟨z*z-z,by rw [map_sub,map_mul,hz]⟩
  obtain ⟨u,hu⟩ := (mem_one_iff _).mp (relativeIntegral hmem)
  refine ⟨2*b,u,?_⟩
  rw [map_add,map_one,map_mul,map_ofNat,hu]
  unfold k
  linear_combination (1-2*a) * ha

end GlobalGenerator

section AbsoluteNorm
open NumberField FractionalIdeal
variable {F : Type} [Field F] [NumberField F]

noncomputable def multMatrix (k : 𝓞 F) :=
  (Int.castRingHom ℤ_[2]).mapMatrix (Algebra.leftMulMatrix (Module.finBasis ℤ (𝓞 F)) k)

theorem integralDet (k : 𝓞 F) :
    (Algebra.norm ℚ (algebraMap (𝓞 F) F (1+4*k)) : ℚ_[2]) =
      (↑(Matrix.det (1+4 • multMatrix k) : ℤ_[2]) : ℚ_[2]) := by
  rw [Algebra.norm_localization ℤ ℤ⁰,Algebra.norm_eq_matrix_det (Module.finBasis ℤ (𝓞 F))]
  have he : 1 + 4*k = 1 + (4 : ℕ) • k := by rw [nsmul_eq_mul,Nat.cast_ofNat]
  rw [he,map_add,map_one,map_nsmul]
  let M := Algebra.leftMulMatrix (Module.finBasis ℤ (𝓞 F)) k
  have h := (Int.castRingHom ℤ_[2]).map_det (1 + 4 • M)
  rw [map_add,map_one,map_nsmul] at h
  unfold multMatrix
  rw [← h]
  simp [M]

theorem normInput (σ : F) (hs : FiniteUnramified σ) :
    Nonempty (NormInput (Algebra.norm ℚ σ)) := by
  obtain ⟨B,hB⟩ := idealSquare σ hs
  obtain ⟨c,k,hk⟩ := integralModel σ hs
  have h := integralDet k
  rw [← hk,map_mul,map_pow,Rat.cast_mul,Rat.cast_pow] at h
  have hn : (Algebra.norm ℚ c : ℚ_[2]) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    have he : (Matrix.det (1+4 • multMatrix k) : ℤ_[2]) = 0 := Subtype.ext h.symm
    have hh := det_one (multMatrix k)
    rw [he,map_zero] at hh
    exact (by decide : (0 : ZMod 4) ≠ 1) hh
  refine ⟨⟨absNorm B,norm_sign hB,(Algebra.norm ℚ c : ℚ_[2])⁻¹,_,multMatrix k,?_⟩⟩
  rw [← h]
  field_simp

theorem normSquare (σ : F) (hs : FiniteUnramified σ) :
    IsSquare (Algebra.norm ℚ σ) := by
  obtain ⟨d⟩ := normInput σ hs
  exact normLaw _ d

end AbsoluteNorm

end R09Trace80

-- SHA-256 of preceding source bytes: a648f52803d22efca4d64812de115db2d46fdc67c9346acc87f4d16679aedf07
