import R09Trace80

open scoped NumberField nonZeroDivisors BigOperators
open NumberField FractionalIdeal
namespace R09Trace80

theorem exactApplication : Quartic ∧ (Bridges → FieldGoal) := consumer target

theorem quartic_from_signs (b s : Fin 4 → Bool) (P : Packet) (hw : Wu P b s)
    (h : sig b = 0) : sig (twisted b s) = 0 := by
  apply exactApplication.1 b s P hw h
  have hb (v : Bool) : |line v| = 1 := by cases v <;> decide
  unfold sig
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [hb])

theorem signAdd (x y : Bit) : signOf (x + y) = signOf x * signOf y :=
  (by decide : ∀ a b : Bit, signOf (a+b) = signOf a * signOf b) x y

theorem orthogonality {R : Type} [CommRing R] [Fintype R] (f : R → Bit)
    (z : R) (h : ∀ x, f (x+z) = f x + 1) : ∑ x, signOf (f x) = 0 := by
  have e := Equiv.sum_comp (Equiv.addRight z) (fun x => signOf (f x))
  change ∑ x, signOf (f (x+z)) = ∑ x, signOf (f x) at e
  simp only [h,signAdd,show signOf 1 = -1 by decide,mul_neg_one,Finset.sum_neg_distrib] at e
  omega

/-- Fourier orthogonality proves representability, with no choice of residue basis. -/
theorem characteristicExists (D : Place) : ∃ w, characteristic D w := by
  let _ := Fintype.ofFinite D.R
  let g := fun x w : D.R => D.T (x^2) - D.T (x*w)
  let a := fun x w => signOf (g x w)
  have two : (2 : D.R) = 0 := by simpa using CharP.cast_eq_zero D.R 2
  have one : ∀ b : Bit, b ≠ 0 → -b = 1 := by decide
  have row (x : D.R) (hx : x ≠ 0) : ∑ w, a x w = 0 := by
    have he : ∃ z, D.T (x*z) ≠ 0 := by
      by_contra! h
      exact hx (D.perfect x h)
    obtain ⟨z,hz⟩ := he
    apply orthogonality (g x) z
    intro w
    unfold g
    rw [mul_add,map_add,← sub_sub,sub_eq_add_neg _ (D.T (x*z)),one _ hz]
  by_contra! hn
  have col (w) : ∑ x, a x w = 0 := by
    have he : ∃ z, g z w ≠ 0 := by
      by_contra! h
      exact hn w (fun z => sub_eq_zero.mp (h z))
    obtain ⟨z,hz⟩ := he
    have h1 : g z w = 1 := bit_ext _ _ (iff_of_false hz one_ne_zero)
    apply orthogonality (fun x => g x w) z
    intro x
    rw [← h1]
    unfold g
    rw [add_sq,two,zero_mul,zero_mul,add_zero,add_mul,map_add,map_add]
    abel
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := a)
  rw [Fintype.sum_eq_single 0 row] at h
  simp only [col,Finset.sum_const_zero] at h
  simp [a,g,signOf] at h

/-- The two named arithmetic inputs below contain no correction bit or signature difference. -/
def VanDerBlij : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (γ : F) (L : FI F), γ ≠ 0 → SelfDual γ L →
    ∀ w ∈ L, (∀ x ∈ L, ∃ z : ℤ, Algebra.trace ℚ F (γ*x*x) - Algebra.trace ℚ F (γ*x*w) = 2*(z : ℚ)) →
    ∀ m : ℤ, Algebra.trace ℚ F (γ*w*w) = (m : ℚ) → (sig (negatives γ) : Oct) = (m : Oct)

/-- The underlying truncated DVR, without any trace or characteristic data. -/
structure Factor where
  R : Type
  [ringR : CommRing R]
  [finiteR : Finite R]
  [charR : CharP R 2]
  K : Type
  [fieldK : Field K]
  [finiteK : Finite K]
  [charK : CharP K 2]
  [alg : Algebra Bit K]
  π : R
  e : ℕ
  pos : 0 < e
  nil : π ^ e = 0
  last : π ^ (e - 1) ≠ 0
  res : R →+* K
  onto : Function.Surjective res
  ker : ∀ x, res x = 0 ↔ π ∣ x

attribute [instance] Factor.ringR Factor.finiteR Factor.charR Factor.fieldK Factor.finiteK
  Factor.charK Factor.alg

variable {F : Type} [Field F] [NumberField F]

structure Decomposition (k : 𝓞 F) where
  n : ℕ
  d : Fin n → Factor
  red : 𝓞 F →+* ((i : Fin n) → (d i).R)
  onto : Function.Surjective red
  ker : ∀ x, red x = 0 ↔ (2 : 𝓞 F) ∣ x
  prime : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 F)
  residue : ∀ i x, (d i).res (red x i) = 0 ↔ x ∈ (prime i).asIdeal
  q : Fin n → (FI F)ˣ
  qval : ∀ i, (q i : FI F) = ((prime i).asIdeal : FI F)
  factorization : ((∏ i, q i ^ (d i).e : (FI F)ˣ) : FI F) = principal (2 : F)
  χ : (FI F)ˣ →* Multiplicative Bit
  positive : ∀ (u : (FI F)ˣ) (x : F), x ≠ 0 → (∀ τ : F →ₐ[ℚ] ℝ, 0 < τ x) →
    (u : FI F) = principal x → χ u = 1
  splitting : ∀ i, χ (q i) = 1 ↔ ∃ b : (d i).K, b^2+b = (d i).res (red k i)

def ArithmeticFactors : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F), FiniteUnramified σ →
    ¬ IsSquare σ → ∀ (c : F) (k : 𝓞 F), σ*c^2 = algebraMap (𝓞 F) F (1+4*k) →
      Nonempty (Decomposition k)

def Chart (L : FI F) (a : F) : Prop :=
  a ∈ L ∧ ∀ x ∈ L, ∃ r : 𝓞 F, ∃ y ∈ L, x = a * algebraMap (𝓞 F) F r + 2*y

def IntegralTrace (γ a : F) (t : 𝓞 F →+ ℤ) : Prop :=
  ∀ x, Algebra.trace ℚ F (γ*a*a*algebraMap (𝓞 F) F x) = (t x : ℚ)

theorem scale_mem {L : FI F} {a : F} (ha : a ∈ L) (x : 𝓞 F) :
    a * algebraMap (𝓞 F) F x ∈ L := by
  rw [mul_comm,← Algebra.smul_def]
  exact (L : Submodule (𝓞 F) F).smul_mem x ha

theorem orderTrace {L : FI F} {a γ : F} (h : SelfDual γ L) (ha : a ∈ L) :
    ∃ t, IntegralTrace γ a t := by
  have e (x : 𝓞 F) : ∃ z : ℤ, Algebra.trace ℚ F (γ*a*a*algebraMap (𝓞 F) F x) = (z : ℚ) := by
    rw [mul_assoc]
    exact (h a).mp ha _ (scale_mem ha x)
  choose f hf using e
  refine ⟨⟨⟨f,?_⟩,?_⟩,hf⟩
  · apply Int.cast_injective (α := ℚ)
    rw [← hf,map_zero,mul_zero,map_zero,Int.cast_zero]
  · intro x y
    apply Int.cast_injective (α := ℚ)
    rw [← hf,Int.cast_add,← hf,← hf,map_add,mul_add,map_add]

theorem trace_two (x : F) : Algebra.trace ℚ F (2*x) = 2*Algebra.trace ℚ F x := by
  rw [two_mul,map_add,two_mul]

theorem traceCoordinates {γ a : F} {t : 𝓞 F →+ ℤ} (ht : IntegralTrace γ a t) (x y : 𝓞 F) :
    Algebra.trace ℚ F (γ*(a*algebraMap (𝓞 F) F x)*(a*algebraMap (𝓞 F) F y)) = (t (x*y) : ℚ) := by
  rw [← ht,map_mul (algebraMap (𝓞 F) F)]
  congr 1
  ring

theorem parallelTrace {β σ c a : F} {k : 𝓞 F} {t : 𝓞 F →+ ℤ}
    (ht : IntegralTrace β a t) (hk : σ*c^2 = algebraMap (𝓞 F) F (1+4*k)) :
    IntegralTrace (β*σ) (a*c) (t.comp (AddMonoidHom.mulLeft (1+4*k))) := by
  intro x
  change _ = (t ((1+4*k)*x) : ℚ)
  rw [← ht,map_mul (algebraMap (𝓞 F) F),← hk]
  congr 1
  ring

theorem evenTrace {a : ℤ} (h : parity (a : Oct) = 0) : ∃ z : ℤ, (a : ℚ) = 2*z := by
  rw [map_intCast] at h
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  exact ⟨z,by rw [hz]; norm_num⟩

theorem fromChart (law : VanDerBlij) {γ a : F} {L : FI F} {t : 𝓞 F →+ ℤ}
    (hg : γ ≠ 0) (h : SelfDual γ L) (hc : Chart L a) (ht : IntegralTrace γ a t)
    (w : 𝓞 F) (hw : ∀ x, parity (t (x^2) : Oct) = parity (t (x*w) : Oct)) :
    (sig (negatives γ) : Oct) = (t (w^2) : Oct) := by
  let f := algebraMap (𝓞 F) F
  refine law F γ L hg h (a*f w) (scale_mem hc.1 w) ?_ (t (w^2))
    (by rw [sq]; exact traceCoordinates ht w w)
  intro x hx
  obtain ⟨r,y,hy,hr⟩ := hc.2 x hx
  have he : parity ((t (r^2) - t (r*w) : ℤ) : Oct) = 0 := by
    rw [Int.cast_sub,map_sub,hw,sub_self]
  obtain ⟨d,hd⟩ := evenTrace he
  obtain ⟨u,hu⟩ := (h y).mp hy _ (scale_mem hc.1 r)
  obtain ⟨v,hv⟩ := (h y).mp hy y hy
  obtain ⟨s,hs⟩ := (h y).mp hy _ (scale_mem hc.1 w)
  refine ⟨d+2*u+2*v-s,?_⟩
  have h1 : γ*x*x = γ*(a*f r)*(a*f r) + 2*(2*(γ*y*(a*f r))) + 2*(2*(γ*y*y)) := by
    rw [hr]; unfold f; ring
  have h2 : γ*x*(a*f w) = γ*(a*f r)*(a*f w) + 2*(γ*y*(a*f w)) := by
    rw [hr]; unfold f; ring
  rw [h1,h2,map_add,map_add,map_add,trace_two,trace_two,trace_two,trace_two,trace_two,
    hu,hv,hs,traceCoordinates ht,traceCoordinates ht]
  rw [sq,Int.cast_sub] at hd
  push_cast
  linarith

/-- Perfect reduction of the actual trace pairing follows from self-duality. -/
theorem perfectOrder {γ a b : F} {I : FI F} {t : 𝓞 F →+ ℤ}
    (h : SelfDual γ I⁻¹) (hc : Chart I⁻¹ a) (ht : IntegralTrace γ a t)
    (hb : b ∈ I) (hi : I ≠ 0) (u : 𝓞 F) (hu : a*b = 1+2*algebraMap (𝓞 F) F u)
    (x : 𝓞 F) (hx : ∀ y, parity (t (x*y) : Oct) = 0) : (2 : 𝓞 F) ∣ x := by
  let f := algebraMap (𝓞 F) F
  have hh : a * f x / 2 ∈ I⁻¹ := by
    apply (h _).mpr
    intro y hy
    obtain ⟨r,z,hz,hr⟩ := hc.2 y hy
    obtain ⟨m,hm⟩ := evenTrace (hx r)
    obtain ⟨n,hn⟩ := (h _).mp (scale_mem hc.1 x) z hz
    refine ⟨m+n,?_⟩
    have he : 2*(γ*(a*f x/2)*y) = γ*(a*f x)*(a*f r) + 2*(γ*(a*f x)*z) := by
      rw [hr]; unfold f; ring
    have ha := congrArg (Algebra.trace ℚ F) he
    rw [trace_two,map_add,trace_two,hn,traceCoordinates ht,hm] at ha
    rw [Int.cast_add]
    linarith
  obtain ⟨v,hv⟩ := (mem_one_iff _).mp ((mem_inv_iff hi).mp hh b hb)
  refine ⟨v-u*x,?_⟩
  apply IsFractionRing.injective (𝓞 F) F
  rw [map_mul,map_ofNat,map_sub,map_mul,hv]
  unfold f
  linear_combination -(algebraMap (𝓞 F) F x) * hu

theorem twistMultiplier {B : FI F} {σ c : F} {k : 𝓞 F}
    (hs : σ ≠ 0) (hB : principal σ = B^2)
    (hk : σ*c^2 = algebraMap (𝓞 F) F (1+4*k)) :
    c ∈ B⁻¹ ∧ σ*c ∈ B := by
  have hb : B ≠ 0 := by
    intro hz
    have hne : principal σ ≠ 0 := spanSingleton_ne_zero_iff.mpr hs
    exact hne (by rw [hB,hz]; simp)
  have hc : c ∈ B⁻¹ := by
    rw [mem_inv_iff hb]
    intro x hx
    have hd := FractionalIdeal.mul_mem_mul hx hx
    rw [← sq,← hB,principal] at hd
    have hh : x*x ∈ principal σ * (1 : FI F) := by rw [mul_one]; exact hd
    obtain ⟨z,hz,hz'⟩ := mem_singleton_mul.mp hh
    obtain ⟨r,hr⟩ := (mem_one_iff _).mp hz
    have he : (c*x)^2 = algebraMap (𝓞 F) F ((1+4*k)*r) := by
      rw [map_mul,hr,← hk,mul_pow,sq x,hz']; ring
    apply (mem_one_iff _).mpr
    apply IsIntegrallyClosed.isIntegral_iff.mp
    exact IsIntegral.of_pow (by decide : 0 < 2) (by rw [he]; exact isIntegral_algebraMap)
  refine ⟨hc,?_⟩
  have hm : σ*c ∈ principal σ * B⁻¹ := mem_singleton_mul.mpr ⟨c,hc,rfl⟩
  rwa [hB,sq,mul_assoc,mul_inv_cancel₀ hb,mul_one] at hm

theorem chartOfPair {L : FI F} {a b : F} (ha : a ∈ L) (hb : b ∈ L⁻¹)
    (hl : L ≠ 0) (u : 𝓞 F) (hu : a*b = 1+2*algebraMap (𝓞 F) F u) : Chart L a := by
  refine ⟨ha,?_⟩
  intro x hx
  obtain ⟨r,hr⟩ := (mem_one_iff _).mp ((mem_inv_iff hl).mp hb x hx)
  refine ⟨r,_,scale_mem hx (-u),?_⟩
  rw [hr,map_neg]
  linear_combination -x * hu

theorem twistChart {I B : FI F} {σ c a b : F} {k : 𝓞 F}
    (hi : I ≠ 0) (hs : σ ≠ 0) (hB : principal σ = B^2)
    (hk : σ*c^2 = algebraMap (𝓞 F) F (1+4*k))
    (ha : a ∈ I⁻¹) (hb : b ∈ I) (u : 𝓞 F)
    (hu : a*b = 1+2*algebraMap (𝓞 F) F u) : Chart (I*B)⁻¹ (a*c) := by
  have hne : B ≠ 0 := by
    intro hz
    have hne : principal σ ≠ 0 := spanSingleton_ne_zero_iff.mpr hs
    exact hne (by rw [hB,hz]; simp)
  obtain ⟨hc,hsc⟩ := twistMultiplier hs hB hk
  apply chartOfPair (b := b*(σ*c)) _ _ (inv_ne_zero (mul_ne_zero hi hne))
    (u + 2*k + 4*u*k)
  · rw [show a*c*(b*(σ*c)) = a*b*(σ*c^2) by ring,hu,hk]
    simp only [map_add,map_mul,map_one,map_ofNat]
    ring
  · rw [mul_inv]
    exact FractionalIdeal.mul_mem_mul ha hc
  · rw [inv_inv]
    exact FractionalIdeal.mul_mem_mul hb hsc

namespace Decomposition
variable {k : 𝓞 F} (D : Decomposition k)
include D

theorem prime_pair (I : FI F) (hi : I ≠ 0) (i : Fin D.n) :
    ∃ a ∈ I⁻¹, ∃ b ∈ I, ∃ z : 𝓞 F, algebraMap (𝓞 F) F z = a*b ∧
      (D.d i).res (D.red z i) ≠ 0 := by
  by_contra! hn
  have hle : I⁻¹*I ≤ ((D.prime i).asIdeal : FI F) := by
    change ((I⁻¹ * I : FI F) : Submodule (𝓞 F) F) ≤ _
    rw [FractionalIdeal.coe_mul]
    apply Submodule.mul_le.mpr
    intro a ha b hb
    obtain ⟨z,hz⟩ := (mem_one_iff _).mp ((mem_inv_iff hi).mp ha _ hb)
    exact (mem_coeIdeal _).mpr ⟨z,(D.residue i z).mp (hn a ha b hb z hz),hz⟩
  rw [inv_mul_cancel₀ hi] at hle
  obtain ⟨x,hx,hx'⟩ := (mem_coeIdeal _).mp (hle (one_mem_one _))
  have he := (IsFractionRing.injective (𝓞 F) F) (hx'.trans (map_one _).symm)
  rw [he] at hx
  exact (D.prime i).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hx)

theorem residue_inverse (i : Fin D.n) (x : (D.d i).R) (h : (D.d i).res x ≠ 0) :
    ∃ y, x*y = 1 := by
  let d := D.d i
  obtain ⟨a,ha⟩ := d.onto (d.res x)⁻¹
  obtain ⟨b,hb⟩ := (d.ker (1-x*a)).mp (by rw [map_sub,map_one,map_mul,ha,mul_inv_cancel₀ h,sub_self])
  have hn : IsNilpotent (1-x*a) := ⟨d.e,by rw [hb,mul_pow,d.nil,zero_mul]⟩
  have hu := hn.isUnit_one_sub
  rw [sub_sub_cancel] at hu
  exact (isUnit_of_mul_isUnit_left hu).exists_right_inv

/-- Patch one pair of local generators at every dyadic prime simultaneously. -/
theorem simultaneousPair (I : FI F) (hi : I ≠ 0) :
    ∃ a ∈ I⁻¹, ∃ b ∈ I, ∃ u : 𝓞 F, a*b = 1+2*algebraMap (𝓞 F) F u := by
  classical
  let f := algebraMap (𝓞 F) F
  choose a ha b hb z hz hne using D.prime_pair I hi
  choose y hy using fun i => D.residue_inverse i (D.red (z i) i) (hne i)
  choose r hr using fun i => D.onto (Pi.single i (y i))
  choose s hs using fun i => D.onto (Pi.single i 1)
  have cross (i j : Fin D.n) : ∃ x : 𝓞 F, f x = a i * b j :=
    (mem_one_iff _).mp ((mem_inv_iff hi).mp (ha i) _ (hb j))
  choose m hm using cross
  let A := ∑ i, a i * f (r i)
  let B := ∑ j, b j * f (s j)
  let Z := ∑ i, ∑ j, m i j * r i * s j
  have H : f Z = A * B := by
    unfold Z A B
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,map_mul,hm]
    ring
  have he : D.red Z = 1 := by
    funext l
    unfold Z
    simp only [map_sum,map_mul,hr,hs,Finset.sum_apply,Pi.mul_apply]
    rw [Fintype.sum_eq_single l,Fintype.sum_eq_single l]
    · have hml : m l l = z l := (IsFractionRing.injective (𝓞 F) F) ((hm l l).trans (hz l).symm)
      rw [hml,Pi.single_eq_same,Pi.single_eq_same,hy,mul_one,Pi.one_apply]
    · intro j hj
      rw [Pi.single_eq_of_ne hj.symm,mul_zero]
    · intro i hi'
      apply Finset.sum_eq_zero
      intro j _
      rw [Pi.single_eq_of_ne hi'.symm,mul_zero,zero_mul]
  obtain ⟨u,hu⟩ := (D.ker (Z-1)).mp (by rw [map_sub,he,map_one,sub_self])
  refine ⟨A,?_,B,?_,u,?_⟩
  · exact (I⁻¹ : FI F).coeToSubmodule.sum_mem (fun i _ => scale_mem (ha i) (r i))
  · exact I.coeToSubmodule.sum_mem (fun i _ => scale_mem (hb i) (s i))
  · rw [← H,show Z = 1+2*u by rw [← hu]; ring,map_add,map_one,map_mul,map_ofNat]

omit D in
def traceBit (t : 𝓞 F →+ ℤ) : (𝓞 F) →+ Bit :=
  parity.toAddMonoidHom.comp ((Int.castRingHom Oct).toAddMonoidHom.comp t)

variable (t : 𝓞 F →+ ℤ)

theorem throughQuotient (x y : 𝓞 F) (h : D.red x = D.red y) : traceBit t x = traceBit t y := by
  obtain ⟨z,hz⟩ := (D.ker (x-y)).mp (by rw [map_sub,h,sub_self])
  rw [← sub_eq_zero,← map_sub,hz,two_mul,map_add,bit_double]

noncomputable def reducedTrace : ((i : Fin D.n) → (D.d i).R) →+ Bit where
  toFun x := traceBit t (Function.surjInv D.onto x)
  map_zero' := (D.throughQuotient t _ 0 (by rw [Function.rightInverse_surjInv D.onto _,map_zero])).trans
    (map_zero _)
  map_add' x y := by
    rw [← map_add]
    apply D.throughQuotient
    rw [map_add,Function.rightInverse_surjInv D.onto _,Function.rightInverse_surjInv D.onto _,
      Function.rightInverse_surjInv D.onto _]

theorem reduce_spec (x : 𝓞 F) : D.reducedTrace t (D.red x) = traceBit t x :=
  D.throughQuotient t _ _ (Function.rightInverse_surjInv D.onto _)

noncomputable def factorTrace (i : Fin D.n) : (D.d i).R →+ Bit where
  toFun x := D.reducedTrace t (Pi.single i x)
  map_zero' := by rw [Pi.single_zero,map_zero]
  map_add' x y := by rw [Pi.single_add,map_add]

theorem sum_trace (x : 𝓞 F) : traceBit t x = ∑ i, D.factorTrace t i (D.red x i) := by
  have h : D.red x = ∑ i, Pi.single i (D.red x i) := by
    funext j
    rw [Finset.sum_apply,Fintype.sum_eq_single j,Pi.single_eq_same]
    intro i hi
    rw [Pi.single_eq_of_ne hi.symm]
  rw [← D.reduce_spec t]
  conv_lhs => rw [h,map_sum]
  rfl

def Perfect : Prop := ∀ x, (∀ y, traceBit t (x*y) = 0) → (2 : 𝓞 F) ∣ x

theorem factor_perfect (hp : Perfect t) (i : Fin D.n) (a : (D.d i).R)
    (h : ∀ b, D.factorTrace t i (a*b) = 0) : a = 0 := by
  obtain ⟨x,hx⟩ := D.onto (Pi.single i a)
  have hz : (2 : 𝓞 F) ∣ x := by
    apply hp
    intro y
    have he : D.red (x*y) = Pi.single i (a * D.red y i) := by
      rw [map_mul,hx]
      funext j
      rw [Pi.mul_apply]
      by_cases hj : j = i
      · subst j; rw [Pi.single_eq_same,Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,zero_mul]
    rw [← D.reduce_spec t,he]
    exact h _
  have hh := congrFun (hx.symm.trans ((D.ker x).mpr hz)) i
  rwa [Pi.single_eq_same,Pi.zero_apply] at hh

noncomputable def place (hp : Perfect t) (i : Fin D.n) : Place where
  R := (D.d i).R
  K := (D.d i).K
  π := (D.d i).π
  e := (D.d i).e
  pos := (D.d i).pos
  nil := (D.d i).nil
  last := (D.d i).last
  res := (D.d i).res
  onto := (D.d i).onto
  ker := (D.d i).ker
  T := D.factorTrace t i
  perfect := D.factor_perfect t hp i

theorem chooseCharacteristic (hp : Perfect t) :
    ∃ w, ∀ x, traceBit t (x^2) = traceBit t (x*w) := by
  choose v hv using fun i => characteristicExists (D.place t hp i)
  obtain ⟨w,hw⟩ := D.onto v
  refine ⟨w,fun x => ?_⟩
  rw [D.sum_trace t,D.sum_trace t,map_pow,map_mul,hw]
  exact Finset.sum_congr rfl (fun i _ => hv i (D.red x i))

theorem product_two : (∑ i, (D.d i).e • (D.χ (D.q i)).toAdd) = (0 : Bit) := by
  have h := D.positive _ 2 two_ne_zero (fun τ => by rw [map_ofNat]; norm_num) D.factorization
  rw [map_prod] at h
  simpa only [map_pow,toAdd_prod,toAdd_pow,toAdd_one] using congrArg Multiplicative.toAdd h

omit D in
def octTrace (t : 𝓞 F →+ ℤ) : 𝓞 F →+ Oct := (Int.castRingHom Oct).toAddMonoidHom.comp t

omit D [NumberField F] in
theorem twistedParity (x : 𝓞 F) :
    traceBit t ((1+4*k)*x) = traceBit t x := by
  have e : (1+4*k)*x = x + (2*k*x + 2*k*x) := by ring
  rw [e,map_add,map_add,bit_double,add_zero]

noncomputable def packet (hp : Perfect t) (w : 𝓞 F)
    (hw : ∀ x, traceBit t (x^2) = traceBit t (x*w)) : Packet where
  n := D.n
  D := D.place t hp
  O := 𝓞 F
  red := D.red
  onto := D.onto
  ker := D.ker
  T := octTrace t
  trace := D.sum_trace t
  κ := k
  w := w
  v := w
  cw := hw
  cv := by
    intro x
    change traceBit t ((1+4*k)*x^2) = traceBit t ((1+4*k)*(x*w))
    rw [twistedParity,twistedParity,hw]
  A := Bit
  p := fun i => (D.χ (D.q i)).toAdd
  ψ := AddMonoidHom.id _
  two := D.product_two
  split := D.splitting

end Decomposition

open Decomposition

theorem packetOfField (law : VanDerBlij) {β σ c : F} {I B : FI F} {k : 𝓞 F}
    (hs : σ ≠ 0) (hb : β ≠ 0) (hi : principal β * delta F = I^2)
    (hB : principal σ = B^2) (hk : σ*c^2 = algebraMap (𝓞 F) F (1+4*k))
    (D : Decomposition k) :
    ∃ P : Packet, Wu P (negatives β) (negatives σ) := by
  have hI : I ≠ 0 := by
    intro h
    have hne : principal β * delta F ≠ 0 :=
      mul_ne_zero (spanSingleton_ne_zero_iff.mpr hb) (coeIdeal_ne_zero.mpr differentIdeal_ne_bot)
    exact hne (by rw [hi,h]; simp)
  obtain ⟨hl,hl'⟩ := latticeLaw F σ β I B hs hb hi hB
  obtain ⟨a,ha,b,hb',u,hu⟩ := D.simultaneousPair I hI
  have hc := chartOfPair ha (by rw [inv_inv]; exact hb' : b ∈ (I⁻¹)⁻¹) (inv_ne_zero hI) u hu
  have hc' := twistChart hI hs hB hk ha hb' u hu
  obtain ⟨t,ht⟩ := orderTrace hl ha
  have hp : Perfect t := perfectOrder hl hc ht hb' hI u hu
  obtain ⟨w,hw⟩ := D.chooseCharacteristic t hp
  refine ⟨D.packet t hp w hw,⟨fromChart law hb hl hc ht w hw,?_⟩⟩
  rw [← signs_mul hb hs]
  apply fromChart law (mul_ne_zero hb hs) hl' hc' (parallelTrace ht hk) w
  intro x
  change traceBit t ((1+4*k)*x^2) = traceBit t ((1+4*k)*(x*w))
  rw [twistedParity,twistedParity,hw]

theorem squareSignature {σ β : F} (hs : σ ≠ 0) (he : IsSquare σ) (hb : β ≠ 0) :
    sig (negatives (β * σ)) = sig (negatives β) ∧ negativeSum (negatives β) (negatives σ) = 0 := by
  have hn : ∀ τ, negatives σ τ = false := by
    intro τ
    obtain ⟨x,hx⟩ := he
    simp [negatives,hx,map_mul,not_lt.mpr (mul_self_nonneg (τ x))]
  rw [signs_mul hb hs]
  simp [sig,twisted,negativeSum,hn]

/-- This is the strengthened conditional field statement. Neither input supplies
an ideal square, a characteristic class, a trace functional, or a parity identity. -/
theorem arithmeticAssembly (factors : ArithmeticFactors) (law : VanDerBlij) : FieldGoal := by
  intro F _ _ σ hs
  refine ⟨normSquare σ hs,?_⟩
  intro β I hb hi
  by_cases h : IsSquare σ
  · obtain ⟨h1,h2⟩ := squareSignature hs.1 h hb
    rw [h1,h2,sub_self]
    exact ⟨dvd_zero _,dvd_zero _⟩
  obtain ⟨B,hB⟩ := idealSquare σ hs
  obtain ⟨c,k,hk⟩ := integralModel σ hs
  obtain ⟨D⟩ := factors F σ hs h c k hk
  obtain ⟨P,hw⟩ := packetOfField law hs.1 hb hi hB hk D
  rw [signs_mul hb hs.1]
  exact (signatureLaw _ _ _ P hw).2

theorem fieldQuartic (factors : ArithmeticFactors) (law : VanDerBlij)
    (σ β : F) (I : FI F) (hs : FiniteUnramified σ) (hb : β ≠ 0)
    (hi : principal β * delta F = I^2) (hz : sig (negatives β) = 0)
    (h4 : |sig (negatives (β*σ))| ≤ 4) : sig (negatives (β*σ)) = 0 := by
  have h := ((arithmeticAssembly factors law F σ hs).2 β I hb hi).1
  rw [abs_le] at h4
  omega

end R09Trace80

#check R09Trace80.exactApplication
#print R09Trace80.exactApplication
#print axioms R09Trace80.exactApplication
#check R09Trace80.quartic_from_signs
#print R09Trace80.quartic_from_signs
#print axioms R09Trace80.quartic_from_signs
#check R09Trace80.arithmeticAssembly
#print R09Trace80.arithmeticAssembly
#print axioms R09Trace80.arithmeticAssembly
#check R09Trace80.fieldQuartic
#print R09Trace80.fieldQuartic
#print axioms R09Trace80.fieldQuartic

-- SHA-256 of preceding source bytes: be62cb89370523a6a04a4bb7e79ff61a84541fd079cefeced7b243745909c310
