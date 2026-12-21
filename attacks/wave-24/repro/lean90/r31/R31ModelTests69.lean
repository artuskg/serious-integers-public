import R31ModelFreeze69
import R31Model69
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Model69.Tests
open R31Atlas59 R31Image68 MvPolynomial
abbrev S := Small ℚ 1

/-- Direct reduction modulo X²+1. -/
theorem normal (p : S) : ∃ a b : ℚ, ∃ r : S, p = C a + C b * X 0 + quad * r := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a,0,0,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,r,rfl⟩ := hp
    obtain ⟨c,d,s,rfl⟩ := hq
    exact ⟨a+c,b+d,r+s,by rw [map_add,map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨a,b,r,rfl⟩ := hp
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    refine ⟨-b,a,C b + r * X 0,?_⟩
    rw [map_neg,quad]
    ring

theorem quadPrime : Prime quad := by
  let t : S →+* ℂ := eval₂Hom (algebraMap ℚ ℂ) (fun _ => Complex.I)
  have zero : t quad = 0 := by simp [t,quad,Complex.I_sq]
  have nz : quad ≠ 0 := by
    intro h
    have v := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0:ℚ))) h
    simp [quad] at v
  apply (Ideal.span_singleton_prime nz).mp
  have ker : Ideal.span {quad} = RingHom.ker t := by
    apply le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr zero)
    intro p hp
    obtain ⟨a,b,r,rfl⟩ := normal p
    rw [RingHom.mem_ker,map_add,map_mul,zero,zero_mul,add_zero] at hp
    have h : (a:ℂ) + (b:ℂ) * Complex.I = 0 := by simpa [t] using hp
    have ha : a = 0 := by simpa using congrArg Complex.re h
    have hb : b = 0 := by simpa using congrArg Complex.im h
    rw [ha,hb,map_zero,zero_mul,zero_add,zero_add]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  rw [ker]
  exact RingHom.ker_isPrime _

theorem localPrime {A B k : Type} [CommRing A] [CommRing B] [Field k]
    (ρ : A →+* k) (j : A →+* B) (r : B →+* k) (inj : Function.Injective j)
    (res : ∀ a, r (j a) = ρ a)
    (unit : ∀ u, ρ u ≠ 0 → IsUnit (j u))
    (frac : ∀ x, ∃ a u, ρ u ≠ 0 ∧ x * j u = j a)
    (a : A) (p : Prime a) (zero : ρ a = 0) : Prime (j a) := by
  refine ⟨(map_ne_zero_iff j inj).mpr p.ne_zero,?_,?_⟩
  · intro h
    exact (h.map r).ne_zero ((res a).trans zero)
  intro x y h
  obtain ⟨b,u,nu,xb⟩ := frac x
  obtain ⟨c,v,nv,yc⟩ := frac y
  obtain ⟨z,hz⟩ := h
  obtain ⟨d,w,nw,zd⟩ := frac z
  have eq : b*c*w = a*(d*(u*v)) := by
    apply inj
    simp only [map_mul,← xb,← yc,← zd]
    linear_combination j u * j v * j w * hz
  have dv : a ∣ b*c := (p.dvd_or_dvd (show a ∣ b*c*w from ⟨_,eq⟩)).resolve_right (by
    rintro ⟨s,hs⟩
    exact nw (by rw [hs,map_mul,zero,zero_mul]))
  rcases p.dvd_or_dvd dv with ⟨s,h⟩|⟨s,h⟩
  · left
    apply (unit u nu).dvd_mul_right.mp
    rw [xb,h,map_mul]; exact dvd_mul_right _ _
  right
  apply (unit v nv).dvd_mul_right.mp
  rw [yc,h,map_mul]; exact dvd_mul_right _ _

def slope {k : Type} [Field k] (ρ : S →+* k) (p : S) (i : Fin 1) : k := ρ (pderiv i p)

theorem lineCotangent {k : Type} [Field k] (ρ : S →+* k) : Cotangent ℚ ρ (slope ρ) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro a
    change slope ρ (C a) = 0
    ext i; simp [slope]
  · intro a b
    ext i; simp [slope]
  · intro a b
    ext i; simp [slope]
  · apply top_unique
    intro v _
    have eq : v = v 0 • slope ρ (X 0) := by
      funext i
      obtain rfl := Subsingleton.elim i (0 : Fin 1)
      simp [slope]
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  intro V g m δ h
  let L : (Fin 1 → k) →ₗ[k] V := {
    toFun := fun x => x 0 • δ (X 0)
    map_add' := fun x y => by simp [add_smul]
    map_smul' := fun c x => by simp [smul_smul] }
  obtain ⟨dc,da,dm⟩ := h
  refine ⟨L,?_⟩
  intro p
  change slope ρ p 0 • δ (X 0) = δ p
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show δ (C a) = 0 from dc a]
    simp [slope]
  | add p q hp hq =>
    rw [da,← hp,← hq]
    simp [slope,add_smul]
  | mul_X p i hp =>
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    rw [dm,← hp]
    simp [slope,add_smul,mul_smul]

/-- A doubled irreducible component over ℚ, using X as local denominator. -/
theorem strictLine : Strict ℚ 1 (quad^2) := by
  refine ⟨inferInstance,?_⟩
  intro k fld ρ _
  refine ⟨slope ρ,lineCotangent ρ,?_⟩
  intro B ring dom j r inj res unit frac
  by_cases h : ρ quad = 0
  · have nz : ρ (X 0) ≠ 0 := by
      intro z
      rw [quad,map_add,map_pow,map_one,z] at h
      simp at h
    have two : (2:k) ≠ 0 := by
      have v := (map_ne_zero_iff (ρ.comp C) (ρ.comp C).injective).mpr (show (2:ℚ) ≠ 0 by norm_num)
      simpa only [map_ofNat] using v
    have ds : slope ρ quad ≠ 0 := by
      intro e
      apply mul_ne_zero two nz
      simpa [slope,quad,pow_two,two_mul] using congrFun e 0
    let z := (j quad,slope ρ quad)
    refine ⟨[z],?_,by simp,?_,?_⟩
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      refine ⟨localPrime ρ j r inj res unit frac quad quadPrime h,
        quad * X 0,X 0,nz,map_mul _ _ _,?_,?_⟩
      · rw [map_mul,h,zero_mul]
      rw [(lineCotangent ρ).1.2.2,h,zero_smul,zero_add]
    · simp [Free,z,ds]
    intro P hp
    simp only [map_pow,List.mem_singleton,exists_eq_left,z]
    exact ⟨hp.mem_of_pow_mem 2,fun hz => by rw [pow_two];exact P.mul_mem_left _ hz⟩
  refine ⟨[],by simp,by simp,by trivial,?_⟩
  intro P hp
  have u : IsUnit (j (quad^2)) := by rw [map_pow]; exact (unit _ h).pow 2
  have miss : j (quad^2) ∉ P := fun e => (P.ne_top_iff_one.mp hp.ne_top) (P.mem_of_dvd u.dvd e)
  simpa using miss

theorem legal : Legal := by
  exact ⟨strictLine,smoothTransfer (AlgHom.id ℚ S) Function.surjective_id _ strictLine,
    Control.doublePoint⟩

theorem near : Near := by
  refine ⟨Control.zeroPivot,?_,?_⟩
  · rintro ⟨ι,inj,_⟩
    have u := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (0:ℚ)) (0:ℚ)
    have eq : (0 : Localization.Away (0:ℚ)) = 1 := by
      apply u.mul_right_cancel
      rw [map_zero,mul_zero,mul_zero]
    have e : Ideal.Quotient.mk (⊥ : Ideal S) 1 = 0 := by
      apply inj
      rw [map_one,map_one,map_zero,eq]
    have := Ideal.Quotient.eq_zero_iff_mem.mp e
    exact one_ne_zero (show (1 : S) = 0 from this)
  intro h
  exact (show _ ∧ _ from h).1 (Submodule.subset_span ⟨_,List.mem_cons_self,rfl⟩)

/-- The common factor vanishes at a closed point. It cannot simply be left in
the list, even though the ratios are regular. -/
def cancelled : Prop :=
  let raw := fun i : ℕ => quad * X (0 : Fin 1) ^ i
  Ideal.span {z | z ∈ ordered (RingHom.id S) 2 raw} ≠ ⊤ ∧
  ∃ g H, g ≠ (0 : S) ∧ (∀ i < 2, raw i = g * H i) ∧
    Ideal.span {z | z ∈ ordered (RingHom.id S) 2 H} = ⊤

theorem cancellation : cancelled := by
  unfold cancelled
  intro raw
  have reg : RegularTuple (RingHom.id S) 2 raw := by
    refine ⟨⟨0,by decide,by simpa [raw] using quadPrime.ne_zero⟩,?_⟩
    intro M hm
    refine ⟨0,by decide,by simpa [raw] using quadPrime.ne_zero,?_⟩
    intro i _
    refine ⟨1,?_,X 0 ^ i,by simp [raw]⟩
    exact M.ne_top_iff_one.mp hm.ne_top
  refine ⟨?_,normalize _ _ _ reg⟩
  obtain ⟨M,hm,hq,_⟩ := Control.closed
  have sub : Ideal.span {z | z ∈ ordered (RingHom.id S) 2 raw} ≤ M := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact M.mul_mem_right _ hq
  intro top
  rw [top] at sub
  exact hm.ne_top (top_unique sub)

/-- An actual nonempty affine image, including the redundant pivot coordinate. -/
def chartExample : Prop :=
  let z : ℕ → S := fun i => if i = 0 then quad else X 0 * quad
  ∃ I : Ideal (Small ℚ 2), Restricts (C : ℚ →+* S) z quad I ∧
    ReducedChart I 1 ((X 1 ^ 2 + 1)^2) ∧ X 0 - 1 ∈ I ∧ X 1 ∉ I

theorem simultaneous : chartExample := by
  unfold chartExample
  intro z
  let R : ℕ → S := fun _ => 1
  let U : ℕ → S := fun i => if i = 0 then 1 else X 0
  let e := segre ℚ 1 2 R U
  have pc : PairChart ℚ 1 2 (0,0) R U := by
    refine ⟨rfl,by simp [U],?_⟩
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨C a,by simp⟩
    | add p q hp hq =>
      obtain ⟨b,hb⟩ := hp
      obtain ⟨c,hc⟩ := hq
      exact ⟨b+c,by rw [map_add,hb,hc]⟩
    | mul_X p i hp =>
      obtain rfl := Subsingleton.elim i (0 : Fin 1)
      obtain ⟨b,hb⟩ := hp
      exact ⟨b*X (.inr (1:Fin 2)),by rw [map_mul,hb,aeval_X]; rfl⟩
  have onto : Function.Surjective e := finiteSurjection (by decide) (by decide) pc
  let t := algebraMap S (FractionRing S)
  have inj : Function.Injective t := IsFractionRing.injective _ _
  have ep (i : Fin 2) : e (X i) = U i := by
    change (segre ℚ 1 2 R U) (X i) = _
    rw [segre,aeval_X,Nat.mod_eq_of_lt i.isLt]
    exact one_mul _
  refine ⟨RingHom.ker e.toRingHom,?_,?_,?_,?_⟩
  · apply restriction e t t _ _ _ inj inj quadPrime.ne_zero
    · intro a
      exact congrArg t (e.commutes a)
    intro i
    rw [ep,← map_mul]
    apply congrArg t
    change U i * quad = z i
    by_cases h : i.val = 0 <;> simp [U,z,h]
  · apply smoothTransfer e onto
    rw [map_pow,map_add,map_pow,map_one,ep]
    exact strictLine
  · change e (X 0 - 1) = 0
    rw [map_sub,map_one,ep]
    exact sub_self _
  change e (X 1) ≠ 0
  rw [ep]
  exact X_ne_zero _

/-- The two geometric branches do not give local rational branch equations.
Even after clearing arbitrary denominators that are units at the origin, the
lowest homogeneous term cannot be a product of passing rational equations. -/
abbrev P := Small ℚ 2
def cone : P := X 0 ^ 2 + X 1 ^ 2
def atOrigin : P →+* ℚ := MvPolynomial.eval (fun _ => 0)
def splitTest : Prop :=
  MvPolynomial.map (algebraMap ℚ ℂ) cone =
    (X 0 + C Complex.I * X 1) * (X 0 - C Complex.I * X 1) ∧
  ∀ u p q : P, atOrigin u ≠ 0 → atOrigin p = 0 → atOrigin q = 0 →
    u * cone ≠ p*q

theorem noDescent : splitTest := by
  constructor
  · rw [cone,map_add,map_pow,map_pow,map_X,map_X,← sq_sub_sq,mul_pow,← map_pow,
      Complex.I_sq,map_neg,map_one]
    ring
  intro u p q nu hp hq eq
  let D (i j : Fin 2) (v : P) := atOrigin (pderiv i (pderiv j v))
  let l (i : Fin 2) (v : P) := atOrigin (pderiv i v)
  have prod (i j) : D i j (p*q) = l i p * l j q + l j p * l i q := by
    simp [D,l,hp,hq]
    ring
  have dx : D 0 0 (u*cone) = 2*atOrigin u := by
    simp [D,cone,pow_two,atOrigin,pderiv_X_of_ne (show (1:Fin 2) ≠ 0 by decide)]
    ring
  have dy : D 1 1 (u*cone) = 2*atOrigin u := by
    simp [D,cone,pow_two,atOrigin,pderiv_X_of_ne (show (0:Fin 2) ≠ 1 by decide)]
    ring
  have cross : D 0 1 (u*cone) = 0 := by
    simp [D,cone,pow_two,atOrigin,pderiv_X_of_ne (show (1:Fin 2) ≠ 0 by decide),
      pderiv_X_of_ne (show (0:Fin 2) ≠ 1 by decide)]
  rw [eq,prod] at dx dy cross
  have a : l 0 p * l 0 q = atOrigin u := by linarith
  have b : l 1 p * l 1 q = atOrigin u := by linarith
  have rel : (l 0 p * l 1 q) * (l 1 p * l 0 q) = atOrigin u ^ 2 := by
    calc
      _ = (l 0 p * l 0 q) * (l 1 p * l 1 q) := by ring
      _ = _ := by rw [a,b,pow_two]
  have neq : 0 < atOrigin u ^ 2 := sq_pos_of_ne_zero nu
  have cx : l 1 p * l 0 q = -(l 0 p * l 1 q) := by linarith
  rw [cx] at rel
  nlinarith [sq_nonneg (l 0 p * l 1 q)]
end R31Model69.Tests
end
