import R31Layers81Freeze

/-! Scalar faces of a translated graph with two sparse layers. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Layers81
open R31Newton67 (Lat axis chi chi_add chi_axis chi_smul mono down)
open R31Pivots76 (Collision Simple)
open R31Roots72 (dx form axisNN monAxisPower)
open scoped Classical
variable {K k : Type} [Field K] [Field k]

namespace Layers
variable (D : Layers K)

theorem coefficients : ∀ i, D.coef i ≠ 0 :=
  D.casesI (D.cg.trans_ne D.ha) (fun i => (D.cu i).trans_ne (D.u.nz i))
    (fun i => (D.cv i).trans_ne (D.v.nz i))

theorem nonnegative : ∀ i, 0 ≤ D.G i := by
  have h (m : ℕ) (i : Fin 3) : 0 ≤ (m:ℤ) • axis i :=
    smul_nonneg (Int.natCast_nonneg _) (axisNN _)
  refine D.casesI ?_ ?_ ?_
  · rw [D.Gg]; exact axisNN _
  · intro i; rw [D.Gu]; exact h _ _
  intro i; rw [D.Gv]; exact add_nonneg (h _ _) (h _ _)

theorem identity : D.graph = form 0 D.b D.G D.coef := by
  let x := dx (0:Fin 3) D.b
  have prod (r s : ℕ) :
      mono x (down ((r:ℤ) • axis 0 + (s:ℤ) • axis 1)) = x 0 ^ r * x 1 ^ s := by
    have u : 0 ≤ (r:ℤ) • axis (0:Fin 3) := smul_nonneg (Int.natCast_nonneg _) (axisNN _)
    have v : 0 ≤ (s:ℤ) • axis (1:Fin 3) := smul_nonneg (Int.natCast_nonneg _) (axisNN _)
    rw [← monAxisPower _ r,← monAxisPower _ s]
    simp only [mono,down,Pi.add_apply,Int.toNat_add (u _) (v _),pow_add,Finset.prod_mul_distrib]
  dsimp only [x] at prod
  rw [form,D.splitSum]
  simp only [graph,Gg,Gu,Gv,cg,cu,cv,R31Newton67.mono_axis,monAxisPower,prod]
  simp [dx,Finset.mul_sum,add_assoc]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem encoding : D.Encoding := ⟨D.coefficients,D.nonnegative,D.identity⟩

abbrev Weight := Lat 3 →ₗ[ℤ] ℤ

def term (φ : K →+* k) (x : Fin 3 → k) (W : Weight) (h : ℤ) (i : D.I) :=
  if W (D.G i) = h then φ (D.coef i) * chi x (D.G i) else 0

def moment (z : D.I → k) (j : Fin 3) := ∑ i, (D.G i j : k) * z i
def du (z : D.I → k) := ∑ i, (D.u.e i : k) * z (D.iu i)
def dv (z : D.I → k) := ∑ i, (D.v.e i : k) * z (D.iv i)

theorem moments (z : D.I → k) :
    D.moment z 2 = z D.ig ∧
    D.moment z 1 = (D.n:k) * ∑ i, z (D.iv i) ∧
    D.moment z 0 = D.du z + D.dv z := by
  unfold moment
  rw [D.splitSum,D.splitSum (fun i => (D.G i 1 : k) * z i),
    D.splitSum (fun i => (D.G i 0 : k) * z i)]
  simp [axis,du,dv,Finset.mul_sum]

theorem wg (W : Weight) : W (D.G D.ig) = W (axis 2) := by rw [D.Gg]
theorem wu (W : Weight) (i) : W (D.G (D.iu i)) = (D.u.e i : ℤ) * W (axis 0) := by
  rw [D.Gu,map_smul,smul_eq_mul]
theorem wv (W : Weight) (i) :
    W (D.G (D.iv i)) = (D.v.e i : ℤ) * W (axis 0) + (D.n:ℤ) * W (axis 1) := by
  rw [D.Gv,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem isolatedZero {r : ℕ} (e : Fin r → ℕ) (inj : Function.Injective e) (z : Fin r → k)
    (sum : ∑ i, z i = 0) {s c h : ℤ} (hs : s ≠ 0)
    (live : ∀ i, z i ≠ 0 → (e i : ℤ) * s + c = h) (i) : z i = 0 := by
  by_contra nz
  have only (j) (ne : j ≠ i) : z j = 0 := by
    by_contra nz'
    have eq := add_right_cancel ((live j nz').trans (live i nz).symm)
    exact ne (inj (Int.ofNat_inj.mp (mul_right_cancel₀ hs eq)))
  exact nz ((Fintype.sum_eq_single i only).symm.trans sum)

theorem horizontalWeight (φ : K →+* k) (x : Fin 3 → k) (W : Weight) (h : ℤ)
    (z : D.I → k) (hz : z = D.term φ x W h)
    (g : z D.ig = 0) (u : ∑ i, z (D.iu i) = 0) (v : ∑ i, z (D.iv i) = 0)
    (l) (hl : z l ≠ 0) : W (axis 0) = 0 := by
  have live (i) (hi : z i ≠ 0) : W (D.G i) = h := by
    by_contra ne
    exact hi (by rw [hz,term,ite_eq_right ne])
  by_contra hs
  apply hl
  refine D.casesI (P := fun i => z i = 0) g ?_ ?_ l
  · exact isolatedZero D.u.e D.u.inj (fun i => z (D.iu i)) u (h := h) (c := 0) hs
      (fun i hi => by rw [add_zero,← D.wu]; exact live _ hi)
  exact isolatedZero D.v.e D.v.inj (fun i => z (D.iv i)) v (h := h)
    (c := (D.n:ℤ) * W (axis 1)) hs (fun i hi => by rw [← D.wv]; exact live _ hi)

/-- Once the horizontal weight is zero, each row has one common multiplier.
This statement includes the lost rows and both logarithmic derivatives. -/
theorem rows (φ : K →+* k) (x : Fin 3 → k) (hx : ∀ i, x i ≠ 0)
    (W : Weight) (hw : W (axis 0) = 0) (h : ℤ)
    (z : D.I → k) (hz : z = D.term φ x W h) :
    let a : k := if 0 = h then 1 else 0
    let b : k := if (D.n:ℤ) * W (axis 1) = h then x 1 ^ D.n else 0
    (∑ i, z (D.iu i)) = a * D.u.atX φ (x 0) ∧
    (∑ i, z (D.iv i)) = b * D.v.atX φ (x 0) ∧
    D.du z = a * D.u.logD φ (x 0) ∧ D.dv z = b * D.v.logD φ (x 0) ∧
    (a = 0 → ∀ i, z (D.iu i) = 0) ∧ (b = 0 → ∀ i, z (D.iv i) = 0) := by
  intro a b
  have u (i) : z (D.iu i) = a * (φ (D.u.c i) * x 0 ^ D.u.e i) := by
    rw [hz,term,D.wu,hw,mul_zero,D.cu,D.Gu,chi_smul,chi_axis,zpow_natCast]
    unfold a
    split <;> simp
  have v (i) : z (D.iv i) = b * (φ (D.v.c i) * x 0 ^ D.v.e i) := by
    rw [hz,term,D.wv,hw,mul_zero,zero_add,D.cv,D.Gv,chi_add hx,
      chi_smul,chi_smul,chi_axis,chi_axis,zpow_natCast,zpow_natCast]
    unfold b
    split <;> ring
  refine ⟨?_,?_,?_,?_,fun e i => by rw [u,e,zero_mul],fun e i => by rw [v,e,zero_mul]⟩
  · simp only [u,Sparse.atX,Finset.mul_sum]
  · simp only [v,Sparse.atX,Finset.mul_sum]
  · simp only [du,u,Sparse.logD,Finset.mul_sum,mul_left_comm]
  · simp only [dv,v,Sparse.logD,Finset.mul_sum,mul_left_comm]

theorem noCollision [CharZero K] (ok : D.Tests) : ¬ Collision 0 D.G D.coef D.b := by
  rintro ⟨k,fld,φ,x,W,l,hx,_,live,total,flat⟩
  let h := W (D.G l)
  let z := D.term φ x W h
  change z l ≠ 0 at live
  change ∑ i, z i = 0 at total
  obtain ⟨time,vertical,horiz⟩ := D.moments z
  have g : z D.ig = 0 := time.symm.trans (flat 2 (by simp))
  have hn : (D.n:k) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero φ).mpr (Nat.cast_ne_zero.mpr D.hn.ne')
  have v := (mul_eq_zero.mp (vertical.symm.trans (flat 1 (by simp)))).resolve_left hn
  rw [D.splitSum,g,v,add_zero,zero_add] at total
  have hw := D.horizontalWeight φ x W h z rfl g total v l live
  let a : k := if 0 = h then 1 else 0
  let b : k := if (D.n:ℤ) * W (axis 1) = h then x 1 ^ D.n else 0
  obtain ⟨su,sv,du',dv',za,zb⟩ := D.rows φ x hx W hw h z rfl
  have one : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! dead
    exact live (D.casesI (P := fun i => z i = 0) g (za dead.1) (zb dead.2) l)
  have ru (ha : a ≠ 0) : D.u.atX φ (x 0) = 0 := (mul_eq_zero.mp (su.symm.trans total)).resolve_left ha
  have rv (hb : b ≠ 0) : D.v.atX φ (x 0) = 0 := (mul_eq_zero.mp (sv.symm.trans v)).resolve_left hb
  obtain ⟨away,su',sv',sep⟩ := ok
  have nx : x 0 ≠ -φ D.b := by
    intro eq
    apply (map_ne_zero φ).mpr away
    simp only [Sparse.atX,RingHom.id_apply,map_mul,map_sum,map_pow,map_neg,← eq]
    rcases one with ha | hb
    · exact mul_eq_zero_of_left (ru ha) _
    exact mul_eq_zero_of_right _ (rv hb)
  have der : a * D.u.logD φ (x 0) + b * D.v.logD φ (x 0) = 0 :=
    (congrArg₂ (· + ·) du' dv').symm.trans (horiz.symm.trans (flat 0 (fun _ => Or.inr nx)))
  by_cases ha : a = 0
  · have hb := one.resolve_left (not_not.mpr ha)
    rw [ha,zero_mul,zero_add] at der
    exact mul_ne_zero hb (sv' k φ _ (hx 0) (rv hb)) der
  have hb : b = 0 := by
    by_contra hne
    exact sep k φ _ (hx 0) (ru ha) (rv hne)
  rw [hb,zero_mul,add_zero] at der
  exact mul_ne_zero ha (su' k φ _ (hx 0) (ru ha)) der

/-- Assemble the literal minimizing term and moments for a horizontal face.
The two inequalities select the row or rows, with the graph strictly higher. -/
theorem assemble (φ : K →+* k) (t y : k) (ht : t ≠ 0) (hy : y ≠ 0)
    (W : Weight) (hw : W (axis 0) = 0) (h : ℤ)
    (hg : h < W (axis 2)) (hu : h ≤ 0) (hv : h ≤ (D.n:ℤ) * W (axis 1))
    (hit : 0 = h ∨ (D.n:ℤ) * W (axis 1) = h)
    (u : (if 0 = h then (1:k) else 0) * D.u.atX φ t = 0)
    (v : (if (D.n:ℤ) * W (axis 1) = h then y ^ D.n else 0) * D.v.atX φ t = 0)
    (der : t = -φ D.b ∨ (if 0 = h then (1:k) else 0) * D.u.logD φ t +
      (if (D.n:ℤ) * W (axis 1) = h then y ^ D.n else 0) * D.v.logD φ t = 0) :
    Collision 0 D.G D.coef D.b := by
  let x : Fin 3 → k := ![t,y,1]
  have hx : ∀ i, x i ≠ 0 := by intro i; fin_cases i <;> simp [x,ht,hy]
  obtain ⟨l,hl⟩ : ∃ l, W (D.G l) = h := by
    rcases hit with hu' | hv'
    · exact ⟨D.iu D.u.start,by rw [D.wu,hw,mul_zero,hu']⟩
    exact ⟨D.iv D.v.start,by rw [D.wv,hw,mul_zero,zero_add,hv']⟩
  have minimum : ∀ i, W (D.G l) ≤ W (D.G i) := by
    rw [hl]
    refine D.casesI ?_ ?_ ?_
    · rw [D.wg]; exact hg.le
    · intro i; rw [D.wu,hw,mul_zero]; exact hu
    intro i; rw [D.wv,hw,mul_zero,zero_add]; exact hv
  refine ⟨k,inferInstance,φ,x,W,l,hx,minimum,?_⟩
  rw [hl]
  let z := D.term φ x W h
  have g : z D.ig = 0 := by
    unfold z term
    rw [D.wg,ite_eq_right hg.ne']
  obtain ⟨su,sv,du',dv',_⟩ := D.rows φ x hx W hw h z rfl
  obtain ⟨time,vertical,horiz⟩ := D.moments z
  refine ⟨?_,?_,?_⟩
  · change z l ≠ 0
    unfold z term
    rw [ite_eq_left hl]
    exact mul_ne_zero ((map_ne_zero φ).mpr (D.coefficients l)) (R31Newton67.chi_nz hx _)
  · change ∑ i, z i = 0
    rw [D.splitSum,g,su.trans u,sv.trans v,add_zero,add_zero]
  intro j guard
  change D.moment z j = 0
  fin_cases j
  · change D.moment z 0 = 0
    rw [horiz,du',dv']
    exact der.resolve_left ((guard rfl).resolve_left (not_not.mpr hw))
  · exact vertical.trans (by rw [sv.trans v,mul_zero])
  exact time.trans g

theorem exposeU (φ : K →+* k) (t : k) (ht : t ≠ 0)
    (hu : D.u.atX φ t = 0) (hd : t = -φ D.b ∨ D.u.logD φ t = 0) :
    Collision 0 D.G D.coef D.b := by
  let W : Weight := (LinearMap.proj 1 : Weight) + (LinearMap.proj 2 : Weight)
  apply D.assemble φ t 1 ht one_ne_zero W (by simp [W,axis]) 0
  · simp [W,axis]
  · exact le_rfl
  · simp [W,axis]
  · exact Or.inl rfl
  · simp [hu]
  · simp [W,axis,D.hn.ne']
  simpa [W,axis,D.hn.ne'] using hd

theorem exposeV (φ : K →+* k) (t : k) (ht : t ≠ 0)
    (hv : D.v.atX φ t = 0) (hd : t = -φ D.b ∨ D.v.logD φ t = 0) :
    Collision 0 D.G D.coef D.b := by
  let W : Weight := -LinearMap.proj 1
  have neg : -(D.n:ℤ) < 0 := by have := D.hn; omega
  apply D.assemble φ t 1 ht one_ne_zero W (by simp [W,axis]) (-(D.n:ℤ))
  · simpa [W,axis] using neg
  · exact neg.le
  · simp [W,axis]
  · exact Or.inr (by simp [W,axis])
  · simp [neg.ne']
  · simp [hv]
  simpa [W,axis,neg.ne'] using hd

theorem common (φ : K →+* k) (t : k) (ht : t ≠ 0) (hu : D.u.atX φ t = 0)
    (hv : D.v.atX φ t = 0) (su : Simple D.u.e D.u.c) (sv : Simple D.v.e D.v.c) :
    Collision 0 D.G D.coef D.b := by
  let j := algebraMap k (AlgebraicClosure k)
  let ψ := j.comp φ
  let s := j t
  have hs : s ≠ 0 := (map_ne_zero j).mpr ht
  have transport (U : Sparse K) (e : U.atX φ t = 0) : U.atX ψ s = 0 := by
    simpa only [Sparse.atX,map_sum,map_mul,map_pow,map_zero,ψ,s,RingHom.comp_apply]
      using congrArg j e
  have ru := transport _ hu
  have rv := transport _ hv
  have du' : D.u.logD ψ s ≠ 0 := su _ ψ s hs ru
  have dv' : D.v.logD ψ s ≠ 0 := sv _ ψ s hs rv
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (-(D.u.logD ψ s) / D.v.logD ψ s) D.hn
  have nz : y ≠ 0 := by
    intro e
    rw [e,zero_pow D.hn.ne'] at hy
    exact div_ne_zero (neg_ne_zero.mpr du') dv' hy.symm
  let W : Weight := LinearMap.proj 2
  apply D.assemble ψ s y hs nz W (by simp [W,axis]) 0
  · simp [W,axis]
  · exact le_rfl
  · simp [W,axis]
  · exact Or.inl rfl
  · simp [ru]
  · simp [rv]
  right
  simp [W,axis,hy,div_mul_cancel₀ _ dv']

theorem tests (no : ¬ Collision 0 D.G D.coef D.b) : D.Tests := by
  have su : Simple D.u.e D.u.c := by
    intro L fld φ t ht h e
    exact no (D.exposeU φ t ht h (Or.inr e))
  have sv : Simple D.v.e D.v.c := by
    intro L fld φ t ht h e
    exact no (D.exposeV φ t ht h (Or.inr e))
  refine ⟨?_,su,sv,fun L fld φ t ht hu hv => no (D.common φ t ht hu hv su sv)⟩
  have nz := neg_ne_zero.mpr D.hb
  exact mul_ne_zero (fun e => no (D.exposeU (RingHom.id K) _ nz e (Or.inl rfl)))
    (fun e => no (D.exposeV (RingHom.id K) _ nz e (Or.inl rfl)))

theorem characterization [CharZero K] : (¬ Collision 0 D.G D.coef D.b) ↔ D.Tests :=
  ⟨D.tests,D.noCollision⟩

end Layers

section Polynomials
open Polynomial
theorem Sparse.evaluate (U : Sparse K) (φ : K →+* k) (t : k) :
    eval₂ φ t U.poly = U.atX φ t := by
  simp only [Sparse.poly,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_X_pow,Sparse.atX]

theorem Sparse.euler (U : Sparse K) (φ : K →+* k) (t : k) :
    eval₂ φ t (Polynomial.X * derivative U.poly) = U.logD φ t := by
  rw [eval₂_mul,eval₂_X,poly,derivative_sum,eval₂_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul_X_pow,eval₂_mul,eval₂_C,eval₂_X_pow,map_mul,map_natCast]
  cases U.e i with
  | zero => simp
  | succ d => rw [Nat.succ_sub_one,pow_succ]; ring

theorem bezoutNonzero {P Q : Polynomial K} (proof : Bezout P Q) (φ : K →+* k)
    (t : k) (ht : t ≠ 0) (h : eval₂ φ t P = 0) : eval₂ φ t Q ≠ 0 := by
  obtain ⟨A,B,r,idn⟩ := proof
  intro e
  have z := congrArg (eval₂ φ t) idn
  rw [eval₂_add,eval₂_mul,eval₂_mul,h,e,mul_zero,mul_zero,zero_add,eval₂_X_pow] at z
  exact pow_ne_zero r ht z.symm

theorem Sparse.simplicity (U : Sparse K) (cert : Bezout U.poly (Polynomial.X * derivative U.poly)) :
    Simple U.e U.c := by
  intro L fld φ t ht root
  have h : U.atX φ t = 0 := root
  have e := bezoutNonzero cert φ t ht ((U.evaluate φ t).trans h)
  rw [U.euler] at e
  exact e

theorem Layers.certified (D : Layers K) (cert : D.Certificate) : D.Tests := by
  obtain ⟨away,u,v,both⟩ := cert
  refine ⟨away,D.u.simplicity u,D.v.simplicity v,?_⟩
  intro L fld φ t ht h e
  exact bezoutNonzero both φ t ht ((D.u.evaluate φ t).trans h) ((D.v.evaluate φ t).trans e)

/-- Enumerate exactly the nonzero coefficients, with no positive-degree hypothesis. -/
theorem sparseOf {P : Polynomial K} (hne : P ≠ 0) : ∃ U : Sparse K, U.poly = P := by
  let S := P.support
  let e := (Fintype.equivFin ↥S).symm
  have pos : 0 < Fintype.card ↥S := by
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr (support_nonempty.mpr hne)
  let U : Sparse K := ⟨_,pos,fun i => (e i).val,fun i => P.coeff (e i).val,
    fun _ _ h => e.injective (Subtype.ext h),fun i => mem_support_iff.mp (e i).property⟩
  refine ⟨U,?_⟩
  let f := fun j => Polynomial.C (P.coeff j) * Polynomial.X ^ j
  calc
    U.poly = ∑ i : ↥S, f i.val := Equiv.sum_comp e (fun i : ↥S => f i.val)
    _ = ∑ i ∈ S, f i := by rw [Finset.univ_eq_attach,Finset.sum_attach S f]
    _ = P := P.as_sum_support_C_mul_X_pow.symm

theorem translatedSimple [CharZero K] (b : K) (P : Polynomial K) (sq : Squarefree P) :
    let U := P.comp (Polynomial.X + Polynomial.C b)
    Bezout U (Polynomial.X * derivative U) := by
  intro U
  have cop : IsCoprime P (derivative P) := PerfectField.separable_iff_squarefree.mpr sq
  have tr : IsCoprime U (derivative U) := by
    unfold U
    rw [derivative_comp]
    have eq : derivative (Polynomial.X + Polynomial.C b) = 1 := by simp
    rw [eq,one_mul]
    exact cop.map (compRingHom _)
  obtain ⟨A,B,h⟩ := tr
  refine ⟨Polynomial.X * A,B,1,?_⟩
  rw [pow_one]
  linear_combination Polynomial.X * h

theorem shiftedSparse (b : K) (P : Polynomial K) (hp : P.eval 0 ≠ 0) :
    ∃ U : Sparse K, U.poly = P.comp (Polynomial.X + Polynomial.C b) ∧
      U.atX (RingHom.id K) (-b) ≠ 0 ∧
      (∑ i, MvPolynomial.C (U.c i) * (MvPolynomial.X (0:ℕ) - MvPolynomial.C b) ^ U.e i) =
        eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) P := by
  let T := P.comp (Polynomial.X + Polynomial.C b)
  have away : T.eval (-b) ≠ 0 := by simpa [T,eval_comp] using hp
  have nz : T ≠ 0 := fun e => away (by rw [e,eval_zero])
  obtain ⟨U,hu⟩ := sparseOf nz
  refine ⟨U,hu,?_,?_⟩
  · rw [← U.evaluate,eval₂_id,hu]
    exact away
  let x : R31Atlas59.RingP K := MvPolynomial.X 0 - MvPolynomial.C b
  have ev : eval₂ MvPolynomial.C x U.poly = eval₂ MvPolynomial.C (MvPolynomial.X 0) P := by
    rw [hu]
    unfold T
    rw [eval₂_comp,eval₂_add,eval₂_X,eval₂_C]
    simp [x]
  rw [Sparse.poly,eval₂_finsetSum] at ev
  simp only [eval₂_mul,eval₂_C,eval₂_X_pow] at ev
  exact ev

theorem original : OriginalTarget := by
  intro L fld cz a b n P Q ha hb hn hp hq cop sp sq
  obtain ⟨U,eu,au,gu⟩ := shiftedSparse b P hp
  obtain ⟨V,ev,av,gv⟩ := shiftedSparse b Q hq
  let D : Layers L := ⟨a,b,n,ha,hb,hn,U,V⟩
  refine ⟨D,rfl,rfl,rfl,eu,ev,?_,mul_ne_zero au av,?_,?_,?_⟩
  · simp only [Layers.graph,D,originalGraph,gu,gv]
  · change Bezout U.poly (Polynomial.X * derivative U.poly)
    rw [eu]
    exact translatedSimple b P sp
  · change Bezout V.poly (Polynomial.X * derivative V.poly)
    rw [ev]
    exact translatedSimple b Q sq
  have h : IsCoprime U.poly V.poly := by
    rw [eu,ev]
    exact cop.map (compRingHom _)
  obtain ⟨A,B,idn⟩ := h
  exact ⟨A,B,0,idn.trans (pow_zero _).symm⟩
end Polynomials

theorem scalar : ScalarTarget := by
  intro L fld cz D
  exact ⟨D.encoding,D.characterization,D.certified⟩

theorem target : Target := ⟨scalar,original⟩
end R31Layers81
end
