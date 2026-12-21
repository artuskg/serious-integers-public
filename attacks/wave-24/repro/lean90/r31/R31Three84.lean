import R31Three84Freeze

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Three84
open R31Newton67 (Lat axis chi chi_nz chi_add chi_smul chi_axis down mono mono_axis)
open R31Roots72 (dx axisNN monAxisPower)
open R31Pivots76 (Collision)
open R31Atlas59 R31Expand56 MvPolynomial
variable {K k L : Type} [Field K] [Field k] [Field L]

namespace Three
variable (D : Three K)
theorem encoding : D.Encoding := by
  have mon (e r : ℕ) :
      mono (dx (0:Fin 3) D.b) (down (exp3 e r)) = (X 0 - C D.b)^e * X 1^r := by
    have h1 : 0 ≤ (e:ℤ) • axis (0:Fin 3) := smul_nonneg (Int.natCast_nonneg _) (axisNN _)
    have h2 : 0 ≤ (r:ℤ) • axis (1:Fin 3) := smul_nonneg (Int.natCast_nonneg _) (axisNN _)
    rw [exp3,show down ((e:ℤ) • axis (0:Fin 3) + (r:ℤ) • axis (1:Fin 3)) =
        down ((e:ℤ) • axis (0:Fin 3)) + down ((r:ℤ) • axis (1:Fin 3)) from
      funext (fun i => Int.toNat_add (h1 i) (h2 i)), R31Newton67.mono_add,monAxisPower,monAxisPower]
    simp [dx]
  have nn (e r : ℕ) : 0 ≤ exp3 e r := add_nonneg
    (smul_nonneg (Int.natCast_nonneg _) (axisNN _))
    (smul_nonneg (Int.natCast_nonneg _) (axisNN _))
  refine ⟨D.casesI (by rw [cg]; exact D.ha) (fun i => by rw [cu]; exact D.u.live i)
    (fun i => by rw [cv]; exact D.v.live i) (fun i => by rw [cw]; exact D.w.live i),
    D.casesI (by rw [Gg]; exact axisNN _) (fun i => by rw [Gu]; exact nn _ _)
    (fun i => by rw [Gv]; exact nn _ _) (fun i => by rw [Gw]; exact nn _ _),?_⟩
  rw [R31Roots72.form,splitSum]
  simp only [Gg,Gu,Gv,Gw,cg,cu,cv,cw,mon,mono_axis,graph,Line.poly,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow,
    pow_zero,mul_one,show dx (0:Fin 3) D.b 2 = X 2 by simp [dx],← mul_assoc,
    ← Finset.sum_mul,show (X 1 : RingP K) ^ (2*D.n) = (X 1 ^ D.n)^2 by rw [mul_comm,pow_mul]]
  ring

theorem separate (cert : D.Certificate) : D.Separate := by
  obtain ⟨A,B,r,eq⟩ := cert
  intro k fld φ t ht u w
  have h := congrArg (Polynomial.eval₂ φ t) eq
  unfold valAt at u w
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,u,w,mul_zero,add_zero,
    Polynomial.eval₂_X_pow] at h
  exact pow_ne_zero r ht h.symm
end Three

namespace Line
variable (R : Line K) (φ : K →+* k) (t : k) (h p : ℤ)
def lower : Prop := ∀ i, p ≤ (R.e i : ℤ) * h
def touch : Prop := ∃ i, (R.e i : ℤ) * h = p
def term (i : Fin R.size) := if (R.e i : ℤ) * h = p then φ (R.c i) * t ^ R.e i else 0
def amount := ∑ i, R.term φ t h p i
def moment := ∑ i, (R.e i : k) * R.term φ t h p i

theorem atZero : R.amount φ t 0 0 = valAt φ t R.poly := by
  simp [amount,term,poly,valAt,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul]

theorem atZeroD : R.moment φ t 0 0 = t * slope φ t R.poly := by
  simp only [moment,term,mul_zero,ite_true,slope,valAt,poly,Polynomial.derivative_sum,
    Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,Polynomial.derivative_X_pow,
    Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,map_natCast,
    Polynomial.eval₂_X_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases R.e i with
  | zero => simp
  | succ n => simp only [Nat.add_one_sub_one,pow_succ,Polynomial.eval₂_natCast]; ring

theorem vanished (miss : ¬ R.touch h p) : R.amount φ t h p = 0 ∧ R.moment φ t h p = 0 := by
  have z (i) : R.term φ t h p i = 0 := ite_eq_right (fun e => miss ⟨i,e⟩)
  simp [amount,moment,z]

theorem isolated (hh : h ≠ 0) (i : Fin R.size) (eq : (R.e i : ℤ) * h = p) :
    R.amount φ t h p = φ (R.c i) * t ^ R.e i ∧
    R.moment φ t h p = (R.e i : k) * (φ (R.c i) * t ^ R.e i) := by
  have z (j) (ne : j ≠ i) : R.term φ t h p j = 0 :=
    ite_eq_right fun e => ne (R.distinct (Int.ofNat_inj.mp (mul_right_cancel₀ hh (e.trans eq.symm))))
  rw [amount,moment,Fintype.sum_eq_single i z,
    Fintype.sum_eq_single i (fun j ne => by rw [z j ne,mul_zero]),term,ite_eq_left eq]
  exact ⟨rfl,rfl⟩

theorem extMap (ψ : k →+* L) :
    R.amount (ψ.comp φ) (ψ t) h p = ψ (R.amount φ t h p) ∧
    R.moment (ψ.comp φ) (ψ t) h p = ψ (R.moment φ t h p) := by
  simp only [amount,moment,term,map_sum,apply_ite ψ,map_zero,map_mul,map_pow,map_natCast,
    RingHom.comp_apply,and_self]
end Line

namespace Three
variable (D : Three K) (φ : K →+* k) (t y : k) (h v m : ℤ)

/-- p is the horizontal level after subtracting the vertical contribution.
The vertical coordinate of the weight is v, before multiplying by n. -/
structure Face : Prop where
  loU : D.u.lower h m
  loV : D.v.lower h (m - D.n*v)
  loW : D.w.lower h (m - 2*D.n*v)
  hit : D.u.touch h m ∨ D.v.touch h (m - D.n*v) ∨ D.w.touch h (m - 2*D.n*v)
  value : D.u.amount φ t h m + y * D.v.amount φ t h (m - D.n*v) +
    y^2 * D.w.amount φ t h (m - 2*D.n*v) = 0
  vertical : D.v.amount φ t h (m - D.n*v) + 2*y * D.w.amount φ t h (m - 2*D.n*v) = 0
  horizontal : h ≠ 0 ∨ t ≠ -φ D.b →
    D.u.moment φ t h m + y * D.v.moment φ t h (m - D.n*v) +
    y^2 * D.w.moment φ t h (m - 2*D.n*v) = 0

def terms (x : Fin 3 → k) (W : Lat 3 →ₗ[ℤ] ℤ) (l : D.I) :=
  if W (D.G l) = m then φ (D.coeff l) * chi x (D.G l) else 0

theorem cost (W : Lat 3 →ₗ[ℤ] ℤ) (e s : ℕ) :
    W (exp3 e s) = (e:ℤ) * W (axis 0) + s * W (axis 1) := by
  rw [exp3,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem planeTerm (R : Line K) (i : Fin R.size) (s : ℕ) (x : Fin 3 → k)
    (hx : ∀ j, x j ≠ 0) (W : Lat 3 →ₗ[ℤ] ℤ) :
    (if W (exp3 (R.e i) s) = m then φ (R.c i) * chi x (exp3 (R.e i) s) else 0) =
      x 1 ^ s * R.term φ (x 0) (W (axis 0)) (m - s * W (axis 1)) i := by
  rw [cost,Line.term,exp3,chi_add hx,chi_smul,chi_smul,chi_axis,chi_axis,zpow_natCast,zpow_natCast]
  simp only [eq_sub_iff_add_eq]
  split <;> ring

theorem sums (x : Fin 3 → k) (hx : ∀ j, x j ≠ 0) (W : Lat 3 →ₗ[ℤ] ℤ) :
    let z := D.terms φ m x W
    let H := W (axis 0)
    let V := W (axis 1)
    let Y := x 1 ^ D.n
    (∑ i, (D.G i 2 : k) * z i) = z D.g ∧
    (∑ i, z i) = z D.g + (D.u.amount φ (x 0) H m + Y * D.v.amount φ (x 0) H (m-D.n*V) +
      Y^2 * D.w.amount φ (x 0) H (m-2*D.n*V)) ∧
    (∑ i, (D.G i 1 : k) * z i) = (D.n:k) * Y *
      (D.v.amount φ (x 0) H (m-D.n*V) + 2*Y * D.w.amount φ (x 0) H (m-2*D.n*V)) ∧
    (∑ i, (D.G i 0 : k) * z i) =
      D.u.moment φ (x 0) H m + Y * D.v.moment φ (x 0) H (m-D.n*V) +
      Y^2 * D.w.moment φ (x 0) H (m-2*D.n*V) := by
  let z := D.terms φ m x W
  have U (i) : z (D.iu i) = D.u.term φ (x 0) (W (axis 0)) m i := by
    unfold z terms
    rw [Gu,cu,planeTerm φ m D.u i 0 x hx W]
    simp
  have V (i) : z (D.iv i) = x 1 ^ D.n *
      D.v.term φ (x 0) (W (axis 0)) (m-D.n*W (axis 1)) i := by
    unfold z terms
    rw [Gv,cv,planeTerm φ m D.v i D.n x hx W]
  have B (i) : z (D.iw i) = (x 1 ^ D.n)^2 *
      D.w.term φ (x 0) (W (axis 0)) (m-2*D.n*W (axis 1)) i := by
    unfold z terms
    rw [Gw,cw,planeTerm φ m D.w i (2*D.n) x hx W,Nat.cast_mul,Nat.cast_ofNat,
      show x 1 ^ (2 * D.n) = (x 1 ^ D.n)^2 by rw [mul_comm,pow_mul]]
  dsimp only
  simp only [splitSum,show D.terms φ m x W = z from rfl,U,V,B,Gg,Gu,Gv,Gw,
    exp3,axis,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  norm_num [Line.amount,Line.moment,← mul_assoc,← Finset.mul_sum]
  repeat' apply And.intro
  all_goals
    try ring1
  simp only [Finset.mul_sum, mul_assoc, mul_comm, add_assoc]

theorem weights (W : Lat 3 →ₗ[ℤ] ℤ) :
    (∀ i, W (D.G (D.iu i)) = (D.u.e i:ℤ) * W (axis 0)) ∧
    (∀ i, W (D.G (D.iv i)) = (D.v.e i:ℤ) * W (axis 0) + D.n * W (axis 1)) ∧
    (∀ i, W (D.G (D.iw i)) = (D.w.e i:ℤ) * W (axis 0) + 2 * D.n * W (axis 1)) := by
  simp [cost]

theorem extract [CharZero K] (bad : Collision 0 D.G D.coeff D.b) :
    ∃ (k : Type) (_ : Field k) (φ : K →+* k) (t y : k) (h v m : ℤ),
      t ≠ 0 ∧ y ≠ 0 ∧ D.Face φ t y h v m := by
  obtain ⟨k,fld,φ,x,W,l,hx,lo,nz,zero,flat⟩ := bad
  let := Freeze.charLift φ
  let m := W (D.G l)
  have ny := pow_ne_zero D.n (hx 1)
  have nn : (D.n:k) ≠ 0 := Nat.cast_ne_zero.mpr D.hn.ne'
  obtain ⟨g,s,b,a⟩ := D.sums φ m x hx W
  have zg : D.terms φ m x W D.g = 0 := g.symm.trans (flat 2 (by simp))
  obtain ⟨wu,wv,ww⟩ := D.weights W
  refine ⟨k,fld,φ,x 0,x 1 ^ D.n,W (axis 0),W (axis 1),m,hx 0,ny,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; rw [← wu]; exact lo _
  · intro i; rw [sub_le_iff_le_add,← wv]; exact lo _
  · intro i; rw [sub_le_iff_le_add,← ww]; exact lo _
  · have hit := D.casesI (P := fun i => D.terms φ m x W i ≠ 0 →
        D.u.touch (W (axis 0)) m ∨ D.v.touch (W (axis 0)) (m - D.n*W (axis 1)) ∨
        D.w.touch (W (axis 0)) (m - 2*D.n*W (axis 1)))
    have live (i) (hn : D.terms φ m x W i ≠ 0) : W (D.G i) = m := by
      by_contra ne
      exact hn (ite_eq_right ne)
    exact hit (fun h => (h zg).elim)
      (fun i h => Or.inl ⟨i,(wu i).symm.trans (live _ h)⟩)
      (fun i h => Or.inr (Or.inl ⟨i,eq_sub_iff_add_eq.mpr ((wv i).symm.trans (live _ h))⟩))
      (fun i h => Or.inr (Or.inr ⟨i,eq_sub_iff_add_eq.mpr ((ww i).symm.trans (live _ h))⟩)) l nz
  · rw [zg,zero_add] at s
    exact s.symm.trans zero
  · exact (mul_eq_zero.mp (b.symm.trans (flat 1 (by simp)))).resolve_left (mul_ne_zero nn ny)
  · exact fun allow => a.symm.trans (flat 0 (fun _ => allow))

def weight : Lat 3 →ₗ[ℤ] ℤ :=
  h • LinearMap.proj 0 + v • LinearMap.proj 1 + (m+1) • LinearMap.proj 2

theorem realize (ht : t ≠ 0) (s : k) (hs : s ≠ 0) (sy : s^D.n = y)
    (F : D.Face φ t y h v m) : Collision 0 D.G D.coeff D.b := by
  let W := weight h v m
  let x : Fin 3 → k := ![t,s,1]
  have hx : ∀ j, x j ≠ 0 := by intro j; fin_cases j <;> simp [x,ht,hs]
  have H : W (axis 0) = h := by simp [W,weight,axis]
  have V : W (axis 1) = v := by simp [W,weight,axis]
  have G : W (D.G D.g) = m+1 := by simp [W,weight,axis]
  obtain ⟨wu,wv,ww⟩ := D.weights W
  simp only [H,V] at wu wv ww
  have lo : ∀ i, m ≤ W (D.G i) := by
    refine D.casesI ?_ ?_ ?_ ?_
    · rw [G]; omega
    · intro i; rw [wu]; exact F.loU i
    · intro i; rw [wv,← sub_le_iff_le_add]; exact F.loV i
    · intro i; rw [ww,← sub_le_iff_le_add]; exact F.loW i
  obtain ⟨l,lead⟩ : ∃ i, W (D.G i) = m := by
    rcases F.hit with ⟨i,e⟩ | ⟨i,e⟩ | ⟨i,e⟩
    · exact ⟨D.iu i,(wu i).trans e⟩
    · exact ⟨D.iv i,(wv i).trans (eq_sub_iff_add_eq.mp e)⟩
    · exact ⟨D.iw i,(ww i).trans (eq_sub_iff_add_eq.mp e)⟩
  refine ⟨k,inferInstance,φ,x,W,l,hx,by rw [lead]; exact lo,?_⟩
  rw [lead]
  obtain ⟨g,a,b,c⟩ := D.sums φ m x hx W
  have zg : D.terms φ m x W D.g = 0 := ite_eq_right (by omega : W (D.G D.g) ≠ m)
  simp only [H,V,show x 0 = t from rfl,show x 1 ^ D.n = y from sy, zg,F.value,F.vertical,
    zero_add,mul_zero] at g a b c
  refine ⟨?_,a,?_⟩
  · exact (ite_eq_left lead).trans_ne (mul_ne_zero ((map_ne_zero φ).mpr (D.encoding.1 l)) (chi_nz hx _))
  · intro j allow
    fin_cases j
    · exact c.trans (F.horizontal (by simpa only [H,show x 0 = t from rfl] using allow rfl))
    · exact b
    · exact g

theorem extend (ψ : k →+* L) (F : D.Face φ t y h v m) :
    D.Face (ψ.comp φ) (ψ t) (ψ y) h v m := by
  refine ⟨F.loU,F.loV,F.loW,F.hit,?_,?_,?_⟩
  · rw [(D.u.extMap φ t h m ψ).1,(D.v.extMap φ t h _ ψ).1,(D.w.extMap φ t h _ ψ).1]
    simpa only [map_add,map_mul,map_pow,map_zero] using congrArg ψ F.value
  · rw [(D.v.extMap φ t h _ ψ).1,(D.w.extMap φ t h _ ψ).1]
    simpa only [map_add,map_mul,map_ofNat,map_zero] using congrArg ψ F.vertical
  · intro allow
    have p : h ≠ 0 ∨ t ≠ -φ D.b := allow.imp_right fun ne e =>
      ne (by rw [e,map_neg]; rfl)
    rw [(D.u.extMap φ t h m ψ).2,(D.v.extMap φ t h _ ψ).2,(D.w.extMap φ t h _ ψ).2]
    simpa only [map_add,map_mul,map_pow,map_zero] using congrArg ψ (F.horizontal p)

theorem collision (ht : t ≠ 0) (hy : y ≠ 0) (F : D.Face φ t y h v m) :
    Collision 0 D.G D.coeff D.b := by
  let ψ := algebraMap k (AlgebraicClosure k)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (ψ y) D.hn
  have ns : s ≠ 0 := fun z => (map_ne_zero ψ).mpr hy (hs.symm.trans (by rw [z,zero_pow D.hn.ne']))
  exact D.realize _ _ _ h v m ((map_ne_zero ψ).mpr ht) s ns hs (D.extend φ t y h v m ψ F)

/-- Elimination without division, including possible zero entries. -/
theorem quad {A B C y : k} (a : A + y * B + y^2 * C = 0) (b : B + 2*y*C = 0) :
    A = y^2*C ∧ B = -2*y*C ∧ B^2 = 4*A*C := by
  have eq : A = y^2*C := by linear_combination a - y*b
  have vb : B = -2*y*C := by linear_combination b
  exact ⟨eq,vb,by rw [eq,vb]; ring⟩

theorem solve [CharZero k] {A B C : k} (nz : A * C ≠ 0) (eq : B^2 = 4*A*C) :
    ∃ y : k, y ≠ 0 ∧ A + y*B + y^2*C = 0 ∧ B + 2*y*C = 0 := by
  have hw := right_ne_zero_of_mul nz
  have hb : B ≠ 0 := by
    intro b
    rw [b,zero_pow (by decide : 2 ≠ 0),mul_assoc] at eq
    exact mul_ne_zero (by norm_num) nz eq.symm
  refine ⟨-B/(2*C),div_ne_zero (neg_ne_zero.mpr hb) (mul_ne_zero (by norm_num) hw),?_,?_⟩
  · field_simp
    linear_combination -eq
  · field_simp
    ring

theorem judge (R : Line K) {p : ℤ} (hh : h ≠ 0) (lower : R.lower h p)
    {i} (eq : (R.e i : ℤ)*h = p) : R.extreme (decide (h < 0)) i := by
  intro l
  have e := lower l
  rw [← eq] at e
  split
  next neg =>
    have hn := of_decide_eq_true neg
    exact_mod_cast (le_of_mul_le_mul_right (by simpa using neg_le_neg e :
      (R.e l:ℤ) * -h ≤ (R.e i:ℤ) * -h) (by omega : 0 < -h))
  next pos =>
    have hp : ¬ h < 0 := fun z => pos (decide_eq_true z)
    exact_mod_cast le_of_mul_le_mul_right e (by omega : 0 < h)

theorem uniqueLive (R : Line K) (p : ℤ) (ht : t ≠ 0) (hh : h ≠ 0) (hit : R.touch h p) :
    R.amount φ t h p ≠ 0 := by
  obtain ⟨i,e⟩ := hit
  rw [(R.isolated φ t h p hh i e).1]
  exact mul_ne_zero ((map_ne_zero φ).mpr (R.live _)) (pow_ne_zero _ ht)

theorem endsExclude [CharZero K] (tests : D.Tests) (ht : t ≠ 0) (hy : y ≠ 0)
    (hh : h ≠ 0) (F : D.Face φ t y h v m) : False := by
  let := Freeze.charLift φ
  obtain ⟨a,b,d⟩ := quad F.value F.vertical
  have c : D.w.amount φ t h (m-2*D.n*v) ≠ 0 := by
    intro z
    rw [z,mul_zero] at a b
    rcases F.hit with u | u | u
    · exact uniqueLive φ t h _ _ ht hh u a
    · exact uniqueLive φ t h _ _ ht hh u b
    · exact uniqueLive φ t h _ _ ht hh u z
  have ua := a.trans_ne (mul_ne_zero (pow_ne_zero 2 hy) c)
  have vb := b.trans_ne (mul_ne_zero (mul_ne_zero (by norm_num) hy) c)
  obtain ⟨i,I⟩ : D.u.touch h m := by
    by_contra no; exact ua (D.u.vanished φ t h _ no).1
  obtain ⟨j,J⟩ : D.v.touch h (m-D.n*v) := by
    by_contra no; exact vb (D.v.vanished φ t h _ no).1
  obtain ⟨l,M⟩ : D.w.touch h (m-2*D.n*v) := by
    by_contra no; exact c (D.w.vanished φ t h _ no).1
  have align : D.u.e i + D.w.e l = 2 * D.v.e j := by
    have e : ((D.u.e i : ℤ) + D.w.e l) * h = (2 * D.v.e j : ℤ) * h := by
      linear_combination I + M - 2 * J
    exact_mod_cast mul_right_cancel₀ hh e
  have both (s : Bool) : D.EndTest s := by cases s; exact tests.2.1; exact tests.2.2
  apply both _ i j l (judge h _ hh F.loU I) (judge h _ hh F.loV J) (judge h _ hh F.loW M) align
  rw [(D.u.isolated φ t h _ hh i I).1,(D.v.isolated φ t h _ hh j J).1,
    (D.w.isolated φ t h _ hh l M).1] at d
  apply φ.injective
  rw [map_pow,map_mul,map_mul,map_ofNat]
  apply mul_right_cancel₀ (pow_ne_zero (D.u.e i + D.w.e l) ht)
  have powers : t ^ (D.u.e i + D.w.e l) = (t ^ D.v.e j)^2 := by
    rw [align,mul_comm,pow_mul]
  conv_lhs => rw [powers]
  conv_rhs => rw [pow_add]
  linear_combination d

def sign (s : Bool) : ℤ := if s then -1 else 1
theorem extremeLower (s : Bool) (R : Line K) (i) (e : R.extreme s i) :
    R.lower ((D.n:ℤ) * sign s) ((R.e i:ℤ) * (D.n * sign s)) := by
  intro l
  have le := e l
  have hn : (0:ℤ) ≤ D.n := by omega
  cases s
  · simp only [sign,Bool.false_eq_true,ite_false,mul_one]
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr le) hn
  · simp only [sign,ite_true,mul_neg,mul_one,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr le) hn

theorem endsNecessary [CharZero K] (clean : ¬ Collision 0 D.G D.coeff D.b) (s : Bool) :
    D.EndTest s := by
  intro i j l eu ev ew align eq
  obtain ⟨r,hr,a,b⟩ := solve (mul_ne_zero (D.u.live i) (D.w.live l)) eq
  let H := (D.n:ℤ) * sign s
  let V := ((D.u.e i:ℤ) - D.v.e j) * sign s
  let M := (D.u.e i:ℤ) * H
  have hh : H ≠ 0 := mul_ne_zero (Int.ofNat_ne_zero.mpr D.hn.ne') (by cases s <;> decide)
  have al : (D.u.e i : ℤ) + D.w.e l = 2 * D.v.e j := by exact_mod_cast align
  have J : (D.v.e j:ℤ)*H = M - D.n*V := by unfold M H V; ring
  have Lw : (D.w.e l:ℤ)*H = M - 2*D.n*V := by unfold M H V; linear_combination D.n * sign s * al
  apply clean
  apply D.collision (RingHom.id K) 1 r H V M one_ne_zero hr
  refine ⟨D.extremeLower s _ _ eu,?_,?_,Or.inl ⟨i,rfl⟩,?_,?_,?_⟩
  · rw [← J]; exact D.extremeLower s _ _ ev
  · rw [← Lw]; exact D.extremeLower s _ _ ew
  · rw [(D.u.isolated _ _ H M hh i rfl).1,(D.v.isolated _ _ H _ hh j J).1,
      (D.w.isolated _ _ H _ hh l Lw).1]
    simpa only [RingHom.id_apply,one_pow,mul_one] using a
  · rw [(D.v.isolated _ _ H _ hh j J).1,(D.w.isolated _ _ H _ hh l Lw).1]
    simpa only [RingHom.id_apply,one_pow,mul_one] using b
  · intro _
    rw [(D.u.isolated _ _ H M hh i rfl).2,(D.v.isolated _ _ H _ hh j J).2,
      (D.w.isolated _ _ H _ hh l Lw).2]
    simp only [RingHom.id_apply,one_pow,mul_one]
    obtain ⟨u,w,_⟩ := quad a b
    have eo : (D.u.e i:K) + D.w.e l = 2 * D.v.e j := by exact_mod_cast align
    rw [u,w]
    linear_combination r^2 * D.w.c l * eo

end Three

namespace Line
variable (R : Line K) (φ : K →+* k) (t : k)
@[simp] theorem zeroLower (p : ℤ) : R.lower 0 p ↔ p ≤ 0 := by
  exact ⟨fun h => by simpa using h R.first,fun le i => by simpa using le⟩
@[simp] theorem zeroHit (p : ℤ) : R.touch 0 p ↔ p = 0 := by
  constructor
  · rintro ⟨i,e⟩; simpa using e.symm
  · rintro rfl; exact ⟨R.first,mul_zero _⟩
theorem empty {p : ℤ} (hp : p < 0) : R.amount φ t 0 p = 0 ∧ R.moment φ t 0 p = 0 :=
  R.vanished φ t 0 p (fun h => hp.ne ((R.zeroHit p).mp h))
end Line

namespace Three
variable (D : Three K) (φ : K →+* k) (t y : k) (v m : ℤ)

def BadRow (R : Line K) : Prop := valAt φ t R.poly = 0 ∧ (t ≠ -φ D.b → slope φ t R.poly = 0)

theorem levels (F : D.Face φ t y 0 v m) :
    m ≤ 0 ∧ m - D.n*v ≤ 0 ∧ m - 2*D.n*v ≤ 0 ∧
    (m = 0 ∨ m - D.n*v = 0 ∨ m - 2*D.n*v = 0) := by
  simpa only [Line.zeroLower,Line.zeroHit] using And.intro F.loU (And.intro F.loV (And.intro F.loW F.hit))

theorem bottom (ht : t ≠ 0) (hv : 0 < v) (F : D.Face φ t y 0 v m) :
    D.BadRow φ t D.u := by
  have nv : 0 < (D.n:ℤ)*v := mul_pos (by exact_mod_cast D.hn) hv
  have lev := D.levels φ t y v m F
  rw [mul_assoc] at lev
  have em : m = 0 := by omega
  subst m
  have v0 := D.v.empty φ t (by omega : 0 - (D.n:ℤ)*v < 0)
  have w0 := D.w.empty φ t (by rw [mul_assoc]; omega : 0 - 2*(D.n:ℤ)*v < 0)
  constructor
  · simpa only [Line.atZero,v0.1,w0.1,mul_zero,add_zero] using F.value
  · intro ne
    apply (mul_eq_zero.mp _).resolve_left ht
    simpa only [Line.atZeroD,v0.2,w0.2,mul_zero,add_zero] using F.horizontal (.inr ne)

theorem upper (ht : t ≠ 0) (hy : y ≠ 0) (hv : v < 0) (F : D.Face φ t y 0 v m) :
    D.BadRow φ t D.w := by
  have nv : (D.n:ℤ)*v < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast D.hn) hv
  have lev := D.levels φ t y v m F
  rw [mul_assoc] at lev
  have em : m - 2*(D.n:ℤ)*v = 0 := by rw [mul_assoc]; omega
  have u0 := D.u.empty φ t (by omega : m < 0)
  have v0 := D.v.empty φ t (by omega : m - (D.n:ℤ)*v < 0)
  constructor
  · have a := F.value
    rw [em,Line.atZero,u0.1,v0.1,mul_zero,zero_add,zero_add] at a
    exact (mul_eq_zero.mp a).resolve_left (pow_ne_zero _ hy)
  · intro ne
    have a := F.horizontal (.inr ne)
    rw [em,Line.atZeroD,u0.2,v0.2,mul_zero,zero_add,zero_add] at a
    exact (mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (pow_ne_zero _ hy))).resolve_left ht

theorem goodRow (R : Line K) (ht : t ≠ 0) (simple : SimpleNZ R.poly)
    (nz : R.poly.eval (-D.b) ≠ 0) (bad : D.BadRow φ t R) : False := by
  apply simple k φ t ht bad.1
  apply bad.2
  intro e
  apply (map_ne_zero φ).mpr nz
  rw [← Polynomial.eval₂_at_apply,map_neg,← e]
  exact bad.1

theorem bottomWitness (ht : t ≠ 0) (bad : D.BadRow φ t D.u) :
    Collision 0 D.G D.coeff D.b := by
  have hn : 0 < (D.n:ℤ) := by exact_mod_cast D.hn
  have v0 := D.v.empty φ t (by omega : 0 - (D.n:ℤ)*1 < 0)
  have w0 := D.w.empty φ t (by omega : 0 - 2*(D.n:ℤ)*1 < 0)
  apply D.realize φ t 1 0 1 0 ht 1 one_ne_zero (one_pow _)
  refine ⟨by simp,by rw [Line.zeroLower]; omega,by rw [Line.zeroLower]; omega,
    Or.inl (by simp),?_,?_,?_⟩
  · rw [Line.atZero,bad.1,v0.1,w0.1]; ring
  · rw [v0.1,w0.1]; ring
  · intro allow
    rw [Line.atZeroD,bad.2 (allow.resolve_left (not_not.mpr rfl)),v0.2,w0.2]
    ring

theorem upperWitness (ht : t ≠ 0) (bad : D.BadRow φ t D.w) :
    Collision 0 D.G D.coeff D.b := by
  have hn : 0 < (D.n:ℤ) := by exact_mod_cast D.hn
  let m := 2*(D.n:ℤ)*(-1)
  have u0 := D.u.empty φ t (by unfold m; omega : m < 0)
  have v0 := D.v.empty φ t (by unfold m; omega : m - (D.n:ℤ)*(-1) < 0)
  have em : m - 2*(D.n:ℤ)*(-1) = 0 := sub_self _
  apply D.realize φ t 1 0 (-1) m ht 1 one_ne_zero (one_pow _)
  refine ⟨by rw [Line.zeroLower]; unfold m; omega,by rw [Line.zeroLower]; unfold m; omega,
    by rw [em]; simp,Or.inr (Or.inr (by rw [em]; simp)),?_,?_,?_⟩
  · rw [em,Line.atZero,bad.1,u0.1,v0.1]; ring
  · rw [em,Line.atZero,bad.1,v0.1]; ring
  · intro allow
    rw [em,Line.atZeroD,bad.2 (allow.resolve_left (not_not.mpr rfl)),u0.2,v0.2]
    ring

theorem outerNecessary (clean : ¬ Collision 0 D.G D.coeff D.b) : D.Outer := by
  refine ⟨?_,?_,mul_ne_zero ?_ ?_⟩
  · intro k fld φ t ht a b
    exact clean (D.bottomWitness φ t ht ⟨a,fun _ => b⟩)
  · intro k fld φ t ht a b
    exact clean (D.upperWitness φ t ht ⟨a,fun _ => b⟩)
  · intro e
    exact clean (D.bottomWitness (RingHom.id K) (-D.b) (neg_ne_zero.mpr D.hb)
      ⟨e,fun ne => (ne rfl).elim⟩)
  · intro e
    exact clean (D.upperWitness (RingHom.id K) (-D.b) (neg_ne_zero.mpr D.hb)
      ⟨e,fun ne => (ne rfl).elim⟩)

def tangent := slope φ t D.u.poly + y * slope φ t D.v.poly + y^2 * slope φ t D.w.poly

theorem deltaValue : valAt φ t D.delta =
    valAt φ t D.v.poly ^ 2 - 4 * valAt φ t D.u.poly * valAt φ t D.w.poly := by
  simp only [valAt,delta,Polynomial.eval₂_pow,Polynomial.eval₂_mul,Polynomial.eval₂_sub,
    Polynomial.eval₂_ofNat,map_ofNat,mul_assoc]

theorem deltaSlope (a : valAt φ t D.u.poly + y * valAt φ t D.v.poly +
    y^2 * valAt φ t D.w.poly = 0)
    (b : valAt φ t D.v.poly + 2*y * valAt φ t D.w.poly = 0) :
    slope φ t D.delta = -4 * valAt φ t D.w.poly * D.tangent φ t y := by
  obtain ⟨u,vv,_⟩ := quad a b
  unfold tangent slope
  rw [delta,pow_two,map_sub,Polynomial.derivative_mul,Polynomial.derivative_mul,
    Polynomial.derivative_mul,Polynomial.derivative_C]
  unfold valAt at *
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,
    Polynomial.eval₂_ofNat,Polynomial.eval₂_zero,map_ofNat,u,vv]
  ring

theorem whole (ht : t ≠ 0) :
    D.Face φ t y 0 0 0 ↔
      valAt φ t D.u.poly + y * valAt φ t D.v.poly + y^2 * valAt φ t D.w.poly = 0 ∧
      valAt φ t D.v.poly + 2*y * valAt φ t D.w.poly = 0 ∧
      (t ≠ -φ D.b → D.tangent φ t y = 0) := by
  constructor
  · intro F
    refine ⟨?_,?_,?_⟩
    · simpa only [mul_zero,sub_zero,Line.atZero] using F.value
    · simpa only [mul_zero,sub_zero,Line.atZero] using F.vertical
    · intro ne
      have h := F.horizontal (.inr ne)
      simp only [mul_zero,sub_zero,Line.atZeroD] at h
      apply (mul_eq_zero.mp _).resolve_left ht
      unfold tangent
      linear_combination h
  rintro ⟨a,b,c⟩
  refine ⟨by simp,by simp,by simp,Or.inl (by simp),?_,?_,?_⟩
  · simpa only [mul_zero,sub_zero,Line.atZero] using a
  · simpa only [mul_zero,sub_zero,Line.atZero] using b
  · intro allow
    have h := c (allow.resolve_left (not_not.mpr rfl))
    unfold tangent at h
    simp only [mul_zero,sub_zero,Line.atZeroD]
    linear_combination t * h

theorem flatExclude [CharZero K] (sep : D.Separate) (inside : D.Interior) (ht : t ≠ 0)
    (hy : y ≠ 0) (F : D.Face φ t y 0 0 0) : False := by
  obtain ⟨a,b,c⟩ := (D.whole φ t y ht).mp F
  obtain ⟨u,_,e⟩ := quad a b
  have w : valAt φ t D.w.poly ≠ 0 := by
    intro z
    exact sep k φ t ht (u.trans (by rw [z,mul_zero])) z
  have nz := mul_ne_zero (u.trans_ne (mul_ne_zero (pow_ne_zero 2 hy) w)) w
  have z : valAt φ t D.delta = 0 := by rw [deltaValue,sub_eq_zero]; exact e
  have ne : t ≠ -φ D.b := by
    intro eq
    apply (map_ne_zero φ).mpr inside.2.1
    rw [← Polynomial.eval₂_at_apply,map_neg,← eq]
    exact z
  apply inside.2.2 k φ t ht nz z
  rw [deltaSlope _ _ _ y a b,c ne,mul_zero]

theorem middleWitness [CharZero K] (ht : t ≠ 0)
    (nz : valAt φ t D.u.poly * valAt φ t D.w.poly ≠ 0) (z : valAt φ t D.delta = 0)
    (dz : t ≠ -φ D.b → slope φ t D.delta = 0) : Collision 0 D.G D.coeff D.b := by
  let := Freeze.charLift φ
  rw [deltaValue,sub_eq_zero] at z
  obtain ⟨r,hr,a,b⟩ := solve nz z
  apply D.collision φ t r 0 0 0 ht hr
  apply (D.whole φ t r ht).mpr
  refine ⟨a,b,?_⟩
  intro allow
  have zero := dz allow
  rw [D.deltaSlope φ t r a b] at zero
  exact (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (by norm_num) (right_ne_zero_of_mul nz))

theorem interiorNecessary [CharZero K] (clean : ¬ Collision 0 D.G D.coeff D.b) : D.Interior := by
  have out := D.outerNecessary clean
  refine ⟨out,?_,?_⟩
  · intro z
    exact clean (D.middleWitness (RingHom.id K) (-D.b) (neg_ne_zero.mpr D.hb) out.2.2 z
      (fun ne => (ne rfl).elim))
  intro k fld φ t ht nz z dz
  exact clean (D.middleWitness φ t ht nz z (fun _ => dz))

theorem exclude [CharZero K] (sep : D.Separate) (tests : D.Tests) :
    ¬ Collision 0 D.G D.coeff D.b := by
  intro bad
  obtain ⟨k,fld,φ,t,y,h,v,m,ht,hy,F⟩ := D.extract bad
  by_cases hh : h = 0
  · subst h
    obtain ⟨su,sw,aw⟩ := tests.1.1
    rcases lt_trichotomy v 0 with nv | rfl | pv
    · exact D.goodRow φ t D.w ht sw (right_ne_zero_of_mul aw) (D.upper φ t y v m ht hy nv F)
    · have e := D.levels φ t y 0 m F
      simp only [mul_zero,sub_zero,or_self] at e
      rw [e.2.2.2] at F
      exact D.flatExclude φ t y sep tests.1 ht hy F
    · exact D.goodRow φ t D.u ht su (left_ne_zero_of_mul aw) (D.bottom φ t y v m ht pv F)
  exact D.endsExclude φ t y h v m tests ht hy hh F

theorem criterion [CharZero K] (sep : D.Separate) :
    ¬ Collision 0 D.G D.coeff D.b ↔ D.Tests :=
  ⟨fun h => ⟨D.interiorNecessary h,D.endsNecessary h false,D.endsNecessary h true⟩,D.exclude sep⟩
end Three

theorem answer : Target := fun _ _ _ D => ⟨D.encoding,D.separate,D.criterion⟩

namespace Three
theorem packedDistinct (D : Three K) : Function.Injective D.G := by
  have hn := D.hn
  intro l r
  obtain hg | ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩ :
      l = D.g ∨ (∃ i, l = D.iu i) ∨ (∃ i, l = D.iv i) ∨ (∃ i, l = D.iw i) :=
    D.casesI (P := fun j => j = D.g ∨ (∃ i, j = D.iu i) ∨ (∃ i, j = D.iv i) ∨ (∃ i, j = D.iw i))
      (.inl rfl) (fun j => .inr (.inl ⟨j,rfl⟩)) (fun j => .inr (.inr (.inl ⟨j,rfl⟩)))
      (fun j => .inr (.inr (.inr ⟨j,rfl⟩))) l
  all_goals
    subst l
    revert r
    refine D.casesI ?_ ?_ ?_ ?_
    all_goals
      first | intro (j : Fin _) e | intro e
      have a := congrFun e 0
      have b := congrFun e 1
      have c := congrFun e 2
      norm_num [exp3,axis] at a b c
      all_goals first | rfl | omega | exact congrArg D.iu (D.u.distinct a) |
        exact congrArg D.iv (D.v.distinct a) | exact congrArg D.iw (D.w.distinct a)
end Three
end R31Three84
