import Mathlib
import BombieriLangHeights
import SharpMordellConjecture

/-! # The Laurent germ of the marked curve of discriminant 277

The rational Laurent parameter is the original affine coordinate at the mark `(0,0)`.
The affine algebra has generators of pole orders three, four and five. The main results
are `pointed`, `prime_form_lattice`, `prime_denominator`, `pluriform_rank`, `formsLe`, `formsLe_two`,
`positive_mass_family`, `height_upper` and `linear_height_lower`. The mass estimates quantify over every
presentation allowed by the archive.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
open scoped LaurentSeries BigOperators NNReal ENNReal
open NumberField SharpMordellConjecture.Arithmetic.MilnorWood
namespace Wave11Marked277

abbrev K := ℚ⸨X⸩
local instance : Algebra ℚ K := HahnSeries.powerSeriesAlgebra ℤ ℚ
private abbrev L := algebraMap ℚ K
private def mon (i : ℤ) : K := HahnSeries.single i 1
private theorem mon_mul (i j : ℤ) : mon i * mon j = mon (i+j) := by simp [mon]

private theorem deriv_single (n : ℤ) (a : ℚ) :
    LaurentSeries.derivative ℚ (HahnSeries.single n a : ℚ⸨X⸩) =
      HahnSeries.single (n-1) (n*a) := by
  simp [LaurentSeries.derivative, zsmul_eq_mul]

private abbrev D := LaurentSeries.derivative ℚ (V := ℚ)

private theorem D_coeff (f : ℚ⸨X⸩) (n : ℤ) : (D f).coeff n =
    ((n:ℚ)+1)*f.coeff (n+1) := by
  simp [D, zsmul_eq_mul]

private theorem D_shift (i : ℤ) (f : ℚ⸨X⸩) :
    D (mon i * f) = (i:ℚ) • (mon (i-1)*f) + mon i * D f := by
  ext n
  simp only [D_coeff, HahnSeries.coeff_add, HahnSeries.coeff_smul, mon,
    HahnSeries.coeff_single_mul, one_mul, smul_eq_mul]
  rw [show n+1-i = n-(i-1) by omega, show n-i+1 = n-(i-1) by omega]
  push_cast
  ring

private theorem D_series (p : PowerSeries ℚ) :
    D (p : ℚ⸨X⸩) = (PowerSeries.derivative p : PowerSeries ℚ) := by
  ext n
  rcases n with n|n
  · simp only [D_coeff, Int.ofNat_eq_natCast, ← Nat.cast_one (R:=ℤ),
      ← Nat.cast_add, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    push_cast; ring
  · cases n with
    | zero => simp [PowerSeries.coeff_coe]
    | succ n => simp [PowerSeries.coeff_coe, show Int.negSucc (n+1)+1 < 0 by omega]

private theorem D_mul (f g : ℚ⸨X⸩) : D (f*g) = f*D g + g*D f := by
  have pure (p q : PowerSeries ℚ) : D ((p : ℚ⸨X⸩)*(q : ℚ⸨X⸩)) =
      (p : ℚ⸨X⸩)*D (q : ℚ⸨X⸩)+(q : ℚ⸨X⸩)*D (p : ℚ⸨X⸩) := by
    rw [← PowerSeries.coe_mul, D_series, Derivation.leibniz]
    simp only [smul_eq_mul, PowerSeries.coe_add, PowerSeries.coe_mul, D_series]
  have aux (i j : ℤ) (p q : PowerSeries ℚ) :
      D ((mon i * (p:ℚ⸨X⸩))*(mon j*(q:ℚ⸨X⸩))) =
        (mon i * (p:ℚ⸨X⸩))*D (mon j*(q:ℚ⸨X⸩))+(mon j*(q:ℚ⸨X⸩))*D (mon i * (p:ℚ⸨X⸩)) := by
    rw [mul_mul_mul_comm,mon_mul,D_shift,D_shift,D_shift,pure]
    have H (q : ℚ) (v : ℚ⸨X⸩) : q • v = HahnSeries.C q * v := by
      ext n; simp only [HahnSeries.C_apply, HahnSeries.coeff_single_mul, HahnSeries.coeff_smul,
        sub_zero, smul_eq_mul]
    simp only [H,Int.cast_add,map_add]
    have h1 : (mon i : ℚ⸨X⸩)*mon (j-1) = mon (i+j-1) := by rw [mon_mul]; congr 1; omega
    have h2 : (mon j : ℚ⸨X⸩)*mon (i-1) = mon (i+j-1) := by rw [mon_mul]; congr 1; omega
    linear_combination -(HahnSeries.C (j:ℚ))*(p:ℚ⸨X⸩)*(q:ℚ⸨X⸩)*h1 -
      (HahnSeries.C (i:ℚ))*(p:ℚ⸨X⸩)*(q:ℚ⸨X⸩)*h2 -
      ((p:ℚ⸨X⸩)*D (q:ℚ⸨X⸩)+(q:ℚ⸨X⸩)*D (p:ℚ⸨X⸩))*(mon_mul i j)
  simpa only [mon,LaurentSeries.single_order_mul_powerSeriesPart] using
    aux f.order g.order f.powerSeriesPart g.powerSeriesPart

private def formalD : Derivation ℤ ℚ⸨X⸩ ℚ⸨X⸩ where
  toFun := D
  map_add' := D.map_add
  map_smul' n f := by
    rw [Algebra.smul_def]
    change D (algebraMap ℤ ℚ⸨X⸩ n * f) = n • D f
    rw [show algebraMap ℤ ℚ⸨X⸩ n = (n:ℚ⸨X⸩) from map_intCast _ n]
    have hn : (n:ℚ⸨X⸩) = HahnSeries.single 0 (n:ℚ) := (map_intCast (HahnSeries.C : ℚ →+* ℚ⸨X⸩) n).symm
    have hz : D (n:ℚ⸨X⸩) = 0 := by rw [hn]; simpa only [Int.cast_zero,zero_mul,map_zero] using deriv_single 0 (n:ℚ)
    rw [D_mul,hz,mul_zero,add_zero,zsmul_eq_mul]
  map_one_eq_zero' := by
    change D 1 = 0
    simpa only [HahnSeries.single_zero_one, Int.cast_zero, zero_mul, map_zero] using deriv_single 0 1
  leibniz' := fun f g => D_mul f g

local instance : CharZero ℚ⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=ℚ)).injective

section
open PowerSeries
private def implicitCoeff {R : Type} [CommRing R] (G : Polynomial (PowerSeries R)) : ℕ → R
  | 0 => 1
  | n+1 => coeff n (G.eval (PowerSeries.mk (fun j => if _h : j ≤ n then implicitCoeff G j else 0)))
termination_by n => n

private theorem implicit_series {R : Type} [CommRing R] (G : Polynomial (PowerSeries R)) :
    ∃ U : PowerSeries R, constantCoeff U = 1 ∧ U = 1 + X*G.eval U := by
  let U := PowerSeries.mk (implicitCoeff G)
  have init : constantCoeff U=1 := by rw [←coeff_zero_eq_constantCoeff_apply]; simp [U,implicitCoeff]
  refine ⟨U,init,?_⟩
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply,map_add,map_mul,constantCoeff_X,
      zero_mul,add_zero,map_one] using init
  | succ n =>
    let T := PowerSeries.mk (fun j => if _h : j ≤ n then implicitCoeff G j else 0)
    have dv : (X : PowerSeries R)^(n+1) ∣ T-U := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      simp [T,U,show j≤n by omega]
    have eq := X_pow_dvd_iff.mp (dv.trans (Polynomial.sub_dvd_eval_sub T U G)) n (by omega)
    rw [map_sub,sub_eq_zero] at eq
    rw [map_add,coeff_succ_X_mul,coeff_one,ite_eq_right (by omega : n+1 ≠ 0),zero_add]
    simpa only [T,U,PowerSeries.coeff_mk,implicitCoeff] using eq

private theorem branch_exists :
    ∃ Y : PowerSeries ℤ, constantCoeff Y = 0 ∧
      Y^2 + (X^3+X^2+X+1)*Y + X^2+X = 0 := by
  let T : PowerSeries ℤ := X
  let Z : Polynomial (PowerSeries ℤ) := Polynomial.X
  obtain ⟨U,_,e⟩ := implicit_series (Z^2-Polynomial.C (T^2+T+1)*Z+1)
  simp only [Z,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_one] at e
  refine ⟨-T*U,by simp [T],?_⟩
  dsimp [T] at *
  linear_combination -X*e

private def Yint := Classical.choose branch_exists
private theorem Yint_spec : constantCoeff Yint = 0 ∧ Yint^2+(X^3+X^2+X+1)*Yint+X^2+X=0 := Classical.choose_spec branch_exists
private def expand : PowerSeries ℤ →+* K :=
  (HahnSeries.ofPowerSeries ℤ ℚ).comp (PowerSeries.map (Int.castRingHom ℚ))
end

def x : K := mon 1
def u : K := mon (-1)
def y : K := expand Yint
def v : K := y*u^3
def a : K := (y+1)*u^3+1
def b : K := a*u
def c : K := (b+1)*u

private theorem expand_X : expand PowerSeries.X = x := by
  simp [expand,x,mon,HahnSeries.ofPowerSeries_X]

theorem equation : y^2+(x^3+x^2+x+1)*y+x^2+x=0 := by
  have h := congrArg expand Yint_spec.2
  simpa only [map_add,map_mul,map_pow,map_one,map_zero,expand_X,y] using h

theorem xu : x*u=1 := by simp [x,u,mon]
private theorem xn : x ≠ 0 := left_ne_zero_of_mul_eq_one xu
private theorem un : u ≠ 0 := right_ne_zero_of_mul_eq_one xu
private theorem u_eq : u = x⁻¹ := eq_inv_of_mul_eq_one_right xu
theorem infinity_equation : v^2+(u^3+u^2+u+1)*v+u^4+u^5=0 := by
  rw [v,u_eq]
  field_simp [xn]
  linear_combination equation

private def ps : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) Yint
private theorem ps_zero : PowerSeries.constantCoeff ps = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,ps,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply,Yint_spec.1,map_zero]
private theorem y_ps : y = (ps : K) := rfl

def thetaPS : PowerSeries ℚ :=
  (2*ps+PowerSeries.X^3+PowerSeries.X^2+PowerSeries.X+1).invOfUnit 1
def theta : K := (thetaPS : K)

private theorem theta_mul : (2*y+x^3+x^2+x+1)*theta=1 := by
  have e := PowerSeries.mul_invOfUnit (2*ps+PowerSeries.X^3+PowerSeries.X^2+PowerSeries.X+1) 1
    (by simp [ps_zero])
  have he := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) e
  simpa only [map_add,map_mul,map_pow,map_ofNat,map_one,theta,thetaPS,y_ps,
    show (HahnSeries.ofPowerSeries ℤ ℚ) PowerSeries.X=x by simp [x,mon,HahnSeries.ofPowerSeries_X]]
    using he
theorem theta_at_mark : theta.coeff 0 = 1 := by
  simp [theta,PowerSeries.coeff_coe,thetaPS,PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_invOfUnit]
private theorem regular_theta (m : ℕ) (n : ℤ) (hn : n<0) : (theta^m).coeff n=0 := by
  rw [show theta^m = ((thetaPS^m : PowerSeries ℚ) : K) from (map_pow (HahnSeries.ofPowerSeries ℤ ℚ) _ _).symm]
  exact (PowerSeries.coeff_coe _ _).trans (ite_eq_left hn)

private theorem order_unit (P : PowerSeries ℚ) (h : PowerSeries.constantCoeff P ≠ 0) :
    (P : K).order=0 ∧ (P : K).leadingCoeff=PowerSeries.constantCoeff P := by
  have z : (P : K).coeff 0 ≠ 0 := by simpa [PowerSeries.coeff_coe,PowerSeries.coeff_zero_eq_constantCoeff_apply] using h
  have eq : (P : K).order=0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero z)
    (by by_contra! hn
        have hz : (P:K).coeff (P:K).order=0 := by simp [PowerSeries.coeff_coe,hn]
        rw [← HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_eq_zero] at hz
        simp [hz] at z)
  exact ⟨eq,by rw [HahnSeries.leadingCoeff_eq,eq]; simp [PowerSeries.coeff_coe,PowerSeries.coeff_zero_eq_constantCoeff_apply]⟩

private def shifted (k : ℕ) (P : PowerSeries ℚ) : K := mon (-(k:ℤ)) * (P : K)

private theorem shifted_initial (k : ℕ) (P : PowerSeries ℚ) (h : PowerSeries.constantCoeff P = 1) :
    (shifted k P).order=-(k:ℤ) ∧ (shifted k P).leadingCoeff=1 := by
  obtain ⟨o,l⟩ := order_unit P (h.trans_ne one_ne_zero)
  have nP : (P:K)≠0 := HahnSeries.leadingCoeff_ne_zero.mp (l.trans_ne (h.trans_ne one_ne_zero))
  have nm (j : ℤ) : mon j ≠ 0 := by simp [mon]
  unfold shifted
  rw [HahnSeries.order_mul (nm _) nP,HahnSeries.leadingCoeff_mul,o,l,h]
  simp [mon]

private def corePS : PowerSeries ℚ := ps+1+PowerSeries.X^3
private theorem shifted_a : a = shifted 3 corePS := by
  have he : (HahnSeries.ofPowerSeries ℤ ℚ) PowerSeries.X = x := by simp [x,mon,HahnSeries.ofPowerSeries_X]
  change _ = mon (-3) * ((HahnSeries.ofPowerSeries ℤ ℚ) (_+_+_^3))
  rw [map_add,map_add,map_one,map_pow,he]
  have m : mon (-3) = u^3 := by simp [u, pow_succ,mon_mul]
  rw [m,a,u_eq,y_ps]; field_simp [xn]
private theorem shifted_b : b = shifted 4 corePS := by
  rw [b,shifted_a]; dsimp [shifted,u]
  rw [mul_right_comm,mon_mul]; rfl
private theorem shifted_c : c = shifted 5 (corePS+PowerSeries.X^4) := by
  have he : (HahnSeries.ofPowerSeries ℤ ℚ) PowerSeries.X=x := by simp [x,mon,HahnSeries.ofPowerSeries_X]
  change _ = mon (-5) * ((HahnSeries.ofPowerSeries ℤ ℚ) (_+_^4))
  rw [map_add,map_pow,he,c,shifted_b]; dsimp [shifted]
  have m : mon (-4) = u^4 := by simp [u,pow_succ,mon_mul]
  have k : mon (-5) = u^5 := by simp [u,pow_succ,mon_mul]
  rw [m,k,u_eq]; field_simp [xn]

theorem generators_initial :
    (a.order = -3 ∧ a.leadingCoeff=1) ∧ (b.order = -4 ∧ b.leadingCoeff=1) ∧
    (c.order = -5 ∧ c.leadingCoeff=1) := by
  rw [shifted_a,shifted_b,shifted_c]
  have h : PowerSeries.constantCoeff corePS=1 := by simp [corePS,ps_zero]
  exact ⟨shifted_initial 3 _ h,shifted_initial 4 _ h,shifted_initial 5 _ (by simp [h])⟩

private theorem basic_eq : (a-1)*a*x^3+(a-1)*x^2+(a-1)*x-a=0 := by
  rw [a,u_eq]; field_simp [xn]; linear_combination equation

private theorem at_infinity : a*u^3=(a-1)*u^2+(a-1)*u+(a-1)*a := by
  rw [u_eq]; field_simp [xn]; linear_combination -basic_eq

/-- The three monic products reduce to a free rank-three normal form over ℚ[a]. -/
theorem products :
    b^2=a*c-b ∧ b*c=a*c+(a-2)*b+a^2*(a-1) ∧
    c^2=(2*a-1)*c+(a^2-2)*b+a*(a+1)*(a-1) := by
  dsimp only [c,b]
  refine ⟨by ring,?_,?_⟩
  · linear_combination a*at_infinity
  · linear_combination (a*u+a+1)*at_infinity


open Polynomial
abbrev Triple := ℚ[X] × ℚ[X] × ℚ[X]

def value {R : Type} [CommRing R] [Algebra ℚ R] (z w t : R) (P : Triple) : R :=
  aeval z P.1 + aeval z P.2.1*w + aeval z P.2.2*t

def relations {R : Type} [CommRing R] (z w t : R) : Prop :=
  w^2=z*t-w ∧ w*t=z*t+(z-2)*w+z^2*(z-1) ∧
  t^2=(2*z-1)*t+(z^2-2)*w+z*(z+1)*(z-1)

private def times (P Q : Triple) : Triple :=
  let k := P.2.1*Q.2.2+P.2.2*Q.2.1
  let l := P.2.2*Q.2.2
  let j := P.2.1*Q.2.1
  (P.1*Q.1+k*X^2*(X-1)+l*X*(X+1)*(X-1),
   P.1*Q.2.1+P.2.1*Q.1-j+k*(X-2)+l*(X^2-2),
   P.1*Q.2.2+P.2.2*Q.1+(j+k)*X+l*(2*X-1))

private theorem value_add {R : Type} [CommRing R] [Algebra ℚ R] (z w t : R) (P Q : Triple) :
    value z w t (P+Q) = value z w t P + value z w t Q := by
  simp [value]; ring
private theorem value_sub {R : Type} [CommRing R] [Algebra ℚ R] (z w t : R) (P Q : Triple) :
    value z w t (P-Q) = value z w t P - value z w t Q := by
  simp [value]; ring

private theorem value_times {R : Type} [CommRing R] [Algebra ℚ R] (z w t : R)
    (H : relations z w t) (P Q : Triple) :
    value z w t (times P Q) = value z w t P * value z w t Q := by
  simp only [value,times,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,aeval_X]
  linear_combination -(aeval z P.2.1)*(aeval z Q.2.1)*H.1 -
    ((aeval z P.2.1)*(aeval z Q.2.2)+(aeval z P.2.2)*(aeval z Q.2.1))*H.2.1 -
    (aeval z P.2.2)*(aeval z Q.2.2)*H.2.2

/-- The three polynomial summands give all functions with their only possible pole at the mark. -/
def A : Subalgebra ℚ K where
  carrier := Set.range (value a b c)
  one_mem' := ⟨(1,0,0),by simp [value]⟩
  zero_mem' := ⟨(0,0,0),by simp [value]⟩
  add_mem' := by rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩; exact ⟨_,value_add a b c P Q⟩
  mul_mem' := by rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩; exact ⟨_,value_times a b c products P Q⟩
  algebraMap_mem' q := ⟨(C q,0,0),by simp [value]⟩

private theorem a_mem : a ∈ A := ⟨(X,0,0),by simp [value]⟩
private theorem b_mem : b ∈ A := ⟨(0,1,0),by simp [value]⟩
private theorem c_mem : c ∈ A := ⟨(0,0,1),by simp [value]⟩

abbrev aa : A := ⟨a,a_mem⟩
abbrev bb : A := ⟨b,b_mem⟩
abbrev cc : A := ⟨c,c_mem⟩

private theorem aeval_mem (B : Subalgebra ℚ K) {z : K} (hz : z ∈ B) (p : ℚ[X]) :
    aeval z p ∈ B := by
  induction p using Polynomial.induction_on with
  | C r => rw [aeval_C]; exact B.algebraMap_mem _
  | add _ _ h j => rw [map_add]; exact B.add_mem h j
  | monomial n r h => rw [pow_succ,←mul_assoc,map_mul,aeval_X]; exact B.mul_mem h hz

theorem generators : A = Algebra.adjoin ℚ ({a,b,c} : Set K) := by
  apply le_antisymm
  · let B := Algebra.adjoin ℚ ({a,b,c} : Set K)
    have ha : a ∈ B := Algebra.subset_adjoin (by simp)
    have hb : b ∈ B := Algebra.subset_adjoin (by simp)
    have hc : c ∈ B := Algebra.subset_adjoin (by simp)
    rintro _ ⟨P,rfl⟩
    exact B.add_mem (B.add_mem (aeval_mem B ha _) (B.mul_mem (aeval_mem B ha _) hb))
      (B.mul_mem (aeval_mem B ha _) hc)
  · apply Algebra.adjoin_le
    intro z hz
    rcases hz with rfl|rfl|h
    · exact a_mem
    · exact b_mem
    · exact (Set.mem_singleton_iff.mp h) ▸ c_mem

private theorem poly_order_neg {K : Type} [Field K] (x : K⸨X⸩)
    {n : ℤ} (hx : x.order=n) (hn : n<0) (p : K[X]) (hp : p ≠ 0) :
    (aeval x p).orderTop = ((n * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have hx' : x ≠ 0 := by rintro rfl; simp at hx; omega
  have hr : (aeval x (C p.leadingCoeff * X^p.natDegree)).orderTop =
      ((n * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [map_mul, aeval_C, map_pow, aeval_X, HahnSeries.orderTop_mul,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.orderTop_single (leadingCoeff_ne_zero.mpr hp), WithTop.coe_zero, zero_add,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero _ hx'), HahnSeries.order_pow, hx]
    congr 1
    simp [mul_comm]
  have he := congrArg (aeval x) p.eraseLead_add_C_mul_X_pow
  rw [map_add] at he
  rw [← he]
  by_cases hz : p.eraseLead = 0
  · simpa [hz] using hr
  · have hi := poly_order_neg x hx hn p.eraseLead hz
    have hd := p.lt_natDegree_of_mem_eraseLead_support (natDegree_mem_support_of_nonzero hz)
    rw [HahnSeries.orderTop_add_eq_right, hr]
    rw [hr, hi, WithTop.coe_lt_coe]
    exact mul_lt_mul_of_neg_left (by exact_mod_cast hd) hn
termination_by p.natDegree
decreasing_by exact p.lt_natDegree_of_mem_eraseLead_support (Polynomial.natDegree_mem_support_of_nonzero hz)

private theorem poly_order {K : Type} [Field K] (x : K⸨X⸩)
    (hx : x.order = -3) (p : K[X]) (hp : p ≠ 0) :
    (aeval x p).orderTop = ((-3 * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  have hr : (aeval x (C p.leadingCoeff * X^p.natDegree)).orderTop =
      ((-3 * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [map_mul, aeval_C, map_pow, aeval_X, HahnSeries.orderTop_mul,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.orderTop_single (leadingCoeff_ne_zero.mpr hp), WithTop.coe_zero, zero_add,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero _ hx'), HahnSeries.order_pow, hx]
    congr 1
    simp [mul_comm]
  have he := congrArg (aeval x) p.eraseLead_add_C_mul_X_pow
  rw [map_add] at he
  rw [← he]
  by_cases hz : p.eraseLead = 0
  · simpa [hz] using hr
  · have hi := poly_order x hx p.eraseLead hz
    have hd := p.lt_natDegree_of_mem_eraseLead_support (natDegree_mem_support_of_nonzero hz)
    rw [HahnSeries.orderTop_add_eq_right, hr]
    rw [hr, hi, WithTop.coe_lt_coe]
    omega
termination_by p.natDegree
decreasing_by exact p.lt_natDegree_of_mem_eraseLead_support (Polynomial.natDegree_mem_support_of_nonzero hz)

private theorem valuation_of_term (p : ℚ[X]) (hp : p ≠ 0) (d : K) (n : ℤ)
    (hd : d.order=n) (dn : d≠0) :
    (aeval a p*d).orderTop = ((-3*(p.natDegree:ℤ)+n : ℤ) : WithTop ℤ) := by
  rw [HahnSeries.orderTop_mul,poly_order a generators_initial.1.1 _ hp,
    ← HahnSeries.order_eq_orderTop_of_ne_zero dn,hd,WithTop.coe_add]

private theorem accumulated {s t : K} {i j : ℤ} (h : s.orderTop=i) (k : t.orderTop=j)
    (hne : i ≠ j) : (s+t).orderTop=i ∨ (s+t).orderTop=j := by
  rcases lt_or_gt_of_ne hne with e|e
  · left; rwa [HahnSeries.orderTop_add_eq_left (h ▸ k ▸ (WithTop.coe_lt_coe.mpr e))]
  · right; rwa [HahnSeries.orderTop_add_eq_right (h ▸ k ▸ (WithTop.coe_lt_coe.mpr e))]

private theorem value_order (P : Triple) :
    (P=0 ∧ value a b c P=0) ∨
    (P.1≠0 ∧ (value a b c P).orderTop=((-3*(P.1.natDegree:ℤ) : ℤ) : WithTop ℤ)) ∨
    (P.2.1≠0 ∧ (value a b c P).orderTop=((-3*(P.2.1.natDegree:ℤ)+(-4) : ℤ) : WithTop ℤ)) ∨
    (P.2.2≠0 ∧ (value a b c P).orderTop=((-3*(P.2.2.natDegree:ℤ)+(-5) : ℤ) : WithTop ℤ)) := by
  obtain ⟨ha,hb,hc⟩ := generators_initial
  have bn : b≠0 := HahnSeries.leadingCoeff_ne_zero.mp (hb.2.trans_ne one_ne_zero)
  have cn : c≠0 := HahnSeries.leadingCoeff_ne_zero.mp (hc.2.trans_ne one_ne_zero)
  obtain ⟨p,q,r⟩ := P
  dsimp only [value,Prod.fst,Prod.snd]
  let vp := fun (h : p≠0) => poly_order a ha.1 p h
  let vq := fun (h : q≠0) => valuation_of_term q h b (-4) hb.1 bn
  let vr := fun (h : r≠0) => valuation_of_term r h c (-5) hc.1 cn
  by_cases kp : p=0 <;> by_cases kq : q=0 <;> by_cases kr : r=0
  · subst p; subst q; subst r; left; exact ⟨rfl,by simp⟩
  · right; right; right; exact ⟨kr,by simpa only [kp,kq,map_zero,zero_mul,zero_add] using vr kr⟩
  · right; right; left; exact ⟨kq,by simpa only [kp,kr,map_zero,zero_mul,zero_add,add_zero] using vq kq⟩
  · rcases accumulated (vq kq) (vr kr) (by omega) with e|e
    · exact Or.inr (Or.inr (Or.inl ⟨kq,by simpa only [kp,map_zero,zero_add] using e⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨kr,by simpa only [kp,map_zero,zero_add] using e⟩))
  · right; left; exact ⟨kp,by simpa only [kq,kr,map_zero,zero_mul,add_zero] using vp kp⟩
  · rcases accumulated (vp kp) (vr kr) (by omega) with e|e
    · exact Or.inr (Or.inl ⟨kp,by simpa only [kq,map_zero,zero_mul,add_zero] using e⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨kr,by simpa only [kq,map_zero,zero_mul,add_zero] using e⟩))
  · rcases accumulated (vp kp) (vq kq) (by omega) with e|e
    · exact Or.inr (Or.inl ⟨kp,by simpa only [kr,map_zero,zero_mul,add_zero] using e⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨kq,by simpa only [kr,map_zero,zero_mul,add_zero] using e⟩))
  · rcases accumulated (vp kp) (vq kq) (by omega) with i|i
    · rcases accumulated i (vr kr) (by omega) with e|e
      · exact Or.inr (Or.inl ⟨kp,e⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨kr,e⟩))
    · rcases accumulated i (vr kr) (by omega) with e|e
      · exact Or.inr (Or.inr (Or.inl ⟨kq,e⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨kr,e⟩))

private theorem value_injective : Function.Injective (value a b c) := by
  intro P Q h
  have h0 : value a b c (P-Q)=0 := by rw [value_sub,h,sub_self]
  rcases value_order (P-Q) with e|e|e|e
  · exact sub_eq_zero.mp e.1
  all_goals have h' := e.2; rw [h0,HahnSeries.orderTop_zero] at h'; exact (WithTop.top_ne_coe h').elim

private theorem pole_bound {f : K} (hf : f ∈ A) :
    f.order ≤ 0 ∧ f.order ≠ -1 ∧ f.order ≠ -2 := by
  obtain ⟨P,rfl⟩ := hf
  rcases value_order P with e|e|e|e
  · simp [e.2]
  all_goals
    have hn : value a b c P ≠ 0 := by intro h; have j := e.2; rw [h,HahnSeries.orderTop_zero] at j; exact WithTop.top_ne_coe j
    have h := e.2
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hn, WithTop.coe_eq_coe] at h
    omega

private def pole (k : ℕ) : K :=
  if k%3=0 then a^(k/3) else if k%3=1 then a^((k-4)/3)*b else a^((k-5)/3)*c

private theorem pole_mem (k : ℕ) : pole k ∈ A := by
  unfold pole; split_ifs
  · exact A.pow_mem a_mem _
  · exact A.mul_mem (A.pow_mem a_mem _) b_mem
  · exact A.mul_mem (A.pow_mem a_mem _) c_mem

private theorem leading_power (f : K) (n : ℕ) : (f^n).leadingCoeff=f.leadingCoeff^n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ,HahnSeries.leadingCoeff_mul,ih]

private theorem pole_initial (k : ℕ) (hk : 3≤k) :
    (pole k).order=-(k:ℤ) ∧ (pole k).leadingCoeff=1 := by
  obtain ⟨ha,hb,hc⟩ := generators_initial
  have an := HahnSeries.leadingCoeff_ne_zero.mp (ha.2.trans_ne one_ne_zero)
  have bn := HahnSeries.leadingCoeff_ne_zero.mp (hb.2.trans_ne one_ne_zero)
  have cn := HahnSeries.leadingCoeff_ne_zero.mp (hc.2.trans_ne one_ne_zero)
  unfold pole; split_ifs <;> simp only [HahnSeries.order_mul (pow_ne_zero _ an) bn,
    HahnSeries.order_mul (pow_ne_zero _ an) cn,HahnSeries.order_pow,HahnSeries.leadingCoeff_mul,
    leading_power,ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,one_pow,mul_one,nsmul_eq_mul,
    and_true] <;> omega

theorem gap_set : {k : ℕ | ∀ f ∈ A, f.order ≠ -(k:ℤ)} = {1,2} := by
  ext k
  change (∀ f ∈ A, f.order ≠ -(k:ℤ)) ↔ k = 1 ∨ k = 2
  constructor
  · intro h
    by_contra! hn
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · exact h 1 A.one_mem (by simp)
    · exact h _ (pole_mem k) (pole_initial k (by omega)).1
  · rintro (rfl|rfl) f hf
    · exact (pole_bound hf).2.1
    · exact (pole_bound hf).2.2


private def coordinates (f : A) : Triple := Classical.choose f.property
private theorem coordinates_spec (f : A) : value a b c (coordinates f)=f.val :=
  Classical.choose_spec f.property

private def atPoint {R : Type} [CommRing R] [Algebra ℚ R] (z w t : R) (H : relations z w t) :
    A →ₐ[ℚ] R where
  toFun f := value z w t (coordinates f)
  map_zero' := by
    have eq : coordinates 0 = (0,0,0) := value_injective ((coordinates_spec 0).trans (by simp [value]))
    simp [eq,value]
  map_one' := by
    have eq : coordinates 1 = (1,0,0) := value_injective ((coordinates_spec 1).trans (by simp [value]))
    simp [eq,value]
  map_add' f g := by
    have eq : coordinates (f+g)=coordinates f+coordinates g := value_injective
      ((coordinates_spec _).trans (by simp [value_add,coordinates_spec]))
    rw [eq,value_add]
  map_mul' f g := by
    have eq : coordinates (f*g)=times (coordinates f) (coordinates g) := value_injective
      ((coordinates_spec _).trans (by rw [value_times a b c products,coordinates_spec,coordinates_spec]; rfl))
    rw [eq,value_times _ _ _ H]
  commutes' q := by
    have eq : coordinates (algebraMap ℚ A q) = (C q,0,0) := value_injective
      ((coordinates_spec _).trans (by simp [value]))
    simp [eq,value]

private theorem atPoint_value {R : Type} [CommRing R] [Algebra ℚ R] (z w t : R) (H : relations z w t)
    (P : Triple) : atPoint z w t H ⟨value a b c P,⟨P,rfl⟩⟩ = value z w t P :=
  congrArg (value z w t) (value_injective (coordinates_spec (⟨value a b c P,⟨P,rfl⟩⟩ : A)))

private theorem map_value {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (z w t : R) (P : Triple) : f (value z w t P)=value (f z) (f w) (f t) P := by
  simp [value, Polynomial.aeval_algHom_apply]

private theorem subtype_value (P : Triple) : (⟨value a b c P,⟨P,rfl⟩⟩ : A) = value aa bb cc P := by
  apply Subtype.ext
  exact (map_value A.val aa bb cc P).symm

private theorem finite_type : Algebra.FiniteType ℚ A := by
  classical
  rw [← Subalgebra.fg_iff_finiteType]
  rw [generators]
  exact ⟨{a,b,c},by simp⟩

private def e1 {R : Type} [CommRing R] (z w t : R) := w^2+w-z*t
private def e2 {R : Type} [CommRing R] (z w t : R) := w*t-z*t-(z-2)*w-z^2*(z-1)
private def e3 {R : Type} [CommRing R] (z w t : R) := t^2-(2*z-1)*t-(z^2-2)*w-z*(z+1)*(z-1)
private theorem equations_iff {R : Type} [CommRing R] (z w t : R) :
    relations z w t ↔ e1 z w t=0 ∧ e2 z w t=0 ∧ e3 z w t=0 := by
  unfold relations e1 e2 e3
  constructor <;> rintro ⟨h,j,k⟩ <;> exact ⟨by linear_combination h,by linear_combination j,by linear_combination k⟩

private def corr1 {R : Type} [CommRing R] (z w t : R) :=
  (1812*w*z - 13770*w + 13770*z - 36423)*e1 z w t +
  (-19536*t + 21907*w + 3624*z^2 + 27591*z + 13814)*e2 z w t +
  (1812*t + 8052*w - 24252*z + 1876)*e3 z w t

private def corr2 {R : Type} [CommRing R] (z w t : R) :=
  (-13088*w*z + 9314*w - 22126*z + 43917)*e1 z w t +
  (19024*t + 7248*w*z - 2655*w - 11148*z^2 - 5035*z - 22097)*e2 z w t +
  (64*t - 20344*w + 18132*z)*e3 z w t

private def corr3 {R : Type} [CommRing R] (z w t : R) :=
  (23678*w*z - 13770*w + 42884*z - 47771)*e1 z w t +
  (9060*t*z - 15584*t - 30748*w*z + 17451*w - 15989*z^2 + 3059*z + 28560)*e2 z w t +
  (-2494*t + 15256*w + 16440*z^2 - 23110*z - 2153)*e3 z w t

/-- An explicit square-zero lifting certificate for the three-generator affine curve. -/
private theorem lift_relations {B : Type} [CommRing B] [Algebra ℚ B] (I : Ideal B) (hI : I^2=⊥)
    (z w t : B) (H : relations (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I w) (Ideal.Quotient.mk I t)) :
    ∃ Z W T : B, relations Z W T ∧ Ideal.Quotient.mk I Z=Ideal.Quotient.mk I z ∧
      Ideal.Quotient.mk I W=Ideal.Quotient.mk I w ∧ Ideal.Quotient.mk I T=Ideal.Quotient.mk I t := by
  obtain ⟨h₁,h₂,h₃⟩ := (equations_iff ..).mp H
  have sq {f g : B} (hf : f ∈ I) (hg : g ∈ I) : f*g=0 := by
    have h : f*g ∈ I^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hf hg
    rwa [hI,Ideal.mem_bot] at h
  have E1 : e1 z w t ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [e1] using h₁)
  have E2 : e2 z w t ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [e2,map_pow,map_sub,map_mul,map_ofNat,map_one] using h₂)
  have E3 : e3 z w t ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [e3,map_pow,map_add,map_sub,map_mul,map_ofNat,map_one] using h₃)
  let k := algebraMap ℚ B (1/277)
  have hk : 277*k=1 := calc
    _ = algebraMap ℚ B (277*(1/277)) := by rw [map_mul,map_ofNat]
    _ = 1 := by norm_num
  let dz := k*corr1 z w t
  have m1 : dz ∈ I := I.mul_mem_left _ (I.add_mem (I.add_mem (I.mul_mem_left _ E1) (I.mul_mem_left _ E2)) (I.mul_mem_left _ E3))
  let dw := k*corr2 z w t
  have m2 : dw ∈ I := I.mul_mem_left _ (I.add_mem (I.add_mem (I.mul_mem_left _ E1) (I.mul_mem_left _ E2)) (I.mul_mem_left _ E3))
  let dt := k*corr3 z w t
  have m3 : dt ∈ I := I.mul_mem_left _ (I.add_mem (I.add_mem (I.mul_mem_left _ E1) (I.mul_mem_left _ E2)) (I.mul_mem_left _ E3))
  refine ⟨z+dz,w+dw,t+dt,(equations_iff ..).mpr ⟨?_,?_,?_⟩,?_,?_,?_⟩
  · have certificate : 277*e1 z w t + (-t)*corr1 z w t+(2*w + 1)*corr2 z w t+(-z)*corr3 z w t =
        (18628 - 26176*z)*(e1 z w t*e1 z w t) + (12684*z + 8460)*(e1 z w t*e2 z w t) + (-15198)*(e1 z w t*e3 z w t) + (-9349)*(e2 z w t*e2 z w t) + (11612)*(e2 z w t*e3 z w t) + (-1812)*(e3 z w t*e3 z w t) := by
      unfold corr1 corr2 corr3 e1 e2 e3; ring
    rw [sq E1 E1,sq E1 E2,sq E1 E3,sq E2 E2,sq E2 E3,sq E3 E3] at certificate
    simp only [mul_zero,add_zero] at certificate
    have lin : e1 z w t+(-t)*dz+(2*w + 1)*dw+(-z)*dt=0 := by
      dsimp only [dz,dw,dt]
      linear_combination k*certificate - e1 z w t*hk
    unfold e1 at lin ⊢
    linear_combination lin + (-1)*(sq m1 m3) + (1)*(sq m2 m2)
  · have certificate : 277*e2 z w t + (-t - w - z^2 - 2*z*(z - 1))*corr1 z w t+(t - z + 2)*corr2 z w t+(w - z)*corr3 z w t =
        (-5436*t + 27302*z - 10872)*(e1 z w t*e1 z w t) + (5436*w - 40212*z + 24064)*(e1 z w t*e2 z w t) + (-12240)*(e1 z w t*e3 z w t) + (10872*z - 1166)*(e2 z w t*e2 z w t) + (5858)*(e2 z w t*e3 z w t) + (-1748)*(e3 z w t*e3 z w t) := by
      unfold corr1 corr2 corr3 e1 e2 e3; ring
    rw [sq E1 E1,sq E1 E2,sq E1 E3,sq E2 E2,sq E2 E3,sq E3 E3] at certificate
    simp only [mul_zero,add_zero] at certificate
    have lin : e2 z w t+(-t - w - z^2 - 2*z*(z - 1))*dz+(t - z + 2)*dw+(w - z)*dt=0 := by
      dsimp only [dz,dw,dt]
      linear_combination k*certificate - e2 z w t*hk
    unfold e2 at lin ⊢
    linear_combination lin + (-dz - 3*z + 1)*(sq m1 m1) + (-1)*(sq m1 m2) + (-1)*(sq m1 m3) + (1)*(sq m2 m3)
  · have certificate : 277*e3 z w t + (-2*t - 2*w*z - z*(z - 1) - z*(z + 1) - (z - 1)*(z + 1))*corr1 z w t+(2 - z^2)*corr2 z w t+(2*t - 2*z + 1)*corr3 z w t =
        (23756*t - 3624*z^2 + 3784*z + 47512)*(e1 z w t*e1 z w t) + (-14496*t - 23756*w - 9342*z - 52748)*(e1 z w t*e2 z w t) + (-4456)*(e1 z w t*e3 z w t) + (14496*w - 276*z + 10040)*(e2 z w t*e2 z w t) + (22312)*(e2 z w t*e3 z w t) + (-8612)*(e3 z w t*e3 z w t) := by
      unfold corr1 corr2 corr3 e1 e2 e3; ring
    rw [sq E1 E1,sq E1 E2,sq E1 E3,sq E2 E2,sq E2 E3,sq E3 E3] at certificate
    simp only [mul_zero,add_zero] at certificate
    have lin : e3 z w t+(-2*t - 2*w*z - z*(z - 1) - z*(z + 1) - (z - 1)*(z + 1))*dz+(2 - z^2)*dw+(2*t - 2*z + 1)*dt=0 := by
      dsimp only [dz,dw,dt]
      linear_combination k*certificate - e3 z w t*hk
    unfold e3 at lin ⊢
    linear_combination lin + (-dw - dz - w - 3*z)*(sq m1 m1) + (-2*z)*(sq m1 m2) + (-2)*(sq m1 m3) + (1)*(sq m3 m3)
  · rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr m1,add_zero]
  · rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr m2,add_zero]
  · rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr m3,add_zero]

theorem smooth : Algebra.Smooth ℚ A := by
  let := finite_type
  refine ⟨?_,Algebra.FinitePresentation.of_finiteType.mp finite_type⟩
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI f
  let π := Ideal.Quotient.mkₐ ℚ I
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (f aa)
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (f bb)
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (f cc)
  have H : relations aa bb cc := ⟨Subtype.ext products.1,Subtype.ext products.2.1,Subtype.ext products.2.2⟩
  have hf : relations (f aa) (f bb) (f cc) := by
    obtain ⟨i,j,k⟩ := H
    exact ⟨by simpa only [map_sub,map_pow,map_mul,map_add,map_ofNat,map_one] using congrArg f i,by simpa only [map_sub,map_pow,map_mul,map_add,map_ofNat,map_one] using congrArg f j,by simpa only [map_sub,map_pow,map_mul,map_add,map_ofNat,map_one] using congrArg f k⟩
  obtain ⟨Z,W,T,l,lz,lw,lt⟩ := lift_relations I hI z w t (by rwa [hz,hw,ht])
  refine ⟨atPoint Z W T l,?_⟩
  ext g
  obtain ⟨g,P,rfl⟩ := g
  change π (atPoint Z W T l ⟨_,_⟩) = _
  rw [atPoint_value,map_value,show π Z=f aa from lz.trans hz,show π W=f bb from lw.trans hw,
    show π T=f cc from lt.trans ht,subtype_value,map_value]

theorem pointed : SharpMordellConjecture.Arithmetic.MilnorWood.IsPointedCurve 2 A := by
  refine ⟨smooth, fun _ h => (pole_bound h).1, ?_⟩
  rw [gap_set,Set.encard_pair (by decide : (1:ℕ) ≠ 2)]
  rfl


private def S := 2*a-1-u^3+u^2+u
private def J := (-3*u^2+2*u+1)*a-2*u-1
private theorem cubic : a^2+(-u^3+u^2+u-1)*a-u^2-u=0 := by linear_combination -at_infinity
private theorem S_theta : S*theta=u^3 := by
  have h : S=(2*y+x^3+x^2+x+1)*u^3 := by
    rw [S,a,u_eq]; field_simp [xn]; ring
  rw [h,mul_right_comm,theta_mul,one_mul]
private theorem Sn : S≠0 := left_ne_zero_of_mul (S_theta.trans_ne (pow_ne_zero 3 un))
private theorem tn : theta≠0 := right_ne_zero_of_mul (theta_mul.trans_ne one_ne_zero)
private theorem Dx : formalD x=1 := by
  change D (HahnSeries.single 1 1)=1
  rw [deriv_single]; norm_num
private theorem Du : formalD u= -u^2 := by
  have e := congrArg formalD xu
  simp only [Derivation.leibniz,smul_eq_mul,Dx,Derivation.map_one_eq_zero,mul_one] at e
  apply mul_left_cancel₀ xn
  linear_combination e+u*xu
private theorem Da : formalD a*u=theta*J := by
  have e := congrArg formalD cubic
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
    Derivation.map_one_eq_zero,map_zero,Du] at e
  have h : S*formalD a = u^2*J := by
    dsimp [S,J]; norm_num at e; linear_combination e
  apply mul_left_cancel₀ Sn
  linear_combination u*h-J*S_theta
private theorem Db : formalD b*u=theta*(u*J-a*S) := by
  rw [b,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Du]
  linear_combination u*Da+a*S_theta
private theorem Dc : formalD c*u=theta*(u^2*J-(2*a*u+1)*S) := by
  rw [c,Derivation.leibniz,map_add,Derivation.map_one_eq_zero,add_zero,smul_eq_mul,smul_eq_mul,Du]
  rw [b]
  have h := Db
  unfold b at h
  linear_combination u*h+(a*u+1)*S_theta

private def coefA {R : Type} [CommRing R] (z w t : R) :=
  7504*t*z-4672*t-11532*w*z+8263*w+5444*z^2-3801*z
private def coefB {R : Type} [CommRing R] (z w t : R) :=
  -4652*t-5628*w*z+10003*w+8180*z^2-8477*z+297

private theorem differential_frame :
    (277:K)*theta = coefA a b c * formalD a + coefB a b c * formalD b := by
  apply mul_right_cancel₀ un
  have cert : coefA a b c * J + coefB a b c*(u*J-a*S)=277*u := by
    dsimp only [coefA,coefB,c,b,J,S]
    linear_combination (-9304*u + a^2*(11256*u-16360) + a*(-9304*u^2+1338*u+14218)-4098)*cubic
  linear_combination -theta*cert - coefA a b c*Da - coefB a b c*Db

private abbrev formSpan (m : ℕ) : Submodule A ℚ⸨X⸩ :=
  Submodule.span A (Set.range fun a : Fin m → A => ∏ i, D (a i).val)

private theorem times_derivative (m : ℕ) (a : A) {f : ℚ⸨X⸩} (h : f ∈ formSpan m) :
    D a.val * f ∈ formSpan (m+1) := by
  refine Submodule.span_induction (p := fun f _ => D a.val*f ∈ formSpan (m+1)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨c,rfl⟩
    apply Submodule.subset_span
    exact ⟨Fin.cons a c, by simp [Fin.prod_univ_succ]⟩
  · simp
  · intro f g _ _ hf hg
    rw [mul_add]
    exact Submodule.add_mem _ hf hg
  · intro s f _ hf
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hf


theorem canonical_pluriform (m : ℕ) : IsPluriform m A (theta^m) := by
  refine ⟨regular_theta m,?_⟩
  change theta^m ∈ formSpan m
  induction m with
  | zero => exact Submodule.subset_span ⟨(fun i : Fin 0 => i.elim0),by simp⟩
  | succ m ih =>
    let hA : A := (algebraMap ℚ A (1/277))*coefA aa bb cc
    let hB : A := (algebraMap ℚ A (1/277))*coefB aa bb cc
    have eq : theta = hA.val*D a+hB.val*D b := by
      have d : (277:K)*L (1/277)=1 := calc
        _ = L (277*(1/277)) := by rw [map_mul,map_ofNat]
        _ = 1 := by norm_num
      change theta = (L (1/277)*coefA a b c)*formalD a+(L (1/277)*coefB a b c)*formalD b
      linear_combination L (1/277)*differential_frame-theta*d
    rw [pow_succ']
    nth_rw 1 [eq]
    rw [add_mul,mul_assoc,mul_assoc]
    exact (formSpan _).add_mem ((formSpan _).smul_mem hA (times_derivative m aa ih))
      ((formSpan _).smul_mem hB (times_derivative m bb ih))

private theorem scaled_coeff (r : ℚ) (z : K) (i : ℤ) : (L r*z).coeff i=r*z.coeff i := by
  rw [LaurentSeries.algebraMap_apply,HahnSeries.C_mul_eq_smul]; rfl

theorem canonical_at_mark (m : ℕ) : (theta^m).coeff 0=1 := by
  rw [show theta^m = ((thetaPS^m : PowerSeries ℚ) : K) from (map_pow (HahnSeries.ofPowerSeries ℤ ℚ) _ _).symm,
    PowerSeries.coeff_coe,ite_eq_right (by decide : ¬(0:ℤ)<0)]
  simp [thetaPS,PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_invOfUnit]

private theorem scalar_pluriform (q : ℚ) (m : ℕ) : IsPluriform m A (L q*theta^m) := by
  exact ⟨fun i hi => by rw [scaled_coeff,regular_theta m i hi,mul_zero],
    (formSpan m).smul_mem (algebraMap ℚ A q) (canonical_pluriform m).2⟩


def chart277 {R : Type} [CommRing R] (x y : R) : R :=
  y ^ 2 + (x ^ 3 + x ^ 2 + x + 1) * y + x ^ 2 + x

def chartInfinity {R : Type} [CommRing R] (u v : R) : R :=
  v^2 + (1 + u + u^2 + u^3)*v + u^4 + u^5

private theorem cancel_four {R : Type} [CommRing R] {c z : R} (hz : 2*z = 1) (hc : 4*c = 0) :
    c = 0 := calc
  c = (2*z)^2*c := by rw [hz]; ring
  _ = z^2*(4*c) := by ring
  _ = 0 := by rw [hc, mul_zero]

/-- Integral Jacobian ideal certificate, valid even for test rings with nilpotents. -/
theorem finite_chart_singular_iff {R : Type} [CommRing R] (x y : R) :
    chart277 x y = 0 ∧ (3*x^2 + 2*x + 1)*y + 2*x + 1 = 0 ∧ 2*y + x^3+x^2+x+1 = 0 ↔
      (277 : R) = 0 ∧ x = 22 ∧ y = 101 := by
  constructor
  · rintro ⟨hf, hx, hy⟩
    unfold chart277 at hf
    let D := x^6 + 2*x^5 + 3*x^4 + 4*x^3 - x^2 - 2*x + 1
    let d := 3*x^5 + 5*x^4 + 6*x^3 + 6*x^2 - x - 1
    have hD : D = 0 := by dsimp [D]; linear_combination (2*y + x^3+x^2+x+1)*hy - 4*hf
    have hd : d = 0 := by dsimp [d]; linear_combination (3*x^2+2*x+1)*hy - 2*hx
    have h4 : (4*(277 : R)) = 0 := by
      dsimp [D, d] at hD hd
      linear_combination (231*x^4+1312*x^3+1626*x^2+2440*x+1527)*hD +
        (-77*x^5-463*x^4-722*x^3-1234*x^2-1033*x+419)*hd
    let z := -2*x^2-2*x-(x+1)*y^3-(5*x^4+7*x^3+6*x^2+3*x+1)*y^2-
      (6*x^3+7*x^2+4*x+1)*y
    have hz : 2*z = 1 := by
      dsimp [z]
      linear_combination -((3*x^2+2*x+1)*y+2*x+1)*hx - (x+1)*y^2*hy
    have hp := cancel_four hz h4
    have h22 : x = 22 := by
      dsimp [D, d] at hD hd
      linear_combination (133*x^3+129*x^2+7*x-90)*hD + (48*x^4-27*x^3+97*x^2-23*x-68)*hd -
        (x^9+2*x^8+4*x^7+5*x^6+x^5-2*x^4-4*x^3-x^2+x)*hp
    rw [h22] at hy
    exact ⟨hp, h22, by linear_combination 139*hy-(y+5598)*hp⟩
  · rintro ⟨hp, rfl, rfl⟩
    unfold chart277
    exact ⟨by linear_combination 4106*hp, by linear_combination 546*hp, by linear_combination 41*hp⟩

/-- The other chart has the same reduced singular subscheme in its Laurent overlap. -/
theorem infinity_chart_singular_iff {R : Type} [CommRing R] (x y : R) :
    chartInfinity x y = 0 ∧ (3*x^2+2*x+1)*y + 4*x^3+5*x^4 = 0 ∧ 2*y+x^3+x^2+x+1 = 0 ↔
      (277 : R) = 0 ∧ x = 63 ∧ y = 103 := by
  constructor
  · rintro ⟨hf, hx, hy⟩
    unfold chartInfinity at hf
    let D := x^6-2*x^5-x^4+4*x^3+3*x^2+2*x+1
    let d := 3*x^5-5*x^4-2*x^3+6*x^2+3*x+1
    have hD : D = 0 := by dsimp [D]; linear_combination (2*y+x^3+x^2+x+1)*hy-4*hf
    have hd : d = 0 := by dsimp [d]; linear_combination (3*x^2+2*x+1)*hy-2*hx
    have h4 : (4*(277 : R)) = 0 := by
      dsimp [D, d] at hD hd
      linear_combination (-2553*x^4+6292*x^3-2998*x^2-3404*x+163)*hD +
        (851*x^5-2381*x^4+942*x^3+2918*x^2+243*x+945)*hd
    let z := -13*x^8-23*x^7-16*x^6-13*x^5-15*x^4-13*x^3-8*x^2-3*x-(x+1)*y^3-
      (5*x^4+7*x^3+6*x^2+3*x+1)*y^2-(15*x^6+23*x^5+18*x^4+14*x^3+10*x^2+5*x+1)*y
    have hz : 2*z = 1 := by
      dsimp [z]
      linear_combination -((3*x^2+2*x+1)*y+4*x^3+5*x^4)*hx-((x+1)*y^2+(x+1)^5)*hy
    have hp := cancel_four hz h4
    have h63 : x = 63 := by
      dsimp [D, d] at hD hd
      linear_combination (40*x^3+112*x^2+100)*hD+(79*x^4+121*x^3-27*x^2+13*x+114)*hd-
        (x^9-4*x^7+2*x^6+6*x^5+2*x^3+4*x^2+2*x+1)*hp
    rw [h63] at hy
    exact ⟨hp, h63, by linear_combination 139*hy-(y+127499)*hp⟩
  · rintro ⟨hp, rfl, rfl⟩
    unfold chartInfinity
    exact ⟨by linear_combination 3734189*hp, by linear_combination 292435*hp, by linear_combination 918*hp⟩


private def h {R : Type} [CommRing R] (z : R) := z^3+z^2+z+1
private def fx {R : Type} [CommRing R] (k : Bool) (z w : R) :=
  (3*z^2+2*z+1)*w + (if k then 4*z^3+5*z^4 else 2*z+1)
private def fy {R : Type} [CommRing R] (z w : R) := 2*w+h z
private def eqn {R : Type} [CommRing R] (k : Bool) (z w : R) :=
  w^2+h z*w+(if k then z^4+z^5 else z^2+z)
private def nodeX (k : Bool) : ℕ := if k then 63 else 22
private def nodeY (k : Bool) : ℕ := if k then 103 else 101

private theorem translate {R : Type} [CommRing R] (k : Bool) (z w : R) (e : eqn k z w=0)
    (j : fx k z w=0) (l : fy z w=0) : z=(nodeX k:R) ∧ w=(nodeY k:R) := by
  cases k
  · apply ((finite_chart_singular_iff z w).mp ?_).2
    exact ⟨by dsimp [eqn,h] at e; unfold chart277; linear_combination e,
      by dsimp [fx] at j; linear_combination j,by dsimp [fy,h] at l; linear_combination l⟩
  · apply ((infinity_chart_singular_iff z w).mp ?_).2
    exact ⟨by dsimp [eqn,h] at e; unfold chartInfinity; linear_combination e,
      by dsimp [fx] at j; linear_combination j,by dsimp [fy,h] at l; linear_combination l⟩

private theorem finite_eq : eqn false x y=0 := by dsimp [eqn,h]; linear_combination equation
private theorem inf_eq : eqn true u v=0 := by dsimp [eqn,h]; linear_combination infinity_equation
private theorem dual_dx : formalD x=fy x y*theta := by
  rw [Dx]; dsimp [fy,h]; linear_combination -theta_mul
private theorem dual_dy : formalD y= -(fx false x y)*theta := by
  have e := congrArg formalD equation
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,Dx,
    Derivation.map_one_eq_zero,map_zero] at e
  dsimp [fx]; norm_num at e
  linear_combination theta*e-(formalD y)*theta_mul

private def thetaInf := -x*theta
private theorem dual_du : formalD u=fy u v*thetaInf := by
  have he : fy u v=S := by dsimp [fy,v,h,S,a]; ring
  rw [Du,he,thetaInf]; linear_combination x*S_theta+u^2*xu
private theorem dual_dv : formalD v= -(fx true u v)*thetaInf := by
  have e := congrArg formalD infinity_equation
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,Derivation.map_one_eq_zero,map_zero] at e
  have he : fy u v=S := by dsimp [fy,v,h,S,a]; ring
  have he' : fy u v*formalD v+fx true u v*formalD u=0 := by
    dsimp [fx,fy,h]; norm_num at e; linear_combination e
  apply mul_left_cancel₀ (he.trans_ne Sn)
  linear_combination he'-(fx true u v)*dual_du

private abbrev curveField := Subfield.closure (A : Set K)
private theorem chart_in_field : x∈curveField ∧ y∈curveField ∧ u∈curveField ∧ v∈curveField := by
  have an := HahnSeries.leadingCoeff_ne_zero.mp (generators_initial.1.2.trans_ne one_ne_zero)
  have ha : a∈curveField := Subfield.subset_closure a_mem
  have hb : b∈curveField := Subfield.subset_closure b_mem
  have hu : u∈curveField := by simpa only [b,mul_div_cancel_left₀ u an] using curveField.div_mem hb ha
  have hx : x∈curveField := by simpa only [u_eq,inv_inv] using curveField.inv_mem hu
  have ye : y=(a-1)*x^3-1 := by rw [a,u_eq]; field_simp [xn]; ring
  have hy : y∈curveField := ye ▸ curveField.sub_mem
    (curveField.mul_mem (curveField.sub_mem ha curveField.one_mem) (curveField.pow_mem hx 3)) curveField.one_mem
  exact ⟨hx,hy,hu,curveField.mul_mem hy (curveField.pow_mem hu _)⟩

private theorem monic_mem (O : ValuationSubring K) (k : Bool) (z w : K) (hz : z∈O) (e : eqn k z w=0) :
    w∈O := by
  let Z : O := ⟨z,hz⟩
  let H := h Z
  let Q : O := if k then Z^4+Z^5 else Z^2+Z
  have he : w^2 = -(H.val*w+Q.val) := by cases k <;> dsimp [eqn,h] at e <;> dsimp [H,Q,h,Z] <;> linear_combination e
  let f := O.valuation
  by_contra bad
  have lt : 1 < f w := lt_of_not_ge (fun h => bad ((O.valuation_le_one_iff _).mp h))
  have vh : f H.val ≤ 1 := (O.valuation_le_one_iff _).mpr H.property
  have vq : f Q.val ≤ 1 := (O.valuation_le_one_iff _).mpr Q.property
  have bound : f w ^ 2 ≤ f w := calc
    _ = f (H.val*w+Q.val) := by rw [←map_pow,he,f.map_neg]
    _ ≤ max (f (H.val*w)) (f Q.val) := f.map_add ..
    _ ≤ f w := max_le (by rw [map_mul]; exact mul_le_of_le_one_left' vh) (vq.trans lt.le)
  exact (lt_irrefl _ (lt_of_lt_of_le (by simpa [pow_two] using mul_lt_mul_of_pos_left lt (zero_lt_one.trans lt)) bound))

private def below (O : ValuationSubring K) (g : O.ValueGroup) : Ideal O where
  carrier := {s | O.valuation s.val ≤ g}
  zero_mem' := by simp
  add_mem' {s t} hs ht := (O.valuation.map_add _ _).trans (max_le hs ht)
  smul_mem' r s hs := by
    change O.valuation (r.val*s.val) ≤ g
    rw [map_mul]; exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr r.property)).trans hs

private theorem chart_test (O : ValuationSubring K) (k : Bool) (z w d : K)
    (hz : z∈O) (e : eqn k z w=0) (hd : d≠0) (hn : fy z w ≠ 0)
    (dz : formalD z=fy z w*d) (dw : formalD w= -(fx k z w)*d) :
    (O.valuation d ≤ O.valuation (D (z-nodeX k)/(z-nodeX k))) ∨
    (O.valuation d ≤ O.valuation (D (w-nodeY k)/(w-nodeY k))) := by
  let Z : O := ⟨z,hz⟩
  let W : O := ⟨w,monic_mem O k z w hz e⟩
  let M := max (O.valuation (fy z w)) (O.valuation (fx k z w))
  let I := below O M
  let π := Ideal.Quotient.mk I
  have qeq : eqn k (π Z) (π W)=0 := by
    have eq : eqn k Z W=0 := Subtype.ext (by cases k <;> exact e)
    cases k <;> simpa only [eqn,h,map_pow,map_mul,map_add,map_one,map_zero,Bool.false_eq_true,ite_false,ite_true] using congrArg π eq
  have jf : fy Z W ∈ I := le_max_left (O.valuation (fy z w)) _
  have jx : fx k Z W ∈ I := by
    cases k
    · exact le_max_right (O.valuation (fy z w)) (O.valuation (fx false z w))
    · exact le_max_right (O.valuation (fy z w)) (O.valuation (fx true z w))
  have fz : fy (π Z) (π W)=0 := by
    simpa only [fy,h,map_add,map_mul,map_pow,map_ofNat,map_one] using (Ideal.Quotient.eq_zero_iff_mem.mpr jf)
  have fw : fx k (π Z) (π W)=0 := by
    cases k <;> simpa only [fx,map_add,map_mul,map_pow,map_ofNat,map_one,Bool.false_eq_true,ite_false,ite_true] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr jx)
  obtain ⟨tz,tw⟩ := translate k (π Z) (π W) qeq fw fz
  have transBound (r : O) (n : ℕ) (hr : π r=n) : O.valuation (r.val-n) ≤ M := by
    have mem : r-(n:O) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,map_natCast,hr,sub_self])
    exact mem
  have test (s : K) (n : ℕ) (j : K) (j0 : j≠0) (ds : formalD s=j*d) (le : O.valuation (s-n) ≤ O.valuation j) :
      O.valuation d ≤ O.valuation (D (s-n)/(s-n)) := by
    have ds' : formalD (s-(n:K))=j*d := by rw [map_sub,Derivation.map_natCast,sub_zero,ds]
    have ne : s-(n:K) ≠ 0 := by intro h; rw [h,map_zero] at ds'; exact (mul_ne_zero j0 hd) ds'.symm
    change O.valuation d ≤ O.valuation (formalD (s-(n:K))/(s-n))
    rw [map_div₀,le_div_iff₀ (O.valuation.pos_iff.mpr ne),ds',map_mul,mul_comm]
    exact mul_le_mul_left le _
  rcases le_total (O.valuation (fx k z w)) (O.valuation (fy z w)) with l|l
  · left; apply test z (nodeX k) _ hn dz
    exact (transBound Z _ tz).trans (max_le le_rfl l)
  · right
    have fn : fx k z w ≠ 0 := O.valuation.pos_iff.mp ((O.valuation.pos_iff.mpr hn).trans_le l)
    apply test w (nodeY k) _ (neg_ne_zero.mpr fn) dw
    rw [O.valuation.map_neg]
    exact (transBound W _ tw).trans (max_le l le_rfl)

/-- The four tests work in arbitrary valuation rings of the entire Laurent field. -/
theorem four_tests (O : ValuationSubring K) : ∃ s ∈ ({x-22,y-101,u-63,v-103} : Set K),
    s ∈ curveField ∧ O.valuation theta ≤ O.valuation (D s/s) := by
  have mem (z : K) (n : ℕ) (hz : z∈curveField) : z-(n:K) ∈ curveField :=
    curveField.sub_mem hz (natCast_mem _ n)
  obtain ⟨hx,hy,hu,hv⟩ := chart_in_field
  rcases O.mem_or_inv_mem x with h|h
  · have n : fy x y≠0 := left_ne_zero_of_mul ((dual_dx.symm.trans Dx).trans_ne one_ne_zero)
    rcases chart_test O false x y theta h finite_eq tn n dual_dx dual_dy with e|e
    · exact ⟨_,by simp,mem _ 22 hx,e⟩
    · exact ⟨_,by simp,mem _ 101 hy,e⟩
  · have hU : u∈O := u_eq ▸ h
    have he : fy u v=S := by dsimp [fy,Wave11Marked277.h,S,a,v]; ring
    have nz : thetaInf≠0 := mul_ne_zero (neg_ne_zero.mpr xn) tn
    have lt : O.valuation theta ≤ O.valuation thetaInf := by
      have ee : theta = -u*thetaInf := by rw [thetaInf,u_eq]; field_simp [xn]
      nth_rw 1 [ee]; rw [map_mul,O.valuation.map_neg]
      exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr hU)
    rcases chart_test O true u v thetaInf hU inf_eq nz (he.trans_ne Sn) dual_du dual_dv with e|e
    · exact ⟨_,by simp,mem _ 63 hu,lt.trans e⟩
    · exact ⟨_,by simp,mem _ 103 hv,lt.trans e⟩

theorem scalar_integral (v₀ : AbsoluteValue ℚ ℝ) (m : ℕ) (q : ℚ) (hq : v₀ q≤1) :
    IsIntegralForm m A (L q*theta^m) v₀ := by
  intro O hO
  obtain ⟨s,_,hs,le⟩ := four_tests O
  refine ⟨s,hs,?_⟩
  rw [map_mul,map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr ((hO q).mpr hq))).trans
    (pow_le_pow_left₀ zero_le le m)


/-- Finite absolute values used in the coefficient Gauss argument. -/
private abbrev Place := {w : AbsoluteValue ℚ ℝ // IsNonarchimedean w ∧
  ∃ p : ℝ, 1<p ∧ ∀ q : ℚ, q≠0 → ∃ n : ℤ, w q=p^n}
private instance : CoeFun Place (fun _ => ℚ → ℝ) := ⟨fun v => v.1⟩
private def integralSeries (O : Subring ℚ) : Subring ℚ⸨X⸩ where
  carrier := {f | ∀ n, f.coeff n ∈ O}
  zero_mem' n := by simp
  one_mem' n := by rw [HahnSeries.coeff_one]; split_ifs <;> simp
  neg_mem' h n := by rw [HahnSeries.coeff_neg]; exact O.neg_mem (h n)
  add_mem' h j n := O.add_mem (h n) (j n)
  mul_mem' h j n := by rw [HahnSeries.coeff_mul]; exact O.sum_mem fun t _ => O.mul_mem (h t.1) (j t.2)

private theorem mon_integral (O : Subring ℚ) (n : ℤ) : mon n ∈ integralSeries O := by
  intro i
  simp only [mon,HahnSeries.coeff_single]; split_ifs <;> simp

private theorem constant_integral (O : Subring ℚ) (c : ℚ) (hc : c ∈ O) : L c ∈ integralSeries O := by
  intro n
  rw [L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single]
  split_ifs <;> simp_all

private def coefficientVal (v : Place) : Valuation ℚ ℝ≥0 where
  toFun q := ⟨v q,v.1.nonneg q⟩
  map_zero' := NNReal.eq (map_zero v.1)
  map_one' := NNReal.eq (map_one v.1)
  map_mul' a b := NNReal.eq (map_mul v.1 a b)
  map_add_le_max' a b := v.2.1 a b

private def seriesMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    HahnSeries ℤ R →+* HahnSeries ℤ S where
  toFun a := a.map f
  map_zero' := HahnSeries.map_zero f.toMonoidWithZeroHom.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

private theorem dominate_reduction {K D : Type} [Field K] [Field D] (R : Subring K) (r : R →+* D) :
    ∃ B : ValuationSubring K, R ≤ B.toSubring ∧ ∀ z : R, B.valuation z.val = 1 ↔ r z ≠ 0 := by
  let P := RingHom.ker r
  have : P.IsPrime := RingHom.ker_isPrime r
  let M := LocalSubring.ofPrime R P
  obtain ⟨B,hB⟩ := M.exists_le_valuationSubring
  let i := Subring.inclusion hB.1
  have : IsLocalHom i := hB.2
  refine ⟨B,(LocalSubring.le_ofPrime R P).trans hB.1,fun z => ?_⟩
  have h := B.valuation_eq_one_iff (i (algebraMap R M.toSubring z))
  exact h.symm.trans ((isUnit_map_iff i _).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ P _))

private abbrev localSeries (v : Place) :=
  integralSeries (coefficientVal v).valuationSubring.toSubring

private theorem coefficient_valuation (v : Place) :
    ∃ B : ValuationSubring ℚ⸨X⸩,
      (∀ q, L q ∈ B ↔ v q ≤ 1) ∧ localSeries v ≤ B.toSubring ∧
      ∀ z : localSeries v, B.valuation z.val = 1 ↔ ∃ i, v (z.val.coeff i) = 1 := by
  let V := (coefficientVal v).valuationSubring
  let R := localSeries v
  let incl := seriesMap V.subtype
  have inj : Function.Injective incl := by
    intro a b e
    apply HahnSeries.ext; funext i; apply Subtype.ext
    exact congrArg (fun f : ℚ⸨X⸩ => f.coeff i) e
  let liftF (z : R) : HahnSeries ℤ V :=
    ⟨fun i => ⟨z.val.coeff i,z.property i⟩,z.val.isPWO_support.mono (fun n hn he => hn (Subtype.ext he))⟩
  have left (z : R) : incl (liftF z) = z.val := rfl
  let j : R →+* HahnSeries ℤ V := {
    toFun := liftF
    map_zero' := inj ((left 0).trans (map_zero incl).symm)
    map_one' := inj ((left 1).trans (map_one incl).symm)
    map_add' a b := inj (by rw [map_add,left,left,left]; rfl)
    map_mul' a b := inj (by rw [map_mul,left,left,left]; rfl) }
  let r := (seriesMap (IsLocalRing.residue V)).comp j
  obtain ⟨B,hB,unit⟩ := dominate_reduction R r
  have units (z : R) : B.valuation z.val = 1 ↔ ∃ i, v (z.val.coeff i) = 1 := by
    rw [unit]
    have coef (i : ℤ) : (r z).coeff i ≠ 0 ↔ v (z.val.coeff i)=1 := by
      change IsLocalRing.residue V ((liftF z).coeff i) ≠ 0 ↔ _
      rw [IsLocalRing.residue_ne_zero_iff_isUnit,V.valuation_eq_one_iff,
        ← (coefficientVal v).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one]
      exact NNReal.coe_inj.symm
    constructor
    · intro h; by_contra! n
      apply h; ext i; exact not_ne_iff.mp (fun hi => n i ((coef i).mp hi))
    · rintro ⟨i,hi⟩ he
      have := (coef i).mpr hi; simp [he] at this
  have constIn (q : ℚ) (hq : v q ≤ 1) : L q ∈ R := by
    intro n
    change v ((L q).coeff n) ≤ 1
    by_cases hn : n=0
    · subst n; simpa only [L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_same] using hq
    · rw [show (L q).coeff n=0 by simp only [L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single,ite_eq_right hn],map_zero]; norm_num
  refine ⟨B,fun q => ⟨?_,fun h => hB (constIn q h)⟩,hB,units⟩
  intro hq
  by_contra! H
  have ne : q ≠ 0 := by rintro rfl; rw [map_zero] at H; linarith
  have hi : v q⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ H
  let z : R := ⟨L q⁻¹,constIn _ hi.le⟩
  have hu : B.valuation z.val = 1 := by
    apply (B.valuation_eq_one_iff ⟨z.val,hB z.property⟩).mp
    exact IsUnit.of_mul_eq_one ⟨L q,hq⟩ (Subtype.ext (show L q⁻¹*L q=1 by rw [←map_mul,inv_mul_cancel₀ ne,map_one]))
  obtain ⟨i,he⟩ := (units z).mp hu
  change v ((L q⁻¹).coeff i)=1 at he
  by_cases e : i=0
  · subst i; rw [L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_same] at he; exact hi.ne he
  · rw [L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single,ite_eq_right e,map_zero] at he; exact zero_ne_one he

private theorem coefficient_max (v : Place) {f : ℚ⸨X⸩} (hf : f ∈ localSeries v) (hn : f ≠ 0) :
    ∃ i, f.coeff i ≠ 0 ∧ ∀ j, v (f.coeff j) ≤ v (f.coeff i) := by
  obtain ⟨p,hp,discrete⟩ := v.2.2
  let P := fun n : ℤ => ∃ i, v (f.coeff i) = p^n
  have nz : f.coeff f.order ≠ 0 := by rwa [←HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_ne_zero]
  obtain ⟨n,he⟩ := discrete _ nz
  obtain ⟨k,⟨i,hi⟩,maximal⟩ := Int.exists_greatest_of_bdd (P:=P)
    ⟨0,fun k ⟨j,hj⟩ => (zpow_le_zpow_iff_right₀ hp).mp (by rw [zpow_zero,←hj]; exact hf j)⟩ ⟨n,_,he⟩
  refine ⟨i,fun hz => ?_,fun j => ?_⟩
  · rw [hz,map_zero] at hi; exact (zpow_ne_zero _ (zero_lt_one.trans hp).ne') hi.symm
  · by_cases hz : f.coeff j=0
    · rw [hz,map_zero]; exact v.1.nonneg _
    obtain ⟨l,hl⟩ := discrete _ hz
    rw [hl,hi]
    exact zpow_le_zpow_right₀ hp.le (maximal l ⟨j,hl⟩)
private theorem bounded_derivative (v : Place) {f : ℚ⸨X⸩} (h : f ∈ localSeries v) :
    D f ∈ localSeries v := by
  let V := (coefficientVal v).valuationSubring
  intro n
  rw [D_coeff]
  exact V.toSubring.mul_mem (V.toSubring.add_mem (intCast_mem _ _) V.one_mem) (h _)


private theorem integral_generators (v₀ : Place) :
    a ∈ localSeries v₀ ∧ b ∈ localSeries v₀ ∧ c ∈ localSeries v₀ := by
  let O := (coefficientVal v₀).valuationSubring.toSubring
  let R := localSeries v₀
  have hu : u∈R := mon_integral O _
  have hy : y∈R := by
    intro i
    rw [y_ps,PowerSeries.coeff_coe]
    split
    · exact O.zero_mem
    · rw [ps,PowerSeries.coeff_map]; exact intCast_mem O _
  have ha : a∈R := R.add_mem (R.mul_mem (R.add_mem hy R.one_mem) (R.pow_mem hu 3)) R.one_mem
  have hb : b∈R := R.mul_mem ha hu
  exact ⟨ha,hb,R.mul_mem (R.add_mem hb R.one_mem) hu⟩

private def bounded (v : Place) : Subalgebra ℚ K where
  carrier := {f | ∃ n : ℕ, n ≠ 0 ∧ (n:K)*f ∈ localSeries v}
  zero_mem' := ⟨1,by decide,by simp⟩
  one_mem' := ⟨1,by decide,by simp⟩
  add_mem' := by
    rintro f g ⟨n,hn,h⟩ ⟨m,hm,j⟩
    refine ⟨n*m,mul_ne_zero hn hm,?_⟩
    convert (localSeries v).add_mem ((localSeries v).mul_mem (natCast_mem _ m) h)
      ((localSeries v).mul_mem (natCast_mem _ n) j) using 1
    push_cast; ring
  mul_mem' := by
    rintro f g ⟨n,hn,h⟩ ⟨m,hm,j⟩
    refine ⟨n*m,mul_ne_zero hn hm,?_⟩
    convert (localSeries v).mul_mem h j using 1
    push_cast; ring
  algebraMap_mem' q := by
    refine ⟨q.den,q.den_nz,?_⟩
    rw [← map_natCast L q.den,←map_mul,mul_comm,Rat.mul_den_eq_num,map_intCast]
    exact intCast_mem _ _

private theorem A_bounded (v : Place) : A ≤ bounded v := by
  have inc {z} (h : z∈localSeries v) : z∈bounded v := ⟨1,by decide,by simpa using h⟩
  obtain ⟨i,j,k⟩ := integral_generators v
  rw [generators]; apply Algebra.adjoin_le
  intro z hz
  rcases hz with rfl|rfl|h
  · exact inc i
  · exact inc j
  · exact (Set.mem_singleton_iff.mp h) ▸ inc k

private theorem derivative_scaled (q : ℚ) (z : K) : D (L q*z) = L q*D z := by
  ext k
  rw [D_coeff,scaled_coeff,scaled_coeff,D_coeff]; ring

private theorem bounded_D (v : Place) {z : K} (h : z∈bounded v) : D z∈bounded v := by
  obtain ⟨n,hn,h⟩ := h
  refine ⟨n,hn,?_⟩
  have eq : D ((n:K)*z)=(n:K)*D z := by simpa only [map_natCast] using derivative_scaled (n:ℚ) z
  exact eq ▸ bounded_derivative v h

private theorem bounded_form (v : Place) (m : ℕ) {η : K} (h : IsPluriform m A η) : η∈bounded v := by
  apply Submodule.span_induction (p:=fun z _ => z∈bounded v) _ _ _ _ h.2
  · rintro _ ⟨f,rfl⟩; exact (bounded v).prod_mem fun i _ => bounded_D v (A_bounded v (f i).property)
  · exact (bounded v).zero_mem
  · exact fun _ _ _ _ i j => (bounded v).add_mem i j
  · exact fun r _ _ i => (bounded v).mul_mem (A_bounded v r.property) i

private theorem coefficient_bound (v : Place) (m : ℕ) {η : K} (H : IsIntegralForm m A η v.1)
    (hη : η∈bounded v) : ∀ j, v (η.coeff j)≤1 := by
  let R := localSeries v
  obtain ⟨B,hc,inc,units⟩ := coefficient_valuation v
  let val := B.valuation
  have gauss (z : K) (hz : z∈R) (nz : z≠0) : ∃ i, z.coeff i≠0 ∧ val z=val (L (z.coeff i)) ∧
      ∀ j, v (z.coeff j)≤v (z.coeff i) := by
    obtain ⟨i,hi,bd⟩ := coefficient_max v hz nz
    let r := (z.coeff i)⁻¹
    have hr : L r*z ∈ R := by
      intro j
      change v ((L r*z).coeff j) ≤ 1
      rw [scaled_coeff,map_mul,show v r = (v (z.coeff i))⁻¹ from map_inv₀ v.1 _,
        inv_mul_le_iff₀ (v.1.pos hi),mul_one]
      exact bd j
    have unit := (units ⟨L r*z,hr⟩).mpr ⟨i,by
      change v ((L r*z).coeff i)=1
      rw [scaled_coeff,inv_mul_cancel₀ hi,map_one]⟩
    change val (L (z.coeff i)⁻¹*z)=1 at unit
    rw [map_mul,map_inv₀,map_inv₀,inv_mul_eq_one₀ ((val.ne_zero_iff).mpr ((map_ne_zero L).mpr hi))] at unit
    exact ⟨i,hi,unit.symm,bd⟩
  have dz (z : K) (hz : z∈R) : val (D z) ≤ val z := by
    by_cases h0 : z=0
    · subst z; change val (formalD 0) ≤ _; simp
    obtain ⟨i,hi,bd⟩ := coefficient_max v hz h0
    let r := (z.coeff i)⁻¹
    let Z := L r*z
    have vpos : 0 < v (z.coeff i) := v.1.pos hi
    have hZ : Z ∈ R := by
      intro j
      change v ((L r*z).coeff j) ≤ 1
      rw [scaled_coeff,map_mul,show v r = (v (z.coeff i))⁻¹ from map_inv₀ v.1 _,inv_mul_le_iff₀ vpos,mul_one]
      exact bd j
    have unitZ : val Z = 1 := (units ⟨Z,hZ⟩).mpr ⟨i,by
      change v ((L r*z).coeff i) = 1
      rw [scaled_coeff,show r*z.coeff i=1 from inv_mul_cancel₀ hi,map_one]⟩
    have zbound := (B.valuation_le_one_iff _).mpr (inc (bounded_derivative v hZ))
    have dv : D Z = L r * D z := by
      ext k; change (D (L r*z)).coeff k = _
      rw [D_coeff,scaled_coeff,scaled_coeff,D_coeff]; ring
    change val (D Z) ≤ 1 at zbound
    rw [←unitZ,dv,show Z = L r*z from rfl,map_mul,map_mul] at zbound
    exact (mul_le_mul_iff_right₀ (val.pos_iff.mpr ((_root_.map_ne_zero L).mpr (inv_ne_zero hi)))).mp zbound

  let T := Subfield.closure (R : Set K)
  have inS : curveField ≤ T := by
    apply Subfield.closure_le.mpr
    intro z hz
    obtain ⟨n,hn,h⟩ := A_bounded v hz
    have ne : (n:K)≠0 := by exact_mod_cast hn
    change z ∈ T
    have h' : (n:K)*z ∈ R := h
    have mem := T.div_mem (Subfield.subset_closure h') (natCast_mem T n)
    simpa only [mul_div_cancel_left₀ z ne] using mem
  obtain ⟨u,hu,he⟩ := H B hc
  have rate (a : ℚ⸨X⸩) (ha : a ∈ R) : val (D a/a) ≤ 1 := by
    by_cases e : a=0
    · simp [e]
    rw [map_div₀,div_le_one₀ (val.pos_iff.mpr e)]
    exact dz a ha
  have vr : val (D u/u) ≤ 1 := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Subfield.mem_closure_iff.mp (inS hu)
    have sub : Subring.closure (R : Set ℚ⸨X⸩) ≤ R := Subring.closure_le.mpr fun _ h => h
    rcases eq_or_ne a 0 with rfl|hna
    · simp
    rcases eq_or_ne b 0 with rfl|hnb
    · simp
    have eq : D (a/b)/(a/b) = D a/a-D b/b := by
      change formalD (a/b)/(a/b)=formalD a/a-formalD b/b
      rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp [hna,hnb]
    rw [eq]
    exact (val.map_sub _ _).trans (max_le (rate a (sub ha)) (rate b (sub hb)))

  have le : val η ≤ 1 := he.trans (pow_le_one₀ zero_le vr)
  intro j
  by_cases nz : η=0
  · simp [nz,show v 0=0 from map_zero v.1]
  obtain ⟨n,hn,h⟩ := hη
  have ne : (n:K)≠0 := by exact_mod_cast hn
  obtain ⟨i,_,unit,bd⟩ := gauss ((n:K)*η) h (mul_ne_zero ne nz)
  have coef (k : ℤ) : ((n:K)*η).coeff k=(n:ℚ)*η.coeff k := by simpa only [map_natCast] using scaled_coeff (n:ℚ) η k
  rw [coef,map_mul L,map_natCast L,map_mul,map_mul] at unit
  have eq := mul_left_cancel₀ (val.ne_zero_iff.mpr ne) unit
  have ci := (hc _).mp ((B.valuation_le_one_iff _).mp (eq ▸ le))
  have bnd := bd j
  simp only [coef,map_mul] at bnd
  exact ((mul_le_mul_iff_right₀ (v.1.pos (by exact_mod_cast hn : (n:ℚ)≠0))).mp bnd).trans ci

private def ofFinite (v : FinitePlace ℚ) : Place := ⟨v.1,v.add_le,by
  let p : ℝ := (v.maximalIdeal.asIdeal.absNorm:ℝ)
  have hp : 1 < p := by dsimp [p]; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have discrete (q : ℚ) (hq : q ≠ 0) : ∃ n : ℤ, v q = p^n := by
    rw [←FinitePlace.norm_embedding_eq,FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ ((v.maximalIdeal.valuation ℚ).ne_zero_iff.mpr hq),NNReal.coe_zpow]
    exact ⟨_,rfl⟩
  exact ⟨p,hp,discrete⟩⟩

private def ofPrime (p : ℕ) [Fact p.Prime] : Place := ⟨Rat.AbsoluteValue.padic p,by
  intro x y
  change ((padicNorm p (x+y):ℚ):ℝ) ≤ max ((padicNorm p x:ℚ):ℝ) ((padicNorm p y:ℚ):ℝ)
  exact_mod_cast padicNorm.nonarchimedean (p:=p) (q:=x) (r:=y),by
  refine ⟨(p:ℝ),by exact_mod_cast (Fact.out : p.Prime).one_lt,fun q hq => ⟨-padicValRat p q,?_⟩⟩
  rw [Rat.AbsoluteValue.padic_eq_padicNorm,padicNorm.eq_zpow_of_nonzero hq,Rat.cast_zpow]
  norm_num⟩

theorem finite_coefficients (v : FinitePlace ℚ) (m : ℕ) (q : ℚ) :
    (∃ η : K, IsPluriform m A η ∧ IsIntegralForm m A η v.1 ∧ η.coeff 0=q) ↔ v q≤1 := by
  constructor
  · rintro ⟨η,h,j,rfl⟩; exact coefficient_bound (ofFinite v) m j (bounded_form _ m h) 0
  · intro h; exact ⟨_,scalar_pluriform q m,scalar_integral _ m q h,by rw [scaled_coeff,canonical_at_mark,mul_one]⟩

theorem prime_coefficients (p : ℕ) [Fact p.Prime] (m : ℕ) (q : ℚ) :
    (∃ η : K, IsPluriform m A η ∧ IsIntegralForm m A η (Rat.AbsoluteValue.padic p) ∧ η.coeff 0=q) ↔
      (Rat.AbsoluteValue.padic p) q≤1 := by
  constructor
  · rintro ⟨η,h,j,rfl⟩; exact coefficient_bound (ofPrime p) m j (bounded_form _ m h) 0
  · intro h; exact ⟨_,scalar_pluriform q m,scalar_integral _ m q h,by rw [scaled_coeff,canonical_at_mark,mul_one]⟩

/-- The archive sum has an attained finite contribution of zero. -/
theorem forms_iff_mass (m : ℕ) (h₀ : ℝ) : FormsLe m A h₀ ↔
    ∀ η : K, IsPluriform m A η → η.coeff 0 ≠ 0 → HasUnitMass m A η (algebraMap ℚ ℂ) →
      Real.log ‖η.coeff 0‖ ≤ h₀ := by
  have av (v : InfinitePlace ℚ) (q : ℚ) : v q=‖q‖ := by
    rw [show v=InfinitePlace.mk (algebraMap ℚ ℂ) from Subsingleton.elim ..]
    change ‖(algebraMap ℚ ℂ) q‖=_
    simp [← Real.norm_eq_abs,Rat.norm_cast_real]
  have mult (v : InfinitePlace ℚ) : v.mult=1 := by
    rw [InfinitePlace.mult,ite_eq_left (IsTotallyReal.isReal _)]
  constructor
  · intro H η reg ne mass
    have h := H (fun _ => η) (fun _ => theta^m) (fun _ => ⟨reg,ne,fun σ _ => Subsingleton.elim σ _ ▸ mass⟩)
      (fun v => ⟨canonical_pluriform m,(canonical_at_mark m).trans_ne one_ne_zero,by
        simpa only [map_one,one_mul] using scalar_integral v.1 m 1 ((map_one v.1).le)⟩)
      (by simp [canonical_at_mark])
    simpa [av,mult,canonical_at_mark] using h
  · intro H η θ hi hf hfin
    have fs : (∑ᶠ v : FinitePlace ℚ, Real.log (v ((θ v).coeff 0))) ≤ 0 := by
      have support : Function.HasFiniteSupport (fun v : FinitePlace ℚ => Real.log (v ((θ v).coeff 0))) :=
        hfin.subset fun v hv he => hv (by change Real.log (v ((θ v).coeff 0))=0; rw [he,Real.log_one])
      simpa only [finsum_zero] using finsum_le_finsum support (Function.hasFiniteSupport_zero (α:=FinitePlace ℚ) (M:=ℝ)) (fun v => Real.log_nonpos (v.1.nonneg _) ((finite_coefficients v m _).mp ⟨_,(hf v).1,(hf v).2.2,rfl⟩))
    have atInf := hi (InfinitePlace.mk (algebraMap ℚ ℂ))
    have H' := H _ atInf.1 atInf.2.1 (atInf.2.2 _ rfl)
    apply (add_le_of_nonpos_right fs).trans
    rw [show InfinitePlace.mk (algebraMap ℚ ℂ)=(default : InfinitePlace ℚ) from Subsingleton.elim ..] at H'
    simpa [av,mult] using H'

theorem finite_discs (v₀ : FinitePlace ℚ) : IsDisc 2 v₀.1 A.val 1 := by
  refine ⟨one_ne_zero,fun f => ⟨rfl,by simp⟩,?_⟩
  intro k hk
  have hk' : 3 ≤ k := by have := hk.1; omega
  let R := localSeries (ofFinite v₀)
  obtain ⟨ia,ib,ic⟩ := integral_generators (ofFinite v₀)
  have integ : pole k∈R := by
    unfold pole; split_ifs
    · exact R.pow_mem ia _
    · exact R.mul_mem (R.pow_mem ia _) ib
    · exact R.mul_mem (R.pow_mem ia _) ic
  exact ⟨pole k,Submodule.subset_span ⟨⟨_,pole_mem k⟩,rfl⟩,(pole_initial k hk').1,
    (pole_initial k hk').2,fun n => integ n⟩

theorem prime_denominator (p : ℕ) [Fact p.Prime] (m : ℕ) (q : ℚ) :
    (∃ η : K, IsPluriform m A η ∧ IsIntegralForm m A η (Rat.AbsoluteValue.padic p) ∧ η.coeff 0=q) ↔
      ¬ p ∣ q.den := by
  rw [prime_coefficients]
  change ((padicNorm p q : ℚ):ℝ) ≤ 1 ↔ _
  rw [← Rat.cast_one (α:=ℝ),Rat.cast_le]
  have nd : (q.den:ℚ)≠0 := by exact_mod_cast q.den_nz
  have hq : padicNorm p q * padicNorm p q.den = padicNorm p q.num := by
    rw [←padicNorm.mul,Rat.mul_den_eq_num]
  constructor
  · intro h hd
    have np : ¬ (p:ℤ) ∣ q.num := by
      intro he
      have ha : p ∣ q.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr he
      exact (Fact.out : p.Prime).not_dvd_one (q.reduced ▸ Nat.dvd_gcd ha hd)
    have h1 := (padicNorm.int_eq_one_iff (p:=p) _).mpr np
    have lt := (padicNorm.nat_lt_one_iff (p:=p) _).mpr hd
    rw [h1] at hq
    nlinarith [padicNorm.nonneg (p:=p) q, padicNorm.nonneg (p:=p) (q.den:ℚ)]
  · intro hn
    rw [(padicNorm.nat_eq_one_iff (p:=p) _).mpr hn,mul_one] at hq
    exact hq.trans_le (padicNorm.of_int _)


/-! ## The two sheets at the mark and the numerator of a regular form -/

private abbrev Qpoly : ℚ[X] := X^4*(X+1)
private abbrev RingU := QuadraticAlgebra ℚ[X] (-Qpoly) (-(h X))

private def evalU {R : Type} [CommRing R] [Algebra ℚ R] (z w : R) (e : eqn true z w=0) :
    RingU →ₐ[ℚ] R where
  toFun f := aeval z f.re + aeval z f.im*w
  map_zero' := by simp
  map_one' := by change aeval z 1+aeval z 0*w=1; simp
  map_add' f g := by simp; ring
  map_mul' f g := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,map_neg,map_pow,
      map_one,aeval_X,Qpoly,h]
    dsimp [eqn,h] at e
    linear_combination -(aeval z f.im)*(aeval z g.im)*e
  commutes' r := by change aeval z (C r)+aeval z 0*w=_; simp

private def U : RingU := .C X
private def V : RingU := ⟨0,1⟩
private theorem eval_U {R : Type} [CommRing R] [Algebra ℚ R] (z w : R) (e) : evalU z w e U=z := by
  simp [U,evalU]
private theorem eval_V {R : Type} [CommRing R] [Algebra ℚ R] (z w : R) (e) : evalU z w e V=w := by simp [V,evalU]

private def Acoord := V+U^3+1
private def Bcoord := Acoord*U
private def Ccoord := (Bcoord+1)*U
private def representative (g : A) : RingU := value Acoord Bcoord Ccoord (coordinates g)
private abbrev emb := evalU u v inf_eq

private theorem on_A (g : A) : emb (representative g) = g.val := by
  have az : emb Acoord=a := by simp only [Acoord,map_add,map_pow,map_one,eval_U,eval_V]; dsimp [a,v]; ring
  rw [representative,map_value,show emb Ccoord=c by simp [Ccoord,Bcoord,map_mul,map_add,map_one,eval_U,az,c,b],
    show emb Bcoord=b by simp [Bcoord,map_mul,eval_U,az,b],az,coordinates_spec]

private def normPoly (P : RingU) : ℚ[X] := P.re^2 - h X * P.re*P.im + Qpoly*P.im^2

private theorem norm_nonsingular {F : Type} [Field F] (n : ℕ) (p q : F[X]) (eq : p^2-h X*p*q+X^n*(X+1)*q^2=0) : p=0 ∧ q=0 := by
  by_cases hq : q=0
  · simpa [hq] using eq
  let d : F[X] := X+1
  have dn : d≠0 := by simpa [d] using (prime_X_sub_C (-1:F)).ne_zero
  have div_of_root (P : F[X]) (hp : P.eval (-1)=0) : d ∣ P := by
    simpa [d] using (dvd_iff_isRoot.mpr hp)
  have p0 : p.eval (-1)=0 := by
    have e := congrArg (Polynomial.eval (-1:F)) eq
    norm_num [h] at e; exact e
  obtain ⟨P,eP⟩ := div_of_root p p0
  have factor : h (X:F[X])=d*(X^2+1) := by dsimp [h,d]; ring
  have red : d*P^2-d*(X^2+1)*P*q+X^n*q^2=0 := by
    apply mul_left_cancel₀ dn
    rw [eP,factor] at eq
    dsimp only [d] at eq ⊢; linear_combination eq
  have q0 : q.eval (-1)=0 := by
    have e := congrArg (Polynomial.eval (-1:F)) red
    simpa [d] using e
  obtain ⟨Q,eQ⟩ := div_of_root q q0
  have Qn : Q≠0 := by intro hz; simp [hz] at eQ; exact hq eQ
  have eq' : P^2-h X*P*Q+X^n*(X+1)*Q^2=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 dn)
    rw [eP,eQ] at eq; linear_combination eq
  obtain ⟨_,bad⟩ := norm_nonsingular n P Q eq'
  exact (Qn bad).elim
termination_by q.natDegree
decreasing_by
  rw [eQ,natDegree_mul dn Qn]
  have : d.natDegree=1 := by simp [d]
  omega

private theorem normPoly_ne {f : RingU} (hf : f≠0) : normPoly f≠0 := by
  intro e
  obtain ⟨j,k⟩ := norm_nonsingular 4 _ _ e
  exact hf (QuadraticAlgebra.ext j k)

private theorem eval_norm {R : Type} [CommRing R] [Algebra ℚ R] (z w : R) (e : eqn true z w=0) (f : RingU) :
    aeval z (normPoly f)= evalU z w e f * (aeval z f.re + aeval z f.im*(-h z-w)) := by
  change _=(aeval z f.re+aeval z f.im*w)*_
  simp only [normPoly,Qpoly,h,map_add,map_sub,map_mul,map_pow,aeval_X,map_one]
  dsimp [eqn,h] at e
  linear_combination (aeval z f.im)^2*e

private theorem eval_u_inj (p : ℚ[X]) (hp : p≠0) : aeval u p≠0 := by
  have hu : u.order= -1 := by simp [u,mon]
  have ho := poly_order_neg u hu (by decide) p hp
  intro e; rw [e,HahnSeries.orderTop_zero] at ho; exact WithTop.top_ne_coe ho

private theorem emb_inj : Function.Injective emb := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f e; by_contra hf
  exact (eval_u_inj _ (normPoly_ne hf)) ((eval_norm u v inf_eq f).trans (by rw [e,zero_mul]))

private def normDeriv (f : RingU) : RingU :=
  (QuadraticAlgebra.C f.re.derivative + QuadraticAlgebra.C f.im.derivative*V)*fy U V -
    QuadraticAlgebra.C f.im*fx true U V

private theorem D_const (r : ℚ) : formalD (L r)=0 := by
  change D (L r)=0
  rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,deriv_single]; simp

private theorem polynomial_D (z : K) (p : ℚ[X]) : formalD (aeval z p)=aeval z p.derivative*formalD z := by
  induction p using Polynomial.induction_on with
  | C r => rw [aeval_C,Polynomial.derivative_C,map_zero,zero_mul]; exact D_const _
  | add P Q h₁ h₂ => simp [h₁,h₂,add_mul]
  | monomial n r ih =>
    rw [pow_succ,←mul_assoc,Polynomial.derivative_mul]
    simp only [map_add,map_mul,Polynomial.derivative_X,mul_one,aeval_X,Derivation.leibniz,
      smul_eq_mul] at *
    rw [ih]; ring

private theorem eval_normDeriv {R : Type} [CommRing R] [Algebra ℚ R] (z w : R) (e : eqn true z w=0) (f : RingU) :
    evalU z w e (normDeriv f) =
      (aeval z f.re.derivative + aeval z f.im.derivative*w)*fy z w - aeval z f.im * fx true z w := by
  have Cev (p : ℚ[X]) : evalU z w e (QuadraticAlgebra.C p)=aeval z p := by simp [evalU]
  unfold normDeriv
  rw [map_sub,map_mul,map_mul,map_add,map_mul,Cev,Cev,Cev,eval_V]
  congr 2 <;> simp only [fy,fx,h,ite_true,map_add,map_mul,map_pow,map_ofNat,map_one,eval_U,eval_V]

private theorem D_eval (w d : K) (e : eqn true u w=0) (dz : formalD u=fy u w*d)
    (dw : formalD w= -(fx true u w)*d) (P : RingU) :
    formalD (evalU u w e P)=evalU u w e (normDeriv P)*d := by
  change formalD (aeval u P.re+aeval u P.im*w)=_
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,polynomial_D,polynomial_D,dz,dw,eval_normDeriv]; ring

private def conjugateV := -h u-v
private theorem conjugate_eq : eqn true u conjugateV=0 := by
  dsimp [eqn,conjugateV,h]; linear_combination infinity_equation
private abbrev conjugateEmb := evalU u conjugateV conjugate_eq

private theorem conjugate_D (P : RingU) :
    formalD (conjugateEmb P)=conjugateEmb (normDeriv P)*(-thetaInf) := by
  apply D_eval
  · rw [dual_du]; dsimp [fy,conjugateV]; ring
  · unfold conjugateV
    simp only [map_sub,map_neg,h,map_add,Derivation.leibniz_pow,Derivation.map_one_eq_zero,smul_eq_mul,dual_du,dual_dv]
    dsimp [fy,fx,h]; norm_num; ring

private def regular : Subring K := (HahnSeries.ofPowerSeries ℤ ℚ).range
private theorem regular_iff (z : K) : z∈regular ↔ ∀ i<0, z.coeff i=0 := by
  constructor
  · rintro ⟨P,rfl⟩ i hi; exact (PowerSeries.coeff_coe P i).trans (ite_eq_left hi)
  · intro h
    refine ⟨PowerSeries.mk (fun i => z.coeff (i:ℤ)),?_⟩
    ext i
    rw [PowerSeries.coeff_coe]
    split_ifs with hi
    · exact (h i hi).symm
    · simp [Int.natAbs_of_nonneg (le_of_not_gt hi)]

private theorem regD {f : K} (h : f∈regular) : formalD f∈regular := by
  apply (regular_iff _).mpr
  intro k hk
  change (D f).coeff k=0
  rw [D_coeff]; by_cases e : k= -1
  · subst k; norm_num
  · rw [(regular_iff _).mp h _ (by omega),mul_zero]

private theorem regX : x∈regular := ⟨PowerSeries.X,by simp [x,mon,HahnSeries.ofPowerSeries_X]⟩
private theorem regY : y∈regular := ⟨ps,rfl⟩
private theorem regTheta : theta∈regular := ⟨thetaPS,rfl⟩
private theorem regDen : fy x y∈regular :=
  regular.add_mem (regular.mul_mem (natCast_mem _ 2) regY)
    (regular.add_mem (regular.add_mem (regular.add_mem (regular.pow_mem regX 3) (regular.pow_mem regX 2)) regX) regular.one_mem)
private theorem regL (q : ℚ) : L q∈regular := ⟨PowerSeries.C q,by rw [PowerSeries.coe_C,L,LaurentSeries.algebraMap_apply]⟩

private theorem reg_conjugate (g : A) : conjugateEmb (representative g) ∈ regular := by
  let t := conjugateEmb Acoord-1
  have ti : t*(y+1)= -1 := by
    change ((evalU u conjugateV conjugate_eq) Acoord-1)*(y+1)=_
    simp only [Acoord,map_add,map_one,map_pow,eval_U,eval_V,conjugateV,h,v,u_eq]
    field_simp [xn]; linear_combination -equation
  let invP := (ps+1).invOfUnit 1
  have invEq : (invP : K)*(y+1)=1 := by
    have e := PowerSeries.invOfUnit_mul (ps+1) 1 (by simp [ps_zero])
    simpa only [map_mul,map_add,map_one,y_ps,invP] using congrArg (HahnSeries.ofPowerSeries ℤ ℚ) e
  have non := right_ne_zero_of_mul (invEq.trans_ne one_ne_zero)
  have et : t= -(invP:K) := mul_right_cancel₀ non (by linear_combination ti+invEq)
  have rt : t∈regular := et ▸ regular.neg_mem ⟨invP,rfl⟩
  have ra : conjugateEmb Acoord∈regular := by
    convert regular.add_mem rt regular.one_mem using 1; dsimp [t]; ring
  have et' : t*(t+1)*x^3+t*x^2+t*x-(t+1)=0 := by
    dsimp [t,Acoord]; simp only [map_add,map_pow,map_one,eval_V,eval_U,conjugateV,h,v,u_eq]
    field_simp [xn]; linear_combination equation
  have eb : conjugateEmb Bcoord=t*(x^2*conjugateEmb Acoord+x+1) := by
    apply mul_right_cancel₀ xn
    rw [Bcoord,map_mul,eval_U,mul_assoc,mul_comm u,xu,mul_one]
    dsimp only [t] at et' ⊢; linear_combination -et'
  have rb : conjugateEmb Bcoord∈regular := eb ▸ regular.mul_mem rt
    (regular.add_mem (regular.add_mem (regular.mul_mem (regular.pow_mem regX 2) ra) regX) regular.one_mem)
  have ec : conjugateEmb Ccoord=t*x*conjugateEmb Acoord+t+conjugateEmb Bcoord := by
    apply mul_right_cancel₀ xn
    rw [Ccoord,map_mul,eval_U,mul_assoc,mul_comm u,xu,mul_one]
    have ac : conjugateEmb Acoord=t+1 := by dsimp [t]; ring
    have bx : conjugateEmb Bcoord*x=conjugateEmb Acoord := by rw [Bcoord,map_mul,eval_U,mul_assoc,mul_comm u,xu,mul_one]
    rw [map_add,map_one]
    linear_combination eb-bx+ac*x
  have rc : conjugateEmb Ccoord∈regular := ec ▸ regular.add_mem
    (regular.add_mem (regular.mul_mem (regular.mul_mem rt regX) ra) rt) rb
  let B : Subalgebra ℚ K := { regular with algebraMap_mem' := regL }
  rw [representative,map_value]
  exact regular.add_mem (regular.add_mem (aeval_mem B ra _) (regular.mul_mem (aeval_mem B ra _) rb))
    (regular.mul_mem (aeval_mem B ra _) rc)

private theorem form_rep (m : ℕ) {η : K} (H : IsPluriform m A η) :
    ∃ P : RingU, η=emb P*thetaInf^m ∧ conjugateEmb P*(-thetaInf)^m ∈ regular := by
  apply Submodule.span_induction (p:=fun z _ => ∃ P : RingU, z=emb P*thetaInf^m ∧
    conjugateEmb P*(-thetaInf)^m∈regular) _ _ _ _ H.2
  · rintro _ ⟨f,rfl⟩
    refine ⟨∏ i, normDeriv (representative (f i)),?_,?_⟩
    · rw [map_prod,show thetaInf^m=∏ _i : Fin m, thetaInf by simp,← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl
      intro i _; change formalD (f i).val=_
      rw [←on_A (f i),D_eval v thetaInf inf_eq dual_du dual_dv]
    · rw [map_prod,show (-thetaInf)^m=∏ _i : Fin m, (-thetaInf) by simp,← Finset.prod_mul_distrib]
      apply regular.prod_mem; intro i _
      rw [←conjugate_D]; exact regD (reg_conjugate _)
  · exact ⟨0,by simp,by simp⟩
  · rintro f g _ _ ⟨P,h,i⟩ ⟨Q,j,k⟩; exact ⟨P+Q,by rw [h,j,map_add,add_mul],by rw [map_add,add_mul]; exact regular.add_mem i k⟩
  · rintro g f _ ⟨P,j,k⟩
    exact ⟨representative g*P,by rw [map_mul,on_A,j,mul_assoc]; rfl,
      by rw [map_mul,mul_assoc]; exact regular.mul_mem (reg_conjugate _) k⟩


private def numer (m : ℕ) (P : RingU) := x^m*aeval u P.re
private def ynumer (m : ℕ) (P : RingU) := x^m*u^3*aeval u P.im
private def ybar := -h x-y

private theorem numerator_regular (m : ℕ) {η : K} (r : η∈regular) (P : RingU)
    (e : η=emb P*thetaInf^m) (e' : conjugateEmb P*(-thetaInf)^m∈regular) :
    numer m P∈regular ∧ ynumer m P∈regular := by
  let W := fy x y
  have unit : theta*W=1 := by dsimp [W,fy,h]; linear_combination theta_mul
  have eq : conjugateV=ybar*u^3 := by
    dsimp [conjugateV,ybar,h,v]; rw [u_eq]; field_simp [xn]; ring
  have first : η*(-W)^m = numer m P+ynumer m P*y := by
    rw [e,mul_assoc,←mul_pow,show thetaInf*(-W)=x by dsimp [thetaInf]; linear_combination x*unit]
    change (aeval u P.re+aeval u P.im*v)*x^m=_
    dsimp [numer,ynumer,v]; ring
  have second : (conjugateEmb P*(-thetaInf)^m)*W^m = numer m P+ynumer m P*ybar := by
    rw [mul_assoc,←mul_pow,show -thetaInf*W=x by dsimp [thetaInf]; linear_combination x*unit]
    change (aeval u P.re+aeval u P.im*conjugateV)*x^m=_
    rw [eq]; dsimp [numer,ynumer]; ring
  have r₁ := first ▸ regular.mul_mem r (regular.pow_mem (regular.neg_mem regDen) m)
  have r₂ := second ▸ regular.mul_mem e' (regular.pow_mem regDen m)
  have diff : (numer m P+ynumer m P*y-(numer m P+ynumer m P*ybar))*theta=ynumer m P := by
    dsimp [ybar,W,fy,h] at *; linear_combination (ynumer m P)*theta_mul
  have rn : ynumer m P∈regular := diff ▸ regular.mul_mem (regular.sub_mem r₁ r₂) regTheta
  exact ⟨by simpa only [add_sub_cancel_right] using regular.sub_mem r₁ (regular.mul_mem rn regY),rn⟩

private theorem reg_order (z : K) (h : z∈regular) : 0 ≤ z.order := by
  by_contra! h'
  have hc := (regular_iff _).mp h _ h'
  rw [←HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_eq_zero] at hc
  simp [hc] at h'

private theorem degree_windows (m : ℕ) (P : RingU) (hr : numer m P∈regular) (hi : ynumer m P∈regular) :
    P.re.natDegree ≤ m ∧ (P.im=0 ∨ P.im.natDegree+3≤ m) := by
  have ox : x.order=1 := by simp [x,mon]
  have ou : u.order= -1 := by simp [u,mon]
  constructor
  · rcases eq_or_ne P.re 0 with e|e
    · simp [e]
    have h := reg_order _ hr
    have p := poly_order_neg u ou (by decide) P.re e
    rw [←HahnSeries.order_eq_orderTop_of_ne_zero (eval_u_inj _ e),WithTop.coe_eq_coe] at p
    rw [numer,HahnSeries.order_mul (pow_ne_zero _ xn) (eval_u_inj _ e),HahnSeries.order_pow,ox,p] at h
    simp only [nsmul_eq_mul,mul_one,neg_one_mul] at h; omega
  · rcases eq_or_ne P.im 0 with e|e
    · exact Or.inl e
    right
    have h := reg_order _ hi
    have p := poly_order_neg u ou (by decide) P.im e
    rw [←HahnSeries.order_eq_orderTop_of_ne_zero (eval_u_inj _ e),WithTop.coe_eq_coe] at p
    rw [ynumer,HahnSeries.order_mul (mul_ne_zero (pow_ne_zero _ xn) (pow_ne_zero _ un)) (eval_u_inj _ e),
      HahnSeries.order_mul (pow_ne_zero _ xn) (pow_ne_zero _ un),HahnSeries.order_pow,HahnSeries.order_pow,
      ox,ou,p] at h
    simp only [nsmul_eq_mul,mul_one,neg_one_mul] at h; omega

private theorem reflect_eval {R : Type} [Field R] [Algebra ℚ R] (z : R) (hz : z≠0) (N : ℕ)
    (P : ℚ[X]) (hp : P.natDegree≤N) :
    aeval z (P.reflect N) = z^N * aeval z⁻¹ P := by
  let := invertibleOfNonzero (inv_ne_zero hz)
  have e := Polynomial.eval₂_reflect_mul_pow (algebraMap ℚ R) z⁻¹ N P hp
  rw [invOf_eq_inv,inv_inv] at e
  change (aeval z (P.reflect N))*z⁻¹^N=aeval z⁻¹ P at e
  rw [←e,inv_pow]; field_simp [hz]

private theorem zero_coeff_eval (P : ℚ[X]) : (aeval x P).coeff 0=P.eval 0 := by
  have e (Q : PowerSeries ℚ) : ((Q:K).coeff 0)=PowerSeries.constantCoeff Q := by simp [PowerSeries.coeff_coe]
  let j : PowerSeries ℚ →ₐ[ℚ] K :=
    { HahnSeries.ofPowerSeries ℤ ℚ with
      commutes' r := by
        change (PowerSeries.C r : K)=L r
        rw [PowerSeries.coe_C,L,LaurentSeries.algebraMap_apply] }
  have jx : j PowerSeries.X=x := by simp [j,x,mon,HahnSeries.ofPowerSeries_X]
  rw [←jx,Polynomial.aeval_algHom_apply]
  change ((aeval PowerSeries.X P : PowerSeries ℚ) : K).coeff 0=_
  rw [e]
  let t : PowerSeries ℚ →ₐ[ℚ] ℚ := { PowerSeries.constantCoeff with commutes' r := by simp }
  change t (aeval PowerSeries.X P)=_
  rw [←Polynomial.aeval_algHom_apply,show t PowerSeries.X=0 from PowerSeries.constantCoeff_X,Polynomial.aeval_def]; simpa using P.coeff_zero_eq_eval_zero

/-- The bounded numerator on the finite chart, retaining the representing element on the other chart. -/
private theorem form_polynomials (m : ℕ) {η : K} (H : IsPluriform m A η) :
    ∃ (P : RingU) (f g : ℚ[X]), η=emb P*thetaInf^m ∧ P.re.natDegree≤ m ∧
      (P.im=0 ∨ P.im.natDegree+3≤ m) ∧ f=P.re.reflect m ∧ g=P.im.reflect (m-3) ∧
      η=(aeval x f+aeval x g*y)*(-theta)^m ∧ η.coeff 0=(-1:ℚ)^m*f.eval 0 := by
  obtain ⟨P,e,e'⟩ := form_rep m H
  obtain ⟨rf,rg⟩ := numerator_regular m ((regular_iff _).mpr H.1) P e e'
  obtain ⟨hd,hg⟩ := degree_windows m P rf rg
  let f := P.re.reflect m
  let g := P.im.reflect (m-3)
  have xf : aeval x f=x^m*aeval u P.re := by rw [u_eq]; exact reflect_eval x xn m _ hd
  have xg : aeval x g=x^m*u^3*aeval u P.im := by
    rcases hg with z|d
    · simp [g,z]
    have dm : m-3+3=m := by omega
    rw [u_eq,reflect_eval x xn _ _ (by omega : P.im.natDegree≤ m-3)]
    nth_rw 2 [←dm]; rw [pow_add,inv_pow]; field_simp [xn]
  have eq : η=(aeval x f+aeval x g*y)*(-theta)^m := by
    rw [e,xf,xg,show thetaInf=x*(-theta) by dsimp [thetaInf]; ring,mul_pow x (-theta)]
    change (aeval u P.re+aeval u P.im*v)*_=_
    dsimp [v]; ring
  have const_mul {z w : K} (hz : z∈regular) (hw : w∈regular) : (z*w).coeff 0=z.coeff 0*w.coeff 0 := by
    obtain ⟨Z,rfl⟩ := hz; obtain ⟨W,rfl⟩ := hw
    rw [←map_mul]; change (HahnSeries.ofPowerSeries ℤ ℚ (Z*W)).coeff 0=_
    rw [PowerSeries.coeff_coe,PowerSeries.coeff_coe,PowerSeries.coeff_coe]; simp
  let B : Subalgebra ℚ K := { regular with algebraMap_mem' := regL }
  have z := aeval_mem B regX f
  have w := aeval_mem B regX g
  have y0 : y.coeff 0=0 := by rw [y_ps,PowerSeries.coeff_coe]; simp [ps_zero]
  have th0 : ((-theta)^m).coeff 0=(-1:ℚ)^m := by
    rw [neg_pow]; rw [const_mul (by exact regular.pow_mem (regular.neg_mem regular.one_mem) _) (regular.pow_mem regTheta _),
      canonical_at_mark,mul_one]
    have t : (-1:K)^m=L ((-1:ℚ)^m) := by simp
    rw [t,L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_same]
  refine ⟨P,f,g,e,hd,hg,rfl,rfl,eq,?_⟩
  rw [eq,const_mul (regular.add_mem z (regular.mul_mem w regY)) (regular.pow_mem (regular.neg_mem regTheta) _),
    HahnSeries.coeff_add,const_mul w regY,y0,mul_zero,add_zero,zero_coeff_eval,th0,mul_comm]


private def xcoefA {R : Type} [CommRing R] (z w t : R) :=
  -7760*t*z+4692*t+13324*w*z-9067*w-7652*z^2+5849*z-277
private def xcoefB {R : Type} [CommRing R] (z w t : R) :=
  6240*t+5820*w*z-11783*w-9508*z^2+8237*z+994

private theorem x_frame :
    (277:K)*(x*theta)=xcoefA a b c*formalD a+xcoefB a b c*formalD b := by
  apply mul_right_cancel₀ un
  have cert : xcoefA a b c * J + xcoefB a b c*(u*J-a*S)=277 := by
    dsimp only [xcoefA,xcoefB,c,b,J,S]
    linear_combination (12480*u+a^2*(19016-11640*u)+a*(12480*u^2-3250*u-14618)+5132)*cubic
  linear_combination -theta*cert-xcoefA a b c*Da-xcoefB a b c*Db+277*theta*xu

private theorem times_xform (n : ℕ) {f : K} (hf : f∈formSpan n) : (x*theta)*f∈formSpan (n+1) := by
  let s : A := algebraMap ℚ A (1/277)*xcoefA aa bb cc
  let t : A := algebraMap ℚ A (1/277)*xcoefB aa bb cc
  have d : (277:K)*L (1/277)=1 := calc
    _ = L (277*(1/277)) := by rw [map_mul,map_ofNat]
    _ = 1 := by norm_num
  have e : x*theta = s.val*D a+t.val*D b := by
    change x*theta=(L (1/277)*xcoefA a b c)*formalD a+(L (1/277)*xcoefB a b c)*formalD b
    linear_combination L (1/277)*x_frame-x*theta*d
  rw [e,add_mul,mul_assoc,mul_assoc]
  exact (formSpan _).add_mem ((formSpan _).smul_mem s (times_derivative _ aa hf))
    ((formSpan _).smul_mem t (times_derivative _ bb hf))

private theorem monomial_form (m n : ℕ) (hn : n≤ m) : x^n*theta^m∈formSpan m := by
  induction n generalizing m with
  | zero => rw [pow_zero,one_mul]; exact (canonical_pluriform m).2
  | succ n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    convert times_xform k (ih k (by omega)) using 1
    simp only [pow_succ]; ring

private theorem y_monomial_form (m n : ℕ) (hn : n+3≤ m) : x^n*y*theta^m∈formSpan m := by
  have eq : x^n*y*theta^m=(a-1)*(x^(n+3)*theta^m)-x^n*theta^m := by
    rw [pow_add,a,u_eq]; field_simp [xn]; ring
  rw [eq]
  exact (formSpan _).sub_mem ((formSpan _).smul_mem (aa-1) (monomial_form _ _ hn)) (monomial_form _ _ (by omega))

private theorem polynomial_form (m : ℕ) (P : ℚ[X]) (f : K) (H : ∀ n ∈ P.support, x^n*f∈formSpan m) :
    aeval x P*f∈formSpan m := by
  rw [P.as_sum_support_C_mul_X_pow,map_sum,Finset.sum_mul]
  apply (formSpan _).sum_mem
  intro n hn; rw [map_mul,map_pow,aeval_C,aeval_X,mul_assoc]
  exact (formSpan _).smul_mem (algebraMap ℚ A _) (H n hn)

/-- The degree windows describe exactly the archive pluriform space. -/
theorem pluriform_iff (m : ℕ) (η : K) : IsPluriform m A η ↔
    ∃ f g : ℚ[X], f.natDegree≤ m ∧ (g=0 ∨ g.natDegree+3≤ m) ∧
      η=(aeval x f+aeval x g*y)*theta^m := by
  constructor
  · intro H
    obtain ⟨P,f,g,_,d,e,rfl,rfl,j,_⟩ := form_polynomials m H
    let s := (-1:ℚ)^m
    have n (Q : ℚ[X]) : (C s*Q).natDegree≤Q.natDegree := by
      exact (natDegree_mul_le.trans (by simp))
    refine ⟨C s*P.re.reflect m,C s*P.im.reflect (m-3),
      (n _).trans (Polynomial.natDegree_reflect_le.trans (max_le le_rfl d)),?_,?_⟩
    · rcases e with k|k
      · left; simp [k]
      · right; have h' := (n (P.im.reflect (m-3))).trans (Polynomial.natDegree_reflect_le.trans (max_le le_rfl (by omega)))
        omega
    · rw [j,show (-theta)^m=(-1:K)^m*theta^m by rw [←mul_pow,neg_one_mul]]
      simp only [s,map_mul,map_pow,map_neg,map_one]; ring
  · rintro ⟨P,Q,hp,hq,rfl⟩
    let B : Subalgebra ℚ K := {regular with algebraMap_mem' := regL}
    refine ⟨(regular_iff _).mp (regular.mul_mem (regular.add_mem (aeval_mem B regX _)
      (regular.mul_mem (aeval_mem B regX _) regY)) (regular.pow_mem regTheta _)),?_⟩
    rw [add_mul,mul_assoc]
    apply (formSpan _).add_mem
    · exact polynomial_form _ _ _ fun n hn => monomial_form _ _ ((le_natDegree_of_mem_supp _ hn).trans hp)
    · apply polynomial_form
      intro n hn
      rcases hq with rfl|h
      · simp at hn
      · rw [←mul_assoc]; exact y_monomial_form _ _ (by have := le_natDegree_of_mem_supp _ hn; omega)


private theorem xy_independent (p q : ℚ[X]) (e : aeval x p+aeval x q*y=0) : p=0 ∧ q=0 := by
  have inj (P : ℚ[X]) (z : aeval x P=0) : P=0 := by
    by_contra hn
    have uinv : u⁻¹=x := by rw [u_eq,inv_inv]
    have E := reflect_eval u un P.natDegree P le_rfl
    rw [uinv,z,mul_zero] at E
    exact eval_u_inj _ (fun he => hn ((Polynomial.reflect_eq_zero_iff).mp he)) E
  apply norm_nonsingular 1 p q
  apply inj
  simp only [h,map_add,map_sub,map_mul,map_pow,aeval_X,map_one,pow_one]
  linear_combination (aeval x p - (x^3+x^2+x+1)*aeval x q-aeval x q*y)*e+
    (aeval x q)^2*equation

private abbrev Numerators (m : ℕ) := degreeLT ℚ (m+1) × degreeLT ℚ (m-2)
private def sections (m : ℕ) : Numerators m →ₗ[ℚ] K where
  toFun P := (aeval x P.1.val+aeval x P.2.val*y)*theta^m
  map_add' P Q := by simp [add_mul]; ring
  map_smul' q P := by simp [Algebra.smul_def,Rat.smul_def]; ring

/-- The rational subspace of regular m-canonical coefficients at the marked germ. -/
def pluriformSpace (m : ℕ) : Submodule ℚ K := (sections m).range

theorem mem_pluriformSpace (m : ℕ) (η : K) : η ∈ pluriformSpace m ↔ IsPluriform m A η := by
  have degree (p : ℚ[X]) (N : ℕ) : p ∈ degreeLT ℚ N ↔ p=0 ∨ p.natDegree<N := by
    by_cases hp : p=0
    · simp [hp]
    · simp only [hp,false_or,Polynomial.mem_degreeLT,Polynomial.natDegree_lt_iff_degree_lt hp]
  rw [pluriform_iff]
  constructor
  · rintro ⟨⟨⟨p,hp⟩,⟨q,hq⟩⟩,rfl⟩
    refine ⟨p,q,?_,?_,rfl⟩
    · rcases (degree p _).mp hp with rfl|d
      · simp
      · omega
    · rcases (degree q _).mp hq with z|d
      · exact Or.inl z
      · right; omega
  · rintro ⟨p,q,hp,hq,rfl⟩
    refine ⟨(⟨p,(degree p _).mpr (Or.inr (by omega))⟩,⟨q,(degree q _).mpr ?_⟩),rfl⟩
    rcases hq with z|d
    · exact Or.inl z
    · right; omega

theorem pluriform_rank (m : ℕ) : Module.finrank ℚ (pluriformSpace m) = m+1+(m-2) := by
  have inj : Function.Injective (sections m) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro P e
    change (aeval x P.1.val+aeval x P.2.val*y)*theta^m=0 at e
    obtain ⟨j,k⟩ := xy_independent _ _ ((mul_eq_zero.mp e).resolve_right (pow_ne_zero _ tn))
    exact Prod.ext (Subtype.ext j) (Subtype.ext k)
  rw [show Module.finrank ℚ (pluriformSpace m)=Module.finrank ℚ (Numerators m) from
    (LinearEquiv.ofInjective (sections m) inj).finrank_eq.symm]
  let e := (degreeLTEquiv ℚ (m+1)).prodCongr (degreeLTEquiv ℚ (m-2))
  rw [e.finrank_eq,Module.finrank_prod]; simp

theorem four_dimensions : Module.finrank ℚ (pluriformSpace 1)=2 ∧ Module.finrank ℚ (pluriformSpace 2)=3 ∧
    Module.finrank ℚ (pluriformSpace 3)=5 ∧ Module.finrank ℚ (pluriformSpace 4)=7 := by
  norm_num [pluriform_rank]

/-! ## The full finite canonical lattice -/

private theorem poly_coeff_at_x (P : ℚ[X]) (n : ℕ) : (aeval x P).coeff n=P.coeff n := by
  let j : PowerSeries ℚ →ₐ[ℚ] K :=
    { HahnSeries.ofPowerSeries ℤ ℚ with
      commutes' r := by
        change (PowerSeries.C r : K)=L r
        rw [PowerSeries.coe_C,L,LaurentSeries.algebraMap_apply] }
  have jx : j PowerSeries.X=x := by simp [j,x,mon,HahnSeries.ofPowerSeries_X]
  rw [←jx,Polynomial.aeval_algHom_apply]
  change ((aeval PowerSeries.X P : PowerSeries ℚ) : K).coeff (n:ℤ)=_
  change ((P.eval₂ PowerSeries.C PowerSeries.X : PowerSeries ℚ) : K).coeff (n:ℤ)=_
  rw [Polynomial.eval₂_C_X_eq_coe,LaurentSeries.coeff_coe_powerSeries,Polynomial.coeff_coe]

private theorem eval_in_subring (O : Subring K) (z : K) (hz : z∈O) (P : ℚ[X])
    (hp : ∀ n, L (P.coeff n)∈O) : aeval z P ∈ O := by
  conv in aeval z P => rw [P.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  apply O.sum_mem
  intro k hk
  rw [map_mul, map_pow, aeval_C, aeval_X]
  exact O.mul_mem (hp k) (O.pow_mem hz k)

private def numeratorNorm {F : Type} [CommRing F] (P Q : F[X]) : F[X] :=
  P^2-h X*P*Q+X*(X+1)*Q^2

private theorem map_numeratorNorm {F S : Type} [CommRing F] [CommRing S] (j : F →+* S) (P Q : F[X]) :
    (numeratorNorm P Q).map j=numeratorNorm (P.map j) (Q.map j) := by
  simp [numeratorNorm,h]

private theorem numerator_conjugate (P Q : ℚ[X]) :
    aeval x (numeratorNorm P Q) = (aeval x P+aeval x Q*y)*(aeval x P+aeval x Q*(-h x-y)) := by
  simp only [numeratorNorm,h,map_add,map_sub,map_mul,map_pow,aeval_X,map_one]
  linear_combination (aeval x Q)^2*equation

private theorem chart_integral_series (w : Place) : x∈localSeries w ∧ y∈localSeries w := by
  refine ⟨mon_integral _ _,?_⟩
  intro i
  rw [y_ps,PowerSeries.coeff_coe]
  split
  · exact Subring.zero_mem _
  · rw [ps,PowerSeries.coeff_map]; exact intCast_mem _ _

private theorem small_numerator (w : Place) (P Q : (coefficientVal w).valuationSubring[X])
    (d : ℚ) (hd : w d < 1) (z : K) (hz : z∈localSeries w)
    (e : aeval x (P.map (coefficientVal w).valuationSubring.subtype)+
      aeval x (Q.map (coefficientVal w).valuationSubring.subtype)*y=L d*z) :
    P.map (IsLocalRing.residue _) = 0 ∧ Q.map (IsLocalRing.residue _) = 0 := by
  let V := (coefficientVal w).valuationSubring
  let R := localSeries w
  let p := P.map V.subtype
  let q := Q.map V.subtype
  let X' := aeval x p
  let Y' := aeval x q
  obtain ⟨ix,iy⟩ := chart_integral_series w
  have eval_mem (T : V[X]) : aeval x (T.map V.subtype) ∈ R := by
    apply eval_in_subring R x ix
    intro n
    rw [Polynomial.coeff_map]
    exact constant_integral _ _ (T.coeff n).property
  have hj : h x ∈ R := R.add_mem (R.add_mem (R.add_mem (R.pow_mem ix 3) (R.pow_mem ix 2)) ix) R.one_mem
  have hbar := R.add_mem (eval_mem P) (R.mul_mem (eval_mem Q) (R.sub_mem (R.neg_mem hj) iy))
  let Z := z*(X'+Y'*(-h x-y))
  have iz : Z ∈ R := R.mul_mem hz hbar
  have ee : aeval x (numeratorNorm p q) = L d*Z := by
    rw [numerator_conjugate,e,mul_assoc]
  let π := IsLocalRing.residue V
  have red : (numeratorNorm P Q).map π=0 := by
    ext n
    rw [Polynomial.coeff_map,Polynomial.coeff_zero]
    by_contra hn
    have unit := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn
    have val := (V.valuation_eq_one_iff _).mp unit
    rw [← (coefficientVal w).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one] at val
    have w1 : w ((numeratorNorm P Q).coeff n).val = 1 := NNReal.coe_inj.mpr val
    have co : ((numeratorNorm P Q).coeff n).val = d*Z.coeff (n:ℤ) := by
      rw [←show ((numeratorNorm P Q).map V.subtype).coeff n=((numeratorNorm P Q).coeff n).val from Polynomial.coeff_map ..,
        map_numeratorNorm,←poly_coeff_at_x,ee,scaled_coeff]
    rw [co,map_mul] at w1
    exact (lt_of_le_of_lt (mul_le_of_le_one_right (w.1.nonneg _) (iz (n:ℤ))) hd).ne w1
  rw [map_numeratorNorm] at red
  apply norm_nonsingular 1
  simpa only [numeratorNorm,pow_one] using red


private theorem rational_numerators (w : Place) (f g : ℚ[X]) (hn : aeval x f+aeval x g*y ∈ localSeries w) :
    ∀ k, w (f.coeff k)≤1 ∧ w (g.coeff k)≤1 := by
  classical
  let S := insert 1 (f.coeffs ∪ g.coeffs)
  obtain ⟨c,hc,largest⟩ := Finset.exists_max_image S (fun t => w t) ⟨1,Finset.mem_insert_self ..⟩
  have wc1 := largest 1 (Finset.mem_insert_self ..)
  rw [map_one] at wc1
  have wpos : 0 < w c := zero_lt_one.trans_le wc1
  have cn : c≠0 := fun e => by rw [e,map_zero] at wpos; exact wpos.false
  have bound (T : ℚ[X]) (cover : T.coeffs⊆S) (i : ℕ) : w (T.coeff i)≤w c := by
    by_cases h0 : T.coeff i=0
    · rw [h0,map_zero]; exact wpos.le
    · exact largest _ (cover (coeff_mem_coeffs h0))
  have fS : f.coeffs⊆S := fun _ ht => Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)
  have gS : g.coeffs⊆S := fun _ ht => Finset.mem_insert_of_mem (Finset.mem_union_right _ ht)
  suffices wc : w c≤1 by exact fun k => ⟨(bound f fS k).trans wc,(bound g gS k).trans wc⟩
  by_contra! bad
  let V := (coefficientVal w).valuationSubring
  have liftT (T : ℚ[X]) (cov : T.coeffs⊆S) : ∃ P : V[X], P.map V.subtype=C c⁻¹*T := by
    apply (mem_lifts _).mp
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    rw [coeff_C_mul]
    refine ⟨⟨_,?_⟩,rfl⟩
    change w (c⁻¹ * T.coeff i) ≤ 1
    rw [map_mul,map_inv₀,inv_mul_le_iff₀ wpos,mul_one]
    exact bound T cov i
  obtain ⟨P,hP⟩ := liftT f fS
  obtain ⟨Q,hQ⟩ := liftT g gS
  have scale : w c⁻¹<1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ bad
  obtain ⟨rP,rQ⟩ := small_numerator w P Q c⁻¹ scale _ hn (by
    rw [hP,hQ,map_mul,map_mul,aeval_C,mul_add,mul_assoc])
  have impossible (T : ℚ[X]) (V₀ : V[X]) (e : V₀.map V.subtype=C c⁻¹*T)
      (red : V₀.map (IsLocalRing.residue V)=0) (mem : c∈T.coeffs) : False := by
    obtain ⟨k,_,hk⟩ := mem_coeffs_iff.mp mem
    have one : V₀.coeff k=1 := by
      apply Subtype.ext
      change (V₀.coeff k).val=1
      rw [←show (V₀.map V.subtype).coeff k=(V₀.coeff k).val from Polynomial.coeff_map ..,
        e,coeff_C_mul,←hk,inv_mul_cancel₀ cn]
    have z := congrArg (fun W => Polynomial.coeff W k) red
    simp [Polynomial.coeff_map,one] at z
  rcases Finset.mem_insert.mp hc with rfl|h
  · rw [map_one] at bad; exact bad.false
  · exact (Finset.mem_union.mp h).elim (impossible f P hP rP) (impossible g Q hQ rQ)


private theorem homogeneous_mem (O : Subring K) (hu : u∈O) (m : ℕ) (P : ℚ[X]) (hd : P.natDegree≤ m)
    (hp : ∀ k, L (P.coeff k)∈O) : u^m*aeval x P∈O := by
  conv in aeval x P => rw [P.as_sum_support_C_mul_X_pow]
  rw [map_sum,Finset.mul_sum]
  apply O.sum_mem
  intro k hk
  have km := (le_natDegree_of_mem_supp k hk).trans hd
  have reduce : u^m*x^k=u^(m-k) := calc
    _ = (u^(m-k)*u^k)*x^k := by rw [←pow_add,Nat.sub_add_cancel km]
    _ = _ := by rw [mul_assoc,←mul_pow,mul_comm u x,xu,one_pow,mul_one]
  rw [map_mul,map_pow,aeval_C,aeval_X,mul_left_comm,reduce]
  exact O.mul_mem (hp k) (O.pow_mem hu _)

private theorem numerator_integral (w : AbsoluteValue ℚ ℝ) (m : ℕ) (f g : ℚ[X]) (hf : f.natDegree≤ m)
    (hg : g=0 ∨ g.natDegree+3≤ m) (hw : ∀ k, w (f.coeff k)≤1 ∧ w (g.coeff k)≤1) :
    IsIntegralForm m A ((aeval x f+aeval x g*y)*theta^m) w := by
  intro O hO
  let N := aeval x f+aeval x g*y
  have use_frame (M d s : K) (hm : M∈O) (hs : s∈curveField) (e : N*theta^m=M*d^m)
      (le : O.valuation d≤O.valuation (D s/s)) :
      ∃ z∈curveField, O.valuation (N*theta^m)≤O.valuation (D z/z)^m := by
    refine ⟨s,hs,?_⟩
    rw [e,map_mul,map_pow]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr hm)).trans (pow_le_pow_left₀ zero_le le m)
  have fi (k : ℕ) := (hO _).mpr (hw k).1
  have gi (k : ℕ) := (hO _).mpr (hw k).2
  rcases O.mem_or_inv_mem x with hx|hu
  · obtain ⟨s,_,hs,le⟩ := four_tests O
    exact use_frame N theta s (O.toSubring.add_mem (eval_in_subring O.toSubring x hx f fi)
      (O.toSubring.mul_mem (eval_in_subring O.toSubring x hx g gi) (monic_mem O false x y hx finite_eq))) hs rfl le
  · have iu : u∈O := u_eq ▸ hu
    have iv := monic_mem O true u v iu inf_eq
    have iN : u^m*N∈O := by
      dsimp only [N]; rw [mul_add]
      apply O.toSubring.add_mem (homogeneous_mem O.toSubring iu m f hf fi)
      rcases hg with rfl|hd
      · simp
      · have dv : u^m*(aeval x g*y)=(u^(m-3)*aeval x g)*v := by
          dsimp only [v]
          rw [show u^m=u^(m-3)*u^3 by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
          ring
        rw [dv]
        exact O.toSubring.mul_mem (homogeneous_mem O.toSubring iu _ g (by omega) gi) iv
    have neg : theta= -u*thetaInf := by rw [thetaInf,u_eq]; field_simp [xn]
    have divs : N*theta^m=((-1:K)^m*(u^m*N))*thetaInf^m := by
      nth_rw 1 [neg]
      rw [show -u=(-1:K)*u by ring]
      simp only [mul_pow]; ring
    have hM : (-1:K)^m*(u^m*N)∈O := O.toSubring.mul_mem (O.toSubring.pow_mem (O.toSubring.neg_mem O.one_mem) _) iN
    have fyS : fy u v=S := by dsimp [fy,h,S,a,v]; ring
    rcases chart_test O true u v thetaInf iu inf_eq (mul_ne_zero (neg_ne_zero.mpr xn) tn)
        (fyS.trans_ne Sn) dual_du dual_dv with hz|hz
    · exact use_frame _ thetaInf _ hM (curveField.sub_mem chart_in_field.2.2.1 (natCast_mem _ 63)) divs hz
    · exact use_frame _ thetaInf _ hM (curveField.sub_mem chart_in_field.2.2.2 (natCast_mem _ 103)) divs hz

private theorem lattice_at_place (w : Place) (m : ℕ) (η : K) :
    IsPluriform m A η ∧ IsIntegralForm m A η w.1 ↔
      ∃ f g : ℚ[X], f.natDegree≤ m ∧ (g=0 ∨ g.natDegree+3≤ m) ∧
        (∀ k, w (f.coeff k)≤1 ∧ w (g.coeff k)≤1) ∧ η=(aeval x f+aeval x g*y)*theta^m := by
  constructor
  · rintro ⟨reg,integ⟩
    obtain ⟨f,g,hf,hg,eq⟩ := (pluriform_iff m η).mp reg
    refine ⟨f,g,hf,hg,?_,eq⟩
    let R := localSeries w
    have ie : η∈R := coefficient_bound w m integ (bounded_form w m reg)
    obtain ⟨ix,iy⟩ := chart_integral_series w
    let D₀ := 2*y+x^3+x^2+x+1
    have id₀ : D₀∈R := R.add_mem (R.add_mem (R.add_mem (R.add_mem (R.mul_mem (by exact natCast_mem R 2) iy)
      (R.pow_mem ix 3)) (R.pow_mem ix 2)) ix) R.one_mem
    have inv : D₀*theta=1 := theta_mul
    have e : η*D₀^m=aeval x f+aeval x g*y := by
      rw [eq,mul_assoc,←mul_pow,mul_comm theta D₀,inv,one_pow,mul_one]
    exact rational_numerators w f g (e ▸ R.mul_mem ie (R.pow_mem id₀ _))
  · rintro ⟨f,g,hf,hg,hc,rfl⟩
    exact ⟨(pluriform_iff m _).mpr ⟨f,g,hf,hg,rfl⟩,numerator_integral w.1 m f g hf hg hc⟩

/-- The finite lattice in both numerator polynomials, at every finite place. -/
theorem finite_form_lattice (w : FinitePlace ℚ) (m : ℕ) (η : K) :
    IsPluriform m A η ∧ IsIntegralForm m A η w.1 ↔
      ∃ f g : ℚ[X], f.natDegree≤ m ∧ (g=0 ∨ g.natDegree+3≤ m) ∧
        (∀ k, w (f.coeff k)≤1 ∧ w (g.coeff k)≤1) ∧ η=(aeval x f+aeval x g*y)*theta^m :=
  lattice_at_place (ofFinite w) m η

/-- The entire integral canonical lattice in reduced-denominator form, including characteristic two. -/
theorem prime_form_lattice (p : ℕ) [Fact p.Prime] (m : ℕ) (η : K) :
    IsPluriform m A η ∧ IsIntegralForm m A η (Rat.AbsoluteValue.padic p) ↔
      ∃ f g : ℚ[X], f.natDegree≤ m ∧ (g=0 ∨ g.natDegree+3≤ m) ∧
        (∀ k, (¬p ∣ (f.coeff k).den) ∧ (¬p ∣ (g.coeff k).den)) ∧ η=(aeval x f+aeval x g*y)*theta^m := by
  have den (q : ℚ) : (ofPrime p) q≤1 ↔ ¬ p ∣ q.den :=
    (prime_coefficients p m q).symm.trans (prime_denominator p m q)
  exact (lattice_at_place (ofPrime p) m η).trans (by simp_rw [den])

/-- For a specified numerator in the degree window, integrality tests every coefficient. -/
theorem prime_numerator_integral_iff (p : ℕ) [Fact p.Prime] (m : ℕ) (f g : ℚ[X])
    (hf : f.natDegree≤ m) (hg : g=0 ∨ g.natDegree+3≤ m) :
    IsIntegralForm m A ((aeval x f+aeval x g*y)*theta^m) (Rat.AbsoluteValue.padic p) ↔
      ∀ k, (¬p ∣ (f.coeff k).den) ∧ (¬p ∣ (g.coeff k).den) := by
  have reg := (pluriform_iff m _).mpr ⟨f,g,hf,hg,rfl⟩
  constructor
  · intro H
    obtain ⟨F,G,_,_,cs,eq⟩ := (prime_form_lattice p m _).mp ⟨reg,H⟩
    have e := mul_right_cancel₀ (pow_ne_zero m tn) eq
    have rel : aeval x (f-F)+aeval x (g-G)*y=0 := by
      rw [map_sub,map_sub]; linear_combination e
    obtain ⟨r,s⟩ := xy_independent _ _ rel
    rwa [sub_eq_zero.mp r,sub_eq_zero.mp s]
  · intro H
    exact ((prime_form_lattice p m _).mpr ⟨f,g,hf,hg,H,rfl⟩).2

section
open Real MeasureTheory Set Filter Metric
open scoped Real Topology
private theorem mean_power {f : ℂ → ℂ} {r p : ℝ} (hr : 0<r) (hp : 0<p)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (h0 : f 0≠0)
    (hn : ∀ z ∈ sphere (0:ℂ) r, f z≠0) :
    ‖f 0‖^p ≤ circleAverage (fun z => ‖f z‖^p) 0 r := by
  let l := fun z => Real.log ‖f z‖
  let A₀ := ‖f 0‖^p
  have hA : 0<A₀ := Real.rpow_pos_of_pos (norm_pos_iff.mpr h0) _
  have J := (show AnalyticOnNhd ℂ f (closedBall 0 |r|) by simpa [abs_of_pos hr] using hf).circleAverage_log_norm hr.ne' h0
  have jpos : l 0≤circleAverage l 0 r := by
    change Real.log ‖f 0‖ ≤ circleAverage (fun z => Real.log ‖f z‖) 0 r
    rw [J]; apply le_add_of_nonneg_left
    classical
    by_cases fin : (Function.support (fun z : ℂ => ((MeromorphicOn.divisor f (closedBall 0 |r|)) z : ℝ)*
        Real.log (r*‖0-z‖⁻¹))).Finite
    · rw [finsum_eq_sum _ fin]
      apply Finset.sum_nonneg
      intro z _
      by_cases h : z∈closedBall (0:ℂ) r
      · by_cases e : z=0
        · subst z; simp
        · have hz : 0<‖z‖ := norm_pos_iff.mpr e
          have bd : ‖z‖≤r := by simpa using h
          rw [abs_of_pos hr]
          have v := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z
          apply mul_nonneg (by exact_mod_cast v) (Real.log_nonneg ?_)
          rw [zero_sub,norm_neg,←div_eq_mul_inv,one_le_div hz]; exact bd
      · have hz : z ∉ closedBall (0:ℂ) |r| := by simpa only [abs_of_pos hr] using h
        have he := Function.locallyFinsuppWithin.apply_eq_zero_of_notMem (MeromorphicOn.divisor f (closedBall 0 |r|)) hz
        simp only [he,Int.cast_zero,zero_mul,le_refl]
    · rw [finsum_of_infinite_support fin]
  have cont := hf.continuousOn.mono (sphere_subset_closedBall (x:=0) (ε:=r))
  have il : CircleIntegrable l 0 r := ((cont.norm).log (fun z hz => norm_ne_zero_iff.mpr (hn z hz))).circleIntegrable hr.le
  have ip : CircleIntegrable (fun z => ‖f z‖^p) 0 r :=
    (cont.norm.rpow_const (fun _ _ => Or.inr hp.le)).circleIntegrable hr.le
  let T := fun z => A₀+(A₀*p)*(l z-l 0)
  have iT : CircleIntegrable T 0 r := (circleIntegrable_const ..).add
    ((il.sub (circleIntegrable_const ..)).const_smul (a := A₀*p))
  have mono := circleAverage_mono iT ip (fun z hz => show T z≤‖f z‖^p by
    have nz := norm_pos_iff.mpr (hn z (abs_of_pos hr ▸ hz))
    have eq : Real.exp (p*(l z-l 0)) = ‖f z‖^p/A₀ := by
      rw [mul_sub,Real.exp_sub]; dsimp [l,A₀]; rw [mul_comm p,mul_comm p,←Real.rpow_def_of_pos nz,
        ←Real.rpow_def_of_pos (norm_pos_iff.mpr h0)]
    have low := Real.add_one_le_exp (p*(l z-l 0))
    rw [eq,le_div_iff₀ hA] at low
    dsimp [T]; linarith)
  have avg : circleAverage T 0 r = A₀+A₀*p*(circleAverage l 0 r-l 0) := by
    change circleAverage ((fun _ : ℂ => A₀) + (A₀*p) • (l-(fun _ => l 0))) 0 r = _
    rw [circleAverage_add (circleIntegrable_const ..) ((il.sub (circleIntegrable_const ..)).const_smul (a := A₀*p)),
      circleAverage_const,circleAverage_smul,circleAverage_sub il (circleIntegrable_const ..),circleAverage_const,smul_eq_mul]
  rw [avg] at mono
  exact (le_add_of_nonneg_right (mul_nonneg (mul_pos hA hp).le (sub_nonneg.mpr jpos))).trans mono

private theorem polar_order {f g : ℂ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (H : ∀ᵐ r : ℝ, 0<r → (∫⁻ t : ℝ in Ioo (-π) π, f (circleMap 0 r t)) ≤
      ∫⁻ t : ℝ in Ioo (-π) π, g (circleMap 0 r t)) : (∫⁻ z, f z) ≤ ∫⁻ z, g z := by
  have form (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ z, F z) = ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r * (∫⁻ t : ℝ in Ioo (-π) π, F (circleMap 0 r t)) := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * F (Complex.polarCoord.symm p)) = _
    have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (Complex.polarCoord.symm p)) :=
      (by apply Measurable.mul (by fun_prop); apply hF.comp; change Measurable (fun t : ℝ × ℝ => Complex.polarCoord.symm t); simp_rw [Complex.polarCoord_symm_apply]; fun_prop)
    rw [show (volume : Measure (ℝ×ℝ))=volume.prod volume from rfl, setLIntegral_prod _ hmeas.aemeasurable]
    apply setLIntegral_congr_fun measurableSet_Ioi; intro r _
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioo; intro t _
    simp [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I]
  rw [form _ hf,form _ hg]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae H,ae_restrict_mem measurableSet_Ioi] with r hr hpos
  exact mul_le_mul_right (hr hpos) _

private theorem disk_mean {f : ℂ → ℂ} (R p : ℝ) (hR : 0<R) (hp : 0<p)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (h0 : f 0≠0) (bad : Set ℂ) (hb : bad.Finite)
    (nz : ∀ z ∈ ball (0:ℂ) R, z ∉ bad → f z≠0) :
    ENNReal.ofReal (π*R^2*‖f 0‖^p) ≤ ∫⁻ z in ball (0:ℂ) R, ‖f z‖ₑ^p := by
  classical
  let B := ball (0:ℂ) R
  let C := ‖f 0‖^p
  let G := fun z => ‖f z‖^p
  have non (z) : 0≤G z := Real.rpow_nonneg (norm_nonneg _) _
  have hc : ContinuousOn G (closedBall 0 R) := hf.continuousOn.norm.rpow_const (fun _ _ => Or.inr hp.le)
  have mg : Measurable (B.indicator (fun z => ENNReal.ofReal (G z))) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hc.mono ball_subset_closedBall)).measurable_piecewise continuousOn_const measurableSet_ball
  have root : ∀ᵐ r : ℝ, r∉ (fun z : ℂ => ‖z‖) '' bad :=
    compl_mem_ae_iff.mpr ((hb.image _).measure_zero volume)
  have cmp := polar_order (measurable_const.indicator measurableSet_ball) mg (f:=B.indicator (fun _ => ENNReal.ofReal C)) (by
    filter_upwards [root] with r hbad
    intro hr
    have inc (t : ℝ) : circleMap 0 r t∈B ↔ r<R := by simp [B,abs_of_pos hr]
    by_cases small : r<R
    · have mean := mean_power hr hp (hf.mono (closedBall_subset_closedBall small.le)) h0 (fun z hz => nz z
        (sphere_subset_ball small hz) (fun he => hbad ⟨z,he,by simpa using hz⟩))
      have ic : Continuous (fun t : ℝ => G (circleMap 0 r t)) :=
        (hc.comp_continuous (continuous_circleMap ..) (fun t => ball_subset_closedBall ((inc t).mpr small)))
      have he := Real.circleAverage_eq_integral_add (f:=G) (c:=0) (R:=r) (-π)
      rw [intervalIntegral.integral_comp_add_right (fun t => G (circleMap 0 r t))] at he
      change C ≤ circleAverage G 0 r at mean
      rw [he,smul_eq_mul,inv_mul_eq_div,le_div_iff₀ two_pi_pos] at mean
      have angle : C*(2*π) ≤ ∫ t in Ioo (-π) π, G (circleMap 0 r t) := by
        rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π)]
        simpa only [zero_add,show 2*π+-π=π by ring] using mean
      simp only [Set.indicator_of_mem ((inc _).mpr small)]
      rw [←ofReal_integral_eq_lintegral_ofReal (ic.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (.of_forall fun t => non _),setLIntegral_const,Real.volume_Ioo,←ENNReal.ofReal_mul (non 0)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [sub_neg_eq_add,←two_mul] using angle)
    · simp only [Set.indicator_of_notMem (fun h => small ((inc _).mp h)),lintegral_zero,le_refl])
  rw [lintegral_indicator measurableSet_ball,lintegral_indicator measurableSet_ball,setLIntegral_const,
    Complex.volume_ball] at cmp
  have measure : volume B=ENNReal.ofReal (π*R^2) := by
    rw [Complex.volume_ball,ENNReal.ofReal_mul pi_pos.le,ENNReal.ofReal_pow hR.le,mul_comm,←NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
  calc
    _ = ENNReal.ofReal C * volume B := by rw [measure,← ENNReal.ofReal_mul (non 0)]; congr 1; ring
    _ ≤ ∫⁻ z in B, ENNReal.ofReal (G z) := by simpa only [B,Complex.volume_ball] using cmp
    _ = _ := by apply setLIntegral_congr_fun measurableSet_ball; intro z _; change ENNReal.ofReal (‖f z‖^p) = ‖f z‖ₑ^p
                rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
end

/-! ## Complex coordinate charts and the mass of an arbitrary presentation -/

open MeasureTheory Set Filter Metric
open scoped Topology Real

private def repMap : A →ₐ[ℚ] RingU where
  toFun := representative
  map_zero' := emb_inj (by rw [on_A,map_zero]; rfl)
  map_one' := emb_inj (by rw [on_A,map_one]; rfl)
  map_add' p q := emb_inj (by rw [on_A,map_add,on_A,on_A]; rfl)
  map_mul' p q := emb_inj (by rw [on_A,map_mul,on_A,on_A]; rfl)
  commutes' q := emb_inj (by rw [on_A,AlgHom.commutes]; rfl)

private theorem rep_aa : repMap aa=Acoord := by
  apply emb_inj
  change emb (representative aa)=_
  rw [on_A]; simp only [Acoord,map_add,map_pow,map_one,eval_V,eval_U]
  dsimp [a,v]; ring

private theorem rep_bb : repMap bb=Bcoord := by
  apply emb_inj
  change emb (representative bb)=_
  rw [on_A,Bcoord,map_mul,←rep_aa,eval_U]
  change b=emb (representative aa)*u; rw [on_A]; rfl

private theorem rep_cc : repMap cc=Ccoord := by
  apply emb_inj
  change emb (representative cc)=_
  rw [on_A,Ccoord,map_mul,map_add,map_one,←rep_bb,eval_U]
  change c=(emb (representative bb)+1)*u; rw [on_A]; rfl

private def delta (z : ℂ) := (h z)^2-4*(z^2+z)
private def discPoly : ℚ[X] := (h X)^2-4*(X^2+X)
private theorem disc_eval (z : ℂ) : aeval z discPoly=delta z := by simp only [discPoly,delta,h,map_add,map_pow,map_mul,map_sub,map_ofNat,map_one,aeval_X]
private theorem disc0 : delta 0=1 := by norm_num [delta,h]

private def root (part sign : Bool) (z : ℂ) : ℂ :=
  let w := if part then Complex.sqrt (delta z) else Complex.I*Complex.sqrt (-(delta z))
  if sign then w else -w
private def side (part : Bool) : Set ℂ := if part then {z | 0≤(delta z).re} else {z | (delta z).re<0}
private theorem root_sq (part sign : Bool) (z : ℂ) : root part sign z ^ 2=delta z := by
  have sq (t : ℂ) : Complex.sqrt t ^2=t := by rw [Complex.sqrt,←Complex.cpow_nat_mul]; norm_num
  cases part <;> cases sign <;> simp [root,sq,mul_pow,Complex.I_sq]
private theorem root_analytic (i : Bool × Bool) (z : ℂ) (hz : z∈side i.1) (hn : delta z≠0) :
    AnalyticAt ℂ (root i.1 i.2) z := by
  have da : AnalyticAt ℂ delta z := by unfold delta h; fun_prop
  have sa (w : ℂ) (hw : w∈Complex.slitPlane) : AnalyticAt ℂ Complex.sqrt w :=
    (show DifferentiableOn ℂ Complex.sqrt Complex.slitPlane from fun _ h => (Complex.differentiableAt_sqrt h).differentiableWithinAt).analyticAt (Complex.isOpen_slitPlane.mem_nhds hw)
  rcases i with ⟨p,s⟩; cases p
  · have hn' : -(delta z)∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by
      change 0 < -(delta z).re; exact neg_pos.mpr (show (delta z).re<0 from hz)))
    have d := (analyticAt_const (v:=Complex.I)).mul ((sa _ hn').comp (f:=fun t => -delta t) da.neg)
    cases s
    · exact d.neg
    · exact d
  · have hn' : delta z∈Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases (show 0≤(delta z).re from hz).lt_or_eq with he|he
      · exact Or.inl he
      · exact Or.inr (fun k => hn (Complex.ext (by simpa using he.symm) (by simpa using k)))
    have d := (sa _ hn').comp da
    cases s
    · exact d.neg
    · exact d

private theorem measurable_side (p : Bool) : MeasurableSet (side p) := by
  cases p <;> dsimp [side,delta,h] <;> measurability

private def ordinate (i : Bool × Bool) (z : ℂ) := (root i.1 i.2 z-h z)/2
private theorem ordinate_eq (i : Bool × Bool) (z : ℂ) : eqn false z (ordinate i z)=0 := by
  have e := root_sq i.1 i.2 z
  dsimp [ordinate,eqn,delta] at *; linear_combination e/4
private theorem denominator (i : Bool × Bool) (z : ℂ) : fy z (ordinate i z)=root i.1 i.2 z := by
  dsimp [fy,ordinate]; ring
private def invY (i : Bool × Bool) (z : ℂ) := ordinate i z * z⁻¹^3
private theorem inv_eq (i : Bool × Bool) (z : ℂ) : eqn true z⁻¹ (invY i z)=0 := by
  rcases eq_or_ne z 0 with rfl|hn
  · simp [eqn,invY,h]
  have e := ordinate_eq i z
  dsimp [eqn,h,invY] at *
  field_simp [hn]
  linear_combination e

private abbrev evalC (i : Bool × Bool) (z : ℂ) := evalU z⁻¹ (invY i z) (inv_eq i z)
private def character (i : Bool × Bool) (z : ℂ) : A →+* ℂ := ((evalC i z).comp repMap).toRingHom
private def slope (φ : A) (i : Bool × Bool) (z : ℂ) := evalC i z (normDeriv (repMap φ)) * (-z / root i.1 i.2 z)

private theorem slope_derivative (φ : A) (i : Bool × Bool) (z : ℂ) (hz : z∈side i.1) (hn : delta z≠0)
    (zn : z≠0) : HasStrictDerivAt (fun t => character i t φ) (slope φ i z) z := by
  let U := fun t : ℂ => t⁻¹
  let V := invY i
  have ha : AnalyticAt ℂ V z := by
    change AnalyticAt ℂ (fun t => ((root i.1 i.2 t-h t)/2)*t⁻¹^3) z
    have rootA := root_analytic i z hz hn
    unfold h; fun_prop (disch := assumption)
  have dV := ha.hasStrictDerivAt
  have dU : HasStrictDerivAt U (-((z⁻¹)^2)) z := by simpa [U,inv_pow] using (hasStrictDerivAt_inv zn)
  have en := inv_eq i z
  have RN : root i.1 i.2 z ≠ 0 := fun e => hn (by rw [← root_sq i.1 i.2 z,e]; norm_num)
  let T := -z / root i.1 i.2 z
  have unit : fy (U z) (V z) = root i.1 i.2 z*z⁻¹^3 := by
    rw [←denominator]; dsimp [U,V,fy,h,invY]; field_simp [zn]; ring
  have fn : fy (U z) (V z)≠0 := unit.trans_ne (mul_ne_zero RN (pow_ne_zero _ (inv_ne_zero zn)))
  have du : -(z⁻¹^2) = fy (U z) (V z)*T := by rw [unit]; dsimp [T]; field_simp [zn,RN]
  have dv : deriv V z = -(fx true (U z) (V z))*T := by
    have de := ((dV.pow 2).add (((((dU.pow 3).add (dU.pow 2)).add dU).add_const 1).mul dV)).add ((dU.pow 4).add (dU.pow 5))
    have eq : (fun t => V t^2+(U t^3+U t^2+U t+1)*V t+(U t^4+U t^5))=fun _ => (0:ℂ) := funext (inv_eq i)
    have zero := de.hasDerivAt
    change HasDerivAt (fun t => V t^2+(U t^3+U t^2+U t+1)*V t+(U t^4+U t^5)) _ z at zero
    rw [eq] at zero
    have q := zero.unique (hasDerivAt_const z 0)
    apply mul_left_cancel₀ fn
    rw [du] at q
    dsimp [fx,fy,h] at *
    linear_combination q
  let P := repMap φ
  have d := ((P.re.hasStrictDerivAt_aeval (U z)).comp z dU).add
    (((P.im.hasStrictDerivAt_aeval (U z)).comp z dU).mul dV)
  apply d.congr_deriv
  change _=evalC i z (normDeriv P)*T
  rw [eval_normDeriv,du,dv]; dsimp only [Function.comp_apply,U,V]; ring

private theorem presentation (m : ℕ) (φ α β : A) (P : RingU) {η : K}
    (e : η=emb P*thetaInf^m) (r : β.val*η=α.val*D φ.val^m) :
    repMap β*P=repMap α*normDeriv (repMap φ)^m := by
  apply emb_inj
  have d := D_eval v thetaInf inf_eq dual_du dual_dv (repMap φ)
  change formalD (emb (representative φ))=_ at d
  rw [on_A] at d
  change β.val*η=α.val*formalD φ.val^m at r
  rw [d,e,mul_pow] at r
  simp only [map_mul,map_pow]
  have b : emb (repMap β)=β.val := on_A _
  have a : emb (repMap α)=α.val := on_A _
  rw [a,b]
  have n : thetaInf≠0 := mul_ne_zero (neg_ne_zero.mpr xn) tn
  exact mul_right_cancel₀ (pow_ne_zero m n) (by simpa only [mul_assoc] using r)

private def good (P : RingU) (z : ℂ) := aeval z⁻¹ (normPoly P)≠0
private theorem good_eval (P : RingU) (i : Bool × Bool) (z : ℂ) (hz : good P z) : evalC i z P≠0 :=
  left_ne_zero_of_mul ((eval_norm _ _ (inv_eq i z) P).symm.trans_ne hz)

private theorem finite_bad (P : RingU) (hn : P≠0) : {z : ℂ | ¬good P z}.Finite := by
  have nz := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr (normPoly_ne hn)
  have roots := Polynomial.finite_setOfPred_isRoot nz
  have h' : {t : ℂ | aeval t (normPoly P)=0}.Finite := by
    simpa only [mem_ofPred_eq,IsRoot,eval_map,aeval_def] using roots
  exact (h'.preimage (f:=fun z : ℂ => z⁻¹) inv_injective.injOn).subset (by intro z hz; simpa [good] using hz)

private theorem char_injective (i j : Bool × Bool) (z t : ℂ) (hs : z∈side i.1) (hs' : t∈side j.1)
    (z0 : z≠0) (n : delta z≠0) (a0 : good (repMap aa) z) (e : character i z=character j t) : i=j ∧ z=t := by
  have A0 := good_eval _ i z a0
  have ev (k : Bool × Bool) (s : ℂ) : character k s bb = character k s aa * s⁻¹ := by
    change evalC k s (repMap bb)=evalC k s (repMap aa)*s⁻¹
    rw [rep_bb,Bcoord,map_mul,rep_aa,eval_U]
  have eb := RingHom.congr_fun e bb; rw [ev,ev,←RingHom.congr_fun e aa] at eb
  have zt : z=t := inv_injective (mul_left_cancel₀ A0 eb)
  subst t
  have ea := RingHom.congr_fun e aa
  change evalC i z (repMap aa)=evalC j z (repMap aa) at ea
  simp only [rep_aa,Acoord,map_add,map_pow,map_one,eval_V,eval_U,add_left_inj] at ea
  have r : root i.1 i.2 z=root j.1 j.2 z := by
    have e' := mul_right_cancel₀ (pow_ne_zero 3 (inv_ne_zero z0)) (show ordinate i z*z⁻¹^3=ordinate j z*z⁻¹^3 from ea)
    dsimp [ordinate] at e'; linear_combination 2*e'
  have side_eq : i.1=j.1 := by
    cases p : i.1 <;> cases q : j.1 <;> simp [side,p,q] at hs hs' ⊢ <;> linarith
  refine ⟨Prod.ext side_eq ?_,rfl⟩
  rw [←side_eq] at r
  have rn : root i.1 i.2 z≠0 := fun e => n (by rw [←root_sq i.1 i.2 z,e]; norm_num)
  cases p : i.2 <;> cases q : j.2 <;> first | rfl | (
    simp only [root,p,q,Bool.false_eq_true,ite_false,ite_true] at r rn
    exfalso; apply rn; linear_combination r/2)

private theorem complex_chart_jacobian {f d : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivAt f (d x) x) (hi : InjOn f s) (g : ℂ → ℝ≥0∞) :
    ∫⁻ t in f '' s, g t = ∫⁻ x in s, ENNReal.ofReal (‖d x‖^2)*g (f x) := by
  let L := fun x => (ContinuousLinearMap.toSpanSingleton ℂ (d x)).restrictScalars ℝ
  have D (x : ℂ) (hx : x ∈ s) : HasFDerivWithinAt f (L x) s x :=
    ((hd x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs D hi]
  apply setLIntegral_congr_fun hs
  intro x _
  have he : (L x).det=‖d x‖^2 := by
    change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ (d x)).toLinearMap.restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
    change Complex.normSq ((ContinuousLinearMap.toSpanSingleton ℂ (d x)).det)=_
    rw [ContinuousLinearMap.det_toSpanSingleton,Complex.normSq_eq_norm_sq]
  dsimp only
  rw [he,abs_of_nonneg (sq_nonneg _)]

private theorem tsum_lintegral_lower (G : ℕ → ℂ → ℝ≥0∞) :
    ∑' n, ∫⁻ t, G n t ≤ ∫⁻ t, ∑' n, G n t := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have b : ∑ i ∈ Finset.range n, ∫⁻ t, G i t ≤ ∫⁻ t, ∑ i ∈ Finset.range n, G i t := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact (add_le_add ih (le_refl _)).trans (le_lintegral_add _ _)
  exact b.trans (lintegral_mono fun _ => ENNReal.sum_le_tsum _)

/-- Counting all branches gives at least the integral in each source chart.
The weights in the fibres may be arbitrary nonnegative functions. -/
private theorem sheet_area {f d : ℂ → ℂ} (s : Set ℂ) (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasStrictDerivAt f (d x) x ∧ d x ≠ 0) (w : ℂ → ℝ≥0∞) :
    (∫⁻ x in s, ENNReal.ofReal (‖d x‖^2)*w x) ≤
      ∫⁻ t : ℂ, ∑' x : {x : ℂ // x∈s ∧ f x=t}, w x := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|hse
  · simp
  let : Nonempty s := hse.to_subtype
  have localInj (x : s) : ∃ U : Set ℂ, IsOpen U ∧ x.val ∈ U ∧ InjOn f U := by
    let D := hd x x.property
    have loc := D.1.eventually_left_inverse D.2
    obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp loc
    exact ⟨U,ho,hx,fun a ha b hb e => (hu ha).symm.trans ((congrArg _ e).trans (hu hb))⟩
  choose U openU hU injU using localInj
  obtain ⟨seq,cover⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover U openU
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hU _⟩)
  let V := fun n => U (seq n) ∩ s
  let P := disjointed V
  have mP (n : ℕ) : MeasurableSet (P n) := MeasurableSet.disjointed (fun i => (openU _).measurableSet.inter hs) n
  have sub (n : ℕ) : P n ⊆ V n := disjointed_subset _ _
  have inc (n : ℕ) : P n ⊆ s := (sub n).trans inter_subset_right
  have inj (n : ℕ) : InjOn f (P n) := (injU _).mono ((sub n).trans inter_subset_left)
  have cov : (⋃ n, P n) = s := by
    rw [show P=disjointed V from rfl,iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cover hx)
    exact mem_iUnion.mpr ⟨n,hn,hx⟩
  let G := fun (n : ℕ) (t : ℂ) => ∑' x : {x : ℂ // x∈P n ∧ f x=t}, w x
  have row (n : ℕ) : (∫⁻ x in P n, ENNReal.ofReal (‖d x‖^2)*w x) ≤ ∫⁻ t, G n t := by
    apply le_trans _ (setLIntegral_le_lintegral (f '' P n) (G n))
    rw [complex_chart_jacobian (mP n) (fun x hx => (hd x (inc n hx)).1.hasDerivAt) (inj n)]
    apply le_of_eq
    apply setLIntegral_congr_fun (mP n)
    intro x hx
    dsimp only
    congr 1
    let q : {z : ℂ // z∈P n ∧ f z=f x} := ⟨x,hx,rfl⟩
    have all (z : {z : ℂ // z∈P n ∧ f z=f x}) : z=q := Subtype.ext (inj n z.property.1 hx z.property.2)
    change w x = ∑' z : {z : ℂ // z∈P n ∧ f z=f x}, w z
    symm
    exact tsum_eq_single q fun z h => (h (all z)).elim
  calc
    _ = ∑' n, ∫⁻ x in P n, ENNReal.ofReal (‖d x‖^2)*w x := by
      conv_lhs => rw [← cov]
      exact lintegral_iUnion mP (disjoint_disjointed V) _
    _ ≤ ∑' n, ∫⁻ t, G n t := ENNReal.tsum_le_tsum row
    _ ≤ ∫⁻ t, ∑' n, G n t := tsum_lintegral_lower G
    _ ≤ _ := by
      apply lintegral_mono
      intro t
      let lift : (Σ n, {x : ℂ // x∈P n ∧ f x=t}) → {x : ℂ // x∈s ∧ f x=t} :=
        fun ⟨n,x⟩ => ⟨x.val,inc n x.property.1,x.property.2⟩
      have injLift : Function.Injective lift := by
        rintro ⟨n,x⟩ ⟨k,y⟩ eq
        have ex : x.val=y.val := congrArg Subtype.val eq
        have nk : n=k := by
          by_contra h
          exact disjoint_left.mp (disjoint_disjointed V h) x.property.1 (ex ▸ y.property.1)
        subst k
        congr 1
        exact Subtype.ext ex
      dsimp only [G]
      rw [← ENNReal.tsum_sigma]
      exact ENNReal.tsum_comp_le_tsum_of_injective injLift (fun x => w x)
private theorem sheet_family {I P : Type} [Fintype I] (s : I → Set ℂ) (χ : I → ℂ → P)
    (φ : P → ℂ) (w : P → ℝ≥0∞) (admissible : P → Prop) (d : I → ℂ → ℂ)
    (hs : ∀ i, MeasurableSet (s i))
    (hd : ∀ i z, z ∈ s i → HasStrictDerivAt (fun u => φ (χ i u)) (d i z) z ∧ d i z ≠ 0)
    (ha : ∀ i z, admissible (χ i z))
    (hi : ∀ i j z t, z∈s i → t∈s j → χ i z=χ j t → i=j ∧ z=t) :
    (∑ i, ∫⁻ z in s i, ENNReal.ofReal (‖d i z‖^2)*w (χ i z)) ≤
      ∫⁻ t, ∑' h : {h : P // admissible h ∧ φ h=t}, w h := by
  classical
  let G := fun (i : I) (t : ℂ) =>
    ∑' z : {z : ℂ // z∈s i ∧ φ (χ i z)=t}, w (χ i z)
  have addInt (S : Finset I) : (∑ i ∈ S, ∫⁻ t, G i t) ≤ ∫⁻ t, ∑ i ∈ S, G i t := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S h ih =>
      simp only [Finset.sum_insert h]
      exact (add_le_add (le_refl _) ih).trans (le_lintegral_add _ _)
  refine (Finset.sum_le_sum (fun i _ => sheet_area (s i) (hs i) (hd i) (fun z => w (χ i z)))).trans
    ((addInt Finset.univ).trans (lintegral_mono ?_))
  intro t
  let lift : (Σ i, {z : ℂ // z∈s i ∧ φ (χ i z)=t}) → {h : P // admissible h ∧ φ h=t} :=
    fun ⟨i,z⟩ => ⟨χ i z,ha i z,z.property.2⟩
  have inj : Function.Injective lift := by
    rintro ⟨i,z⟩ ⟨j,u⟩ e
    obtain ⟨rfl,he⟩ := hi i j z u z.property.1 u.property.1 (congrArg Subtype.val e)
    congr 1; exact Subtype.ext he
  change ∑ i, G i t ≤ _
  rw [show (∑ i, G i t) = ∑' i, G i t from (tsum_fintype _).symm]
  dsimp only [G]; rw [← ENNReal.tsum_sigma]
  exact ENNReal.tsum_comp_le_tsum_of_injective inj (fun x => w x)

private def chartForm (m : ℕ) (f g : ℚ[X]) (i : Bool × Bool) (z : ℂ) :=
  (aeval z f + aeval z g * ordinate i z)/(root i.1 i.2 z)^m

private theorem reflected_value (m : ℕ) (P : RingU) (hp : P.re.natDegree≤ m)
    (hq : P.im=0 ∨ P.im.natDegree+3≤ m) (z : ℂ) (zn : z≠0) (i : Bool × Bool) :
    evalC i z P*z^m = aeval z (P.re.reflect m) + aeval z (P.im.reflect (m-3))*ordinate i z := by
  rw [reflect_eval z zn m P.re hp]
  change (aeval z⁻¹ P.re + aeval z⁻¹ P.im * (ordinate i z*z⁻¹^3))*z^m=_
  rcases hq with e|e
  · simp [e,mul_comm]
  rw [reflect_eval z zn _ _ (by omega)]
  have dm : m=m-3+3 := by omega
  have zm : z^m=z^(m-3)*z^3 := by rw [←pow_add,←dm]
  rw [zm]
  field_simp [zn]

private theorem chart_jac (m : ℕ) (hm : 0< m) (φ α β : A) (P : RingU)
    (hp : P.re.natDegree≤ m) (hq : P.im=0 ∨ P.im.natDegree+3≤ m)
    (e : repMap β*P=repMap α*normDeriv (repMap φ)^m)
    (i : Bool × Bool) (z : ℂ) (zn : z≠0) (rn : root i.1 i.2 z≠0) (bn : character i z β≠0) :
    ENNReal.ofReal (‖slope φ i z‖^2)*‖character i z α/character i z β‖ₑ^(2/m:ℝ) =
    ‖chartForm m (P.re.reflect m) (P.im.reflect (m-3)) i z‖ₑ^(2/m:ℝ) := by
  have ee := congrArg (evalC i z) e
  simp only [map_mul,map_pow] at ee
  change character i z β*evalC i z P=character i z α*(evalC i z (normDeriv (repMap φ)))^m at ee
  let W := character i z α / character i z β
  have we : W*(slope φ i z)^m = (-1:ℂ)^m*chartForm m (P.re.reflect m) (P.im.reflect (m-3)) i z := by
    rw [chartForm,←reflected_value m P hp hq z zn i,slope,mul_pow,div_pow,neg_eq_neg_one_mul z,mul_pow]
    dsimp [W]; field_simp [bn,rn]; linear_combination -ee
  have nr := congrArg norm we
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at nr
  have pow := congrArg (fun t : ℝ => t^(2/m:ℝ)) nr
  rw [Real.mul_rpow (norm_nonneg _) (pow_nonneg (norm_nonneg _) _),←Real.rpow_natCast_mul (norm_nonneg _),
    show (m:ℝ)*(2/m)=2 by
      have h' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
      field_simp] at pow
  rw [Real.rpow_two,mul_comm] at pow
  change ENNReal.ofReal (‖slope φ i z‖^2)*‖W‖ₑ^_=_
  simp only [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity : 0≤(2/m:ℝ)),
    ←ENNReal.ofReal_mul (sq_nonneg _),pow]

/-- Any mass presentation dominates the area of the two analytic sheets in the affine coordinate. -/
private theorem chart_mass (m : ℕ) (hm : 0< m) (η : K) (nz : η.coeff 0≠0) (P : RingU)
    (ep : η=emb P*thetaInf^m) (hp : P.re.natDegree≤ m) (hq : P.im=0 ∨ P.im.natDegree+3≤ m)
    (σ : ℚ →+* ℂ) (mass : HasUnitMass m A η σ) :
    (∑ i : Bool × Bool, ∫⁻ z in side i.1, ‖chartForm m (P.re.reflect m) (P.im.reflect (m-3)) i z‖ₑ^(2/m:ℝ))≤1 := by
  classical
  obtain ⟨φ,α,β,bn,er,ub⟩ := mass
  have pr := presentation m φ α β P ep er
  have rp (b : A) (hb : b≠0) : repMap b≠0 := by
    intro e; apply hb; apply Subtype.ext
    exact (on_A b).symm.trans ((congrArg emb e).trans (map_zero emb))
  have pn : P≠0 := by rintro rfl; simp [ep] at nz
  have nonD : normDeriv (repMap φ)≠0 := by
    intro e; rw [e,zero_pow hm.ne',mul_zero] at pr
    have r := congrArg emb pr
    rw [map_mul,map_zero] at r
    have nn (Q : RingU) (n : Q≠0) : emb Q≠0 := fun e => n (emb_inj (e.trans (map_zero emb).symm))
    exact (mul_ne_zero (nn _ (rp _ bn)) (nn _ pn)) r
  have an : (aa:A)≠0 := by
    intro e
    exact (HahnSeries.leadingCoeff_ne_zero.mp (generators_initial.1.2.trans_ne one_ne_zero)) (congrArg Subtype.val e)
  have dn : discPoly≠0 := by intro e; have r := disc_eval 0; rw [e,map_zero,disc0] at r; exact zero_ne_one r
  have db : {z : ℂ | delta z=0}.Finite := by
    have nz := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr dn
    simpa only [mem_ofPred_eq,IsRoot,eval_map,←aeval_def,disc_eval] using Polynomial.finite_setOfPred_isRoot nz
  let bad := ({0} : Set ℂ) ∪ {z | delta z=0} ∪ {z | ¬good (repMap aa) z} ∪
    {z | ¬good (repMap β) z} ∪ {z | ¬good (normDeriv (repMap φ)) z}
  have fin : bad.Finite := ((((finite_singleton _).union db).union (finite_bad _ (rp _ an))).union
    (finite_bad _ (rp _ bn))).union (finite_bad _ nonD)
  have ok {z : ℂ} (hz : z∉bad) : z≠0 ∧ delta z≠0 ∧ good (repMap aa) z ∧ good (repMap β) z ∧ good (normDeriv (repMap φ)) z := by
    simpa [bad,not_or,and_assoc] using hz
  let s := fun i : Bool × Bool => side i.1 \ bad
  have ms (i : Bool × Bool) : MeasurableSet (s i) := (measurable_side _).diff fin.measurableSet
  let W := fun χ : A →+* ℂ => ‖χ α/χ β‖ₑ^(2/m:ℝ)
  have rn (i : Bool × Bool) (z : ℂ) (n : delta z≠0) : root i.1 i.2 z≠0 := by
    intro e; apply n; rw [←root_sq i.1 i.2 z,e]; norm_num
  have bound := (sheet_family s character (fun χ => χ φ) W (fun χ => χ.comp (algebraMap ℚ A)=σ)
    (slope φ) ms (fun i z hz => by
      obtain ⟨z0,n,_,_,d⟩ := ok hz.2
      exact ⟨slope_derivative φ i z hz.1 n z0,mul_ne_zero (good_eval _ i z d) (div_ne_zero (neg_ne_zero.mpr z0) (rn _ _ n))⟩)
    (fun _ _ => Subsingleton.elim ..) (fun i j z t hz ht ec => char_injective i j z t hz.1 ht.1 (ok hz.2).1
      (ok hz.2).2.1 (ok hz.2).2.2.1 ec)).trans ub
  apply le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) bound
  have he : side i.1 =ᵐ[volume] s i := by
    filter_upwards [compl_mem_ae_iff.mpr (fin.measure_zero volume)] with z hz
    apply propext
    change z∈side i.1 ↔ z∈side i.1 ∧ z∉bad
    exact ⟨fun h => ⟨h,hz⟩,And.left⟩
  rw [Measure.restrict_congr_set he]
  apply setLIntegral_congr_fun (ms i)
  intro z hz; exact (chart_jac m hm φ α β P hp hq pr i z (ok hz.2).1 (rn _ _ (ok hz.2).2.1) (good_eval _ i z (ok hz.2).2.2.2.1)).symm

/-! ## The marked disk and the quadratic differential estimate -/

private def envelope (t : ℝ) := t^6+2*t^5+3*t^4+4*t^3+t^2+2*t

private theorem disc_envelope (z : ℂ) {R : ℝ} (hr : ‖z‖≤R) : ‖delta z-1‖≤envelope R := by
  have eq : delta z-1=z^6+2*z^5+3*z^4+4*z^3-z^2-2*z := by dsimp [delta,h]; ring
  rw [eq]; unfold envelope
  calc
    _ ≤ ‖z^6‖+‖2*z^5‖+‖3*z^4‖+‖4*z^3‖+‖z^2‖+‖2*z‖ := by
      grw [norm_sub_le,norm_sub_le,norm_add_le,norm_add_le,norm_add_le]
    _ ≤ _ := by simp only [norm_pow,norm_mul,Complex.norm_ofNat]; gcongr

private theorem disc_small (z : ℂ) (hz : ‖z‖≤1/3) : 0<(delta z).re := by
  have le := disc_envelope z hz
  norm_num [envelope] at le
  have re := (neg_le_abs (delta z-1).re).trans (Complex.abs_re_le_norm _)
  simp only [Complex.sub_re,Complex.one_re] at re
  linarith

private theorem disc_unit (z : ℂ) (hz : ‖z‖≤1) : ‖delta z‖≤14 := by
  have le := disc_envelope z hz
  norm_num [envelope] at le
  have tr := norm_add_le (delta z-1) 1
  rw [sub_add_cancel,norm_one] at tr
  linarith

private theorem value_zero (m : ℕ) (f g : ℚ[X]) :
    chartForm m f g (true,true) 0 = ((f.eval 0 : ℚ) : ℂ) := by
  have rr : root true true 0=1 := by simp [root,disc0,Complex.sqrt]
  have yy : ordinate (true,true) 0=0 := by simp [ordinate,rr,h]
  simp [chartForm,yy,rr,aeval_def,eval₂_at_zero,coeff_zero_eq_eval_zero]

private theorem coeff_norm (q : ℚ) (m : ℕ) : ‖(-1:ℚ)^m*q‖=‖(q:ℂ)‖ := by
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_ratCast]
  rw [←Real.norm_eq_abs,Rat.norm_cast_real]

/-- Every archive presentation of a nonzero marked section obeys the disk mass bound. -/
theorem mass_bound (m : ℕ) (hm : 0< m) (η : K) (reg : IsPluriform m A η)
    (nz : η.coeff 0≠0) (σ : ℚ →+* ℂ) (mass : HasUnitMass m A η σ) :
    ‖η.coeff 0‖ ^ (2/(m:ℝ)) ≤ 9/Real.pi := by
  classical
  obtain ⟨P,f,g,ep,hp,hq,rfl,rfl,_,ec⟩ := form_polynomials m reg
  let f := P.re.reflect m
  let g := P.im.reflect (m-3)
  let i : Bool × Bool := (true,true)
  let F := chartForm m f g i
  let B := ball (0:ℂ) (1/3:ℝ)
  have pn : P≠0 := by rintro rfl; simp [ep] at nz
  have eq0 : ‖F 0‖=‖η.coeff 0‖ := by rw [ec,coeff_norm]; exact congrArg norm (value_zero m f g)
  have n0 : F 0≠0 := norm_pos_iff.mp (eq0 ▸ norm_pos_iff.mpr nz)
  have small {z : ℂ} (hz : z∈closedBall (0:ℂ) (1/3:ℝ)) : 0<(delta z).re := disc_small z (by simpa using hz)
  have rn {z : ℂ} (hz : z∈closedBall (0:ℂ) (1/3:ℝ)) : root i.1 i.2 z≠0 := by
    intro e; have t := root_sq i.1 i.2 z; rw [e,zero_pow (by decide)] at t; have l := small hz; simp [←t] at l
  have inc : B⊆side i.1 := fun z hz => (small (ball_subset_closedBall hz)).le
  have anal : AnalyticOnNhd ℂ F (closedBall (0:ℂ) (1/3:ℝ)) := by
    intro z hz
    have n : delta z≠0 := fun e => by have w := small hz; simp [e] at w
    have ra := root_analytic i z (small hz).le n
    have fa := (analyticAt_id (𝕜:=ℂ) (z:=z)).aeval_polynomial f
    have ga := (analyticAt_id (𝕜:=ℂ) (z:=z)).aeval_polynomial g
    change AnalyticAt ℂ (fun t => (aeval t f+aeval t g*((root i.1 i.2 t-h t)/2))/(root i.1 i.2 t)^m) z
    unfold h
    fun_prop (disch := first | assumption | exact pow_ne_zero m (rn hz))
  let bad := ({0} : Set ℂ) ∪ {z | ¬good P z}
  have bfin : bad.Finite := (finite_singleton _).union (finite_bad P pn)
  have nn (z : ℂ) (hz : z∈B) (he : z∉bad) : F z≠0 := by
    have ok : z≠0 ∧ good P z := by simpa [bad,not_or] using he
    exact div_ne_zero ((reflected_value m P hp hq z ok.1 i).symm.trans_ne (mul_ne_zero (good_eval P i z ok.2) (pow_ne_zero m ok.1))) (pow_ne_zero _ (rn (ball_subset_closedBall hz)))
  have h := disk_mean (1/3) (2/m) (by norm_num) (by positivity) anal n0 bad bfin nn
  have bound := chart_mass m hm η nz P ep hp hq σ mass
  have le : (∫⁻ z in B, ‖F z‖ₑ^(2/m:ℝ))≤1 := (lintegral_mono_set inc).trans
    ((Finset.single_le_sum (f:=fun j : Bool × Bool => ∫⁻ z in side j.1, ‖chartForm m f g j z‖ₑ^(2/m:ℝ))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans bound)
  have hh := h.trans le
  rw [eq0,←ENNReal.ofReal_one] at hh
  have real := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hh
  apply (le_div_iff₀ Real.pi_pos).mpr
  linarith

private theorem finite_poly_zeros (f : ℚ[X]) (hn : f≠0) : {z : ℂ | aeval z f=0}.Finite := by
  have n := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hn
  simpa only [mem_ofPred_eq,IsRoot,eval_map,aeval_def] using Polynomial.finite_setOfPred_isRoot n

/-- The two sheets give the stronger comparison for quadratic differentials. -/
theorem mass_bound_two (η : K) (reg : IsPluriform 2 A η) (nz : η.coeff 0≠0)
    (σ : ℚ →+* ℂ) (mass : HasUnitMass 2 A η σ) : ‖η.coeff 0‖≤7/Real.pi := by
  classical
  obtain ⟨P,_,_,ep,hp,hq,rfl,rfl,_,ec⟩ := form_polynomials 2 reg
  have g0 : P.im=0 := hq.resolve_right (by omega)
  let f := P.re.reflect 2
  let F := fun z : ℂ => aeval z f
  let G := fun z : ℂ => ‖F z / delta z‖ₑ
  let B := ball (0:ℂ) (1:ℝ)
  have eq0 : ‖F 0‖=‖η.coeff 0‖ := by
    rw [ec,coeff_norm,← value_zero 2 f (0:ℚ[X])]
    simp [F,chartForm,root,disc0,Complex.sqrt]
  have n0 : F 0≠0 := norm_pos_iff.mp (eq0 ▸ norm_pos_iff.mpr nz)
  have fn : f≠0 := fun e => n0 (by simp [F,e])
  have ff := disk_mean (f:=F) 1 1 (by norm_num) (by norm_num) (fun z _ =>
    (analyticAt_id (𝕜:=ℂ) (z:=z)).aeval_polynomial f) n0 _ (finite_poly_zeros f fn) (fun _ _ h => h)
  have w := chart_mass 2 (by decide) η nz P ep hp hq σ mass
  have e (j : Bool × Bool) (z : ℂ) : ‖chartForm 2 (P.re.reflect 2) (P.im.reflect (2-3)) j z‖ₑ^(2/(2:ℕ):ℝ) = G z := by
    simp [chartForm,G,F,f,g0,root_sq]
  simp_rw [e] at w
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at w
  have split : (∫⁻ z in side true, G z)+(∫⁻ z in side false, G z)=∫⁻ z, G z := by
    have dis : Disjoint (side true) (side false) := disjoint_left.mpr fun z h k =>
      (not_lt_of_ge (show 0≤(delta z).re from h)) (show (delta z).re<0 from k)
    have un : side true ∪ side false=univ := by ext z; simp [side,le_or_gt]
    rw [←lintegral_union (measurable_side false) dis,un,Measure.restrict_univ]
  rw [add_add_add_comm,split] at w
  change (∫⁻ z, G z)+(∫⁻ z, G z)≤1 at w
  have aeN : ∀ᵐ z : ℂ, delta z≠0 := by
    have dn : discPoly≠0 := by intro e; have r := disc_eval 0; rw [e,map_zero,disc0] at r; exact zero_ne_one r
    change {z : ℂ | delta z=0}ᶜ ∈ ae volume
    simpa only [disc_eval] using compl_mem_ae_iff.mpr ((finite_poly_zeros discPoly dn).measure_zero volume)
  have comp : (∫⁻ z in B, ‖F z‖ₑ)≤14*∫⁻ z, G z := by
    rw [←lintegral_const_mul' _ _ (by norm_num : (14:ℝ≥0∞)≠⊤)]
    apply le_trans _ (setLIntegral_le_lintegral B _)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae aeN,ae_restrict_mem (measurableSet_ball (x:=(0:ℂ)) (ε:=1))] with z hn hz
    have dz := disc_unit z (by simpa using (ball_subset_closedBall hz))
    have q : ‖F z‖ ≤ 14*‖F z / delta z‖ := by
      rw [norm_div,mul_div_assoc',le_div_iff₀ (norm_pos_iff.mpr hn),mul_comm (14:ℝ)]
      exact mul_le_mul_of_nonneg_left dz (norm_nonneg _)
    simpa only [G,←ofReal_norm,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤14),ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal q
  have bd : (14:ℝ≥0∞)*(∫⁻ z, G z)≤7 := calc
    _ = 7*((∫⁻ z, G z)+(∫⁻ z, G z)) := by ring
    _ ≤ 7*1 := mul_le_mul_right w _
    _ = _ := mul_one _
  norm_num only [one_pow,mul_one,Real.rpow_one,ENNReal.rpow_one] at ff
  have ub := ff.trans (comp.trans bd)
  rw [eq0,←show ENNReal.ofReal 7=7 by norm_num] at ub
  have hh := (ENNReal.ofReal_le_ofReal_iff (by norm_num : 0≤(7:ℝ))).mp ub
  rwa [le_div_iff₀ Real.pi_pos,mul_comm]

/-- The all-degree sufficient bound in the archive's normalization. -/
theorem formsLe (m : ℕ) (hm : 0< m) : FormsLe m A ((m:ℝ)/2 * Real.log (9/Real.pi)) := by
  apply (forms_iff_mass m _).mpr
  intro η reg nz H
  have pos := norm_pos_iff.mpr nz
  have e := Real.log_le_log (Real.rpow_pos_of_pos pos _) (mass_bound m hm η reg nz _ H)
  rw [Real.log_rpow pos] at e
  have h' : (0:ℝ)< m := by exact_mod_cast hm
  rw [div_mul_eq_mul_div,div_le_iff₀ h'] at e
  linarith

theorem formsLe_one : FormsLe 1 A (Real.log (9/Real.pi)/2) := by
  convert formsLe 1 (by decide) using 1; norm_num; ring

theorem formsLe_two : FormsLe 2 A (Real.log (7/Real.pi)) := by
  apply (forms_iff_mass 2 _).mpr
  exact fun η reg nz H => Real.log_le_log (norm_pos_iff.mpr nz) (mass_bound_two η reg nz _ H)

/-- The recorded germ lies over the stated rational mark, with the original parameter. -/
theorem marked_coordinates : x=HahnSeries.single 1 1 ∧ y.coeff 0=0 ∧ theta.coeff 0=1 := by
  refine ⟨rfl,?_,theta_at_mark⟩
  rw [y_ps,PowerSeries.coeff_coe]; simp [ps_zero]

/-- The three pole generators and the original plane coordinates generate the same field. -/
theorem curve_field_eq : Subfield.closure (A : Set K)=Subfield.closure ({x,y} : Set K) := by
  let G := Subfield.closure ({x,y} : Set K)
  have hx : x∈G := Subfield.subset_closure (by simp)
  have hy : y∈G := Subfield.subset_closure (by simp)
  have hu : u∈G := u_eq ▸ G.inv_mem hx
  have ha : a∈G := G.add_mem (G.mul_mem (G.add_mem hy G.one_mem) (G.pow_mem hu 3)) G.one_mem
  have hb : b∈G := G.mul_mem ha hu
  have hc : c∈G := G.mul_mem (G.add_mem hb G.one_mem) hu
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    have ar (q : ℚ) : L q∈G := by
      have he : L q=(q:K) := by simpa only [Rat.cast_id] using (map_ratCast L q)
      rw [he]; exact SubfieldClass.ratCast_mem G q
    let B : Subalgebra ℚ K := {G.toSubring with algebraMap_mem' := ar}
    change A≤B
    rw [generators]; apply Algebra.adjoin_le
    intro t ht; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  · apply Subfield.closure_le.mpr
    intro t ht; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact chart_in_field.1
    · exact chart_in_field.2.1

/-- The first nonzero homogeneous term of the translated equation in characteristic 277. -/
theorem node_expansion {R : Type} [CommRing R] (hp : (277:R)=0) (t r s : R) :
    chart277 (22+t*r) (101+t*s) =
      t^2*(s^2+112*r*s+120*r^2)+t^3*(67*r^2*s+101*r^3)+t^4*r^3*s := by
  unfold chart277
  linear_combination (4106+546*t*r+41*t*s+24*t^2*r^2+5*t^2*r*s)*hp

set_option maxRecDepth 8192 in
/-- The tangent cone at the special point has no projective direction over the residue field. -/
theorem nonsplit_node (r s : ZMod 277) (e : s^2+112*r*s+120*r^2=0) : r=0 ∧ s=0 := by
  let _ : Fact (Nat.Prime 277) := ⟨by norm_num⟩
  have noSlope (w : ZMod 277) : w^2+112*w+120≠0 := by
    intro e
    let d := 2*w+112
    have sq : d^2=153 := by
      have c : (11911:ZMod 277)=0 := by decide
      dsimp [d]; linear_combination 4*e+c
    have dn : d≠0 := by intro z; rw [z,zero_pow (by decide)] at sq; exact (by decide : (0:ZMod 277)≠153) sq
    have ff := ZMod.pow_card_sub_one_eq_one dn
    rw [show 277-1=2*138 by decide,pow_mul,sq] at ff
    exact (by decide : (153:ZMod 277)^138≠1) ff
  rcases eq_or_ne r 0 with h|h
  · subst r; exact ⟨rfl,by simpa using e⟩
  · exact (noSlope (s/r) (by field_simp [h]; linear_combination e)).elim

/-! ## Finiteness of the trigonal presentation -/

private theorem rational_integrable (P Q : ℂ[X]) (s : ℝ) (d : ℕ) (hs : 0<s) (hs' : s<2)
    (hd : 2<(d:ℝ)*s) (deg : (P*X^d).degree≤Q.degree)
    (simple : ∀ z : ℂ, Q.eval z=0 → Q.derivative.eval z≠0) :
    Integrable (fun z : ℂ => ‖P.eval z/Q.eval z‖^s) := by
  let f := fun z : ℂ => ‖P.eval z/Q.eval z‖^s
  have meas : AEStronglyMeasurable f volume := ((P.continuous.measurable.div Q.continuous.measurable).norm.pow_const s).aestronglyMeasurable
  have loc : LocallyIntegrable f volume := by
    intro z
    by_cases hz : Q.eval z=0
    · obtain ⟨q,eq⟩ := dvd_iff_isRoot.mpr hz
      have qn : q.eval z≠0 := by
        have e := simple z hz
        rw [eq,Polynomial.derivative_mul] at e
        simpa using e
      have loc₀ : IntegrableAtFilter (fun w : ℂ => ‖w‖^(-s)) (𝓝 0) volume := by
        refine ⟨ball 0 1,ball_mem_nhds _ zero_lt_one,integrableOn_ball_of_norm_le_rpow (C:=1) (α:=s)
          (by norm_num) (by simpa using hs') (.of_forall fun w => ?_) ((measurable_id.norm.pow_const (-s)).aestronglyMeasurable)⟩
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]
      let e := Homeomorph.addRight (-z)
      have ref : IntegrableAtFilter (fun w : ℂ => ‖w-z‖^(-s)) (𝓝 z) volume := by
        apply (e.measurableEmbedding.integrableAtFilter_map_iff (f:=fun w : ℂ => ‖w‖^(-s))).mp
        rw [e.map_nhds_eq,show e z=0 from add_neg_cancel z]
        change IntegrableAtFilter _ _ (Measure.map (fun w : ℂ => w+(-z)) volume)
        rw [map_add_right_eq_self]; exact loc₀
      let c := fun w : ℂ => ‖P.eval w/q.eval w‖^s
      have cont : ContinuousAt c z := by dsimp [c]; fun_prop (disch := first | exact qn | positivity)
      apply Asymptotics.IsBigO.integrableAtFilter (g:=fun w : ℂ => ‖w-z‖^(-s)) _ meas.stronglyMeasurableAtFilter ref
      apply Asymptotics.IsBigO.of_bound (c z+1)
      filter_upwards [cont.eventually_lt_const (by linarith : c z<c z+1)] with w hw
      have point : f w = c w * ‖w-z‖^(-s) := by
        dsimp [f,c]
        rw [eq,eval_mul,eval_sub,eval_X,eval_C,show P.eval w/((w-z)*q.eval w)=(P.eval w/q.eval w)*(w-z)⁻¹ by
          rw [div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv,mul_assoc],norm_mul,norm_inv,
          Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)),Real.inv_rpow (norm_nonneg _),Real.rpow_neg (norm_nonneg _)]
      rw [Real.norm_of_nonneg (by dsimp [f]; positivity),Real.norm_of_nonneg (by positivity),point]
      exact mul_le_mul_of_nonneg_right hw.le (by positivity)
    · have cont : ContinuousAt f z := by dsimp [f]; fun_prop (disch := first | exact hz | positivity)
      exact cont.tendsto.integrableAtFilter meas.stronglyMeasurableAtFilter (volume.finiteAt_nhds _)
  let G := fun w : ℂ => (1+‖w‖)^(-((d:ℝ)*s))
  apply loc.integrable_of_isBigO_cocompact (g:=G) _ ((integrable_one_add_norm (μ:=volume) (by simpa using hd)).integrableAtFilter _)
  have b := Polynomial.isBigO_cobounded_of_degree_le deg
  rw [Metric.cobounded_eq_cocompact] at b
  obtain ⟨C,bC⟩ := b.bound
  let M := (|C|+1)*2^d
  apply Asymptotics.IsBigO.of_bound (M^s)
  filter_upwards [bC,tendsto_norm_cocompact_atTop (Ici_mem_atTop (1:ℝ))] with w hw h1
  change 1≤‖w‖ at h1
  have scale : ‖P.eval w/Q.eval w‖*(1+‖w‖)^d≤M := by
    rw [norm_div]; by_cases z : Q.eval w=0
    · simp [z,M]; positivity
    have pos := norm_pos_iff.mpr z
    rw [div_mul_eq_mul_div,div_le_iff₀ pos]
    simp only [eval_mul,eval_pow,eval_X,norm_mul,norm_pow] at hw
    calc
      _ ≤ ‖P.eval w‖*(2*‖w‖)^d := by gcongr; linarith
      _ = (‖P.eval w‖*‖w‖^d)*2^d := by ring
      _ ≤ (C*‖Q.eval w‖)*2^d := by gcongr
      _ ≤ M*‖Q.eval w‖ := by dsimp [M]; nlinarith [mul_nonneg (show 0≤|C|+1-C by linarith [le_abs_self C]) (mul_nonneg (norm_nonneg (Q.eval w)) (by positivity : 0≤(2:ℝ)^d))]
  have h' := Real.rpow_le_rpow (by positivity : 0≤‖P.eval w/Q.eval w‖*(1+‖w‖)^d) scale hs.le
  rw [Real.mul_rpow (norm_nonneg _) (by positivity),←Real.rpow_natCast_mul (by positivity)] at h'
  change ‖‖P.eval w/Q.eval w‖^s‖≤M^s*‖(1+‖w‖)^(-((d:ℝ)*s))‖
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),Real.rpow_neg (by positivity),
    ←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact h'

private def quartic {R : Type} [CommRing R] (t : R) := 27*t^4+22*t^3-31*t^2+10*t-1
private def coeffA (t : ℂ) := (3*t-1)/quartic t
private def coeffB (t : ℂ) := t/((t-1)*quartic t)

private theorem coeff_integrals :
    Integrable (fun t : ℂ => ‖coeffA t‖) ∧ Integrable (fun t : ℂ => ‖coeffB t‖^(2/3:ℝ)) := by
  let Q := quartic (X:ℂ[X])
  have q (t : ℂ) : Q.eval t=quartic t := by simp [Q,quartic]
  have der (t : ℂ) : Q.derivative.eval t=108*t^3+66*t^2-62*t+10 := by
    dsimp [Q,quartic]; simp [Polynomial.derivative_pow]; ring
  have sn (t : ℂ) (ht : Q.eval t=0) : Q.derivative.eval t≠0 := by
    rw [q] at ht; dsimp [quartic] at ht; rw [der]; intro e
    have h : (2216:ℂ)=0 := by linear_combination (-587628*t^2 - 444426*t + 284014)*ht+(146907*t^3 + 141032*t^2 - 150994*t + 28623)*e
    norm_num at h
  have qd : (4:WithBot ℕ)≤Q.degree := le_degree_of_ne_zero (by
    dsimp [Q,quartic]; norm_num [Polynomial.coeff_mul_X_pow,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_one])
  have dega : (((3*X-1)*X^3 : ℂ[X]).degree≤Q.degree) := by
    exact (show ((3*X-1)*X^3 : ℂ[X]).degree≤4 by compute_degree!).trans qd
  have degb : ((X*X^4 : ℂ[X]).degree≤((X-1)*Q).degree) := by
    rw [degree_mul (p:=X-1) (q:=Q)]; have d1 : (X-1 : ℂ[X]).degree=1 := by compute_degree!
    rw [d1]; exact (show (X*X^4 : ℂ[X]).degree≤1+4 by compute_degree!).trans (add_le_add_right qd 1)
  have ha := rational_integrable (3*X-1) Q 1 3 (by norm_num) (by norm_num) (by norm_num) dega sn
  have hb := rational_integrable X ((X-1)*Q) (2/3) 4 (by norm_num) (by norm_num) (by norm_num) degb (by
    intro z he
    simp only [eval_mul,eval_sub,eval_X,eval_one,mul_eq_zero] at he
    rw [Polynomial.derivative_mul]
    rcases he with ez|ez
    · have := sub_eq_zero.mp ez; subst z; norm_num [q,quartic]
    · have n : z-1≠0 := by intro e; have := sub_eq_zero.mp e; subst z; norm_num [q,quartic] at ez
      simpa [ez] using mul_ne_zero n (sn z ez))
  exact ⟨by simpa [coeffA,q] using ha,by simpa [coeffB,q] using hb⟩

private def trig {R : Type} [CommRing R] (t b : R) := b^3-(t-1)*b^2-t*(t-1)*b-(t-1)*t^3
private def jac {R : Type} [CommRing R] (t b : R) := 3*b^2-2*(t-1)*b-t*(t-1)
private def betaA := jac aa bb

private theorem trig_rel : trig aa bb=0 := by
  apply Subtype.ext
  change trig a b=0
  dsimp [trig,b]; linear_combination a^2*at_infinity

private theorem beta_ne : betaA≠0 := by
  let j := atPoint (0:ℚ) (-1) (-2) (by norm_num [relations])
  have on (P : Triple) : j (value aa bb cc P)= value 0 (-1) (-2) P := by
    rw [←subtype_value]; exact atPoint_value ..
  have ea := on (X,0,0); have eb := on (0,1,0)
  simp [value] at ea eb
  intro e
  have zz := congrArg j e
  simp only [betaA,jac,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero,ea,eb] at zz
  norm_num at zz

private theorem trig_presentation : betaA.val*theta = -bb.val*D aa.val := by
  change jac a b*theta = -b*formalD a
  have e := Da
  dsimp [J] at e; dsimp [jac,b]; linear_combination a*e

private theorem resolvent (t b : ℂ) (e : trig t b=0) (h₀ : t≠0) (h₁ : t-1≠0) (hQ : quartic t≠0) :
    (b/jac t b)^3 = coeffA t*(b/jac t b)+coeffB t := by
  have id : (t-1)*quartic t*b^3-(t-1)*(3*t-1)*b*(jac t b)^2-t*(jac t b)^3=0 := by
    dsimp [trig,jac,quartic] at *
    linear_combination (-27*b^3*t + 9*b^2*t - 9*b^2 - 3*b*t^2 + 6*b*t - 3*b - t^3 + 2*t^2 - t)*e
  have hn : jac t b≠0 := by
    intro z; rw [z,zero_pow (by decide),zero_pow (by decide)] at id
    have b0 : b=0 := by simp [h₁,hQ] at id; exact id
    rw [b0] at e; simp [trig,h₁,h₀] at e
  dsimp [coeffA,coeffB]; field_simp [hn,hQ,h₁]; linear_combination id

private def density (t : ℂ) : ℝ := 2*‖coeffA t‖+2^(2/3:ℝ)*‖coeffB t‖^(2/3:ℝ)
private theorem density_nonneg (t : ℂ) : 0≤density t := by dsimp [density]; positivity
private theorem root_bound (t w : ℂ) (e : w^3=coeffA t*w+coeffB t) : ‖w‖^2≤density t := by
  have le := norm_add_le (coeffA t*w) (coeffB t)
  rw [←e,norm_pow,norm_mul] at le
  rcases le_total (‖w‖^2) (2*‖coeffA t‖) with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have n : ‖w‖^3≤2*‖coeffB t‖ := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (norm_nonneg w)]
  have r := Real.rpow_le_rpow (by positivity) n (by norm_num : 0≤(2/3:ℝ))
  rw [←Real.rpow_natCast_mul (norm_nonneg _),show ((3:ℕ):ℝ)*(2/3)=2 by norm_num,Real.rpow_two,
    Real.mul_rpow (by norm_num) (norm_nonneg _)] at r
  exact r.trans (le_add_of_nonneg_left (by positivity))

private abbrev Fiber (σ : ℚ →+* ℂ) (t : ℂ) := {χ : A →+* ℂ // χ.comp (algebraMap ℚ A)=σ ∧ χ aa=t}

private theorem fiber_count (σ : ℚ →+* ℂ) (t : ℂ) (hn : t≠0) :
    Nonempty (Fiber σ t ↪ Fin 3) := by
  classical
  let P : ℂ[X] := trig (C t) X
  have mon : P.natDegree=3 := by dsimp [P,trig]; compute_degree!
  have pn : P≠0 := by intro r; simp [r] at mon
  have tr (χ : Fiber σ t) : P.eval (χ.val bb)=0 := by
    have e := congrArg χ.val trig_rel
    simpa only [P,trig,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_one,map_sub,map_mul,map_pow,map_one,map_zero,χ.property.2] using e
  let Y := {z : ℂ // z∈P.roots.toFinset}
  let j (χ : Fiber σ t) : Y := ⟨χ.val bb,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots pn).mpr (tr χ))⟩
  have inj : Function.Injective j := by
    intro χ ψ he
    have eb : χ.val bb=ψ.val bb := congrArg Subtype.val he
    have ey (r : Fiber σ t) : t*r.val cc=(r.val bb)^2+r.val bb := by
      have eq : aa*cc=bb^2+bb := Subtype.ext (by change a*c=b^2+b; linear_combination -products.1)
      simpa only [map_mul,map_add,map_pow,r.property.2] using congrArg r.val eq
    have ec := mul_left_cancel₀ hn ((ey χ).trans ((by rw [eb] : (χ.val bb)^2+χ.val bb=(ψ.val bb)^2+ψ.val bb).trans (ey ψ).symm))
    let asAlg (r : Fiber σ t) : A →ₐ[ℚ] ℂ := {r.val with commutes' q := RingHom.congr_fun (Subsingleton.elim (r.val.comp (algebraMap ℚ A)) (algebraMap ℚ ℂ)) q}
    apply Subtype.ext; apply RingHom.ext; intro b
    have v : b=value aa bb cc (coordinates b) := Subtype.ext ((coordinates_spec b).symm.trans (map_value A.val aa bb cc (coordinates b)).symm)
    change asAlg χ b=asAlg ψ b
    rw [v,map_value,map_value]
    change value (χ.val aa) (χ.val bb) (χ.val cc) _=value (ψ.val aa) (ψ.val bb) (ψ.val cc) _
    rw [χ.property.2,ψ.property.2,eb,ec]
  let e : Fiber σ t ↪ Y := ⟨j,inj⟩
  have card : Fintype.card Y≤3 := by
    change Fintype.card {z // z∈P.roots.toFinset}≤3
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (P.card_roots'.trans mon.le)
  exact ⟨(e.trans (Fintype.equivFin Y).toEmbedding).trans (Fin.castLEEmb card)⟩

private theorem finite_mass_majorant (σ : ℚ →+* ℂ) :
    (∫⁻ t, ∑' χ : Fiber σ t, ‖χ.val bb/χ.val betaA‖ₑ^2) ≤ ENNReal.ofReal (∫ t : ℂ, 3*density t) := by
  classical
  have integ : Integrable (fun t : ℂ => 3*density t) :=
    ((coeff_integrals.1.const_mul 2).add (coeff_integrals.2.const_mul _)).const_mul 3
  rw [ofReal_integral_eq_lintegral_ofReal integ (.of_forall fun t => mul_nonneg (by norm_num) (density_nonneg t))]
  have nz : quartic (X:ℂ[X])≠0 := by intro e; have h := congrArg (Polynomial.eval (0:ℂ)) e; norm_num [quartic] at h
  have aeQ : ∀ᵐ t : ℂ, quartic t≠0 := by
    change {z : ℂ | quartic z=0}ᶜ ∈ ae volume
    have h := compl_mem_ae_iff.mpr ((Polynomial.finite_setOfPred_isRoot nz).measure_zero volume)
    simpa only [mem_ofPred_eq,IsRoot,quartic,eval_add,eval_sub,eval_mul,eval_ofNat,eval_pow,eval_X,eval_one] using h
  apply lintegral_mono_ae
  have exc (p : ℂ) : ∀ᵐ t : ℂ, t≠p := compl_mem_ae_iff.mpr (measure_singleton p)
  filter_upwards [aeQ,exc 0,exc 1] with t hQ h0 h1
  obtain ⟨j⟩ := fiber_count σ t h0
  calc
    _ ≤ ∑' _χ : Fiber σ t, ENNReal.ofReal (density t) := by
      apply ENNReal.tsum_le_tsum; intro χ
      have e := congrArg χ.val trig_rel
      have y : trig t (χ.val bb)=0 := by simpa only [trig,map_mul,map_sub,map_pow,map_one,map_zero,χ.property.2] using e
      have eq : χ.val betaA=jac t (χ.val bb) := by simp only [betaA,jac,map_mul,map_sub,map_pow,map_one,map_ofNat,χ.property.2]
      rw [eq,←ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]; exact ENNReal.ofReal_le_ofReal (root_bound _ _ (resolvent _ _ y h0 (sub_ne_zero.mpr h1) hQ))
    _ ≤ ∑' _i : Fin 3, ENNReal.ofReal (density t) := ENNReal.tsum_comp_le_tsum_of_injective j.injective (fun _ => ENNReal.ofReal (density t))
    _ = _ := by simp [tsum_fintype,ENNReal.ofReal_mul (by norm_num : 0≤(3:ℝ))]

/-- A single nonzero rational scaling gives an archive unit-mass section in every positive degree. -/
theorem positive_mass_family : ∃ n : ℕ, 0<n ∧ ∀ m : ℕ, 0< m → ∀ σ : ℚ →+* ℂ,
    HasUnitMass m A ((L (n:ℚ)⁻¹*theta)^m) σ := by
  classical
  let M : ℝ := ∫ t : ℂ, 3*density t
  obtain ⟨k,hk⟩ := exists_nat_gt (max M 1)
  have kr : 1<(k:ℝ) := (le_max_right _ _).trans_lt hk
  have kk : 0<k := by exact_mod_cast (zero_lt_one.trans kr)
  refine ⟨k,kk,?_⟩
  intro m hm σ
  let q := (k:ℚ)⁻¹
  let α : A := -(algebraMap ℚ A q)*bb
  have base : HasUnitMass 1 A (L q*theta) σ := by
    refine ⟨aa,α,betaA,beta_ne,?_,?_⟩
    · change betaA.val*(L q*theta)=(-L q*b)*D a^1
      rw [pow_one]; linear_combination L q*trig_presentation
    · have eval (χ : A →+* ℂ) : χ α= -(q:ℂ)*χ bb := by
        change χ (-(algebraMap ℚ A q)*bb)=_; rw [map_mul,map_neg]
        have e := RingHom.congr_fun (Subsingleton.elim (χ.comp (algebraMap ℚ A)) (algebraMap ℚ ℂ)) q
        rw [show χ (algebraMap ℚ A q)=(q:ℂ) from e]
      have row (t : ℂ) (χ : Fiber σ t) : ‖χ.val α/χ.val betaA‖ₑ^(2/(1:ℕ):ℝ) =
          ‖(q:ℂ)‖ₑ^2 * ‖χ.val bb/χ.val betaA‖ₑ^2 := by
        rw [eval,mul_div_assoc,enorm_mul,enorm_neg]; norm_num [mul_pow]
      change (∫⁻ t, ∑' χ : Fiber σ t, ‖χ.val α / χ.val betaA‖ₑ^(2/(1:ℕ):ℝ))≤1
      simp_rw [row,ENNReal.tsum_mul_left]
      rw [lintegral_const_mul' _ _ (by finiteness)]
      refine (mul_le_mul_right (finite_mass_majorant σ) _).trans ?_
      have normq : ‖(q:ℂ)‖=(k:ℝ)⁻¹ := by simp [q]
      rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _),normq,←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      change (k:ℝ)⁻¹^2*M≤1
      rw [inv_pow,inv_mul_le_iff₀ (by positivity : 0<(k:ℝ)^2),mul_one]
      exact (le_max_left M 1).trans (hk.le.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr kr.le) (show (0:ℝ)≤k by positivity)]))
  obtain ⟨φ,α,β,n,e,mass⟩ := base
  refine ⟨φ,α^m,β^m,pow_ne_zero _ n,?_,?_⟩
  · simpa [q,mul_pow] using congrArg (fun z : K => z^m) e
  · have pw (z : ℂ) : ‖z^m‖ₑ^(2/m:ℝ)=‖z‖ₑ^(2/(1:ℕ):ℝ) := by
      rw [enorm_pow,←ENNReal.rpow_natCast_mul]
      congr 1; have ne : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
      push_cast; field_simp
    simp_rw [map_pow,← div_pow,pw]; exact mass

/-- The hypotheses of the archive inequality have a simultaneous family in every positive degree. -/
theorem local_family : ∃ n : ℕ, 0<n ∧ ∀ m : ℕ, 0< m →
    (IsPluriform m A ((L (n:ℚ)⁻¹*theta)^m) ∧ ((L (n:ℚ)⁻¹*theta)^m).coeff 0≠0 ∧
      ∀ σ : ℚ →+* ℂ, HasUnitMass m A ((L (n:ℚ)⁻¹*theta)^m) σ) ∧
    (IsPluriform m A (theta^m) ∧ (theta^m).coeff 0=1 ∧ ∀ v : FinitePlace ℚ, IsIntegralForm m A (theta^m) v.1) := by
  obtain ⟨n,nn,h⟩ := positive_mass_family
  refine ⟨n,nn,fun m hm => ⟨⟨?_,?_,h m hm⟩,canonical_pluriform m,canonical_at_mark m,?_⟩⟩
  · rw [mul_pow,←map_pow]; exact scalar_pluriform _ _
  · rw [mul_pow,←map_pow,scaled_coeff,canonical_at_mark,mul_one]
    exact pow_ne_zero m (inv_ne_zero (by exact_mod_cast nn.ne'))
  · intro v; simpa only [map_one,one_mul] using scalar_integral v.1 m 1 (le_of_eq (map_one v.1))

/-- The degree-one mass predicate excludes twice the marked canonical differential. -/
theorem twice_theta_excluded (σ : ℚ →+* ℂ) : ¬HasUnitMass 1 A (L 2*theta) σ := by
  intro H
  have r : IsPluriform 1 A (L 2*theta) := by simpa only [pow_one] using scalar_pluriform 2 1
  have z : (L 2*theta).coeff 0=2 := by rw [scaled_coeff,theta_at_mark,mul_one]
  have le := mass_bound 1 (by decide) _ r (z.trans_ne (by norm_num)) σ H
  rw [z,←Rat.norm_cast_real,Real.norm_eq_abs] at le; norm_num at le
  have b := (le_div_iff₀ Real.pi_pos).mp le
  linarith [Real.pi_gt_three]

/-- In degree two the improved constant excludes three times the canonical square. -/
theorem triple_square_excluded (σ : ℚ →+* ℂ) : ¬HasUnitMass 2 A (L 3*theta^2) σ := by
  intro H
  have z : (L 3*theta^2).coeff 0=3 := by rw [scaled_coeff,canonical_at_mark,mul_one]
  have le := mass_bound_two _ (scalar_pluriform 3 2) (z.trans_ne (by norm_num)) σ H
  rw [z,←Rat.norm_cast_real,Real.norm_eq_abs] at le; norm_num at le
  have b := (le_div_iff₀ Real.pi_pos).mp le
  linarith [Real.pi_gt_three]

/-! ## A rational archimedean disc for all five pole orders -/

private abbrev rad : ℝ := 1/8
private def truncNorm (n : ℕ) (f : PowerSeries ℚ) : ℝ :=
  ∑ j ∈ Finset.range n, ‖PowerSeries.coeff j f‖ * rad^j
private theorem trunc_nonneg (n : ℕ) (f : PowerSeries ℚ) : 0≤truncNorm n f :=
  Finset.sum_nonneg fun _ _ => by positivity
private theorem trunc_add (n : ℕ) (f g : PowerSeries ℚ) :
    truncNorm n (f+g)≤truncNorm n f+truncNorm n g := by
  dsimp [truncNorm]; rw [←Finset.sum_add_distrib]; apply Finset.sum_le_sum
  intro i _; rw [map_add,←add_mul]; gcongr; exact norm_add_le ..
private theorem trunc_neg (n : ℕ) (f : PowerSeries ℚ) : truncNorm n (-f)=truncNorm n f := by simp [truncNorm]
private theorem trunc_sub (n : ℕ) (f g : PowerSeries ℚ) :
    truncNorm n (f-g)≤truncNorm n f+truncNorm n g := by
  rw [sub_eq_add_neg,←trunc_neg n g]; exact trunc_add ..
private theorem trunc_one (n : ℕ) : truncNorm n 1≤1 := by
  cases n <;> simp [truncNorm,PowerSeries.coeff_one,Finset.sum_range_succ']
private theorem trunc_Xpow (n k : ℕ) : truncNorm n ((PowerSeries.X : PowerSeries ℚ)^k)≤rad^k := by
  simp only [truncNorm,PowerSeries.coeff_X_pow,apply_ite norm,norm_one,norm_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · positivity
private theorem trunc_Xmul (n : ℕ) (f : PowerSeries ℚ) :
    truncNorm (n+1) (PowerSeries.X*f)=rad*truncNorm n f := by
  simp only [truncNorm,Finset.sum_range_succ',PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul,PowerSeries.constantCoeff_X,zero_mul,norm_zero,zero_mul,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring

private theorem trunc_mul (n : ℕ) (f g : PowerSeries ℚ) :
    truncNorm n (f*g)≤truncNorm n f*truncNorm n g := by
  classical
  let R := Finset.range n
  let w (p : ℕ × ℕ) := (‖PowerSeries.coeff p.1 f‖*rad^p.1)*(‖PowerSeries.coeff p.2 g‖*rad^p.2)
  have inner (j : ℕ) : ‖PowerSeries.coeff j (f*g)‖*rad^j≤∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, w p := by
    rw [PowerSeries.coeff_mul]
    calc
      _ ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, ‖PowerSeries.coeff p.1 f*PowerSeries.coeff p.2 g‖)*rad^j :=
        mul_le_mul_of_nonneg_right (norm_sum_le ..) (by positivity)
      _ = _ := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p hp
        rw [norm_mul,←Finset.HasAntidiagonal.mem_antidiagonal.mp hp,pow_add]; dsimp [w]; ring
  have ds : (R : Set ℕ).PairwiseDisjoint (fun j => Finset.HasAntidiagonal.antidiagonal j) := by
    intro j _ k _ hk; exact Finset.disjoint_left.mpr fun p hj h => hk ((Finset.HasAntidiagonal.mem_antidiagonal.mp hj).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.mp h))
  have sub : R.biUnion (fun j => Finset.HasAntidiagonal.antidiagonal j) ⊆ R ×ˢ R := by
    intro p hp
    obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hp; obtain e := Finset.HasAntidiagonal.mem_antidiagonal.mp h
    have h' := Finset.mem_range.mp hj
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  calc
    _ ≤ ∑ j ∈ R, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, w p := Finset.sum_le_sum fun j _ => inner j
    _ = _ := (Finset.sum_biUnion ds).symm
    _ ≤ ∑ p ∈ R ×ˢ R, w p := Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by dsimp [w]; positivity)
    _ = truncNorm n f*truncNorm n g := by
      rw [Finset.sum_product]; dsimp only [truncNorm,w,R]; rw [Finset.sum_mul_sum]

private theorem branch_U : ∃ U : PowerSeries ℚ, PowerSeries.constantCoeff U=1 ∧ ps= -PowerSeries.X*U ∧
    U=1+PowerSeries.X*(U^2-(PowerSeries.X^2+PowerSeries.X+1)*U+1) := by
  let T : PowerSeries ℚ := PowerSeries.X
  let Z : Polynomial (PowerSeries ℚ) := Polynomial.X
  obtain ⟨U,h₀,e⟩ := implicit_series (Z^2-Polynomial.C (T^2+T+1)*Z+1)
  simp only [Z,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_one] at e
  have eq : ps= -T*U := by
    have ee := congrArg (PowerSeries.map (Int.castRingHom ℚ)) Yint_spec.2
    change _= (PowerSeries.map (Int.castRingHom ℚ)) 0 at ee
    simp only [map_add,map_pow,map_mul,map_one,map_zero,PowerSeries.map_X] at ee
    change ps^2+(T^3+T^2+T+1)*ps+T^2+T=0 at ee
    have j : (ps-(-T*U))*(ps+(-T*U)+(T^3+T^2+T+1))=0 := by linear_combination ee+T*e
    have nz : ps+(-T*U)+(T^3+T^2+T+1)≠0 := by
      intro hn; have jj := congrArg PowerSeries.constantCoeff hn; simp [T,ps_zero] at jj
    exact sub_eq_zero.mp ((mul_eq_zero.mp j).resolve_right nz)
  exact ⟨U,h₀,eq,e⟩

private theorem ps_small : ∀ n, truncNorm n ps≤1/4 := by
  let T : PowerSeries ℚ := PowerSeries.X
  obtain ⟨U,_,eq,e⟩ := branch_U
  change U=1+PowerSeries.X*(U^2-(T^2+T+1)*U+1) at e
  have factor (n : ℕ) : truncNorm n (T^2+T+1)≤3/2 := by
    have h1 : truncNorm n T≤rad :=  by simpa [T] using trunc_Xpow n 1
    exact (trunc_add n _ _).trans (by have := trunc_Xpow n 2; dsimp [rad] at *; linarith [trunc_add n (T^2) T,trunc_one n])
  have ub : ∀ n, truncNorm n U≤2 := by
    intro n; induction n with
    | zero => simp [truncNorm]
    | succ n ih =>
      nth_rw 1 [e]
      apply (trunc_add _ _ _).trans
      rw [trunc_Xmul]
      have u2 : truncNorm n (U^2) ≤ 4 := by rw [sq]; exact (trunc_mul ..).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ih) (add_nonneg (trunc_nonneg n U) (by norm_num : 0≤(2:ℝ)))])
      have prod : truncNorm n ((T^2+T+1)*U)≤3 := (trunc_mul ..).trans (by nlinarith [mul_le_mul (factor n) ih (trunc_nonneg n U) (by norm_num : 0≤(3/2:ℝ))])
      dsimp [rad]; linarith [trunc_one (n+1),trunc_add n (U^2-(T^2+T+1)*U) 1,trunc_sub n (U^2) ((T^2+T+1)*U),trunc_one n]
  intro n; rw [eq,neg_mul,trunc_neg]
  cases n with
  | zero => simp [truncNorm]
  | succ n => rw [trunc_Xmul]; dsimp [rad]; linarith [ub n]

private theorem core_norm (n : ℕ) : truncNorm n corePS≤4/3 ∧ truncNorm n (corePS+PowerSeries.X^4)≤2 := by
  have h : truncNorm n corePS≤4/3 := (trunc_add ..).trans (by have := trunc_Xpow n 3; dsimp [rad] at this; linarith [trunc_add n ps 1,ps_small n,trunc_one n])
  exact ⟨h,(trunc_add ..).trans (by have := trunc_Xpow n 4; dsimp [rad] at this; linarith)⟩

private theorem shifted_mul (k j : ℕ) (f g : PowerSeries ℚ) :
    shifted k f*shifted j g=shifted (k+j) (f*g) := by
  dsimp only [shifted]
  rw [map_mul,mul_mul_mul_comm,mon_mul]; push_cast; ring_nf


section
variable {F : Type} [Field F]
private theorem order_of_first {f : F⸨X⸩} {i : ℤ} (hi : f.coeff i ≠ 0)
    (h : ∀ j < i, f.coeff j = 0) : f.order = i := by
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hi)
  by_contra! hlt
  have hz := h _ hlt
  rw [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq_zero] at hz
  simp [hz] at hi

private def twistSeries {S : Type} [Field S] [Algebra F S] (μ : S) (_hμ : μ ≠ 0)
    (f : F⸨X⸩) : S⸨X⸩ where
  coeff i := μ^i * algebraMap F S (f.coeff i)
  isPWO_support' := f.isPWO_support.mono fun i hi => by
    exact fun he => hi (by simp [he])

private theorem twist_support {S : Type} [Field S] [Algebra F S] (μ : S) (hμ : μ ≠ 0)
    (f : F⸨X⸩) : (twistSeries μ hμ f).support = f.support := by
  ext i
  simp [HahnSeries.mem_support, twistSeries, zpow_ne_zero i hμ]

private def chartHom {S : Type} [Field S] [Algebra ℚ S] (μ : S) (hμ : μ ≠ 0) :
    ℚ⸨X⸩ →+* S⸨X⸩ where
  toFun := twistSeries μ hμ
  map_zero' := by ext i; simp [twistSeries]
  map_one' := by
    ext i
    by_cases hi : i = 0 <;> simp [twistSeries, HahnSeries.coeff_one, hi]
  map_add' f g := by
    ext i
    change μ^i * algebraMap ℚ S (f.coeff i + g.coeff i) = _
    rw [map_add, mul_add]
    rfl
  map_mul' f g := by
    ext i
    change μ ^ i * algebraMap ℚ S ((f*g).coeff i) = _
    rw [HahnSeries.coeff_mul, map_sum, Finset.mul_sum, HahnSeries.coeff_mul]
    have H : Finset.antidiagonal (twistSeries μ hμ f).isPWO_support
        (twistSeries μ hμ g).isPWO_support i =
        Finset.antidiagonal f.isPWO_support g.isPWO_support i := by
      ext ij
      simp only [Finset.mem_antidiagonal, twist_support]
    rw [H]
    apply Finset.sum_congr rfl
    intro ij hij
    have he := (Finset.mem_antidiagonal.mp hij).2.2
    change _ = (μ ^ ij.1 * _) * (μ ^ ij.2 * _)
    rw [← he, zpow_add₀ hμ, map_mul]
    ring

def chart {S : Type} [Field S] [Algebra ℚ S] (μ : S) (hμ : μ ≠ 0) :
    ℚ⸨X⸩ →ₐ[ℚ] S⸨X⸩ where
  __ := chartHom μ hμ
  commutes' r := RingHom.congr_fun (Subsingleton.elim ((chartHom μ hμ).comp (algebraMap ℚ _))
    (algebraMap ℚ _)) r

private theorem chart_initial {S : Type} [Field S] [Algebra ℚ S] (μ : S) (hμ : μ ≠ 0)
    (f : ℚ⸨X⸩) :
    (chart μ hμ f).order = f.order ∧ (chart μ hμ f).leadingCoeff =
      μ ^ f.order * algebraMap ℚ S f.leadingCoeff := by
  by_cases hf : f = 0
  · simp [hf]
  have hc : f.coeff f.order ≠ 0 := by
    rwa [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_ne_zero]
  have ho : (chart μ hμ f).order = f.order := by
    apply order_of_first
    · change μ^f.order * algebraMap ℚ S (f.coeff f.order) ≠ 0
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero (algebraMap ℚ S)).mpr hc)
    · intro j hj
      change μ^j * algebraMap ℚ S (f.coeff j) = 0
      simp [HahnSeries.coeff_eq_zero_of_lt_order hj]
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, HahnSeries.leadingCoeff_eq]; rfl⟩


end
private theorem window_series (k : ℕ) (hk : k∈Icc 4 8) : ∃ P : PowerSeries ℚ,
    PowerSeries.constantCoeff P=1 ∧ shifted k P∈A ∧ ∀ n, truncNorm n P≤2 := by
  let B := corePS
  let C := corePS+PowerSeries.X^4
  have b1 : PowerSeries.constantCoeff B=1 := by simp [B,corePS,ps_zero]
  have c1 : PowerSeries.constantCoeff C=1 := by simp [C,corePS,ps_zero]
  have sq (n) : truncNorm n (B*B)≤2 := (trunc_mul ..).trans (by
    have t := core_norm n; exact (mul_le_mul t.1 t.1 (trunc_nonneg ..) (by norm_num)).trans (by norm_num : (4/3:ℝ)*(4/3)≤2))
  have Bnd (n) : truncNorm n B≤2 := (core_norm n).1.trans (by norm_num)
  have Cnd (n) : truncNorm n C≤2 := (core_norm n).2
  obtain ⟨lo,hi⟩ := hk
  interval_cases k
  · exact ⟨B,b1,shifted_b ▸ b_mem,Bnd⟩
  · exact ⟨C,c1,shifted_c ▸ c_mem,Cnd⟩
  · exact ⟨B*B,by rw [map_mul,b1,mul_one],by
      rw [show 6=3+3 by decide,←shifted_mul,←shifted_a]; exact A.mul_mem a_mem a_mem,sq⟩
  · exact ⟨B*B,by rw [map_mul,b1,mul_one],by
      rw [show 7=3+4 by decide,←shifted_mul,←shifted_a,←shifted_b]; exact A.mul_mem a_mem b_mem,sq⟩
  · exact ⟨B*B,by rw [map_mul,b1,mul_one],by
      rw [show 8=4+4 by decide,←shifted_mul,←shifted_b]; exact A.mul_mem b_mem b_mem,sq⟩

private def radiusQ : ℚ := 1/8
private theorem radius_ne : radiusQ≠0 := by norm_num [radiusQ]

private theorem rat_place (v : InfinitePlace ℚ) (q : ℚ) : v q=‖q‖ := by
  rw [show v=InfinitePlace.mk (algebraMap ℚ ℂ) from Subsingleton.elim ..]
  change ‖(algebraMap ℚ ℂ) q‖=_
  simp [← Real.norm_eq_abs,Rat.norm_cast_real]

private theorem normalized_coeff (k : ℕ) (P : PowerSeries ℚ) (i : ℤ) :
    (radiusQ^k • chart radiusQ radius_ne (shifted k P)).coeff i =
    radiusQ^(i+(k:ℤ))*((P:K).coeff (i+(k:ℤ))) := by
  change radiusQ^k*(radiusQ^i*algebraMap ℚ ℚ ((shifted k P).coeff i))=_
  have sh : (shifted k P).coeff i=(P:K).coeff (i+(k:ℤ)) := by simp [shifted,mon,HahnSeries.coeff_single_mul]
  rw [sh,Algebra.algebraMap_self_apply,←mul_assoc,←zpow_natCast radiusQ k,←zpow_add₀ radius_ne,add_comm]

/-- A rational scaling of the original parameter realizes the full archimedean window. -/
theorem infinite_disc (v : InfinitePlace ℚ) :
    IsDisc 2 v.1 ((chart radiusQ radius_ne).comp A.val) radiusQ := by
  refine ⟨radius_ne,fun f => chart_initial radiusQ radius_ne f.val,?_⟩
  intro k hk
  obtain ⟨P,p0,mem,nb⟩ := window_series k hk
  let f := radiusQ^k • chart radiusQ radius_ne (shifted k P)
  have at0 : f.coeff (-(k:ℤ))=1 := by
    rw [show f.coeff (-(k:ℤ))=_ from normalized_coeff k P _,neg_add_cancel,zpow_zero,one_mul,PowerSeries.coeff_coe]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using p0
  have init : f.order= -(k:ℤ) := order_of_first (at0.trans_ne one_ne_zero) (fun j hj => by
    rw [show f.coeff j=_ from normalized_coeff k P j,PowerSeries.coeff_coe,ite_eq_left (by omega),mul_zero])
  refine ⟨f,Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_,mem⟩,rfl⟩),init,by rw [HahnSeries.leadingCoeff_eq,init,at0],?_⟩
  intro j
  change v (f.coeff j)≤1
  rw [rat_place,show f.coeff j=_ from normalized_coeff k P j]
  generalize j+(k:ℤ)=i
  by_cases hi : i<0
  · rw [PowerSeries.coeff_coe,ite_eq_left hi,mul_zero,norm_zero]; norm_num
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  rw [zpow_natCast,PowerSeries.coeff_coe,ite_eq_right (by omega),Int.natAbs_natCast,norm_mul,norm_pow]
  cases n with
  | zero => simp [p0,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    have low : 1≤truncNorm (n+1) P := by
      have le := Finset.single_le_sum (s:=Finset.range (n+1)) (f:=fun j => ‖PowerSeries.coeff j P‖*rad^j)
        (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : 0<n+1))
      simpa only [truncNorm,PowerSeries.coeff_zero_eq_constantCoeff_apply,p0,norm_one,pow_zero,mul_one] using le
    have bd := nb (n+2)
    rw [truncNorm,Finset.sum_range_succ] at bd
    change truncNorm (n+1) P + ‖PowerSeries.coeff (n+1) P‖*rad^(n+1)≤2 at bd
    have radnorm : ‖radiusQ‖=rad := by norm_num [radiusQ,rad,Real.norm_eq_abs,←Rat.norm_cast_real]
    rw [radnorm,mul_comm]; linarith

/-- An explicit upper bound realized over the rational base field. -/
theorem height_upper : HeightLe 2 A (Real.log 8) := by
  refine ⟨ℚ,inferInstance,inferInstance,inferInstance,fun _ => radiusQ,fun _ => 1,
    fun v => ⟨_,infinite_disc v⟩,fun v => ⟨_,finite_discs v⟩,by simp,?_⟩
  simp
  norm_num [radiusQ]
  rw [one_div,Real.log_inv,neg_neg]

/-- Both choices are monic of order four. Their next coefficients exhibit the freedom in the window. -/
theorem fourth_window_choices : b∈A ∧ b+a∈A ∧
    b.order= -4 ∧ b.leadingCoeff=1 ∧ (b+a).order= -4 ∧ (b+a).leadingCoeff=1 ∧
    b.coeff (-3)= -1 ∧ (b+a).coeff (-3)=0 := by
  have one : PowerSeries.coeff 1 ps= -1 := by
    obtain ⟨U,h₀,eq,_⟩ := branch_U
    rw [eq,neg_mul,map_neg,show 1=0+1 by decide,PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,h₀]
  have atb : b.coeff (-3)= -1 := by
    rw [shifted_b]; simp [shifted,mon,HahnSeries.coeff_single_mul,corePS,PowerSeries.coeff_coe,
      one]
  have ata : a.coeff (-3)=1 := by rw [←generators_initial.1.1,←HahnSeries.leadingCoeff_eq]; exact generators_initial.1.2
  have newP : b+a=shifted 4 (corePS+PowerSeries.X*corePS) := by
    rw [shifted_b,shifted_a]; dsimp only [shifted]; rw [map_add,map_mul,mul_add,←mul_assoc]
    have e : ((PowerSeries.X : PowerSeries ℚ):K)=mon 1 := by simp [mon,HahnSeries.ofPowerSeries_X]
    rw [e,mon_mul]; rfl
  have ini := shifted_initial 4 (corePS+PowerSeries.X*corePS) (by simp [corePS,ps_zero])
  exact ⟨b_mem,A.add_mem b_mem a_mem,generators_initial.2.1.1,generators_initial.2.1.2,newP ▸ ini.1,
    newP ▸ ini.2,atb,by rw [HahnSeries.coeff_add,atb,ata]; norm_num⟩

/-! ## Bounds for all linear parameter charts -/

private theorem branch_jet : PowerSeries.coeff 1 ps= -1 ∧ PowerSeries.coeff 2 ps= -1 ∧
    PowerSeries.coeff 4 ps=1 ∧ PowerSeries.coeff 5 ps=2 := by
  let T : PowerSeries ℚ := PowerSeries.X
  let P := -T-T^2+T^4+2*T^5
  have eq := congrArg (PowerSeries.map (Int.castRingHom ℚ)) Yint_spec.2
  simp only [map_add,map_pow,map_mul,map_one,map_zero,PowerSeries.map_X] at eq
  change ps^2+(T^3+T^2+T+1)*ps+T^2+T=0 at eq
  let B := ps+P+(T^3+T^2+T+1)
  have unit : IsUnit B := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [B,P,T,ps_zero])
  have dv : T^6 ∣ (ps-P)*B := by
    refine ⟨-4*T^4-4*T^3-3*T^2+T+3,?_⟩
    dsimp only [B,P]
    linear_combination eq
  obtain ⟨b,hb⟩ := unit
  rw [←hb] at dv
  have dv' := dvd_mul_of_dvd_left dv (↑b⁻¹ : PowerSeries ℚ)
  rw [mul_assoc,Units.mul_inv,mul_one] at dv'
  have co (k : ℕ) (hk : k<6) : PowerSeries.coeff k ps=PowerSeries.coeff k P := by
    have z := PowerSeries.X_pow_dvd_iff.mp dv' k hk
    simpa only [map_sub,sub_eq_zero] using z
  rw [co 1 (by decide),co 2 (by decide),co 4 (by decide),co 5 (by decide)]
  norm_num [P,T,two_mul,PowerSeries.coeff_X_pow,PowerSeries.coeff_X]

private theorem polar_relations (z : K) (hz : z∈A) (low : ∀ i < -4, z.coeff i=0) :
    z.coeff (-2)+z.coeff (-3)+2*z.coeff (-4)=0 ∧ z.coeff 1-z.coeff (-3)-3*z.coeff (-4)=0 := by
  obtain ⟨y1,y2,y4,y5⟩ := branch_jet
  have jet (k i : ℕ) (j : ℤ) (eq : j+(k:ℤ)=i) :
      (shifted k corePS).coeff j=PowerSeries.coeff i corePS := by
    simp only [shifted,mon,HahnSeries.coeff_single_mul,one_mul,sub_neg_eq_add,eq,LaurentSeries.coeff_coe_powerSeries]
  have a4 : a.coeff (-4)=0 := HahnSeries.coeff_eq_zero_of_lt_order (by rw [generators_initial.1.1]; decide)
  have a3 : a.coeff (-3)=1 := by rw [←generators_initial.1.1,←HahnSeries.leadingCoeff_eq]; exact generators_initial.1.2
  have b4 : b.coeff (-4)=1 := by rw [←generators_initial.2.1.1,←HahnSeries.leadingCoeff_eq]; exact generators_initial.2.1.2
  have b3 := fourth_window_choices.2.2.2.2.2.2.1
  have a2 : a.coeff (-2)= -1 := by rw [shifted_a,jet 3 1 _ (by decide)]; simp [corePS,y1]
  have b2 : b.coeff (-2)= -1 := by rw [shifted_b,jet 4 2 _ (by decide)]; simp [corePS,y2]
  have a1 : a.coeff 1=1 := by rw [shifted_a,jet 3 4 _ (by decide)]; simp [corePS,y4]
  have b1 : b.coeff 1=2 := by rw [shifted_b,jet 4 5 _ (by decide)]; simp [corePS,y5]
  let t := z.coeff (-4)
  let s := z.coeff (-3)+t
  let w := z-L t*b-L s*a
  have iw : w∈A := A.sub_mem (A.sub_mem hz (A.mul_mem (A.algebraMap_mem t) b_mem)) (A.mul_mem (A.algebraMap_mem s) a_mem)
  have cf (i : ℤ) : w.coeff i=z.coeff i-t*b.coeff i-s*a.coeff i := by
    simp only [w,HahnSeries.coeff_sub,scaled_coeff]
  have lowW (i : ℤ) (hi : i≤ -3) : w.coeff i=0 := by
    by_cases hi4 : i < -4
    · have ha : i<a.order := by rw [generators_initial.1.1]; omega
      have hb : i<b.order := by rw [generators_initial.2.1.1]; omega
      simp [cf,low i hi4,HahnSeries.coeff_eq_zero_of_lt_order ha,HahnSeries.coeff_eq_zero_of_lt_order hb]
    · rcases (show i= -4 ∨ i= -3 by omega) with rfl|rfl
      · rw [cf,a4,b4]; dsimp [t]; ring
      · rw [cf,a3,b3]; dsimp [s,t]; ring
  let W := w-L (w.coeff 0)
  have cw (i : ℤ) : W.coeff i=w.coeff i-(if i=0 then w.coeff 0 else 0) := by
    simp only [W,HahnSeries.coeff_sub,L,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single]
    split_ifs <;> rfl
  have zero : W=0 := by
    by_contra nz
    have lead : W.coeff W.order≠0 := by rwa [←HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_ne_zero]
    obtain ⟨le,g1,g2⟩ := pole_bound (A.sub_mem iw (A.algebraMap_mem (w.coeff 0)))
    have ne : W.order≠0 := by intro he; apply lead; rw [he,cw]; simp
    have lo : W.order≤ -3 := by change W.order≤0 at le; change W.order≠ -1 at g1; change W.order≠ -2 at g2; omega
    apply lead
    rw [cw,lowW _ lo,ite_eq_right ne,sub_zero]
  have ce (i : ℤ) (hi : i≠0) : w.coeff i=0 := by
    have e := congrArg (fun R : K => R.coeff i) zero
    simpa only [cw,ite_eq_right hi,sub_zero,HahnSeries.coeff_zero] using e
  have first := ce (-2) (by decide)
  have last := ce 1 (by decide)
  rw [cf,a2,b2] at first
  rw [cf,a1,b1] at last
  dsimp [s,t] at first last
  constructor <;> linarith

private def projected {E : Type} [Field E] [Algebra ℚ E] (μ : E) (ℓ : Module.Dual ℚ E) (f : E⸨X⸩) : K where
  coeff i := ℓ (μ^(-i)*f.coeff i)
  isPWO_support' := f.isPWO_support.mono fun i hi hz => hi (by simp [hz])

private theorem projected_mem {E : Type} [Field E] [Algebra ℚ E] (μ : E) (hn : μ≠0)
    (f : E⸨X⸩) (hf : f∈Submodule.span E (Set.range ((chart μ hn).comp A.val))) :
    ∀ ℓ : Module.Dual ℚ E, projected μ ℓ f∈A := by
  apply Submodule.span_induction (p:=fun z _ => ∀ ℓ : Module.Dual ℚ E, projected μ ℓ z∈A) _ _ _ _ hf
  · rintro _ ⟨z,rfl⟩ ℓ
    have e : projected μ ℓ (((chart μ hn).comp A.val) z)=L (ℓ 1)*z.val := by
      ext i
      change ℓ (μ^(-i)*(μ^i*algebraMap ℚ E (z.val.coeff i)))=_
      rw [←mul_assoc,←zpow_add₀ hn,neg_add_cancel,zpow_zero,one_mul,scaled_coeff]
      rw [show algebraMap ℚ E (z.val.coeff i)=z.val.coeff i • (1:E) by simp [Algebra.smul_def],
        map_smul,smul_eq_mul,mul_comm]
    rw [e]; exact A.mul_mem (A.algebraMap_mem _) z.property
  · intro ℓ; have e : projected μ ℓ 0=0 := by ext i; simp [projected]
    rw [e]; exact A.zero_mem
  · intro f g _ _ a b ℓ
    have e : projected μ ℓ (f+g)=projected μ ℓ f+projected μ ℓ g := by
      ext i; simp [projected,mul_add]
    rw [e]; exact A.add_mem (a ℓ) (b ℓ)
  · intro c f _ h ℓ
    let φ := ℓ.comp (LinearMap.mul ℚ E c)
    have e : projected μ ℓ (c • f)=projected μ φ f := by
      ext i
      change ℓ (μ^(-i)*(c*f.coeff i))=ℓ (c*(μ^(-i)*f.coeff i))
      rw [mul_left_comm]
    rw [e]; exact h φ

/-- Every monic order-four witness in a linearly rescaled chart obeys both jet relations. -/
theorem linear_disc_relations {E : Type} [Field E] [Algebra ℚ E] (μ : E) (hn : μ≠0)
    (w : AbsoluteValue E ℝ) (H : IsDisc 2 w ((chart μ hn).comp A.val) μ) :
    ∃ s t r : E, w s≤1 ∧ w t≤1 ∧ w r≤1 ∧ 2*μ^2+s*μ+t=0 ∧ 3*μ^5+s*μ^4-r=0 := by
  obtain ⟨f,hf,ord,lead,coeff⟩ := H.2.2 4 (by constructor <;> decide)
  refine ⟨f.coeff (-3),f.coeff (-2),f.coeff 1,coeff _,coeff _,coeff _,?_⟩
  have c4 : f.coeff (-4)=1 := by rw [←show f.order= -4 from ord,←HahnSeries.leadingCoeff_eq]; exact lead
  have rel (ℓ : Module.Dual ℚ E) := polar_relations _ (projected_mem μ hn f hf ℓ) (fun i hi => by
    have lt : i<f.order := by rw [ord]; exact hi
    simp [projected,HahnSeries.coeff_eq_zero_of_lt_order lt])
  constructor
  · have all : μ^2*f.coeff (-2)+μ^3*f.coeff (-3)+2*μ^4=0 := by
      apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
      intro ℓ
      have eq := (rel ℓ).1
      change ℓ (μ^(-(-2:ℤ))*f.coeff (-2))+ℓ (μ^(-(-3:ℤ))*f.coeff (-3))+2*ℓ (μ^(-(-4:ℤ))*f.coeff (-4))=0 at eq
      simp only [neg_neg,zpow_ofNat,c4,mul_one] at eq
      rw [show (2:E)*μ^4=(2:ℚ) • (μ^4) by simp [Algebra.smul_def],map_add,map_add,map_smul,smul_eq_mul]
      exact eq
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination all
  · have all : μ⁻¹*f.coeff 1-μ^3*f.coeff (-3)-3*μ^4=0 := by
      apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
      intro ℓ
      have eq := (rel ℓ).2
      change ℓ (μ^(-(1:ℤ))*f.coeff 1)-ℓ (μ^(-(-3:ℤ))*f.coeff (-3))-3*ℓ (μ^(-(-4:ℤ))*f.coeff (-4))=0 at eq
      simp only [neg_neg,zpow_ofNat,zpow_neg_one,c4,mul_one] at eq
      rw [show (3:E)*μ^4=(3:ℚ) • (μ^4) by simp [Algebra.smul_def],map_sub,map_sub,map_smul,smul_eq_mul]
      exact eq
    field_simp [hn] at all
    linear_combination -all

/-- Every archimedean linear chart satisfying the archive window has scale at most one. -/
theorem linear_infinite_radius {E : Type} [Field E] [NumberField E] (v : InfinitePlace E)
    (μ : E) (hn : μ≠0) (H : IsDisc 2 v.1 ((chart μ hn).comp A.val) μ) : v μ≤1 := by
  obtain ⟨s,t,r,hs,ht,_,eq,_⟩ := linear_disc_relations μ hn v.1 H
  have e : (2:E)*μ^2= -(s*μ+t) := by linear_combination eq
  have two : v (2:E)=2 := by
    change v ((2:ℕ):E)=_
    rw [InfinitePlace.map_natCast]; norm_num
  have le : 2*(v μ)^2≤v μ+1 := calc
    _ = v ((2:E)*μ^2) := by rw [map_mul,map_pow,two]
    _ = v (s*μ+t) := by rw [e]; exact map_neg_eq_map v.1 _
    _ ≤ v (s*μ)+v t := v.1.add_le ..
    _ ≤ _ := by rw [map_mul]; exact add_le_add (mul_le_of_le_one_left (v.1.nonneg _) hs) ht
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr bad) (show 0<2*v μ+1 by linarith)]

/-- Every finite linear chart satisfying the archive window has scale at most one, including at two. -/
theorem linear_finite_radius {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
    (μ : E) (hn : μ≠0) (H : IsDisc 2 v.1 ((chart μ hn).comp A.val) μ) : v μ≤1 := by
  obtain ⟨s,t,r,hs,ht,hr,e₂,e₃⟩ := linear_disc_relations μ hn v.1 H
  by_contra! large
  have strict (c a b : E) (n : ℕ) (ha : v a≤1) (hb : v b≤1) (eq : c*μ^(n+1)=a*μ^n+b) : v c<1 := by
    have le : v c*(v μ)^(n+1) ≤ (v μ)^n := calc
      _ = v (c*μ^(n+1)) := by rw [map_mul,map_pow]
      _ = v (a*μ^n+b) := congrArg v eq
      _ ≤ max (v (a*μ^n)) (v b) := v.add_le ..
      _ ≤ _ := by rw [map_mul,map_pow]; exact max_le (mul_le_of_le_one_left (pow_nonneg (v.1.nonneg _) _) ha)
                    (hb.trans (one_le_pow₀ large.le))
    have bound : v c*v μ≤1 := by
      apply (mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans large) n)).mp
      change v c*v μ*(v μ)^n≤1*(v μ)^n
      rw [one_mul,mul_right_comm,mul_assoc,←pow_succ]
      exact le
    by_contra! bad
    have t := mul_le_mul_of_nonneg_right bad (v.1.nonneg μ)
    change 1*v μ≤v c*v μ at t
    linarith
  have neg (c : E) : v (-c)=v c := map_neg_eq_map v.1 c
  have v₂ := strict 2 (-s) (-t) 1 (by rw [neg]; exact hs) (by rw [neg]; exact ht) (by linear_combination e₂)
  have v₃ := strict 3 (-s) r 4 (by rw [neg]; exact hs) hr (by linear_combination e₃)
  have bad : v (1:E)<1 := calc
    _ = v ((3:E)+(-2)) := by norm_num
    _ ≤ max (v (3:E)) (v (-2:E)) := v.add_le ..
    _ < _ := by rw [neg]; exact max_lt v₃ v₂
  simp only [map_one,lt_self_iff_false] at bad

/-- Height data using scalar reparametrizations over any number field has nonnegative height. -/
theorem linear_height_lower {E : Type} [Field E] [NumberField E]
    (μ : InfinitePlace E → E) (ν : FinitePlace E → E) (hμ : ∀ v, μ v≠0) (hν : ∀ v, ν v≠0)
    (hi : ∀ v : InfinitePlace E, IsDisc 2 v.1 ((chart (μ v) (hμ v)).comp A.val) (μ v))
    (hf : ∀ v : FinitePlace E, IsDisc 2 v.1 ((chart (ν v) (hν v)).comp A.val) (ν v))
    (fs : {v : FinitePlace E | v (ν v)≠1}.Finite) {h₀ : ℝ}
    (height : -(∑ v : InfinitePlace E, v.mult*Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤
      (Module.finrank ℚ E:ℝ)*h₀) : 0≤h₀ := by
  have ai : ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) ≤ 0 := Finset.sum_nonpos fun v _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos (v.1.nonneg _) (linear_infinite_radius v _ _ (hi v)))
  have sf : Function.HasFiniteSupport (fun v : FinitePlace E => Real.log (v (ν v))) :=
    fs.subset fun v hv he => hv (by simp [he])
  have bd := finsum_le_finsum sf (Function.hasFiniteSupport_zero (α:=FinitePlace E) (M:=ℝ))
    (fun v => Real.log_nonpos (v.1.nonneg _) (linear_finite_radius v _ _ (hf v)))
  simp only [finsum_zero] at bd
  have d : 0<(Module.finrank ℚ E:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=E)
  apply nonneg_of_mul_nonneg_right _ d
  linarith

end Wave11Marked277
