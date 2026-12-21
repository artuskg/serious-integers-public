import Degree70Freeze
import R27Degree70

noncomputable section
namespace Degree70Apply
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500

open Polynomial
open R27Degree70
open R27Log68.Lock (conjugate)

theorem indexBound : Degree70Freeze.IndexBound := by
  intro f T z τ B P tr hd reg
  let _ := (P.finite tr).fintype
  obtain ⟨γ,h,_⟩ := stable z τ B P tr hd reg
  refine ⟨γ,fun k => ⟨finiteSpace z τ B P tr reg k,rr z τ B P tr h k⟩,?_,?_⟩
  · obtain ⟨k,hk⟩ := h.2
    refine ⟨k,fun l le => ?_⟩
    exact sub_eq_iff_eq_add'.mp (hk l le)
  intro eq
  subst γ
  exact simplePoleZero z τ B P tr reg h

theorem legal : Degree70Freeze.Legal := by
  have a := Marks69Apply.Shear.actual 3 (by decide)
  exact ⟨a.1,a.2.2.2⟩

theorem twoTests : Degree70Freeze.TwoTests := by
  unfold Degree70Freeze.TwoTests
  intro q e l r
  have a : e = 2 := Marks69Apply.weighted.1
  have b : l = 1 := by
    unfold l
    rw [(AdjoinRoot.powerBasis X_ne_zero).finrank,AdjoinRoot.powerBasis_dim,natDegree_X]
  have c : r = 1 := by
    unfold r
    rw [(AdjoinRoot.powerBasis (X_sub_C_ne_zero (1:Kt))).finrank,
      AdjoinRoot.powerBasis_dim,natDegree_X_sub_C]
  have d : (1 / intoRat (q^2)).intDegree + 2*(e:ℤ) = 0 := Marks69Apply.weighted.2
  exact ⟨R27Log68.Driver.quadratic.1,a,b,c,by omega,d,by omega⟩

theorem near : Degree70Freeze.Near := by
  have a := Marks69Apply.near
  refine ⟨a.2.1,a.2.2.1,a.2.2.2.1,by decide,by decide,?_⟩
  rintro ⟨γ,h,g⟩
  have b : γ ≠ 0 := g
  have := h (by omega)
  omega

open Marks69Apply.Shear in
theorem cubicDerivative :
    let h : 1 < 3 := by decide
    let P := family 3 h
    let d := data 3 h
    ∃ x : Mark P, RationalPoint P x ∧ (∀ y : Mark P, y = x) ∧
      ∃ (p : Parameter d x) (a : O x.val), IsUnit a ∧
        embedAt d x a = Poles.axis (maxAxis (endAt 3 h) (path 3 h) (atlas 3 h) P (tr 3 h) x) *
          embedAt d x p.u ^ 3 ∧
        differential d x p a 3 ≠ 0 ∧ (d.v x).v (differential d x p a 3) = -4 := by
  intro h P d
  let _ := (P.finite (tr 3 h)).fintype
  obtain ⟨w,hw⟩ := P.punctured (tr 3 h)
  let x : Mark P := ⟨w,hw⟩
  obtain ⟨r,o⟩ := singlePoint P (tr 3 h) (Marks69Apply.Shear.unique 3 h) x
  obtain ⟨p⟩ := parameterAt d x
  obtain ⟨a,eq,u,n,e⟩ := actualDerivative (endAt 3 h) (path 3 h) (atlas 3 h) P (tr 3 h) x p
  have s : poleSize ((marks (endAt 3 h) (path 3 h) (atlas 3 h) P (tr 3 h)).v x) = 3 :=
    (atMark 3 h x).2.2.1
  rw [s] at eq n e
  exact ⟨x,r,o,p,a,u,eq,n,by norm_num at e; exact e⟩

section Closed
open Module (finrank)
open scoped nonZeroDivisors

variable {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y) (B : R27Marks69.Atlas z)
    (P : Extension z.fixed) (tr : Transcendental ℚ f)
local notation "F" => E f
local notation "K₀" => R27Pencil59.K
local notation "D" => marks z τ B P tr
local notation "W" => space D
local notation "W₁" => space D (fun _ => 1)

variable [Fintype (Mark P)]

/-- On a singleton the powers of a simple pole force all rational layers to be full. -/
theorem lineIndex (reg : Regular f) {γ : ℕ} (h : R27Degree70.Stable z τ B P tr γ)
    (x : Mark P) (wx : weight P x = 1) (one : ∀ y : Mark P, y = x)
    (sp : SimplePole z τ B P tr x) : γ = 0 := by
  obtain ⟨u,nu,ou⟩ := sp
  let U := fun n : ℕ => W (fun _ => (n:ℤ))
  have low (n : ℕ) : n+1 ≤ finrank F (U n) := by
    induction n with
    | zero =>
      change 1 ≤ finrank F (W (fun _ => ((0:ℕ):ℤ)))
      exact (constantRank z τ B P tr reg).ge
    | succ n ih =>
      have fin : Module.Finite F (U (n+1)) := finiteSpace z τ B P tr reg _
      have lt : U n < U (n+1) := by
        refine lt_of_le_of_ne (incl D (fun _ => by dsimp; omega)) ?_
        intro eq
        have a : toField f u ^ (n+1) ∈ U (n+1) := by
          refine (R27Degree70.mem D _ _).mpr ⟨⟨u^(n+1),map_pow _ _ _⟩,fun y => .inr ?_⟩
          rw [one y,((D).v x).power nu,ou]; omega
        rw [← eq] at a
        have bad := ((R27Degree70.mem D _ _).mp a).2 x |>.resolve_left (pow_ne_zero _ nu)
        rw [((D).v x).power nu,ou] at bad
        omega
      exact Nat.succ_le_of_lt (ih.trans_lt (Submodule.finrank_lt_finrank_of_lt lt))
  obtain ⟨k,hk⟩ := h.2
  let n := (k x).toNat
  have pos (m : ℤ) : m ≤ (m.toNat:ℤ) := by omega
  have eq := hk (fun _ => (n : ℤ)) (fun y => by rw [one y]; exact pos (k x))
  have un : (Finset.univ : Finset (Mark P)) = {x} := by ext y; simp [one y]
  unfold defect deg at eq
  rw [un,Finset.sum_singleton,wx,Nat.cast_one,mul_one] at eq
  change 1 + (n:ℤ) - (finrank F (U n) : ℤ) = _ at eq
  have := low n
  omega

/-- Multiply the first window by u^n. Its projection to the last layer
has precisely the constants as kernel and exhausts the layer. -/
theorem layerStep (reg : Regular f) (h : R27Degree70.Stable z τ B P tr 0)
    (u : FibreRing f) (nu : toField f u ≠ 0)
    (ou : ∀ x : Mark P, ((D).v x).v (toField f u) = -1) (n : ℕ)
    (w : K₀) (hw : w ∈ W (fun _ => (n:ℤ)+1)) :
    ∃ a ∈ W₁, w - toField f u ^ n * a ∈ W (fun _ => (n:ℤ)) := by
  let k : Mark P → ℤ := fun _ => n
  let l : Mark P → ℤ := fun _ => (n:ℤ)+1
  let m := LinearMap.mulLeft F (toField f u ^ n)
  have test (a : K₀) (ha : a ∈ W₁) (j : ℤ) :
      m a ∈ W (fun _ => (n:ℤ)+j) ↔ a ∈ W (fun _ => j) := by
    obtain ⟨⟨v,rfl⟩,_⟩ := (R27Degree70.mem D _ _).mp ha
    have aff : m (toField f v) ∈ Set.range (toField f) :=
      ⟨u^n*v,by rw [map_mul,map_pow]; rfl⟩
    by_cases z' : toField f v = 0
    · rw [z',map_zero]; exact iff_of_true (zero_mem _) (zero_mem _)
    have nz := mul_ne_zero (pow_ne_zero n nu) z'
    rw [R27Degree70.mem,R27Degree70.mem,and_iff_right aff,
      and_iff_right (show toField f v ∈ Set.range (toField f) from ⟨v,rfl⟩)]
    apply forall_congr'
    intro x
    change (toField f u ^ n * toField f v = 0 ∨ _ ≤ ((D).v x).v (toField f u ^ n * toField f v)) ↔ _
    rw [or_iff_right nz,or_iff_right z',((D).v x).product (pow_ne_zero _ nu) z',
      ((D).v x).power nu,ou]
    omega
  let g := (m.comp (W₁).subtype).codRestrict (W l) (fun a => (test a a.property 1).mpr a.property)
  obtain ⟨φ,cut⟩ := strips z τ B P tr k l
  let ψ := φ.comp g
  have eq : (LinearMap.ker ψ).map (W₁).subtype = W 0 := by
    have test0 (a : W₁) : a ∈ LinearMap.ker ψ ↔ a.val ∈ W 0 := by
      have t := test a a.property 0
      simp only [add_zero] at t
      exact (LinearMap.mem_ker.trans (cut (g a))).trans t
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩; exact (test0 a).mp ha
    intro a
    exact ⟨⟨y,incl D (show (0 : Mark P → ℤ) ≤ fun _ => 1 from fun _ => zero_le_one) a⟩,
      (test0 _).mpr a,rfl⟩
  have ker : finrank F (LinearMap.ker ψ) = 1 := by
    rw [((LinearMap.ker ψ).equivMapOfInjective (W₁).subtype (W₁).subtype_injective).finrank_eq,
      eq,constantRank z τ B P tr reg]
  have fin := finiteSpace z τ B P tr reg (fun _ => 1)
  have onto : Function.Surjective ψ := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have r := ψ.finrank_range_add_finrank_ker
    have p := partsSize k l (fun _ => by dsimp [k,l]; omega)
    have df : deg l - deg k = deg (P := P) (fun _ => 1) := by
      unfold deg
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [l,k]; ring
    rw [df] at p
    have b := fullAtZero z τ B P tr reg h (fun _ => 1) (fun _ => zero_le_one)
    omega
  obtain ⟨a,ha⟩ := onto (φ ⟨w,hw⟩)
  refine ⟨a,a.property,(cut (⟨w,hw⟩ - g a)).mp ?_⟩
  rw [map_sub,sub_eq_zero]
  exact ha.symm

theorem firstBasis (reg : Regular f) (h : R27Degree70.Stable z τ B P tr 0)
    (x : Mark P) (two : weight P x = 2) (one : ∀ y : Mark P, y = x)
    (u : FibreRing f) (nu : toField f u ≠ 0) (ou : ((D).v x).v (toField f u) = -1) :
    ∃ v : FibreRing f, toField f v ∈ W₁ ∧
      (∀ a b : F, toField f v ≠ a.val + b.val * toField f u) ∧
      ∀ w ∈ W₁, ∃ a b c : F, w = a.val + b.val * toField f u + c.val * toField f v := by
  have fin := finiteSpace z τ B P tr reg (fun _ => 1)
  have un : (Finset.univ : Finset (Mark P)) = {x} := by ext y; simp [one y]
  have rank : finrank F (W₁) = 3 := by
    have l := fullAtZero z τ B P tr reg h (fun _ => 1) (fun _ => zero_le_one)
    unfold deg at l
    rw [un,Finset.sum_singleton,two] at l
    exact Int.ofNat_inj.mp (l.trans (by norm_num))
  have cu (a b : F) (e : a.val + b.val * toField f u = 0) : a = 0 ∧ b = 0 := by
    by_cases nb : b = 0
    · subst b; simp only [ZeroMemClass.coe_zero,zero_mul,add_zero] at e; exact ⟨Subtype.ext e,rfl⟩
    have bn : b.val ≠ 0 := fun eq => nb (Subtype.ext eq)
    have eq : toField f u = (-a/b).val := by
      change _ = -a.val / b.val
      exact (eq_div_iff bn).mpr (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_right e)
    have r := (Poles.St D x).trivial (-a/b) (eq ▸ nu)
    rw [← eq,ou] at r
    omega
  have uin : toField f u ∈ W₁ := by
    refine (R27Degree70.mem D _ _).mpr ⟨⟨u,rfl⟩,fun y => .inr ?_⟩
    rw [one y,ou]
  let t : (F × F) →ₗ[F] K₀ :=
    { toFun := fun p => p.1.val + p.2.val * toField f u
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp [Algebra.smul_def]; ring }
  have out : ¬ W₁ ≤ LinearMap.range t := by
    intro sub
    have r := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le t)
    rw [rank,Module.finrank_prod,Module.finrank_self] at r
    omega
  obtain ⟨w,hw,no⟩ := Set.not_subset.mp (show ¬ (W₁ : Set K₀) ⊆ LinearMap.range t from out)
  obtain ⟨v,rfl⟩ := ((R27Degree70.mem D _ _).mp hw).1
  have avoid (a b : F) (e : toField f v = a.val + b.val * toField f u) : False :=
    no ⟨(a,b),e.symm⟩
  have cn (a : F) : a.val ∈ W₁ := by
    apply incl D (show (0 : Mark P → ℤ) ≤ fun _ => 1 from fun _ => zero_le_one)
    rw [constants z τ B P tr reg]
    exact ⟨a,rfl⟩
  let g : (F × F × F) →ₗ[F] W₁ :=
    { toFun := fun p => ⟨p.1.val + p.2.1.val * toField f u + p.2.2.val * toField f v,
        (W₁).add_mem ((W₁).add_mem (cn _) ((W₁).smul_mem p.2.1 uin)) ((W₁).smul_mem p.2.2 hw)⟩
      map_add' := by intros; apply Subtype.ext; simp; ring
      map_smul' := by intros; apply Subtype.ext; simp [Algebra.smul_def]; ring }
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    rintro ⟨a,b,c⟩ e
    have eq : a.val + b.val * toField f u + c.val * toField f v = 0 :=
      congrArg Subtype.val e
    by_cases h0 : c = 0
    · subst c
      simp only [ZeroMemClass.coe_zero,zero_mul,add_zero] at eq
      obtain ⟨rfl,rfl⟩ := cu a b eq
      rfl
    have nc : c.val ≠ 0 := fun e => h0 (Subtype.ext e)
    exfalso
    apply avoid (-a/c) (-b/c)
    change toField f v = -a.val/c.val + -b.val/c.val * toField f u
    field_simp
    linear_combination eq
  have onto : Function.Surjective g := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj,rank,Module.finrank_prod,Module.finrank_prod,
      Module.finrank_self]
  refine ⟨v,hw,avoid,fun w a => ?_⟩
  obtain ⟨⟨b,c,d⟩,e⟩ := onto ⟨w,a⟩
  exact ⟨b,c,d,(congrArg Subtype.val e).symm⟩

/-- Output of completing squares in the original field. -/
theorem normalizeConic {k J : Type} [Field k] [Field J] [CharZero k] [CharZero J]
    [Algebra k J] (closed : ∀ w : J, IsAlgebraic k w → ∃ a : k, w = algebraMap k J a)
    (u v : J) (trans : Transcendental k u)
    (avoid : ∀ a b : k, v ≠ algebraMap k J a + algebraMap k J b * u)
    (high : ∀ a b c d : k,
      (v - algebraMap k J a - algebraMap k J b * u)^2 ≠ algebraMap k J c + algebraMap k J d * u)
    (a b c d e : k)
    (eq : v^2 = algebraMap k J a + algebraMap k J b * u + algebraMap k J c * v +
      algebraMap k J d * u^2 + algebraMap k J e * u * v) :
    ∃ r s t A C : k, A ≠ 0 ∧ C ≠ 0 ∧
      (v - algebraMap k J s - algebraMap k J t * u)^2 =
        algebraMap k J A * (u + algebraMap k J r)^2 + algebraMap k J C := by
  let i := algebraMap k J
  let s := c/2
  let t := e/2
  let A := d+t^2
  let B := b+2*s*t
  let H := a+s^2
  let V := v-i s-i t*u
  have h : V^2 = i H + i B * u + i A * u^2 := by
    simp only [V,H,B,A,s,t,i,map_add,map_pow,map_mul,map_div₀,map_ofNat]
    linear_combination eq
  have na : A ≠ 0 := by
    intro zero
    rw [zero,map_zero,zero_mul,add_zero] at h
    exact high s t H B h
  let r := B/(2*A)
  let C := H-A*r^2
  let U := u+i r
  have nu : U ≠ 0 := by
    intro zero
    have e0 : u = i (-r) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left zero
    exact trans (e0.symm ▸ isAlgebraic_algebraMap _)
  have rr : 2*A*r = B := mul_div_cancel₀ B (mul_ne_zero (by norm_num) na)
  have hv : V^2 = i A * U^2 + i C := by
    have p : 2*i A*i r = i B := by simpa only [map_mul,map_ofNat] using congrArg i rr
    rw [h]
    unfold U C
    rw [map_sub,map_mul,map_pow]
    linear_combination -u * p
  refine ⟨r,s,t,A,C,na,?_,hv⟩
  intro zero
  rw [zero,map_zero,add_zero] at hv
  have sq : (V/U)^2 = i A := by rw [div_pow,hv,mul_div_cancel_right₀ _ (pow_ne_zero 2 nu)]
  have alg : IsAlgebraic k (V/U) :=
    ⟨X^2 - Polynomial.C A,X_pow_sub_C_ne_zero (by decide : 0 < (2:ℕ)) _,
      by rw [map_sub,map_pow,aeval_X,aeval_C,sq,sub_self]⟩
  obtain ⟨l,hl⟩ := closed _ alg
  have m : V = i l * U := (div_eq_iff nu).mp hl
  apply avoid (s+l*r) (t+l)
  change v = i _ + i _ * u
  rw [map_add,map_mul,map_add]
  unfold V U at m
  linear_combination m

omit [Fintype (Mark P)] in
theorem orderOne (reg : Regular f) (x : Mark P) (one : ∀ y : Mark P, y = x)
    (w : K₀) (hw : w ∈ W₁) (out : ∀ c : F, w ≠ c.val) :
    w ≠ 0 ∧ ((D).v x).v w = -1 ∧ w^2 ∉ W₁ := by
  have nw : w ≠ 0 := out 0
  have low := ((R27Degree70.mem D _ _).mp hw).2 x |>.resolve_left nw
  have o : ((D).v x).v w = -1 := by
    by_contra ne
    have high : 0 ≤ ((D).v x).v w := by omega
    have base := constantAtMarks z τ B P tr reg w ((R27Degree70.mem D _ _).mp hw).1
      (fun y => by rw [one y]; exact (((D).v x).regular _).mpr (.inr high))
    exact out ⟨w,base⟩ rfl
  refine ⟨nw,o,fun bad => ?_⟩
  have h := ((R27Degree70.mem D _ _).mp bad).2 x |>.resolve_left (pow_ne_zero _ nw)
  rw [((D).v x).power nw,o] at h
  omega

def Generate (u v : FibreRing f) : Prop :=
  ∀ S : Subalgebra F (FibreRing f), u ∈ S → v ∈ S → ∀ b : FibreRing f, b ∈ S

/-- A single degree-two closed pole of index zero forces a two-generator
norm equation with nonzero coefficients. -/
theorem conic (reg : Regular f) (h : R27Degree70.Stable z τ B P tr 0)
    (x : Mark P) (two : weight P x = 2) (one : ∀ y : Mark P, y = x) :
    ∃ (U V : FibreRing f) (A C : F), A ≠ 0 ∧ C ≠ 0 ∧
      V^2 = scalar f A * U^2 + scalar f C ∧ Generate U V ∧ Transcendental F U ∧
      toField f U ≠ 0 ∧ ((D).v x).v (toField f U) = -1 ∧
      toField f V ≠ 0 ∧ ((D).v x).v (toField f V) = -1 := by
  obtain ⟨u,nu,ou⟩ := simplePoleZero z τ B P tr reg h x
  have ord (y : Mark P) : ((D).v y).v (toField f u) = -1 := by rw [one y]; exact ou
  have tu : Transcendental F (toField f u) := by
    intro alg
    have o := (Poles.St D x).trivial ⟨_,relativelyClosed reg _ alg⟩ nu
    change ((D).v x).v (toField f u) = 0 at o
    omega
  obtain ⟨v,hv,avoid,span⟩ := firstBasis z τ B P tr reg h x two one u nu ou
  have hu : toField f u ∈ W₁ :=
    (R27Degree70.mem D _ _).mpr ⟨⟨u,rfl⟩,fun y => .inr (ord y).ge⟩
  have cn (a : F) : a.val ∈ W₁ := by
    apply incl D (show (0 : Mark P → ℤ) ≤ fun _ => 1 from fun _ => zero_le_one)
    rw [constants z τ B P tr reg]
    exact ⟨a,rfl⟩
  have diff (s t : F) :
      toField f v - s.val - t.val * toField f u ∈ W₁ ∧
      ∀ c : F, toField f v - s.val - t.val * toField f u ≠ c.val := by
    refine ⟨(W₁).sub_mem ((W₁).sub_mem hv (cn s)) ((W₁).smul_mem t hu),fun c eq => ?_⟩
    apply avoid (s+c) t
    change toField f v = s.val + c.val + _
    linear_combination eq
  have sq : (toField f v)^2 ∈ W (fun _ => ((1:ℕ):ℤ)+1) := by
    refine (R27Degree70.mem D _ _).mpr ⟨⟨v^2,map_pow _ _ _⟩,fun y => ?_⟩
    by_cases nv : toField f v = 0
    · exact .inl (by rw [nv]; norm_num)
    have low := ((R27Degree70.mem D _ _).mp hv).2 y |>.resolve_left nv
    right
    rw [((D).v y).power nv]
    omega
  obtain ⟨l,hl,r⟩ := layerStep z τ B P tr reg h u nu ord 1 _ sq
  rw [pow_one] at r
  obtain ⟨a,b,c,aa⟩ := span _ r
  obtain ⟨d,e,g,bb⟩ := span _ hl
  rw [bb] at aa
  obtain ⟨i,s,t,A,C,na,nc,eq⟩ :=
    normalizeConic (k := F) (J := K₀) (fun w alg => ⟨⟨w,relativelyClosed reg _ alg⟩,rfl⟩)
      _ _ tu avoid (fun s t a b e => (orderOne z τ B P tr reg x one _
        (diff s t).1 (diff s t).2).2.2 (e.symm ▸
          (W₁).add_mem (cn a) ((W₁).smul_mem b hu))) a (b+d) c e g
      (by change _ = a.val + (b.val+d.val) * toField f u + c.val * toField f v + e.val * (toField f u)^2 + g.val * toField f u * toField f v
          linear_combination aa)
  let U := u + scalar f i
  let V := v - scalar f s - scalar f t * u
  have scalarEq (a : F) : toField f (scalar f a) = a.val := (toField f).commutes a
  have eu : toField f U = toField f u + i.val := by unfold U; rw [map_add,scalarEq]
  have ev : toField f V = toField f v - s.val - t.val * toField f u := by
    unfold V; rw [map_sub,map_sub,map_mul,scalarEq,scalarEq]
  obtain ⟨nU,oU,_⟩ := orderOne z τ B P tr reg x one (toField f U)
    (by rw [eu]; exact (W₁).add_mem hu (cn i)) (by
      intro k ek
      rw [eu] at ek
      have hh : toField f u = algebraMap F K₀ (k-i) := eq_sub_of_add_eq ek
      exact tu (hh.symm ▸ isAlgebraic_algebraMap _))
  obtain ⟨nV,oV,_⟩ := orderOne z τ B P tr reg x one (toField f V)
    (ev.symm ▸ (diff s t).1) (by rw [ev]; exact (diff s t).2)
  refine ⟨U,V,A,C,na,nc,toField_injective f ?_,?_,?_,nU,oU,nV,oV⟩
  · rw [map_pow,map_add,map_mul,map_pow,scalarEq,scalarEq,eu,ev]
    exact eq
  · intro S hU hV
    have sc (a : F) : scalar f a ∈ S := S.algebraMap_mem _
    have su : u ∈ S := by simpa [U] using S.sub_mem hU (sc i)
    have sv : v ∈ S := by
      simpa [V] using S.add_mem (S.add_mem hV (S.mul_mem (sc t) su)) (sc s)
    let M := S.map (toField f)
    have step (w : K₀) (hw : w ∈ W₁) : w ∈ M := by
      obtain ⟨a,b,c,rfl⟩ := span w hw
      exact M.add_mem (M.add_mem (M.algebraMap_mem a) (M.mul_mem (M.algebraMap_mem b)
        ⟨u,su,rfl⟩)) (M.mul_mem (M.algebraMap_mem c) ⟨v,sv,rfl⟩)
    have all (n : ℕ) (w : K₀) (hw : w ∈ W (fun _ => (n:ℤ))) : w ∈ M := by
      induction n generalizing w with
      | zero => exact step w (incl D (fun _ => by norm_num) hw)
      | succ n ih =>
        rw [Nat.cast_succ] at hw
        obtain ⟨j,hj,hj'⟩ := layerStep z τ B P tr reg h u nu ord n w hw
        simpa only [sub_add_cancel] using M.add_mem (ih _ hj')
          (M.mul_mem (M.pow_mem (step _ hu) n) (step j hj))
    intro q
    let n := (-((D).v x).v (toField f q)).toNat
    have inM := all n (toField f q) ((R27Degree70.mem D _ _).mpr
      ⟨⟨q,rfl⟩,fun y => .inr (by rw [one y]; unfold n; omega)⟩)
    obtain ⟨p,hp,he⟩ := inM
    exact toField_injective f he ▸ hp
  intro alg
  have k := relativelyClosed reg _ (alg.algHom (toField f))
  have o := (Poles.St D x).trivial ⟨_,k⟩ nU
  change ((D).v x).v (toField f U) = 0 at o
  omega

omit [Fintype (Mark P)] in
/-- The leading square class comes from the marked residue field itself. -/
theorem leadRoot (x : Mark P) (u v : FibreRing f) (A C : F)
    (eq : v^2 = scalar f A * u^2 + scalar f C)
    (nu : toField f u ≠ 0) (ou : ((D).v x).v (toField f u) = -1)
    (nv : toField f v ≠ 0) (ov : ((D).v x).v (toField f v) = -1) :
    ∃ r : P.curve.residueField x.val, r^2 = P.residueMap x.val A := by
  let i := embedAt D x
  let ρ := IsLocalRing.residue (O x.val)
  let p := (D).v x
  have ran : p.R = i.range := embedAtRange D x
  have ok : toField f v / toField f u ∈ p.R :=
    (p.quotient nv nu).mpr (ou.trans ov.symm).le
  obtain ⟨a,ha⟩ := ran.le ok
  have no : 1 / toField f u ∈ p.R := (p.quotient one_ne_zero nu).mpr
    (by change p.v _ = -1 at ou; rw [ou,p.one]; decide)
  obtain ⟨b,hb⟩ := ran.le no
  have nb : i b ≠ 0 := hb.symm ▸ div_ne_zero one_ne_zero nu
  have o := p.product nb nu
  rw [hb,div_mul_cancel₀ _ nu,p.one,show p.v (toField f u) = -1 from ou] at o
  have pos : 0 < p.v (i b) := by rw [hb]; omega
  have zero : ρ b = 0 := (IsLocalRing.residue_eq_zero_iff b).mpr
    ((EndCharts64.posIff p i (embedAtInj D x) ran b nb).mp pos)
  have act (r : F) : i (action P x.val r) = r.val := (Poles.St D x).base r
  have e : a^2 = action P x.val A + action P x.val C * b^2 := by
    apply embedAtInj D x
    change i (a^2) = i (action P x.val A + action P x.val C * b^2)
    rw [map_pow,map_add,map_mul,map_pow,ha,hb,act,act,div_pow,div_pow]
    have h := congrArg (toField f) eq
    rw [map_pow,map_add,map_mul,map_pow,show toField f (scalar f A) = A.val from
      (toField f).commutes A,show toField f (scalar f C) = C.val from (toField f).commutes C] at h
    rw [h]
    field_simp
  refine ⟨ρ a,?_⟩
  have rr : (ρ a)^2 = ρ (action P x.val A) := by
    rw [← map_pow,e,map_add,map_mul,map_pow,zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
  exact rr.trans (DFunLike.congr_fun (induced P x.val) A)

theorem clearUnit {J : Type} [CommRing J] [Algebra Kt J] (w : J)
    (gen : ∀ S : Subalgebra Kt J, w ∈ S →
      (∀ y : J, ∀ c : Kt, w*y = algebraMap Kt J c → y ∈ S) → ∀ a : J, a ∈ S) :
    ∀ a : J, ∃ (m : ℕ) (p : Kt[X]), aeval w p = a * w^m := by
  let ok (a : J) := ∃ (m : ℕ) (p : Kt[X]), aeval w p = a * w^m
  have co (a : Kt) : ok (algebraMap Kt J a) := ⟨0,Polynomial.C a,by rw [aeval_C,pow_zero,mul_one]⟩
  let S : Subalgebra Kt J :=
    { carrier := {x | ok x}
      one_mem' := by change ok 1; simpa using co 1
      zero_mem' := by change ok 0; simpa using co 0
      algebraMap_mem' := co
      add_mem' := by
        rintro a b ⟨m,p,hp⟩ ⟨n,q,hq⟩
        refine ⟨m+n,p*X^n + q*X^m,?_⟩
        rw [map_add,map_mul,map_mul,map_pow,map_pow,aeval_X,hp,hq,add_mul,pow_add]
        ring
      mul_mem' := by
        rintro a b ⟨m,p,hp⟩ ⟨n,q,hq⟩
        exact ⟨m+n,p*q,by rw [map_mul,hp,hq,pow_add]; ring⟩ }
  exact gen S ⟨0,X,by rw [aeval_X,pow_zero,mul_one]⟩
    (fun y c e => ⟨1,Polynomial.C c,by rw [aeval_C,pow_one,mul_comm,e]⟩)

theorem normIso {J : Type} [CommRing J] [Algebra Kt J] (u v : J)
    (tu : Transcendental Kt u) (r d : Kt) (nr : r ≠ 0) (nd : d ≠ 0)
    (eq : v^2 = algebraMap Kt J (r^2) * u^2 + algebraMap Kt J d)
    (gen : ∀ S : Subalgebra Kt J, u ∈ S → v ∈ S → ∀ a : J, a ∈ S) :
    ∃ e : LP ≃+* J, ∀ c, e (R27Adjoint69Marks.lc c) = algebraMap Kt J c := by
  let i := algebraMap Kt J
  let w := v + i r * u
  let y := v - i r * u
  have eq' : v^2 = i r ^ 2 * u^2 + i d := by rw [← map_pow]; exact eq
  have prod : w*y = i d := by unfold w y; linear_combination eq'
  have uw : IsUnit w := isUnit_of_dvd_unit (dvd_mul_right w y)
    (prod.symm ▸ (isUnit_iff_ne_zero.mpr nd).map i)
  have recover (S : Subalgebra Kt J) (hw : w ∈ S) (hy : y ∈ S) : u ∈ S ∧ v ∈ S := by
    have hu : u ∈ S := by
      have e : i ((2*r)⁻¹) * (w-y) = u := by
        have a : w-y = i (2*r) * u := by unfold w y; rw [map_mul,map_ofNat]; ring
        rw [a,← mul_assoc,← map_mul,inv_mul_cancel₀ (mul_ne_zero (by norm_num) nr),map_one,one_mul]
      exact e ▸ S.mul_mem (S.algebraMap_mem _) (S.sub_mem hw hy)
    exact ⟨hu,by simpa [w,i] using S.sub_mem hw (S.mul_mem (S.algebraMap_mem r) hu)⟩
  have trw : Transcendental Kt w := by
    intro alg
    let S := Algebra.adjoin Kt {w}
    have fin : Module.Finite Kt S := Algebra.finite_adjoin_simple_of_isIntegral alg.isIntegral
    have hw : w ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
    let m := LinearMap.mulLeft Kt (⟨w,hw⟩ : S)
    have inj : Function.Injective m := fun _ _ e =>
      Subtype.ext (uw.mul_left_cancel (congrArg Subtype.val e))
    obtain ⟨a,ea⟩ := LinearMap.surjective_of_injective inj (⟨i d,S.algebraMap_mem _⟩ : S)
    have hy : y ∈ S := by
      have ha : w * a.val = i d := congrArg Subtype.val ea
      rw [← uw.mul_left_cancel (ha.trans prod.symm)]
      exact a.property
    let t : S := ⟨u,(recover S hw hy).1⟩
    exact tu ((Algebra.IsAlgebraic.isAlgebraic (R := Kt) t).algHom S.val)
  apply R27Adjoint69Marks.localIso w uw (transcendental_iff_injective.mp trw)
  apply clearUnit w
  intro S hw hy
  obtain ⟨a,b⟩ := recover S hw (hy y d prod)
  exact gen S a b


section Norm
variable {k J : Type} [Field k] [CommRing J] [Algebra k J]
open Polynomial

def normPoly (a d : k) (p q : k[X]) := p^2 - (C a*X^2+C d)*q^2

theorem lowNorm (a d : k) (na : a ≠ 0) (ns : ∀ r : k, r^2 ≠ a) (p q : k[X])
    (low : (normPoly a d p q).natDegree ≤ 1) : q = 0 ∧ p.natDegree = 0 := by
  by_cases nq : q = 0
  · subst q
    simp only [normPoly,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,natDegree_pow] at low
    exact ⟨rfl,by omega⟩
  let b := C a * X^2 + C d
  have deg : (C a * X^2).natDegree = 2 := by rw [natDegree_C_mul na,natDegree_X_pow]
  have h : (C d).degree < (C a * X^2).degree :=
    degree_lt_degree (by rw [natDegree_C,deg]; decide)
  have lc : b.leadingCoeff = a := by
    unfold b
    rw [add_comm,leadingCoeff_add_of_degree_lt h,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_C,
      leadingCoeff_X,one_pow,mul_one]
  have nb := leadingCoeff_ne_zero.mp (lc ▸ na : b.leadingCoeff ≠ 0)
  have db : b.natDegree = 2 := by unfold b; rw [natDegree_add_C,deg]
  have dbq : 2 ≤ (b*q^2).natDegree := by rw [natDegree_mul nb (pow_ne_zero _ nq),db]; omega
  have e : p^2 = b*q^2 + normPoly a d p q := by unfold normPoly b; ring
  have lead := congrArg leadingCoeff e
  rw [leadingCoeff_pow,add_comm (b*q^2),leadingCoeff_add_of_degree_lt (degree_lt_degree (by omega)),
    leadingCoeff_mul,leadingCoeff_pow,lc] at lead
  exact (ns (p.leadingCoeff / q.leadingCoeff)
    (by rw [div_pow,lead,mul_div_cancel_right₀ _ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr nq))])).elim

theorem pairUnique (u v : J) (tu : Transcendental k u) (a d : k)
    (na : a ≠ 0) (ns : ∀ r : k, r^2 ≠ a)
    (eq : v^2 = algebraMap k J a * u^2 + algebraMap k J d)
    (p q r s : k[X]) (e : aeval u p + v*aeval u q = aeval u r + v*aeval u s) :
    p = r ∧ q = s := by
  let m := p-r
  let n := q-s
  have z : aeval u m + v*aeval u n = 0 := by
    unfold m n
    rw [map_sub,map_sub]
    linear_combination e
  have zero : normPoly a d m n = 0 := by
    apply transcendental_iff_injective.mp tu
    unfold normPoly
    rw [map_sub,map_pow,map_mul,map_add,map_mul,map_pow,aeval_C,aeval_X,aeval_C,
      map_pow,← eq,map_zero,← mul_pow,eq_neg_of_add_eq_zero_left z,neg_sq,sub_self]
  have n0 := (lowNorm a d na ns m n (by rw [zero,natDegree_zero]; decide)).1
  rw [n0,map_zero,mul_zero,add_zero] at z
  exact ⟨sub_eq_zero.mp ((transcendental_iff_injective.mp tu) (z.trans (map_zero _).symm)),
    sub_eq_zero.mp n0⟩

theorem pairForms (u v : J) (a d : k)
    (eq : v^2 = algebraMap k J a * u^2 + algebraMap k J d)
    (gen : ∀ S : Subalgebra k J, u ∈ S → v ∈ S → ∀ w : J, w ∈ S) :
    ∀ w : J, ∃ p q : k[X], w = aeval u p + v*aeval u q := by
  let S : Subalgebra k J :=
    { carrier := {w | ∃ p q : k[X], w = aeval u p + v*aeval u q}
      one_mem' := ⟨1,0,by simp⟩
      zero_mem' := ⟨0,0,by simp⟩
      algebraMap_mem' := fun c => ⟨C c,0,by simp⟩
      add_mem' := by
        rintro _ _ ⟨p,q,rfl⟩ ⟨r,s,rfl⟩
        exact ⟨p+r,q+s,by rw [map_add,map_add]; ring⟩
      mul_mem' := by
        rintro _ _ ⟨p,q,rfl⟩ ⟨r,s,rfl⟩
        refine ⟨p*r+(C a*X^2+C d)*q*s,p*s+q*r,?_⟩
        simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,← eq]
        ring }
  exact gen S ⟨X,0,by simp⟩ ⟨0,1,by simp⟩

/-- In a factorial affine norm curve, one affine rational point suffices.
If a is nonsquare, u-x is irreducible by the norm degree but is not prime. -/
theorem rationalSplit [UniqueFactorizationMonoid J] (u v : J) (tu : Transcendental k u)
    (a d : k) (na : a ≠ 0) (eq : v^2 = algebraMap k J a * u^2 + algebraMap k J d)
    (gen : ∀ S : Subalgebra k J, u ∈ S → v ∈ S → ∀ w : J, w ∈ S)
    (x y : k) (pt : y^2 = a*x^2+d) : ∃ r : k, r^2 = a := by
  by_contra! ns
  have form := pairForms u v a d eq gen
  have uniq := pairUnique u v tu a d na ns eq
  let i := algebraMap k J
  let t := X - C x
  let w := u-i x
  have eval : aeval u t = w := by unfold t w i; rw [map_sub,aeval_X,aeval_C]
  have nw : w ≠ 0 := by
    intro bad
    exact tu ((sub_eq_zero.mp bad).symm ▸ isAlgebraic_algebraMap _)
  have nodiv (c : k) : ¬ w ∣ v + i c := by
    rintro ⟨z,hz⟩
    obtain ⟨p,q,rfl⟩ := form z
    have h := (uniq (C c) 1 (t*p) (t*q) (by
      rw [aeval_C,map_one,mul_one,map_mul,map_mul,eval]
      change i c + v = _
      linear_combination hz)).2
    have e := congrArg (Polynomial.eval x) h
    simp [t] at e
  have ir : Irreducible w := by
    refine ⟨fun he => nodiv 0 he.dvd,fun b c e => ?_⟩
    obtain ⟨p,q,rfl⟩ := form b
    obtain ⟨r,s,rfl⟩ := form c
    let l := C a*X^2+C d
    have pair := uniq t 0 (p*r+l*q*s) (p*s+q*r) (by
      rw [eval,map_zero,mul_zero,add_zero,e]
      simp only [l,map_add,map_mul,map_pow,aeval_C,aeval_X,← eq]
      ring)
    have prod : normPoly a d p q * normPoly a d r s = t^2 := by
      calc
        _ = normPoly a d (p*r+l*q*s) (p*s+q*r) := by unfold normPoly l; ring
        _ = _ := by rw [← pair.1,← pair.2]; simp [normPoly]
    have hne : normPoly a d p q * normPoly a d r s ≠ 0 :=
      prod.symm ▸ pow_ne_zero 2 (X_sub_C_ne_zero x)
    have deg := congrArg natDegree prod
    rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
      natDegree_pow,show t.natDegree = 1 from natDegree_X_sub_C x] at deg
    have unit (p q : k[X]) (low : (normPoly a d p q).natDegree ≤ 1)
        (nz : aeval u p + v * aeval u q ≠ 0) : IsUnit (aeval u p + v * aeval u q) := by
      obtain ⟨rfl,hp⟩ := lowNorm a d na ns p q low
      rw [map_zero,mul_zero,add_zero,eq_C_of_natDegree_eq_zero hp,aeval_C] at nz ⊢
      exact (isUnit_iff_ne_zero.mpr (show p.coeff 0 ≠ 0 from
        fun h => nz (by rw [h,map_zero]))).map (algebraMap k J)
    have ne := e ▸ nw
    rcases le_or_gt (normPoly a d p q).natDegree 1 with low|high
    · exact .inl (unit p q low (left_ne_zero_of_mul ne))
    exact .inr (unit r s (by omega) (right_ne_zero_of_mul ne))
  have dv : w ∣ (v+i (-y))*(v+i y) := by
    refine ⟨i a * (u+i x),?_⟩
    have ey := congrArg i pt
    rw [map_pow,map_add,map_mul,map_pow] at ey
    rw [map_neg]
    change v^2 = i a * u^2 + i d at eq
    unfold w
    linear_combination eq - ey
  exact ((UniqueFactorizationMonoid.irreducible_iff_prime.mp ir).dvd_or_dvd dv).elim
    (nodiv _) (nodiv _)
end Norm

section Equations
variable {k σ ι : Type} [Field k] [Fintype σ] [Fintype ι] [IsAlgClosed k]

omit [Fintype σ] in
theorem cutHeight (k : Type) [Field k] (s : Finset σ) :
    let fixed := MvPolynomial.aeval (R := k)
      (fun i : σ => if i ∈ s then 0 else MvPolynomial.X i : σ → MvPolynomial σ k)
    (s.card:ℕ∞) ≤ (RingHom.ker fixed).height := by
  let g (t : Finset σ) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    MvPolynomial.aeval (fun i => if i ∈ t then 0 else MvPolynomial.X i)
  change (s.card:ℕ∞) ≤ (RingHom.ker (g s)).height
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have comp : (g (insert i s)).comp (g s) = g (insert i s) := by
      ext j
      by_cases h : j ∈ s <;> simp [g,h]
    have lt : RingHom.ker (g s) < RingHom.ker (g (insert i s)) := by
      apply lt_of_le_not_ge
      · intro p e
        change g s p = 0 at e
        change g _ p = 0
        exact (DFunLike.congr_fun comp p).symm.trans (by rw [AlgHom.comp_apply,e,map_zero])
      intro rev
      have hz : g s (MvPolynomial.X i) = 0 := rev
        (show g (insert i s) (MvPolynomial.X i) = 0 by simp [g])
      simp [g,hi] at hz
    have ps : (RingHom.ker (g s)).IsPrime := RingHom.ker_isPrime _
    have p : (RingHom.ker (g (insert i s))).IsPrime := RingHom.ker_isPrime _
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)

/-- A common zero different from the origin, by the height of the origin
and the height theorem. The inputs need only vanish there. -/
theorem commonZero (g : ι → MvPolynomial σ k) (low : Fintype.card ι < Fintype.card σ)
    (zero : ∀ i, MvPolynomial.eval (0 : σ → k) (g i) = 0) :
    ∃ t : σ → k, t ≠ 0 ∧ ∀ i, MvPolynomial.eval t (g i) = 0 := by
  let R₁ := MvPolynomial σ k
  let origin := MvPolynomial.eval (0 : σ → k)
  let c := MvPolynomial.C (σ := σ) (R := k)
  let u : R₁ →ₐ[k] R₁ := MvPolynomial.aeval
    (fun i : σ => if i ∈ Finset.univ then 0 else MvPolynomial.X i)
  have uc : u.toRingHom = c.comp origin := by
    apply RingHom.ext
    intro p
    change u p = c (origin p)
    have onX (i : σ) : u (MvPolynomial.X i) = c (origin (MvPolynomial.X i)) := by
      unfold u
      rw [MvPolynomial.aeval_X]
      simp [origin]
    induction p using MvPolynomial.induction_on with
    | C i =>
      rw [show origin (MvPolynomial.C i) = i by simp [origin]]
      exact u.commutes i
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,onX]
  let J := RingHom.ker u
  have memJ (p : MvPolynomial σ k) : p ∈ J ↔ origin p = 0 := by
    change u.toRingHom p = 0 ↔ _
    rw [uc,RingHom.comp_apply,map_eq_zero_iff c (MvPolynomial.C_injective σ k)]
  let I := Ideal.span (Set.range g)
  by_contra! only
  have minimal : J ∈ I.minimalPrimes := by
    refine ⟨⟨RingHom.ker_isPrime _,Ideal.span_le.mpr ?_⟩,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (memJ _).mpr (zero i)
    rintro B ⟨pr,le⟩ _
    intro p hp
    apply (show I.radical ≤ B by
      rw [← pr.radical]
      exact Ideal.radical_mono le)
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k) I]
    intro t ht
    have all (i) : MvPolynomial.eval t (g i) = 0 := ht (g i) (Ideal.subset_span (Set.mem_range_self i))
    have e : t = 0 := by
      by_contra ne
      obtain ⟨i,bad⟩ := only t ne
      exact bad (all i)
    subst t
    exact (memJ _).mp hp
  have hi := cutHeight k (Finset.univ : Finset σ)
  have upper := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range g) minimal
  have bound : (Set.range g).ncard ≤ Fintype.card ι := by
    change Nat.card (Set.range g) ≤ _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_range_le g
  have lt : ((Set.range g).ncard : ℕ∞) < ((Finset.univ : Finset σ).card:ℕ∞) := by
    rw [Finset.card_univ]
    exact_mod_cast bound.trans_lt low
  exact lt.not_ge (hi.trans upper)

abbrev Unknowns (n : ℕ) := Fin 3 × Fin n

def trialPoly (k : Type) [Field k] (n : ℕ) (i : Fin 3) :
    Polynomial (MvPolynomial (Unknowns n) k) :=
  ∑ j : Fin n, monomial j.val (MvPolynomial.X (i,j))

omit [IsAlgClosed k] in
theorem trialCoeff (n : ℕ) (i : Fin 3) (j : Fin n) :
    (trialPoly k n i).coeff j.val = MvPolynomial.X (i,j) := by
  unfold trialPoly
  rw [finsetSum_coeff]
  simp [coeff_monomial,Fin.ext_iff.symm]

theorem trialBound (k : Type) [Field k] (n : ℕ) (i : Fin 3) :
    (trialPoly k n i).natDegree ≤ n := by
  unfold trialPoly
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw [← C_mul_X_pow_eq_monomial]
  exact (natDegree_C_mul_X_pow_le _ _).trans j.isLt.le

theorem trialZero (k : Type) [Field k] (n : ℕ) (i : Fin 3) :
    (trialPoly k n i).map (MvPolynomial.eval (0 : Unknowns n → k)) = 0 := by
  unfold trialPoly
  rw [Polynomial.map_sum]
  simp [Polynomial.map_monomial]

theorem conePoly (a b d : k[X]) :
    ∃ x y z : k[X], ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ b*y^2 = a*x^2+d*z^2 := by
  let m := max a.natDegree (max b.natDegree d.natDegree)
  let n := m+2
  let K₁ := MvPolynomial (Unknowns n) k
  let c : k →+* K₁ := MvPolynomial.C
  let u := trialPoly k n
  let q := (b.map c)*(u 1)^2 - ((a.map c)*(u 0)^2 + (d.map c)*(u 2)^2)
  let g := fun j : Fin (m+2*n+1) => q.coeff j.val
  have low : Fintype.card (Fin (m+2*n+1)) < Fintype.card (Unknowns n) := by
    simp only [Unknowns,Fintype.card_prod,Fintype.card_fin]
    unfold n
    omega
  have ht (p : k[X]) (pm : p.natDegree ≤ m) (i : Fin 3) :
      (p.map c * (u i)^2).natDegree ≤ m+2*n := by
    apply natDegree_mul_le.trans
    rw [natDegree_map,natDegree_pow]
    exact Nat.add_le_add pm (Nat.mul_le_mul_left _ (trialBound k n i))
  have bd : q.natDegree ≤ m+2*n := by
    apply (natDegree_sub_le _ _).trans
    refine max_le (ht b (by unfold m; omega) 1) ((natDegree_add_le _ _).trans ?_)
    exact max_le (ht a (by unfold m; omega) 0) (ht d (by unfold m; omega) 2)
  let val (t : Unknowns n → k) := MvPolynomial.eval t
  let v (t : Unknowns n → k) (i : Fin 3) := (u i).map (val t)
  have form (t : Unknowns n → k) :
      q.map (val t) = b * (v t 1)^2 - (a * (v t 0)^2 + d * (v t 2)^2) := by
    have base : (val t).comp c = RingHom.id _ := by ext; simp [val,c]
    simp only [q,v,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,
      Polynomial.map_pow,Polynomial.map_map,base,Polynomial.map_id]
  have zero (j) : MvPolynomial.eval (0 : Unknowns n → k) (g j) = 0 := by
    have h : q.map (val 0) = 0 := by rw [form]; simp [u,v,val,trialZero]
    change val 0 (q.coeff j.val) = 0
    rw [← coeff_map,h,coeff_zero]
  obtain ⟨t,nt,h⟩ := commonZero g low zero
  have ans : q.map (val t) = 0 := by
    ext j
    rw [coeff_zero,coeff_map]
    by_cases hj : j < m+2*n+1
    · exact h ⟨j,hj⟩
    rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j),map_zero]
  rw [form] at ans
  refine ⟨v t 0,v t 1,v t 2,?_,sub_eq_zero.mp ans⟩
  rintro ⟨z0,z1,z2⟩
  apply nt
  funext p
  obtain ⟨i,j⟩ := p
  have z : v t i = 0 := by fin_cases i <;> assumption
  have eq := congrArg (fun w : k[X] => w.coeff j.val) z
  simpa only [v,u,val,coeff_map,trialCoeff,MvPolynomial.eval_X,coeff_zero,Pi.zero_apply] using eq
end Equations

theorem conicPoint (a d : Kt) :
    (∃ r : Kt, r^2 = a) ∨ ∃ x y : Kt, y^2 = a*x^2+d := by
  let b := algebraMap L[X] Kt
  obtain ⟨x,y,z,nz,eq⟩ := conePoly (a.num*d.denom) (a.denom*d.denom) (d.num*a.denom)
  have na : b a.denom ≠ 0 := RatFunc.algebraMap_ne_zero a.denom_ne_zero
  have nd : b d.denom ≠ 0 := RatFunc.algebraMap_ne_zero d.denom_ne_zero
  have num (c : Kt) : b c.num = c*b c.denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero c.denom_ne_zero)).mp (RatFunc.num_div_denom c)
  have e : (b y)^2 = a * (b x)^2 + d * (b z)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero na nd)
    have p := congrArg b eq
    simp only [map_mul,map_pow,map_add,num] at p
    linear_combination p
  by_cases zero : b z = 0
  · rw [zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at e
    have nx : b x ≠ 0 := by
      intro h
      have ny : b y = 0 := by rw [h] at e; simpa using e
      exact nz ⟨(map_eq_zero_iff _ (RatFunc.algebraMap_injective L)).mp h,
        (map_eq_zero_iff _ (RatFunc.algebraMap_injective L)).mp ny,
        (map_eq_zero_iff _ (RatFunc.algebraMap_injective L)).mp zero⟩
    exact .inl ⟨b y / b x,by rw [div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero _ nx)]⟩
  right
  refine ⟨b x / b z,b y / b z,?_⟩
  rw [div_pow,div_pow,e,add_div,mul_div_cancel_right₀ _ (pow_ne_zero 2 zero),mul_div_assoc]

theorem afterLift (trf : Transcendental ℚ f) (u v : FibreRing f)
    (a d : F) (na : a ≠ 0) (nd : d ≠ 0)
    (eq : v^2 = scalar f a * u^2 + scalar f d) (gen : Generate u v)
    (tu : Transcendental F u) (b : F →+* Kt)
    (hb : ∀ p : ℚ[X], b (param f p) = algebraMap L[X] Kt (p.map (algebraMap ℚ L)))
    : Multiplicative f := by
  obtain ⟨g,inj,plane,base⟩ := extensionMap trf
  obtain ⟨c,hc⟩ := geometricBase f
  let _ := b.toAlgebra
  let _ := c.toAlgebra
  let _ := (c.comp b).toAlgebra
  have : IsScalarTower F Kt (generic f) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have alg : Algebra.IsAlgebraic F Kt := algExtension b hb
  have comm : g.comp (scalar f) = c.comp b := by
    have := parameterFraction trf
    apply IsLocalization.ringHom_ext ℚ[X]⁰
    apply RingHom.ext
    intro p
    change g (scalar f (param f p)) = c (b (param f p))
    rw [base,hb,hc]
  let G : FibreRing f →ₐ[F] generic f := { g with commutes' := DFunLike.congr_fun comm }
  let w := G u
  have tw : Transcendental Kt w := by
    apply upTr (k := F)
    rintro ⟨p,np,hp⟩
    exact tu ⟨p,np,inj (show G (aeval u p) = G 0 by rw [← aeval_algHom_apply,map_zero]; exact hp)⟩
  have eq' : (G v)^2 = c (b a) * (G u)^2 + c (b d) := by
    have sc (x : F) : G (scalar f x) = c (b x) := DFunLike.congr_fun comm x
    rw [← sc,← sc,← map_pow,eq,map_add,map_mul,map_pow]
  have gg (S : Subalgebra Kt (generic f)) (hu : G u ∈ S) (hv : G v ∈ S) :
      ∀ w : generic f, w ∈ S := by
    let T := (S.restrictScalars F).comap G
    have im (z : FibreRing f) : G z ∈ S := gen T hu hv z
    have onA (z : A) : embed f z ∈ S := by
      induction z using MvPolynomial.induction_on with
      | C s =>
        have e := hc (C s)
        rw [show pol f (C s) = MvPolynomial.C s by simp [pol]] at e
        rw [← e]
        exact S.algebraMap_mem _
      | add a t ha ht => rw [map_add]; exact S.add_mem ha ht
      | mul_X a i ha =>
        rw [map_mul]
        apply S.mul_mem ha
        have e : G (j f (MvPolynomial.X i)) = embed f (MvPolynomial.X i) := by
          change g _ = _
          rw [plane]; simp [extend]
        exact e ▸ im _
    intro x
    obtain ⟨⟨z,⟨_,q,hq,rfl⟩⟩,e⟩ := IsLocalization.surj (denominators f) x
    change x * embed f (pol f q) = embed f z at e
    have n := RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hq)
    have k : x = embed f z * c (algebraMap L[X] Kt q)⁻¹ := by
      rw [← e,← hc,mul_assoc,← map_mul,mul_inv_cancel₀ n,map_one,mul_one]
    rw [k]
    exact S.mul_mem (onA z) (S.algebraMap_mem _)
  have rootEx : ∃ r : Kt, r^2 = b a := by
    rcases conicPoint (b a) (b d) with yes|⟨x,y,pt⟩
    · exact yes
    exact rationalSplit w (G v) tw (b a) (b d) ((map_ne_zero_iff _ b.injective).mpr na)
      eq' gg x y pt
  obtain ⟨r,root⟩ := rootEx
  have nr : r ≠ 0 := by
    intro zero
    have e := (map_ne_zero_iff _ b.injective).mpr na
    rw [← root,zero] at e
    simp at e
  rw [← root] at eq'
  obtain ⟨e,he⟩ := normIso w (G v) tw r (b d) nr ((map_ne_zero_iff _ b.injective).mpr nd) eq' gg
  refine ⟨e.symm,fun p => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  exact (hc _).symm.trans (he _).symm

/-- A single closed degree-two mark, with no rationality or splitting assumption. -/
theorem closedChart (reg : Regular f) (h : R27Degree70.Stable z τ B P tr 0)
    (x : Mark P) (two : weight P x = 2) (one : ∀ y : Mark P, y = x) :
    R27Marks69.Two.Chart f := by
  obtain ⟨u,v,a,d,na,nd,eq,gen,tu,_⟩ := conic z τ B P tr reg h x two one
  obtain ⟨b,hb⟩ := fieldExtension tr
  exact chartOfUnit (afterLift tr u v a d na nd eq gen tu b hb)

theorem weightTwo (hd : 0 < f.totalDegree) (reg : Regular f) (h : R27Degree70.Stable z τ B P tr 0)
    (two : (∑ x, weight P x) = 2) : R27Marks69.Two.Chart f := by
  rcases twoCases z τ B P tr hd reg h two with yes|⟨x,a,b⟩
  · exact yes
  exact closedChart z τ B P tr reg h x a b


/-- Thus the entire nonpositive branch is impossible on the original arc,
even before composition and the section hypotheses are used. -/
theorem forcedPositive {s t : ℝ} (hs : s < t) (hd : 2 < f.totalDegree) (reg : Regular f)
    (arc : ArcPair s t (liftRat f)) (neg : ¬ Multiplicative f) {γ : ℕ}
    (h : R27Degree70.Stable z τ B P tr γ) :
    2 < 2*γ + ∑ x, weight P x := by
  obtain ⟨w,hw⟩ := P.punctured tr
  let x : Mark P := ⟨w,hw⟩
  have pos := ((counted P tr x).2.1).trans_le (Finset.single_le_sum
    (f := weight P) (fun i _ => Nat.zero_le _) (Finset.mem_univ x))
  by_contra! small
  have zero : γ = 0 := by omega
  subst γ
  rcases (show (∑ i, weight P i) = 1 ∨ (∑ i, weight P i) = 2 by omega) with a|b
  · obtain ⟨rat,only⟩ := singlePoint P tr a x
    obtain ⟨u,nu,o⟩ := simplePoleZero z τ B P tr reg h x
    have line := R27Marks69.simple z τ B P tr reg x rat only u nu o
    exact (noCoordinate hs hd arc).2 (.inl (oneMarkLine hd reg line))
  exact neg (splitLaurent (R27Marks69.Two.forcedSplit (weightTwo z τ B P tr
    (by omega) reg h b)))

/-- On the composed side, positive signed degree itself forces rigidity.
Every lift at every positive power pays at least the indicated total loss. -/
theorem rigidCost (hd : 0 < f.totalDegree) (reg : Regular f) (comp : Composed z.fixed)
    {γ : ℕ} (h : R27Degree70.Stable z τ B P tr γ)
    (pos : 0 < signed z τ B P tr) :
    RigidPole z.fixed ∧
      ∀ (m : ℕ), 0 < m → ∀ V : Submodule ℚ R, R27Degree70.Lift z τ B P tr m V →
        ∀ [Fintype (Vert z τ B)],
          (m:ℤ) * signed z τ B P tr ≤ ((∑ i, loss z τ B m V i : ℕ):ℤ) + γ := by
  have r : RigidPole z.fixed := by
    by_contra nr
    exact pos.ne' (frameZero z τ B P tr hd reg comp nr)
  refine ⟨r,fun m hm V l _ => ?_⟩
  exact price z τ B P tr h m V l ((commonLimit z.fixed hd comp m).2 r hm)

open EndCharts64 in
theorem determinantOrders :
    let M := tensor (R27Canonical64.K z.y) z.fixed.C.F
    ∃ e : z.fixed.bundle ≅ M,
      B.C.Compatible M (fun i => e.hom.app _ (B.s i)) ∧
      (∀ i x hx, OAI.NumberTheory.Vojta.Generates M (e.hom.app _ (B.s i)) x hx) ∧
      ∀ (choice : Mark P → B.C.I), (∀ x, P.q x.val ∈ B.C.U (choice x)) →
        let k := fun x => ((D).v x).v (b z.y B.C (choice x))
        deg k = signed z τ B P tr ∧
        (R27Degree70.Frame z τ B P tr → ∀ x, k x = ordinary z τ B P tr x + 1) := by
  intro M
  obtain ⟨e,compat,gen⟩ := Marks69Apply.determinant z B
  refine ⟨e,compat,gen,?_⟩
  intro choice hx k
  have eq (x : Mark P) : k x = ((D).v x).v ((D).a x) :=
    (Marks69Apply.unitChange z B τ P tr x (choice x) (hx x)).2.2
  exact ⟨Finset.sum_congr rfl (fun x _ => congrArg (· * (weight P x : ℤ)) (eq x)),
    fun frame x => (eq x).trans (compareOrder z τ B P tr frame x).2⟩

def TestsAt : Prop :=
  letI := (P.finite tr).fintype
  ∀ γ, R27Degree70.Stable z τ B P tr γ →
    (2 < 2*γ + ∑ x, weight P x →
      R27Degree70.Frame z τ B P tr ∧ Duality z τ B P tr (ordinary z τ B P tr) ∧
        Budget z τ B P tr γ)

omit [Fintype (Mark P)] in
theorem liftGeometry (reg : Regular f) (p : TestsAt z τ B P tr) :
    GeometryAt z τ B P tr := by
  let _ := (P.finite tr).fintype
  intro γ h
  refine ⟨p γ h,fun eq x a b => ?_⟩
  subst γ
  exact closedChart z τ B P tr reg h x a b

end Closed

def Tests : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal R27Composed67.tails67) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
    RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
    Composed z.fixed →
    let τ := Classical.choice (Trace.history (lt_trans (by decide : 0 < 2) hd) z.valid)
    let B := Classical.choice (R27Marks69.anchored z)
    TestsAt z τ B P (nonconstant (domainRegular f _ ns).1)

theorem sufficient (g : Tests) : R27Degree70.Geometry := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res cases neg comp
  let τ := Classical.choice (Trace.history (lt_trans (by decide : 0 < 2) hd) z.valid)
  exact liftGeometry z τ (Classical.choice (R27Marks69.anchored z)) P _ (domainRegular f _ ns)
    (g s t f hs hd hi hu ns arc cl gi cmp sm miss small res cases neg comp)

open Marks69Apply.Shear in
theorem cubicIndex :
    let h : 1 < 3 := by decide
    let P := family 3 h
    letI := (P.finite (tr 3 h)).fintype
    R27Degree70.Stable (endAt 3 h) (path 3 h) (atlas 3 h) P (tr 3 h) 0 := by
  intro h P
  let _ := (P.finite (tr 3 h)).fintype
  have pos : 0 < (Marks69Apply.Shear.f 3).totalDegree := by rw [Marks69Apply.Shear.deg 3 h]; decide
  obtain ⟨γ,g,_⟩ := stable (endAt 3 h) (path 3 h) (atlas 3 h) P (tr 3 h) pos (reg 3 h)
  obtain ⟨w,hw⟩ := P.punctured (tr 3 h)
  let x : Mark P := ⟨w,hw⟩
  obtain ⟨_,o⟩ := singlePoint P (tr 3 h) (Marks69Apply.Shear.unique 3 h) x
  have zero := lineIndex (endAt 3 h) (path 3 h) (atlas 3 h) P (tr 3 h) (reg 3 h) g x
    (atMark 3 h x).2.2.2 o ⟨j _ Marks69Apply.Shear.x,
      by rw [toField_j]; exact Seat59.inc_ne (MvPolynomial.X_ne_zero _),
      by rw [toField_j]; exact (atMark 3 h x).1⟩
  exact zero ▸ g

theorem guarded (h : Degree70Freeze.Target) : Tests := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res cases neg comp
  have pay := R27Marks69.geometric h
  exact ((noCoordinate hs hd arc).2
    (R27Composed67.composed _ pay s t f hs hd hi hu ns arc cl gi cmp sm miss small res
      cases neg comp)).elim

theorem equivalence : Tests ↔ Degree70Freeze.Target :=
  ⟨fun g => R27Degree70.remaining (sufficient g),guarded⟩

theorem consumer : Degree70Freeze.Consumer := by
  intro input
  have loc := R27Marks69.selected R27Composed67.tails67 input
  have pay := R27Log68.payment _ (R27Log68.inputOfLocal _ loc)
  exact ⟨loc,pay,fun trans => ⟨R27Composed67.frontier _ trans pay,
    fun tv planes => R27Composed67.finalApplication tv trans pay planes⟩⟩

theorem finalOriginal : Degree70Freeze.Final := by
  intro input trans tv planes
  exact ((consumer input).2.2 trans).2 tv planes

theorem strongest (g : R27Degree70.Geometry)
    (trans : TransverseInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  finalOriginal (R27Degree70.remaining g) trans tv planes

theorem viaPositive (g : Tests) (trans : TransverseInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  strongest (sufficient g) trans tv planes

end Degree70Apply
end
