import SharpMordellConjecture
import BombieriLangHeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

noncomputable section
open scoped LaurentSeries PowerSeries BigOperators Matrix
open SharpMordellConjecture.Arithmetic.MilnorWood
open NumberField

namespace Wave10Core

variable {F : Type} [Field F]

/-- Catalan generating series before substitution. -/
def catSeries (F : Type) [Field F] : PowerSeries F :=
  PowerSeries.mk fun n => (catalan n : F)

private theorem cat_eq : catSeries F = 1 + (catSeries F ^ 2) * PowerSeries.X := by
  ext n
  cases n with
  | zero => simp [catSeries]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by simp), zero_add,
      ← pow_one (PowerSeries.X : PowerSeries F), PowerSeries.coeff_mul_X_pow]
    simp only [sq, PowerSeries.coeff_mul, catSeries,
      PowerSeries.coeff_mk, catalan_succ', Nat.cast_sum, Nat.cast_mul]

private def branch (F : Type) [Field F] : PowerSeries F := 1 - catSeries F * PowerSeries.X

private theorem branch_sq : branch F ^ 2 = branch F - PowerSeries.X := by
  unfold branch
  linear_combination -PowerSeries.X * (congrArg (fun p : PowerSeries F => p) (cat_eq (F := F)))

/-- The degree-zero unit in the Catalan chart, with parameter q = 2 μ⁴. -/
def discUnit (q : F) : F⸨X⸩ :=
  ((PowerSeries.expand 4 (by decide) (PowerSeries.rescale (-q) (branch F)) : PowerSeries F) : F⸨X⸩)

def mon (i : ℤ) : F⸨X⸩ := HahnSeries.single i 1

private theorem mon_mul (i j : ℤ) : (mon i : F⸨X⸩) * mon j = mon (i+j) := by
  simp [mon, HahnSeries.single_mul_single]

private theorem unit_sq (q : F) :
    discUnit q ^ 2 = discUnit q + algebraMap F F⸨X⸩ q * mon 4 := by
  let h := congrArg (fun p : PowerSeries F =>
    ((PowerSeries.expand 4 (by decide) (PowerSeries.rescale (-q) p) : PowerSeries F) : F⸨X⸩))
    (branch_sq (F := F))
  simpa [discUnit, map_sub, PowerSeries.rescale_X, PowerSeries.expand_X, PowerSeries.expand_C,
    PowerSeries.coe_X, PowerSeries.coe_C, PowerSeries.coe_mul, PowerSeries.coe_pow,
    PowerSeries.coe_sub, LaurentSeries.algebraMap_apply, HahnSeries.single_pow, mon] using h

/-- μ²x(μt), −μ³y(μt), and their common pole translates. -/
def window (d : ℕ) (q : F) : F⸨X⸩ := mon (-(d : ℤ)) * discUnit q

theorem window_square (q : F) :
    window 2 q ^ 2 = window 4 q + algebraMap F F⸨X⸩ q := by
  unfold window
  rw [mul_pow, unit_sq, mul_add, sq, mon_mul, mul_left_comm, mon_mul]
  simp [mon]

def x : ℚ⸨X⸩ := window 2 2
def y : ℚ⸨X⸩ := -window 3 2

private theorem window_product (i j : ℕ) (q : F) :
    mon (-(i : ℤ)) * window j q = window (i+j) q := by
  rw [window, ← mul_assoc, mon_mul]
  simp [window, add_comm]

theorem curve_equation : y ^ 2 = x ^ 3 - 2*x := by
  have h₁ : mon (-1) * x = window 3 (2 : ℚ) := window_product 1 2 2
  have h₂ : mon (-2) * x = window 4 (2 : ℚ) := window_product 2 2 2
  have hs : x ^ 2 = window 4 (2 : ℚ) + 2 := by simpa [x] using window_square (2 : ℚ)
  have hm : (mon (-1) : ℚ⸨X⸩) ^ 2 = mon (-2) := by rw [sq, mon_mul]; rfl
  rw [y, neg_sq, ← h₁, mul_pow, hm]
  linear_combination -x * (hs.trans (congrArg (· + 2) h₂.symm))

private theorem coeff_branch_succ (n : ℕ) :
    PowerSeries.coeff (n+1) (branch F) = -(catalan n : F) := by
  rw [branch, map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by simp), zero_sub,
    ← pow_one (PowerSeries.X : PowerSeries F), PowerSeries.coeff_mul_X_pow]
  simp [catSeries]

private theorem coeff_branch_zero : PowerSeries.coeff 0 (branch F) = 1 := by
  simp [branch]

private theorem unit_coeff (q : F) (n : ℤ) : (discUnit q).coeff n =
    if n < 0 then 0 else if 4 ∣ n.natAbs then
      (-q)^(n.natAbs/4) * PowerSeries.coeff (n.natAbs/4) (branch F) else 0 := by
  simp only [discUnit, PowerSeries.coeff_coe, PowerSeries.coeff_expand, PowerSeries.coeff_rescale]

private theorem unit_zero (q : F) : (discUnit q).coeff 0 = 1 := by
  simp [unit_coeff, coeff_branch_zero]

private theorem window_coeff (d : ℕ) (q : F) (i : ℤ) :
    (window d q).coeff i = (discUnit q).coeff (i+d) := by
  simp [window, mon, HahnSeries.coeff_single_mul]

private theorem order_of_first {f : F⸨X⸩} {i : ℤ} (hi : f.coeff i ≠ 0)
    (h : ∀ j < i, f.coeff j = 0) : f.order = i := by
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hi)
  by_contra! hlt
  have hz := h _ hlt
  rw [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq_zero] at hz
  simp [hz] at hi

theorem window_initial (d : ℕ) (q : F) :
    (window d q).order = -(d : ℤ) ∧ (window d q).leadingCoeff = 1 := by
  have hc : (window d q).coeff (-(d:ℤ)) = 1 := by simp [window_coeff, unit_zero]
  have ho := order_of_first (hc ▸ one_ne_zero) (fun j hj => by
    rw [window_coeff, unit_coeff, ite_eq_left_iff.mpr (by omega)])
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hc]⟩

open Polynomial in
abbrev Coord := QuadraticAlgebra ℚ[X] (X^3 - 2*X) 0

open Polynomial in
def Xc : Coord := .C X
def Yc : Coord := ⟨0,1⟩

open Polynomial in
def pointMap {S : Type} [CommRing S] [Algebra ℚ S] (u v : S)
    (h : v^2 = u^3 - 2*u) : Coord →ₐ[ℚ] S where
  toFun z := aeval u z.re + aeval u z.im * v
  map_zero' := by simp
  map_one' := by change aeval u 1 + aeval u 0 * v = 1; simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
      map_sub, map_pow, aeval_X, map_ofNat, zero_mul, add_zero]
    linear_combination -(aeval u a.im * aeval u b.im) * h
  commutes' r := by change aeval u (C r) + aeval u 0 * v = _; simp

private theorem pointMap_X {S : Type} [CommRing S] [Algebra ℚ S] (u v : S) (h) :
    pointMap u v h Xc = u := by simp [pointMap, Xc]

private theorem pointMap_Y {S : Type} [CommRing S] [Algebra ℚ S] (u v : S) (h) :
    pointMap u v h Yc = v := by simp [pointMap, Yc]

def embed : Coord →ₐ[ℚ] ℚ⸨X⸩ := pointMap x y curve_equation
def A : Subalgebra ℚ ℚ⸨X⸩ := embed.range

private theorem window_mem (k : ℕ) (hk : k ∈ Set.Icc 2 4) : window k (2 : ℚ) ∈ A := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k
  · exact ⟨Xc, pointMap_X ..⟩
  · refine ⟨-Yc, ?_⟩
    change embed (-Yc) = _
    rw [map_neg, embed, pointMap_Y, y, neg_neg]
  · refine ⟨Xc^2 - 2, ?_⟩
    change embed (Xc^2 - 2) = _
    rw [map_sub, map_pow, map_ofNat, embed, pointMap_X, x, window_square]
    simp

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

private theorem unit_four (q : F) (j : ℕ) :
    (discUnit q).coeff (4*(j:ℤ)) = (-q)^j * PowerSeries.coeff j (branch F) := by
  rw [unit_coeff]
  simp [Int.natAbs_mul]

private theorem unit_away (q : F) (i : ℤ) (hi : ¬∃ j : ℕ, i = 4*(j:ℤ)) :
    (discUnit q).coeff i = 0 := by
  rw [unit_coeff]
  split_ifs with hn hd
  · rfl
  · obtain ⟨j,hj⟩ := hd
    exfalso
    apply hi
    exact ⟨j, by omega⟩
  · rfl

private theorem chart_window {S : Type} [Field S] [Algebra ℚ S] (μ : S) (hμ : μ ≠ 0)
    (k : ℕ) : μ^k • chart μ hμ (window k 2) = window k (2*μ^4) := by
  ext i
  change μ^k * (μ^i * algebraMap ℚ S ((window k 2).coeff i)) = _
  simp only [window_coeff, ← mul_assoc, ← zpow_natCast μ k, ← zpow_add₀ hμ]
  rw [add_comm (k:ℤ) i]
  by_cases hi : ∃ j : ℕ, i+k = 4*(j:ℤ)
  · obtain ⟨j,hj⟩ := hi
    rw [hj, unit_four, unit_four, map_mul, map_pow, map_neg, map_ofNat,
      show (4:ℤ)*(j:ℤ) = ((4*j:ℕ):ℤ) by push_cast; rfl, zpow_natCast, pow_mul,
      show -(2*μ^4) = μ^4*(-2) by ring, mul_pow]
    have hc : algebraMap ℚ S (PowerSeries.coeff j (branch ℚ)) = PowerSeries.coeff j (branch S) := by
      cases j with
      | zero => simp [coeff_branch_zero]
      | succ j => simp [coeff_branch_succ]
    rw [hc]; ring
  · simp [unit_away _ _ hi]

private theorem window_bound (v : AbsoluteValue F ℝ) (q : F)
    (hb : ∀ j : ℕ, v q ^ (j+1) * v (catalan j : F) ≤ 1) (k : ℕ) (i : ℤ) :
    v ((window k q).coeff i) ≤ 1 := by
  rw [window_coeff]
  by_cases hi : ∃ j : ℕ, i+k = 4*(j:ℤ)
  · obtain ⟨j,hj⟩ := hi
    rw [hj, unit_four]
    cases j with
    | zero => simp [coeff_branch_zero]
    | succ j => simpa [coeff_branch_succ] using hb j
  · simp [unit_away _ _ hi]

theorem isDisc_of_catalan {S : Type} [Field S] [Algebra ℚ S] (v : AbsoluteValue S ℝ)
    (μ : S) (hμ : μ ≠ 0) (hb : ∀ j : ℕ, v (2*μ^4)^(j+1) * v (catalan j : S) ≤ 1) :
    IsDisc 1 v ((chart μ hμ).comp A.val) μ := by
  refine ⟨hμ, fun f => chart_initial μ hμ f.1, ?_⟩
  intro k hk
  let b : A := ⟨window k 2, window_mem k hk⟩
  refine ⟨window k (2*μ^4), ?_, (window_initial ..).1, (window_initial ..).2, window_bound v _ hb k⟩
  rw [← chart_window μ hμ k]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)


private theorem x_nonzero : x ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp
  (by rw [x, (window_initial ..).2]; exact one_ne_zero)

private theorem y_nonzero : y ≠ 0 := neg_ne_zero.mpr (HahnSeries.leadingCoeff_ne_zero.mp
  (by rw [(window_initial ..).2]; exact one_ne_zero))

open Polynomial in
private theorem eval_order (p : ℚ[X]) (hp : p ≠ 0) :
    (aeval x p).orderTop = ((-2 * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have hr : (aeval x (C p.leadingCoeff * X^p.natDegree)).orderTop =
      ((-2 * (p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [map_mul, aeval_C, map_pow, aeval_X, HahnSeries.orderTop_mul,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.orderTop_single (leadingCoeff_ne_zero.mpr hp), WithTop.coe_zero, zero_add,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero _ x_nonzero),
      HahnSeries.order_pow, x, (window_initial ..).1]
    congr 1
    simp [mul_comm]
  have he := congrArg (aeval x) p.eraseLead_add_C_mul_X_pow
  rw [map_add] at he
  rw [← he]
  by_cases hz : p.eraseLead = 0
  · simpa [hz] using hr
  · have hi := eval_order p.eraseLead hz
    have hd := p.lt_natDegree_of_mem_eraseLead_support (natDegree_mem_support_of_nonzero hz)
    rw [HahnSeries.orderTop_add_eq_right, hr]
    rw [hr, hi, WithTop.coe_lt_coe]
    omega
termination_by p.natDegree
decreasing_by exact p.lt_natDegree_of_mem_eraseLead_support (Polynomial.natDegree_mem_support_of_nonzero hz)

private theorem y_order : y.orderTop = ((-3:ℤ) : WithTop ℤ) := by
  rw [y, HahnSeries.orderTop_neg, ← HahnSeries.order_eq_orderTop_of_ne_zero (neg_ne_zero.mp y_nonzero),
    (window_initial ..).1]
  rfl

/-- The two parity classes of nonzero Laurent normal forms. -/
private theorem normal_order (z : Coord) (hz : z ≠ 0) :
    ∃ n : ℕ, (embed z).orderTop = ((-2*(n:ℤ) : ℤ) : WithTop ℤ) ∨
      (embed z).orderTop = ((-2*(n:ℤ)-3 : ℤ) : WithTop ℤ) := by
  change ∃ n : ℕ, (Polynomial.aeval x z.re + Polynomial.aeval x z.im*y).orderTop = _ ∨
    (Polynomial.aeval x z.re + Polynomial.aeval x z.im*y).orderTop = _
  by_cases hq : z.im = 0
  · have hp : z.re ≠ 0 := fun h => hz (QuadraticAlgebra.ext h hq)
    exact ⟨_, Or.inl (by simpa [hq] using eval_order _ hp)⟩
  · have hqy : (Polynomial.aeval x z.im * y).orderTop =
        ((-2*(z.im.natDegree:ℤ)-3 : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, eval_order _ hq, y_order, ← WithTop.coe_add]; rfl
    by_cases hp : z.re = 0
    · exact ⟨_, Or.inr (by simpa [hp] using hqy)⟩
    · have hpo := eval_order _ hp
      by_cases hlt : -2*(z.re.natDegree:ℤ) < -2*(z.im.natDegree:ℤ)-3
      · exact ⟨_, Or.inl ((HahnSeries.orderTop_add_eq_left (by rw [hpo,hqy]; exact_mod_cast hlt)).trans hpo)⟩
      · have hgt : -2*(z.im.natDegree:ℤ)-3 < -2*(z.re.natDegree:ℤ) := by omega
        exact ⟨_, Or.inr ((HahnSeries.orderTop_add_eq_right (by rw [hpo,hqy]; exact_mod_cast hgt)).trans hqy)⟩

private theorem embed_injective : Function.Injective embed := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra hn
  obtain ⟨n,h|h⟩ := normal_order z hn <;> rw [hz, HahnSeries.orderTop_zero] at h <;> exact WithTop.top_ne_coe h

def coordEquiv : Coord ≃ₐ[ℚ] A := AlgEquiv.ofInjective embed embed_injective
def mark : Fin 1 → A →ₐ[ℚ] ℚ := fun _ => (pointMap 2 2 (by norm_num)).comp coordEquiv.symm.toAlgHom

private theorem marked_window (k : ℕ) (hk : k ∈ Set.Icc 2 4) (i : Fin 1) :
    mark i ⟨window k 2, window_mem k hk⟩ = (if k = 3 then -2 else 2) := by
  have lift (z : Coord) (hz : embed z = window k 2) :
      mark i ⟨window k 2, window_mem k hk⟩ = pointMap 2 2 (by norm_num) z := by
    have h : (⟨window k 2, window_mem k hk⟩ : A) = coordEquiv z := Subtype.ext hz.symm
    rw [h]; simp [mark]
  obtain ⟨hl,hu⟩ := hk
  interval_cases k
  · rw [lift Xc (pointMap_X ..), pointMap_X]; decide
  · rw [lift (-Yc) (by rw [map_neg, embed, pointMap_Y, y, neg_neg]), map_neg, pointMap_Y]
    decide
  · rw [lift (Xc^2-2) (by rw [map_sub, map_pow, map_ofNat, embed, pointMap_X, x, window_square]; simp),
      map_sub, map_pow, map_ofNat, pointMap_X]
    norm_num

private theorem pointed_orders (f : ℚ⸨X⸩) (hf : f ∈ A) : f.order ≤ 0 ∧ f.order ≠ -1 := by
  obtain ⟨z,rfl⟩ := hf
  change (embed z).order ≤ 0 ∧ (embed z).order ≠ -1
  by_cases he : embed z = 0
  · simp [he]
  have hz : z ≠ 0 := fun h => he (by simp [h])
  obtain ⟨n,h|h⟩ := normal_order z hz <;>
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero he, WithTop.coe_eq_coe] at h <;> omega

private theorem gap_set : {k : ℕ | ∀ f ∈ A, f.order ≠ -(k:ℤ)} = {1} := by
  ext k
  constructor
  · intro h
    by_contra hk
    have hne : k ≠ 1 := hk
    by_cases hev : Even k
    · obtain ⟨j,hj⟩ := hev
      exact h (x^j) (A.pow_mem (window_mem 2 (by decide)) _) (by
        rw [HahnSeries.order_pow, x, (window_initial ..).1]; simp; omega)
    · have hn : k = 2*((k-3)/2)+3 := by rw [Nat.even_iff] at hev; omega
      let j := (k-3)/2
      have hy' : y ∈ A := ⟨Yc, pointMap_Y ..⟩
      exact h (x^j*y) (A.mul_mem (A.pow_mem (window_mem 2 (by decide)) _) hy') (by
        rw [HahnSeries.order_mul (pow_ne_zero _ x_nonzero) y_nonzero,
          HahnSeries.order_pow, x, (window_initial ..).1]
        have ho := y_order
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero y_nonzero, WithTop.coe_eq_coe] at ho
        simp [ho, j]; omega)
  · rintro (rfl : k = 1)
    exact fun f hf => (pointed_orders f hf).2


private theorem C_aeval (p : Polynomial ℚ) : Polynomial.aeval Xc p = (.C p : Coord) := by
  let f := IsScalarTower.toAlgHom ℚ (Polynomial ℚ) Coord
  change Polynomial.aeval (f Polynomial.X) p = f p
  rw [Polynomial.aeval_algHom, AlgHom.comp_apply, Polynomial.aeval_X_left_apply]

private theorem coord_hom_ext {B : Type} [CommRing B] [Algebra ℚ B] (f g : Coord →ₐ[ℚ] B)
    (hx : f Xc = g Xc) (hy : f Yc = g Yc) : f = g := by
  ext1 z
  have hz : z = Polynomial.aeval Xc z.re + Polynomial.aeval Xc z.im * Yc := by
    rw [C_aeval,C_aeval]
    apply QuadraticAlgebra.ext <;> simp [Yc]
  rw [hz, map_add, map_add, map_mul, map_mul, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, hx, hy]

private theorem smooth_coord : Algebra.Smooth ℚ Coord := by
  refine ⟨?_, Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.trans (S := Polynomial ℚ) inferInstance inferInstance)⟩
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI f
  let π := Ideal.Quotient.mkₐ ℚ I
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (f Xc)
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (f Yc)
  change π u = f Xc at hu
  change π v = f Yc at hv
  have hc : Yc^2 = Xc^3-2*Xc := by
    apply QuadraticAlgebra.ext <;> simp [Xc, Yc, pow_succ, -QuadraticAlgebra.C_ofNat,
      show (2 : Coord) = QuadraticAlgebra.C 2 by rfl]
  let e := v^2-u^3+2*u
  have he : π e = 0 := by
    simp only [e, map_add, map_sub, map_pow, map_mul, map_ofNat, hu, hv]
    have h := congrArg f hc
    simp only [map_sub, map_pow, map_mul, map_ofNat] at h
    linear_combination h
  have heI := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp he
  have he2 : e^2 = 0 := by
    have h : e*e ∈ I^2 := by rw [sq]; exact Ideal.mul_mem_mul heI heI
    rwa [hI, Ideal.mem_bot, ← sq] at h
  let d := algebraMap ℚ B (1/16)
  have hd : 16*d = 1 := calc
    _ = algebraMap ℚ B (16*(1/16)) := by rw [map_mul,map_ofNat]
    _ = 1 := by norm_num
  let a := 2*d*(3*u^2-2*2)
  let b := 9*d*u*v
  have hlin : (3*u^2-2)*a - 2*v*b = 1 - 18*d*u*e := by
    dsimp [a,b,e]; linear_combination hd
  have hc' : (v+e*b)^2 = (u+e*a)^3-2*(u+e*a) := by
    apply sub_eq_zero.mp
    calc
      _ = e-e*((3*u^2-2)*a-2*v*b)+e^2*(b^2-3*u*a^2-e*a^3) := by dsimp [e]; ring
      _ = 0 := by rw [hlin,he2]; linear_combination (18*d*u)*he2
  refine ⟨pointMap (u+e*a) (v+e*b) hc', coord_hom_ext _ _ ?_ ?_⟩
  · change π (pointMap _ _ hc' Xc) = _
    rw [pointMap_X, map_add, map_mul, he, zero_mul, add_zero, hu]
  · change π (pointMap _ _ hc' Yc) = _
    rw [pointMap_Y, map_add, map_mul, he, zero_mul, add_zero, hv]

theorem pointed : IsPointedCurve 1 A := by
  let _ := smooth_coord
  exact ⟨Algebra.Smooth.of_equiv coordEquiv, fun f hf => (pointed_orders f hf).1,
    by rw [gap_set, Set.encard_singleton]; rfl⟩

private theorem marked_disc_of_catalan {S : Type} [Field S] [Algebra ℚ S] (v : AbsoluteValue S ℝ)
    (μ : S) (hμ : μ ≠ 0) (hb : ∀ j : ℕ, v (2*μ^4)^(j+1) * v (catalan j : S) ≤ 1)
    (hq : ∀ k ∈ Set.Icc 2 4, v (2*μ^k) ≤ 1) :
    IsMarkedDisc 1 mark v ((chart μ hμ).comp A.val) μ := by
  classical
  refine ⟨hμ, fun f => chart_initial μ hμ f.1, ?_⟩
  intro k hk
  let b : A := ⟨window k 2, window_mem k hk⟩
  refine ⟨Finsupp.single b (μ^k), window k (2*μ^4), ?_, (window_initial ..).1,
    (window_initial ..).2, window_bound v _ hb k, ?_⟩
  · simpa [b] using (chart_window μ hμ k).symm
  · intro i
    have h := marked_window k hk i
    change mark i b = _ at h
    simp only [Finsupp.sum_single_index, zero_mul, h]
    split_ifs <;> simpa [mul_comm] using hq k hk

private theorem fourth_root_field : ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (a : K), a^4 = 2 := by
  let r := Real.sqrt (Real.sqrt 2)
  have hr : r^4 = 2 := by
    dsimp [r]; rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  have hi : IsIntegral ℚ r := ⟨Polynomial.X^4 - Polynomial.C 2,
    Polynomial.monic_X_pow_sub_C _ (by decide), by simp [hr]⟩
  let L := IntermediateField.adjoin ℚ {r}
  let _ : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hi
  let _ : NumberField L := {}
  exact ⟨L, inferInstance, inferInstance, ⟨r, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    Subtype.ext hr⟩

private theorem root_norm {K : Type} [Field K] [NumberField K] (a : K) (ha : a^4=2)
    (v : InfinitePlace K) : v a ^ 4 = 2 := by
  rw [← map_pow, ha]; exact v.map_natCast 2

private theorem finite_disc_data {K : Type} [Field K] [NumberField K] (a : K) (ha : a^4=2)
    (v : FinitePlace K) :
    (∀ j : ℕ, v (2*(a⁻¹)^4)^(j+1)*v (catalan j : K) ≤ 1) ∧
    (∀ k ∈ Set.Icc 2 4, v (2*(a⁻¹)^k) ≤ 1) := by
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  have H (n : ℕ) : v (n:K) ≤ 1 :=
    (show IsNonarchimedean v.1 from v.add_le).apply_natCast_le_one (map_zero_le v.1 1) (map_one v.1)
  have hv : v a ≤ 1 := by
    have he : v a ^ 4 ≤ 1 := by rw [← map_pow, ha]; exact H 2
    exact le_of_not_gt fun hg => (one_lt_pow₀ hg (by decide : 4 ≠ 0)).not_ge he
  constructor
  · intro j
    simpa [← ha, ← mul_pow, hn] using H (catalan j)
  · intro k hk
    have e : a^(4-k)*a^k=a^4 := by rw [← pow_add, Nat.sub_add_cancel hk.2]
    rw [← ha, ← e, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hn), map_pow]
    exact pow_le_one₀ (apply_nonneg v.1 _) hv

private theorem infinite_disc_data {K : Type} [Field K] [NumberField K] (a : K) (ha : a^4=2)
    (v : InfinitePlace K) :
    (∀ j : ℕ, v (2*(a⁻¹^3)^4)^(j+1)*v (catalan j : K) ≤ 1) ∧
    (∀ k ∈ Set.Icc 2 4, v (2*(a⁻¹^3)^k) ≤ 1) := by
  have h := root_norm a ha v
  have hp : 0 ≤ v a := apply_nonneg v.1 a
  have hv : 1 ≤ v a := by
    by_contra! g
    have := pow_lt_one₀ hp g (by decide : 4 ≠ 0)
    linarith
  have h2 : v (2:K) = 2 := v.map_natCast 2
  have hvq : v (2*(a⁻¹^3)^4) = 1/4 := by
    rw [map_mul, h2, map_pow, map_pow, map_inv₀, ← pow_mul, show 3*4 = 4*3 by decide,
      pow_mul, inv_pow, h]; norm_num
  constructor
  · intro j
    have hb : (catalan j : ℝ) ≤ 4^j := by
      exact_mod_cast (catalan_eq_centralBinom_div j ▸ (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow j))
    rw [hvq, v.map_natCast]
    calc
      _ ≤ (1/4:ℝ)^(j+1)*4^j := by gcongr
      _ = 1/4 := by rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
      _ ≤ 1 := by norm_num
  · intro k hk
    rw [map_mul, h2, map_pow, map_pow, map_inv₀, ← pow_mul, inv_pow]
    apply (mul_inv_le_iff₀' (by positivity)).mpr
    rw [mul_one, ← h]
    exact pow_le_pow_right₀ hv (by have := hk.1; omega)

private theorem height_sum {K : Type} [Field K] [NumberField K] (a : K) (ha : a^4=2) :
    -(∑ v : InfinitePlace K, v.mult * Real.log (v (a⁻¹^3)) +
      ∑ᶠ v : FinitePlace K, Real.log (v (a⁻¹))) =
      Module.finrank ℚ K * ((1/2)*Real.log 2) := by
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  have hl (v : InfinitePlace K) : Real.log (v a) = Real.log 2 / 4 := by
    have he := congrArg Real.log (root_norm a ha v)
    rw [Real.log_pow] at he
    norm_num at he
    linarith
  have hsum (b : K) (hb : b ≠ 0) :
      (∑ v : InfinitePlace K, v.mult * Real.log (v b)) +
      ∑ᶠ v : FinitePlace K, Real.log (v b) = 0 := by
    have hp := NumberField.prod_abs_eq_one hb
    have hnz := hp.trans_ne one_ne_zero
    have he := congrArg Real.log hp
    rw [Real.log_mul (left_ne_zero_of_mul hnz) (right_ne_zero_of_mul hnz),
      Real.log_prod (f := fun i : InfinitePlace K => (i b)^i.mult)
        (fun i _ => pow_ne_zero _ ((map_ne_zero i.1).mpr hb)),
      Real.log_finprod (fun (v : FinitePlace K) => FinitePlace.pos_iff.mpr hb), Real.log_one] at he
    simpa only [Real.log_pow] using he
  have he := hsum a⁻¹ (inv_ne_zero hn)
  simp only [map_pow, Real.log_pow, map_inv₀, Real.log_inv, hl] at he ⊢
  simp only [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at he ⊢
  push_cast at he ⊢
  linarith

/-- Literal adelic certificate on the concrete rational Laurent algebra and at (2,2). -/
theorem heights : HeightLe 1 A ((1/2)*Real.log 2) ∧ MarkedHeightLe 1 mark ((1/2)*Real.log 2) := by
  obtain ⟨K, _, _, a, ha⟩ := fourth_root_field
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  have hfin := FinitePlace.hasFiniteMulSupport (inv_ne_zero hn)
  have hsum := (height_sum a ha).le
  constructor
  · refine ⟨K, inferInstance, inferInstance, inferInstance, fun _ => a⁻¹^3, fun _ => a⁻¹,
      fun v => ⟨_, isDisc_of_catalan v.1 _ (by positivity) (infinite_disc_data a ha v).1⟩,
      fun v => ⟨_, isDisc_of_catalan v.1 _ (inv_ne_zero hn) (finite_disc_data a ha v).1⟩, hfin, hsum⟩
  · refine ⟨K, inferInstance, inferInstance, inferInstance, fun _ => a⁻¹^3, fun _ => a⁻¹,
      fun v => ⟨_, marked_disc_of_catalan v.1 _ (by positivity) (infinite_disc_data a ha v).1
        (infinite_disc_data a ha v).2⟩,
      fun v => ⟨_, marked_disc_of_catalan v.1 _ (inv_ne_zero hn) (finite_disc_data a ha v).1
        (finite_disc_data a ha v).2⟩, hfin, hsum⟩


private theorem deriv_single (n : ℤ) (a : ℚ) :
    LaurentSeries.derivative ℚ (HahnSeries.single n a : ℚ⸨X⸩) =
      HahnSeries.single (n-1) (n*a) := by
  simp [LaurentSeries.derivative, zsmul_eq_mul]

/-- D_t = (3s²)⁻¹ D_s on the formal Laurent field, for t = s³. -/
def dByCube (f : ℚ⸨X⸩) : ℚ⸨X⸩ :=
  HahnSeries.single (-2) (1/3 : ℚ) * LaurentSeries.derivative ℚ f

private theorem dByCube_monomial (n : ℤ) (a : ℚ) :
    dByCube (HahnSeries.single n a) = HahnSeries.single (n-3) (n*a/3) := by
  rw [dByCube,deriv_single,HahnSeries.single_mul_single]
  congr 1 <;> ring_nf

/-- The same parameter change contributes a single Jacobian factor to a logarithmic direction. -/
theorem cubic_log_direction :
    LaurentSeries.derivative ℚ (V := ℚ) (mon 1) / mon 1 = (mon (-1) : ℚ⸨X⸩) ∧
    dByCube (mon 1) / mon 1 = HahnSeries.single (-3) (1/3 : ℚ) := by
  constructor <;> norm_num [mon,deriv_single,dByCube_monomial,HahnSeries.single_div_single]

open Matrix in
theorem cubic_wronskian :
    (Matrix.of fun (i j : Fin 4) => (dByCube^[i.val]) (HahnSeries.single (j.val : ℤ) 1)).det =
      HahnSeries.single (-12) (12/3^6 : ℚ) := by
  let M : Matrix (Fin 4) (Fin 4) ℚ⸨X⸩ := !![1,mon 1,mon 2,mon 3;
    0,HahnSeries.single (-2) (1/3),HahnSeries.single (-1) (2/3),1;
    0,HahnSeries.single (-5) (-2/9),HahnSeries.single (-4) (-2/9),0;
    0,HahnSeries.single (-8) (10/27),HahnSeries.single (-7) (8/27),0]
  have hz : dByCube 0 = 0 := by simp [dByCube]
  have h₁ : dByCube 1 = 0 := by simpa using dByCube_monomial 0 1
  have hn (f : ℚ⸨X⸩) : dByCube (-f) = - dByCube f := by simp [dByCube]
  have he : (Matrix.of fun (i j : Fin 4) =>
      (dByCube^[i.val]) (HahnSeries.single (j.val : ℤ) 1)) = M := by
    ext1 i j
    fin_cases i <;> fin_cases j <;> norm_num [M, mon, Function.iterate_succ_apply',
      dByCube_monomial, hz, hn, h₁]
  rw [he]
  norm_num [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, HahnSeries.single_mul_single]
  ext i
  by_cases hi : i = -12 <;> norm_num [HahnSeries.coeff_add, HahnSeries.coeff_neg,
    HahnSeries.coeff_sub, HahnSeries.coeff_single, hi]

/-- The trace pairing in the integral basis of the quadratic order. -/
theorem trace_gram :
    (Matrix.of fun (i j : Fin 2) =>
      QuadraticAlgebra.trace ((![(1 : QuadraticAlgebra ℤ 7 0), ⟨0,1⟩] i) *
        (![(1 : QuadraticAlgebra ℤ 7 0), ⟨0,1⟩] j))) = !![2,0;0,14] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem trace_index : (!![2,0;0,14] : Matrix (Fin 2) (Fin 2) ℤ).det = 28 ∧
    padicValNat 7 28 = 1 := by
  constructor
  · decide
  · rw [show 28 = 7^1*4 by decide, padicValNat.mul (by decide) (by decide),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 4)]

open BombieriLangHeights.AbcStatement in
/-- Any replacement of the archive's basis of derivations changes its determinant once. -/
theorem change_logJacobian (P : Pair) (b : Module.Basis (Fin P.n) P.K (Derivation ℚ P.K P.K))
    (u : Fin P.n → P.K) :
    ({P with der := b} : Pair).logJacobian u =
    P.logJacobian u * (P.der.toMatrix b).det := by
  unfold Pair.logJacobian
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Module.Basis.toMatrix_apply]
  let ev : Derivation ℚ P.K P.K →ₗ[P.K] P.K :=
    { toFun := fun d => d (u i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hv := congrArg ev (P.der.sum_repr (b j))
  rw [map_sum] at hv
  change (∑ k, (P.der.repr (b j)) k * P.der k (u i)) = b j (u i) at hv
  rw [← hv, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem monomial_log_matrix {K : Type} [Field K] (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    (!![2/u,3/v;5/u,7/v] : Matrix (Fin 2) (Fin 2) K).det = -1/(u*v) ∧
    ((!![2/u,3/v;5/u,7/v] : Matrix (Fin 2) (Fin 2) K) * (!![3,1;2,3]).transpose).det =
      -7/(u*v) := by
  rw [Matrix.det_mul, Matrix.det_transpose]
  constructor <;> simp [Matrix.det_fin_two] <;> field_simp <;> ring

abbrev BlockRing := QuadraticAlgebra ℤ 2 0

private def block (u t : ℤ) (z : BlockRing) : Matrix (Fin 2) (Fin 2) ℤ :=
  let z' := z * (⟨u,t⟩ : BlockRing)
  !![z.re,z'.re;z.im,z'.im]

private def factorAt (d t : ℤ) : BlockRing := ⟨d^2, 2*d*t⟩

/-- Evaluation in the monic Newton basis 1,T,F₀,TF₀,F₀F₁,TF₀F₁. -/
def movingMatrix (t : ℤ) :=
  Matrix.fromBlocks (block 0 t 1) 0 (Matrix.fromRows (block 1 t 1) (block 2 t 1))
    (Matrix.fromBlocks (block 1 t (factorAt 1 t)) 0 (block 2 t (factorAt 2 t))
      (block 2 t (factorAt 2 t * factorAt 1 t)))

theorem moving_determinant (t : ℤ) :
    (movingMatrix t).det = -(16*t^3*(8*t^2-1)^2*(2*t^2-1)) := by
  simp [movingMatrix, Matrix.det_fromBlocks_zero₁₂, block, factorAt,
    Matrix.det_fin_two, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  ring

theorem moving_valuation (m : ℕ) (hm : 0 < m) :
    padicValInt 7 (movingMatrix ((7:ℤ)^m)).det = 3*m := by
  let t : ℤ := 7^m
  have hd : 7 ∣ t := dvd_pow_self _ (by omega)
  have unit (a : ℤ) : ¬ (7:ℤ) ∣ a*t^2-1 := by
    have hd' : 7 ∣ a*t^2 := dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ (by decide))) _
    omega
  have u8 := unit 8
  have u2 := unit 2
  have hn (a : ℤ) (hu : ¬ (7:ℤ) ∣ a) : a ≠ 0 := by rintro rfl; simp at hu
  have hv (a : ℤ) (hu : ¬ (7:ℤ) ∣ a) : padicValInt 7 a = 0 :=
    padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr hu))
  rw [moving_determinant]
  change padicValInt 7 (-(16*t^3*(8*t^2-1)^2*(2*t^2-1))) = _
  have ht : t ≠ 0 := pow_ne_zero _ (by decide)
  have ht3 : t^3 ≠ 0 := pow_ne_zero _ ht
  have h8 := hn _ u8
  have h2 := hn _ u2
  have hval : padicValInt 7 (t^3) = 3*m := by
    simp [padicValInt, t, Int.natAbs_pow, padicValNat.pow]
  have hval8 : padicValInt 7 ((8*t^2-1)^2) = 0 := by
    rw [sq,padicValInt.mul h8 h8,hv _ u8,zero_add]
  have hv16 : padicValInt 7 16 = 0 := hv _ (by decide)
  rw [show ∀ a:ℤ, padicValInt 7 (-a) = padicValInt 7 a from fun a => by simp [padicValInt],
    padicValInt.mul (mul_ne_zero (mul_ne_zero (by decide) ht3) (pow_ne_zero _ h8)) h2,
    padicValInt.mul (mul_ne_zero (by decide) ht3) (pow_ne_zero _ h8),
    padicValInt.mul (by decide) ht3,hv16,hval,hval8,hv _ u2]
  omega

theorem residual_seven (m : ℕ) (hm : 0 < m) :
    (padicValInt 7 (movingMatrix ((7:ℤ)^m)).det : ℤ) -
      padicValNat 7 ((7^m)^3) = 0 := by
  rw [moving_valuation m hm, padicValNat.pow, padicValNat.prime_pow]
  simp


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
      ((p:ℚ⸨X⸩)*D (q:ℚ⸨X⸩)+(q:ℚ⸨X⸩)*D (p:ℚ⸨X⸩))*(mon_mul (F:=ℚ) i j)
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
local instance : Algebra ℚ ℚ⸨X⸩ := HahnSeries.powerSeriesAlgebra ℤ ℚ

/-- Coefficient of the invariant differential dx/(2y) in the t chart. -/
def w : ℚ⸨X⸩ := D x/(2*y)

private theorem wx : formalD x = 2*y*w := by
  change D x = 2*y*(D x/(2*y))
  field_simp [y_nonzero]

private theorem wy : formalD y = (3*x^2-2)*w := by
  have h := congrArg formalD curve_equation
  simp only [map_sub, Derivation.leibniz_pow, Derivation.leibniz, show formalD 2 = 0 from formalD.map_natCast 2,
    nsmul_eq_mul, smul_eq_mul, mul_zero, add_zero] at h
  norm_num at h
  apply mul_left_cancel₀ (show 2*y ≠ 0 from mul_ne_zero (by norm_num) y_nonzero)
  rw [wx] at h
  linear_combination h

theorem w_initial : w.order = 0 ∧ w.coeff 0 = 1 := by
  have hx := (window_initial 2 (2:ℚ))
  have hc : x.coeff (-2) = 1 := by rw [x,window_coeff]; norm_num [unit_zero]
  have hdc : (D x).coeff (-3) = -2 := by rw [D_coeff]; norm_num [hc]
  have hdo : (D x).order = -3 := by
    apply order_of_first (hdc.trans_ne (by decide))
    intro j hj
    rw [D_coeff,HahnSeries.coeff_eq_zero_of_lt_order (show j+1 < x.order by rw [x,hx.1]; omega),mul_zero]
  have hyc : (2*y).leadingCoeff = -2 := by
    rw [HahnSeries.leadingCoeff_mul, y, HahnSeries.leadingCoeff_neg, (window_initial ..).2]
    rw [show (2:ℚ⸨X⸩) = HahnSeries.single 0 (2:ℚ) from (map_ofNat HahnSeries.C 2).symm,
      HahnSeries.leadingCoeff_of_single]; norm_num
  have hdn : D x ≠ 0 := fun h => by rw [h] at hdc; norm_num at hdc
  have hw : w ≠ 0 := div_ne_zero hdn (mul_ne_zero (by norm_num) y_nonzero)
  have H : w*(2*y) = D x := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) y_nonzero)
  have ho := congrArg HahnSeries.order H
  rw [HahnSeries.order_mul hw (mul_ne_zero (by norm_num) y_nonzero),
    HahnSeries.order_mul (by norm_num) y_nonzero, hdo, y, HahnSeries.order_neg, (window_initial ..).1] at ho
  have h2o : (2:ℚ⸨X⸩).order = 0 := by
    rw [show (2:ℚ⸨X⸩) = HahnSeries.single 0 (2:ℚ) from (map_ofNat HahnSeries.C 2).symm,
      HahnSeries.order_single (by norm_num)]
  rw [h2o] at ho
  have hw0 : w.order = 0 := by omega
  have hl := congrArg HahnSeries.leadingCoeff H
  rw [HahnSeries.leadingCoeff_mul, hyc, HahnSeries.leadingCoeff_eq (x:=D x), hdo, hdc,
    HahnSeries.leadingCoeff_eq,hw0] at hl
  exact ⟨hw0, by linarith⟩


private theorem w_ne : w ≠ 0 := fun h => by
  have H := w_initial.2
  simp [h] at H

private def parameter := -x/y
private def plusTwo := x^2+2
private def rate (u : ℚ⸨X⸩) := formalD u / (u*w)

private theorem plus_ne : plusTwo ≠ 0 := by
  let p : Polynomial ℚ := Polynomial.X^2+2
  have hp : p ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num [p] at this
  have ho := eval_order p hp
  have he : Polynomial.aeval x p = plusTwo := by simp only [p,plusTwo,map_add,map_pow,Polynomial.aeval_X,map_ofNat]
  intro h
  rw [he,h,HahnSeries.orderTop_zero] at ho
  exact WithTop.top_ne_coe ho

private theorem rate_y : rate y = (3*x^2-2)/y := by
  rw [rate,wy]; field_simp [w_ne,y_nonzero]

private theorem rate_plus : rate plusTwo = 4*x*y/plusTwo := by
  have h : formalD plusTwo = 2*x*formalD x := by
    simp [plusTwo,show formalD 2 = 0 from formalD.map_natCast 2,
      nsmul_eq_mul, smul_eq_mul, mul_assoc]
  rw [rate,h,wx]; field_simp [w_ne,plus_ne]; ring

private theorem rate_t : rate parameter = -plusTwo/y := by
  have ht : parameter ≠ 0 := div_ne_zero (neg_ne_zero.mpr x_nonzero) y_nonzero
  rw [rate, div_eq_iff (mul_ne_zero ht w_ne)]
  simp only [parameter, plusTwo, Derivation.leibniz_div, map_neg, smul_eq_mul, wx, wy]
  field_simp [y_nonzero]
  linear_combination -2*w*curve_equation

theorem logarithmic_product : rate parameter * rate plusTwo = -4*x := by
  rw [rate_t,rate_plus]; field_simp [plus_ne,y_nonzero]

private theorem log_threshold (O : ValuationSubring ℚ⸨X⸩) :
    ∃ u ∈ Subfield.closure (A : Set ℚ⸨X⸩), O.valuation 2 ^ 5 ≤ O.valuation (rate u) ^ 4 := by
  let v := O.valuation
  let R := max (v (rate parameter)) (max (v (rate plusTwo)) (v (rate y)))
  have h₂ : v 2 ≤ 1 := (O.valuation_le_one_iff _).mpr (natCast_mem O 2)
  have h₃ : v 3 ≤ 1 := (O.valuation_le_one_iff _).mpr (natCast_mem O 3)
  have hR : v 2 ^ 5 ≤ R ^ 4 := by
    by_cases h : v 2 ≤ v x ^ 2
    · have Hb : v (rate parameter) * v (rate plusTwo) = v 2 ^ 2 * v x := by
        rw [← map_mul, logarithmic_product, map_mul, v.map_neg, ← map_pow]
        norm_num
      calc
        v 2 ^ 5 = v 2 ^ 4 * v 2 := pow_succ _ 4
        _ ≤ v 2 ^ 4 * v x ^ 2 := by gcongr
        _ = (v (rate parameter)*v (rate plusTwo))^2 := by rw [Hb,mul_pow,← pow_mul]
        _ ≤ (R*R)^2 := by
          gcongr
          · exact le_max_left ..
          · exact (le_max_left ..).trans (le_max_right ..)
        _ = R^4 := by rw [← sq,← pow_mul]
    · have hl := lt_of_not_ge h
      have hu : v x ≤ 1 := by
        by_contra! hn
        exact (one_lt_pow₀ hn (by decide : 2 ≠ 0)).not_ge (hl.le.trans h₂)
      have Hx : v (x^2-2) = v 2 := v.map_sub_eq_of_lt_right (by rwa [map_pow])
      have Hy : v (3*x^2-2) = v 2 := by
        apply v.map_sub_eq_of_lt_right
        rw [map_mul,map_pow]
        exact ((mul_le_mul_left h₃ _).trans_eq (one_mul _)).trans_lt hl
      have Hy₁ : v y ≤ 1 := by
        have He := congrArg v (show y^2=x*(x^2-2) by linear_combination curve_equation)
        rw [map_pow,map_mul,Hx] at He
        by_contra! hn
        exact (one_lt_pow₀ hn (by decide : 2 ≠ 0)).not_ge
          (He.le.trans (mul_le_one' hu h₂))
      have hz : v 2 ≤ v (rate y) := by
        rw [rate_y, map_div₀, Hy, le_div_iff₀ (v.pos_iff.mpr y_nonzero)]
        simpa only [mul_one] using mul_le_mul_right Hy₁ (v 2)
      calc
        v 2 ^ 5 ≤ v 2 ^ 4 := pow_le_pow_of_le_one (zero_le) h₂ (by decide)
        _ ≤ R^4 := by gcongr; exact (hz.trans (le_max_right ..)).trans (le_max_right ..)
  let K := Subfield.closure (A : Set ℚ⸨X⸩)
  have hx : x ∈ K := Subfield.subset_closure (window_mem 2 (by decide))
  have hy : y ∈ K := Subfield.subset_closure (show y ∈ A from ⟨Yc, pointMap_Y ..⟩)
  have ht : parameter ∈ K := K.div_mem (K.neg_mem hx) hy
  have hb : plusTwo ∈ K := K.add_mem (K.pow_mem hx 2) (natCast_mem K 2)
  rcases max_choice (v (rate parameter)) (max (v (rate plusTwo)) (v (rate y))) with h|h
  · exact ⟨_,ht, h ▸ hR⟩
  · rcases max_choice (v (rate plusTwo)) (v (rate y)) with h'|h'
    · exact ⟨_,hb,(h.trans h') ▸ hR⟩
    · exact ⟨_,hy,(h.trans h') ▸ hR⟩

/-- Sufficiency for every valuation subring, including arbitrary rank. -/
theorem integral_at_ceiling (v : AbsoluteValue ℚ ℝ) (m k : ℕ) (hk : 5*m ≤ 4*k) :
    IsIntegralForm m A ((2:ℚ⸨X⸩)^k*w^m) v := by
  intro O _
  obtain ⟨u,hu,h⟩ := log_threshold O
  have h₂ : O.valuation 2 ≤ 1 := (O.valuation_le_one_iff _).mpr (natCast_mem O 2)
  have hc : O.valuation 2 ^ k ≤ O.valuation (rate u)^m := by
    by_contra! hn
    have H := pow_lt_pow_left₀ hn (zero_le) (by decide : 4 ≠ 0)
    have hb := (pow_le_pow_of_le_one (zero_le) h₂ hk).trans (by
      rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (zero_le) h m :
      O.valuation 2 ^ (5*m) ≤ O.valuation (rate u) ^ (4*m))
    rw [← pow_mul,← pow_mul,Nat.mul_comm m 4,Nat.mul_comm k 4] at H
    exact H.not_ge hb
  refine ⟨u,hu,?_⟩
  change O.valuation _ ≤ O.valuation (formalD u / u)^m
  have he : formalD u / u = rate u * w := by
    unfold rate
    by_cases hu' : u=0
    · simp [hu']
    · field_simp [hu',w_ne]
  rw [he,map_mul,map_pow,map_pow,map_mul,mul_pow]
  exact mul_le_mul_left hc _


private theorem x_mem : x ∈ A := ⟨Xc, pointMap_X ..⟩
private theorem y_mem : y ∈ A := ⟨Yc, pointMap_Y ..⟩

private def bezX : A := ⟨(algebraMap ℚ ℚ⸨X⸩ (-(9/16)))*(x*y),
  A.mul_mem (A.algebraMap_mem _) (A.mul_mem x_mem y_mem)⟩
private def bezY : A := ⟨(algebraMap ℚ ℚ⸨X⸩ (1/8))*(3*x^2-4),
  A.mul_mem (A.algebraMap_mem _) (A.sub_mem (A.mul_mem (natCast_mem A 3) (A.pow_mem x_mem 2))
    (natCast_mem A 4))⟩

private theorem differential_frame : w = bezX.val * D x + bezY.val * D y := by
  change w = bezX.val * formalD x + bezY.val * formalD y
  rw [wx,wy]
  simp only [bezX,bezY,map_neg,map_div₀,map_ofNat,map_one]
  linear_combination (9/8:ℚ⸨X⸩)*x*w*curve_equation

private abbrev products (m : ℕ) : Submodule A ℚ⸨X⸩ :=
  Submodule.span A (Set.range fun a : Fin m → A => ∏ i, D (a i).val)

private theorem times_derivative (m : ℕ) (a : A) {f : ℚ⸨X⸩} (h : f ∈ products m) :
    D a.val * f ∈ products (m+1) := by
  refine Submodule.span_induction (p := fun f _ => D a.val*f ∈ products (m+1)) ?_ ?_ ?_ ?_ h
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

theorem pluriform (m : ℕ) : IsPluriform m A (w^m) := by
  constructor
  · intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    simpa only [HahnSeries.order_pow,w_initial.1,smul_zero] using hn
  · change w^m ∈ products m
    induction m with
    | zero =>
      exact Submodule.subset_span ⟨(fun i : Fin 0 => i.elim0), by simp⟩
    | succ m hm =>
      rw [pow_succ']
      nth_rw 1 [differential_frame]
      rw [add_mul,mul_assoc,mul_assoc]
      exact (products _).add_mem ((products _).smul_mem bezX (times_derivative m ⟨x,x_mem⟩ hm))
        ((products _).smul_mem bezY (times_derivative m ⟨y,y_mem⟩ hm))

theorem pluriform_constant (m : ℕ) : (w^m).coeff 0 = 1 := by
  have ho : (w^m).order = 0 := by simp [HahnSeries.order_pow,w_initial.1]
  rw [← ho,← HahnSeries.leadingCoeff_eq]
  have hl : w.leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq,w_initial.1,w_initial.2]
  clear ho
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,HahnSeries.leadingCoeff_mul,hl,ih,mul_one]


private def delta : Derivation ℤ ℚ⸨X⸩ ℚ⸨X⸩ := w⁻¹ • formalD

private theorem delta_mem (f : A) : delta f.val ∈ A := by
  have dx : delta x = 2*y := by
    rw [delta,Derivation.smul_apply,smul_eq_mul,wx]; field_simp [w_ne]
  have dy : delta y = 3*x^2-2 := by
    rw [delta,Derivation.smul_apply,smul_eq_mul,wy]; field_simp [w_ne]
  have hC (q : ℚ) : delta (algebraMap ℚ ℚ⸨X⸩ q) = 0 := by
    rw [delta,Derivation.smul_apply,smul_eq_mul,LaurentSeries.algebraMap_apply]
    change w⁻¹ * (D (HahnSeries.single 0 q)) = 0
    simp only [D,deriv_single,Int.cast_zero,zero_mul,map_zero,mul_zero]
  have px (p : Polynomial ℚ) : Polynomial.aeval x p ∈ A := by
    use (QuadraticAlgebra.C p : Coord)
    change Polynomial.aeval x p + Polynomial.aeval x 0*y = _
    simp
  have hx' : delta x ∈ A := dx ▸ A.mul_mem (natCast_mem A 2) y_mem
  have hy' : delta y ∈ A := dy ▸ A.sub_mem (A.mul_mem (natCast_mem A 3) (A.pow_mem x_mem 2)) (natCast_mem A 2)
  have dp (p : Polynomial ℚ) : delta (Polynomial.aeval x p) ∈ A := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add]; exact A.add_mem hp hq
    | monomial n c =>
      rw [Polynomial.aeval_monomial,Derivation.leibniz,hC,smul_zero,add_zero,smul_eq_mul]
      apply A.mul_mem (A.algebraMap_mem _)
      rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
      exact A.mul_mem (natCast_mem A n) (A.mul_mem (A.pow_mem x_mem _) hx')
  obtain ⟨p,hp⟩ := f.property
  change embed p = f.val at hp
  rw [← hp]
  change delta (Polynomial.aeval x p.re+Polynomial.aeval x p.im*y) ∈ _
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact A.add_mem (dp _) (A.add_mem (A.mul_mem (px _) hy') (A.mul_mem y_mem (dp _)))

private theorem regular_constant (f : A) (hn : 0 ≤ f.val.order) :
    f.val = algebraMap ℚ ℚ⸨X⸩ (f.val.coeff 0) := by
  let c := f.val.coeff 0
  let z := f.val - algebraMap ℚ ℚ⸨X⸩ c
  have hz : z ∈ A := A.sub_mem f.property (A.algebraMap_mem _)
  apply sub_eq_zero.mp
  change z = 0
  by_contra h
  have hle := (pointed_orders z hz).1
  have he : z.coeff z.order ≠ 0 := by rwa [← HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_ne_zero]
  apply he
  change (f.val-algebraMap ℚ ℚ⸨X⸩ c).coeff z.order = 0
  rw [HahnSeries.coeff_sub,LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
  rcases lt_or_eq_of_le hle with hl|he
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (hl.trans_le hn)]
    simp [hl.ne]
  · simp [he,c]

/-- All archive pluriforms on this chart are scalar multiples of the invariant generator. -/
theorem classify_pluriform (m : ℕ) (η : ℚ⸨X⸩) (hη : IsPluriform m A η) :
    ∃ c : ℚ, η = algebraMap ℚ ℚ⸨X⸩ c * w^m := by
  have dw (a : A) : D a.val = delta a.val*w := by
    change formalD a.val = (w⁻¹ * formalD a.val)*w
    field_simp [w_ne]
  have rep : ∃ a : A, η = a.val*w^m := by
    refine Submodule.span_induction (p:=fun g _ => ∃ a : A, g=a.val*w^m) ?_ ?_ ?_ ?_ hη.2
    · rintro _ ⟨b,rfl⟩
      refine ⟨∏ i, (⟨_,delta_mem (b i)⟩ : A), ?_⟩
      change (∏ i, D (b i).val) = _; simp only [dw,Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      change _ = A.val (∏ i, (⟨_,delta_mem (b i)⟩ : A))*w^m
      rw [map_prod]; rfl
    · exact ⟨0,by simp⟩
    · rintro f g _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a+b,by simp [add_mul]⟩
    · rintro s f _ ⟨a,rfl⟩
      exact ⟨s*a,by change s.val*(a.val*w^m)=(s.val*a.val)*w^m; ring⟩
  obtain ⟨a,ha⟩ := rep
  by_cases hz : a.val = 0
  · exact ⟨0,by simp [ha,hz]⟩
  have hn : η ≠ 0 := ha ▸ mul_ne_zero hz (pow_ne_zero _ w_ne)
  have ho : 0 ≤ η.order := by
    by_contra! hn'
    have he := hη.1 _ hn'
    rw [← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq_zero] at he
    exact hn he
  rw [ha,HahnSeries.order_mul hz (pow_ne_zero _ w_ne),HahnSeries.order_pow,
    w_initial.1,smul_zero,add_zero] at ho
  exact ⟨_,ha.trans (congrArg (· * w^m) (regular_constant a ho))⟩


private theorem scalar_coeff (c : ℚ) (m : ℕ) (n : ℤ) :
    (algebraMap ℚ ℚ⸨X⸩ c * w^m).coeff n = c*(w^m).coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul,sub_zero]

private theorem scalar_pluriform (c : ℚ) (m : ℕ) :
    IsPluriform m A (algebraMap ℚ ℚ⸨X⸩ c * w^m) := by
  refine ⟨fun n hn => by rw [scalar_coeff,(pluriform m).1 n hn,mul_zero], ?_⟩
  exact (products m).smul_mem (algebraMap ℚ A c) (pluriform m).2

/-- The scalar-family reduction preserves every archive place and both local tests. -/
theorem formsLe_iff_scalars (m : ℕ) (h : ℝ) :
    FormsLe m A h ↔ ∀ (c : InfinitePlace ℚ → ℚ) (d : FinitePlace ℚ → ℚ),
      (∀ v, c v ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
        HasUnitMass m A (algebraMap ℚ ℚ⸨X⸩ (c v)*w^m) σ) →
      (∀ v, d v ≠ 0 ∧ IsIntegralForm m A (algebraMap ℚ ℚ⸨X⸩ (d v)*w^m) v.1) →
      {v : FinitePlace ℚ | v (d v) ≠ 1}.Finite →
      ∑ v : InfinitePlace ℚ, v.mult * Real.log (v (c v)) +
        ∑ᶠ v : FinitePlace ℚ, Real.log (v (d v)) ≤ h := by
  have hc (q : ℚ) : (algebraMap ℚ ℚ⸨X⸩ q*w^m).coeff 0 = q := by
    rw [scalar_coeff,pluriform_constant,mul_one]
  constructor
  · intro H c d hi hf hs
    simpa only [hc] using H (fun v => algebraMap ℚ ℚ⸨X⸩ (c v)*w^m)
      (fun v => algebraMap ℚ ℚ⸨X⸩ (d v)*w^m)
      (fun v => ⟨scalar_pluriform .., (hc _).trans_ne (hi v).1, (hi v).2⟩)
      (fun v => ⟨scalar_pluriform .., (hc _).trans_ne (hf v).1, (hf v).2⟩)
      (by simpa only [hc] using hs)
  · intro H η θ hi hf hs
    have rep (f : ℚ⸨X⸩) (hp : IsPluriform m A f) :
        f = algebraMap ℚ ℚ⸨X⸩ (f.coeff 0)*w^m := by
      obtain ⟨q,hq⟩ := classify_pluriform m f hp
      rw [hq,hc]
    apply H _ _ _ _ hs
    · intro v
      exact ⟨(hi v).2.1, by rw [← rep _ (hi v).1]; exact (hi v).2.2⟩
    · intro v
      exact ⟨(hf v).2.1, by rw [← rep _ (hf v).1]; exact (hf v).2.2⟩


theorem trace_dual (z : QuadraticAlgebra ℚ 7 0) :
    (∀ a b : ℤ, ∃ n : ℤ, QuadraticAlgebra.trace (z * ⟨a,b⟩) = (n:ℚ)) ↔
      ∃ c d : ℤ, z.re = c/2 ∧ z.im = d/14 := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := h 1 0
    obtain ⟨d,hd⟩ := h 0 1
    simp [QuadraticAlgebra.trace_def] at hc hd
    exact ⟨c,d, by linarith, by linarith⟩
  · rintro ⟨c,d,hc,hd⟩ a b
    refine ⟨c*a+d*b,?_⟩
    simp [QuadraticAlgebra.trace_def,hc,hd]; ring

/-- In dual coordinates (c,d), the original integral lattice has kernel c=0 mod 2,
d=0 mod 14 under this surjective reduction. -/
theorem trace_quotient_index :
    ((Int.castAddHom (ZMod 2)).prodMap (Int.castAddHom (ZMod 14))).ker.index = 28 := by
  let f := (Int.castAddHom (ZMod 2)).prodMap (Int.castAddHom (ZMod 14))
  have hf : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := ZMod.intCast_surjective a
    obtain ⟨v,hv⟩ := ZMod.intCast_surjective b
    exact ⟨(u,v),Prod.ext hu hv⟩
  change f.ker.index = 28
  rw [AddSubgroup.index_ker, f.range_eq_top_of_surjective hf]
  simp [Nat.card_eq_fintype_card]

open MvPolynomial in
/-- The logarithmic matrix comes from actual partial derivatives of the two monomials. -/
theorem monomial_partials :
    let R := MvPolynomial (Fin 2) ℚ
    let φ := algebraMap R (FractionRing R)
    let f : Fin 2 → R := ![X 0^2*X 1^3, X 0^5*X 1^7]
    let J := Matrix.of fun (i j : Fin 2) => φ (pderiv j (f i)) / φ (f i)
    J.det = -1 / (φ (X 0)*φ (X 1)) ∧
      (J * (!![3,1;2,3]).transpose).det = -7 / (φ (X 0)*φ (X 1)) := by
  dsimp only
  let R := MvPolynomial (Fin 2) ℚ
  let φ := algebraMap R (FractionRing R)
  have hn (i : Fin 2) : φ (X i) ≠ 0 := fun h => X_ne_zero i
    (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero φ).symm))
  have he : (Matrix.of fun (i j : Fin 2) => φ (pderiv j
      (![X 0^2*X 1^3, X 0^5*X 1^7] i)) / φ (![X 0^2*X 1^3, X 0^5*X 1^7] i)) =
      !![2/φ (X 0),3/φ (X 1);5/φ (X 0),7/φ (X 1)] := by
    ext i j
    dsimp [φ,R] at hn ⊢
    fin_cases i <;> fin_cases j <;> norm_num [pderiv_pow,pderiv_X,Pi.single_apply,
      Derivation.leibniz,smul_eq_mul,map_ofNat] <;> field_simp [hn]
  rw [he]
  exact monomial_log_matrix _ _ (hn 0) (hn 1)


theorem rescaled_square {S : Type} [Field S] [Algebra ℚ S] (μ : S) (hμ : μ ≠ 0) :
    (μ^2 • chart μ hμ x)^2 = mon (-2) * (μ^2 • chart μ hμ x) + algebraMap S S⸨X⸩ (2*μ^4) := by
  rw [x,chart_window μ hμ 2,window_square]
  exact congrArg (· + algebraMap S S⸨X⸩ (2*μ^4)) (window_product 2 2 (2*μ^4)).symm

theorem marked_point (i : Fin 1) : mark i (coordEquiv Xc) = 2 ∧ mark i (coordEquiv Yc) = 2 := by
  simp [mark,pointMap_X,pointMap_Y]

theorem integral_candidate (m : ℕ) (v : AbsoluteValue ℚ ℝ) :
    let k := (5*m+3)/4
    let θ := (2:ℚ⸨X⸩)^k*w^m
    IsPluriform m A θ ∧ θ.coeff 0 = (2:ℚ)^k ∧ IsIntegralForm m A θ v := by
  dsimp only
  have h := scalar_pluriform ((2:ℚ)^((5*m+3)/4)) m
  have hc := scalar_coeff ((2:ℚ)^((5*m+3)/4)) m 0
  simp only [map_pow,map_ofNat,pluriform_constant,mul_one] at h hc
  exact ⟨h,hc,integral_at_ceiling v m _ (by omega)⟩

theorem gram_determinant {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℚ) :
    (B.transpose*M*B).det = B.det^2*M.det := by simp [Matrix.det_mul,Matrix.det_transpose]; ring

private abbrev xA : A := coordEquiv Xc
private abbrev yA : A := coordEquiv Yc

private theorem xA_val : xA.val = x := pointMap_X x y curve_equation
private theorem yA_val : yA.val = y := pointMap_Y x y curve_equation

private theorem fiber_curve {T : ℂ} (χ : A →+* ℂ) (hT : χ xA = T) :
    χ yA ^ 2 = T^3 - 2*T := by
  have h : yA^2 = xA^3-2*xA := Subtype.ext (by
    change yA.val^2 = xA.val^3-2*xA.val
    rw [xA_val,yA_val,curve_equation])
  simpa only [map_sub,map_mul,map_pow,map_ofNat,hT] using congrArg χ h

private def fiberEquiv (σ : ℚ →+* ℂ) (T : ℂ) :
    {χ : A →+* ℂ // χ.comp (algebraMap ℚ A) = σ ∧ χ xA = T} ≃
    {Y : ℂ // Y^2 = T^3-2*T} where
  toFun χ := ⟨χ.val yA, fiber_curve χ.val χ.property.2⟩
  invFun Y := ⟨((pointMap T Y.val Y.property).comp coordEquiv.symm.toAlgHom).toRingHom,
    Subsingleton.elim _ _, by simp [xA,pointMap_X]⟩
  left_inv χ := by
    apply Subtype.ext
    have hY := fiber_curve χ.val χ.property.2
    have H : (χ.val.toRatAlgHom.comp coordEquiv.toAlgHom) = pointMap T (χ.val yA) hY :=
      coord_hom_ext _ _ ((χ.property.2).trans (pointMap_X T (χ.val yA) hY).symm)
        (pointMap_Y T (χ.val yA) hY).symm
    ext a
    obtain ⟨z,rfl⟩ := coordEquiv.surjective a
    exact (by simpa using (AlgHom.congr_fun H z).symm)
  right_inv Y := Subtype.ext (by simp [yA,pointMap_Y])

open MeasureTheory in
/-- A fixed mass presentation with the archive's entire fiber replaced by the two-sheet equation. -/
theorem unitMass_of_x_integral (m : ℕ) (c : ℚ) (σ : ℚ →+* ℂ)
    (h : ∫⁻ T : ℂ, ∑' Y : {Y : ℂ // Y^2 = T^3-2*T},
      ‖σ c/(2*Y.val)^m‖ₑ ^ (2/m:ℝ) ≤ 1) :
    HasUnitMass m A (algebraMap ℚ ℚ⸨X⸩ c*w^m) σ := by
  let a := algebraMap ℚ A c
  let b := (2*yA)^m
  have hb : b.val = (2*y)^m := by
    change (2*yA.val)^m = _; rw [yA_val]
  have hn : b ≠ 0 := by
    intro h'
    have hh : b.val = 0 := congrArg Subtype.val h'
    rw [hb] at hh
    exact pow_ne_zero _ (mul_ne_zero (by norm_num) y_nonzero) hh
  refine ⟨xA,a,b,hn,?_,?_⟩
  · change b.val*(algebraMap ℚ ℚ⸨X⸩ c*w^m) = (algebraMap ℚ ℚ⸨X⸩ c)*(formalD xA.val)^m
    rw [hb,xA_val,wx,mul_pow]; ring
  · apply le_trans (le_of_eq (MeasureTheory.lintegral_congr (fun T => ?_))) h
    let e := fiberEquiv σ T
    rw [← e.tsum_eq (fun Y => ‖σ c/(2*Y.val)^m‖ₑ ^ (2/m:ℝ))]
    apply tsum_congr
    intro χ
    have hc : χ.val a = σ c := RingHom.congr_fun χ.property.1 c
    change ‖χ.val a/χ.val ((2*yA)^m)‖ₑ ^ (2/m:ℝ) = ‖σ c/(2*χ.val yA)^m‖ₑ ^ (2/m:ℝ)
    rw [hc,map_pow,map_mul,map_ofNat]


/-- Gauss coordinate on the concrete Laurent realization of the elliptic function field. -/
def zGauss : ℚ⸨X⸩ := (x^2+2)/(4*x)

theorem gauss_equations : x^2-4*zGauss*x+2 = 0 ∧ y^2 = 4*x*(zGauss*x-1) := by
  rw [zGauss]
  constructor
  · field_simp [x_nonzero]; ring
  · rw [curve_equation]; field_simp [x_nonzero]; ring

/-- Differential numerators in the valuation basis, with the archive's Laurent derivative. -/
theorem gauss_differentials :
    D zGauss = w*(y*(1-4*zGauss^2+zGauss*x)) ∧
    D x = w*(2*y) ∧ D y = w*(12*zGauss*x-8) ∧
    D (x*y) = w*((80*zGauss^2-16)*x-40*zGauss) := by
  change formalD zGauss = _ ∧ formalD x = _ ∧ formalD y = _ ∧ formalD (x*y) = _
  have hfour : formalD 4 = 0 := formalD.map_natCast 4
  have htwo : formalD 2 = 0 := formalD.map_natCast 2
  refine ⟨?_,wx.trans (mul_comm ..),?_,?_⟩
  · simp only [zGauss,Derivation.leibniz_div,Derivation.leibniz_pow,Derivation.leibniz,map_add,
      htwo,hfour,wx,smul_eq_mul,nsmul_eq_mul]
    field_simp [x_nonzero]; ring
  · rw [wy,zGauss]; field_simp [x_nonzero]; ring
  · rw [Derivation.leibniz,wx,wy,zGauss]
    simp only [smul_eq_mul]
    field_simp [x_nonzero]
    linear_combination 32*x*w*curve_equation

open Polynomial in
theorem quartic_eisenstein :
    (X^4-C 8*X^2-C 2 : ℤ[X]).IsEisensteinAt (Ideal.span ({2} : Set ℤ)) := by
  let f : ℤ[X] := X^4-C 8*X^2-C 2
  have hdeg : f.natDegree=4 := by dsimp [f]; compute_degree!
  change f.IsEisensteinAt _
  constructor
  · rw [leadingCoeff,hdeg,Ideal.mem_span_singleton]
    norm_num [f,coeff_sub,coeff_X_pow]
  · intro n hn
    rw [hdeg] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [f,coeff_sub,coeff_X_pow]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [f,coeff_sub,coeff_X_pow]

open scoped ENNReal NNReal
open MeasureTheory Set Filter

private def radial (r : ℝ) : ℝ := if r < 4 then r⁻¹ else 4/r^3

private theorem radial_nonneg (z : ℂ) : 0 ≤ radial ‖z‖ := by
  unfold radial
  split <;> positivity

private theorem radial_integral :
    Integrable (fun z : ℂ => radial ‖z‖) ∧ (∫ z : ℂ, radial ‖z‖) = 10*Real.pi := by
  let f := fun r : ℝ => r * radial r
  have h₁ : EqOn f (fun _ => 1) (Ioo 0 4) := by
    intro r hr
    simp [f,radial,hr.2,ne_of_gt hr.1]
  have h₂ : EqOn f (fun r => 4*r^(-2:ℝ)) (Ici 4) := by
    intro r hr
    have hp : 0 < r := lt_of_lt_of_le (by norm_num) hr
    dsimp [f,radial]
    rw [ite_eq_right (not_lt.mpr hr),Real.rpow_neg hp.le]
    norm_num
    field_simp
  have i₁ : IntegrableOn f (Ioo 0 4) := (integrableOn_congr_fun h₁ measurableSet_Ioo).mpr
    (integrableOn_const (by simp))
  have i₂ : IntegrableOn f (Ici 4) := (integrableOn_congr_fun h₂ measurableSet_Ici).mpr (by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul 4)
  have hu := Ioo_union_Ici_eq_Ioi (by norm_num : (0:ℝ)<4)
  have hdis : Disjoint (Ioo (0:ℝ) 4) (Ici 4) := Set.disjoint_left.mpr fun _ h g => h.2.not_ge g
  have he : (∫ r : ℝ in Ioi 0, f r) = 5 := by
    rw [← hu,setIntegral_union hdis measurableSet_Ici i₁ i₂,
      setIntegral_congr_fun measurableSet_Ioo h₁,setIntegral_congr_fun measurableSet_Ici h₂,
      setIntegral_const,Real.volume_real_Ioo_of_le (by norm_num),integral_Ici_eq_integral_Ioi,
      integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  constructor
  · rw [integrable_fun_norm_addHaar]
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
    change IntegrableOn f (Ioi 0)
    rw [← hu]
    exact i₁.union i₂
  · rw [integral_fun_norm_addHaar]
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
    change (2:ℕ) • (volume.real (Metric.ball (0:ℂ) 1) * ∫ r : ℝ in Ioi 0, f r) = _
    rw [he,Measure.real,Complex.volume_ball]
    norm_num [NNReal.coe_real_pi]; ring


private theorem cubic_domination (R z : ℂ) (hr : R^2 = 2) (hr' : ‖R‖ < 2) :
    ‖(z^3-2*z)⁻¹‖ ≤ radial ‖z‖/2 + radial ‖z-R‖/4 + radial ‖z+R‖/4 := by
  by_cases hsmall : ‖z‖ < 2
  · have hzr : ‖z-R‖ < 4 := (norm_sub_le ..).trans_lt (by linarith)
    have hza : ‖z+R‖ < 4 := (norm_add_le ..).trans_lt (by linarith)
    rw [radial,ite_eq_left (show ‖z‖ < 4 by linarith),radial,ite_eq_left hzr,radial,ite_eq_left hza]
    by_cases hz : z^3-2*z=0
    · rw [hz, inv_zero,norm_zero]; positivity
    have hf : z*(z-R)*(z+R) = z^3-2*z := by linear_combination -z*hr
    have hprod : z*(z-R)*(z+R) ≠ 0 := hf.trans_ne hz
    have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
    have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
    have h₃ := right_ne_zero_of_mul hprod
    have hpf : (z^3-2*z)⁻¹ = (-1/2)*z⁻¹ + (1/4)*(z-R)⁻¹ + (1/4)*(z+R)⁻¹ := by
      rw [← hf]; field_simp
      ring_nf
      norm_num [hr]
    rw [hpf]
    calc
      _ ≤ (‖(-1/2:ℂ)*z⁻¹‖+‖(1/4:ℂ)*(z-R)⁻¹‖)+‖(1/4:ℂ)*(z+R)⁻¹‖ :=
        (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)
      _ ≤ _ := by
        simp only [norm_mul,norm_div,norm_neg,norm_one,norm_inv,Complex.norm_ofNat]
        have a := inv_nonneg.mpr (norm_nonneg z)
        have b := inv_nonneg.mpr (norm_nonneg (z-R))
        have c := inv_nonneg.mpr (norm_nonneg (z+R))
        linarith
  · have h₁ : 2 ≤ ‖z‖ := le_of_not_gt hsmall
    have hp : 0 < ‖z‖ := by linarith
    have hn := norm_sub_norm_le (z^3) (2*z)
    simp only [norm_pow,norm_mul,Complex.norm_ofNat] at hn
    have hc : ‖z‖^3/2 ≤ ‖z^3-2*z‖ := by
      nlinarith [mul_nonneg (show 0 ≤ ‖z‖^2-4 by nlinarith) hp.le]
    have hg : 0 < ‖z^3-2*z‖ := lt_of_lt_of_le (by positivity) hc
    have hbound : ‖(z^3-2*z)⁻¹‖ ≤ radial ‖z‖/2 := by
      rw [norm_inv,radial]
      split
      · rw [show ‖z‖⁻¹/2 = (2*‖z‖)⁻¹ by simp [div_eq_mul_inv]]
        apply (inv_le_inv₀ hg (by positivity)).mpr
        nlinarith [mul_nonneg (show 0 ≤ ‖z‖^2-4 by nlinarith) hp.le]
      · rw [div_div,le_div_iff₀ (by positivity),inv_mul_eq_div,div_le_iff₀ hg]
        linarith
    linarith [radial_nonneg (z-R),radial_nonneg (z+R)]


private theorem cubic_integral_le : (∫⁻ T : ℂ, ENNReal.ofReal ‖(T^3-2*T)⁻¹‖) ≤
    ENNReal.ofReal (10*Real.pi) := by
  obtain ⟨R,hR⟩ := IsAlgClosed.exists_pow_nat_eq (2:ℂ) (by decide : 0<2)
  have hRn := congrArg (norm (E := ℂ)) hR
  simp only [norm_pow,Complex.norm_ofNat] at hRn
  have hR' : ‖R‖ < 2 := by nlinarith
  let f := fun T : ℂ => radial ‖T‖
  obtain ⟨hi,hv⟩ := radial_integral
  change Integrable f at hi
  change (∫ T : ℂ, f T) = _ at hv
  let g₀ := fun T : ℂ => f T / 2
  let g₁ := fun T : ℂ => f (T-R) / 4
  let g₂ := fun T : ℂ => f (T+R) / 4
  have i₀ : Integrable g₀ := hi.div_const 2
  have i₁ : Integrable g₁ := (hi.comp_sub_right R).div_const 4
  have i₂ : Integrable g₂ := (hi.comp_add_right R).div_const 4
  have i₀₁ : Integrable (fun T => g₀ T + g₁ T) := i₀.add i₁
  have hI : Integrable (fun T => (g₀ T + g₁ T) + g₂ T) := i₀₁.add i₂
  calc
    _ ≤ ∫⁻ T : ℂ, ENNReal.ofReal (g₀ T + g₁ T + g₂ T) :=
      lintegral_mono fun T => ENNReal.ofReal_le_ofReal (cubic_domination R T hR hR')
    _ = ENNReal.ofReal (∫ T : ℂ, g₀ T + g₁ T + g₂ T) :=
      (ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun T =>
        add_nonneg (add_nonneg (div_nonneg (radial_nonneg T) (by norm_num))
          (div_nonneg (radial_nonneg _) (by norm_num))) (div_nonneg (radial_nonneg _) (by norm_num)))).symm
    _ = _ := by
      rw [integral_add i₀₁ i₂,integral_add i₀ i₁]
      simp only [g₀,g₁,g₂,integral_div,integral_sub_right_eq_self,integral_add_right_eq_self,hv]
      congr 1
      ring

private theorem fiber_tsum_le (a : ℂ) (c : ℝ≥0∞) :
    (∑' _Y : {Y : ℂ // Y^2=a}, c) ≤ 2*c := by
  classical
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0<2)
  let f := fun Y : {Y : ℂ // Y^2=a} => decide (Y.val=r)
  have inj : Function.Injective f := by
    intro Y Z he
    have cases' (S : {Y : ℂ // Y^2=a}) := sq_eq_sq_iff_eq_or_eq_neg.mp (S.property.trans hr.symm)
    rcases cases' Y with h|h <;> rcases cases' Z with g|g
    · exact Subtype.ext (h.trans g.symm)
    · exact Subtype.ext (h.trans (by simpa [f,h] using he.symm : Z.val=r).symm)
    · exact Subtype.ext ((by simpa [f,g] using he : Y.val=r).trans g.symm)
    · exact Subtype.ext (h.trans g.symm)
  calc
    _ ≤ ∑' _ : Bool, c := ENNReal.summable.tsum_le_tsum_of_inj f inj (fun _ _ => zero_le)
      (fun _ => le_rfl) ENNReal.summable
    _ = _ := by simp [tsum_fintype,two_mul]

private theorem fiber_rpow (m : ℕ) (hm : 0 < m) (n : ℕ) (σ : ℚ →+* ℂ) (T Y : ℂ)
    (hY : Y^2 = T^3-2*T) :
    ‖σ (((n:ℚ)⁻¹)^m)/(2*Y)^m‖ₑ ^ (2/m:ℝ) =
      ENNReal.ofReal ((4*(n:ℝ)^2)⁻¹ * ‖(T^3-2*T)⁻¹‖) := by
  have he : (m:ℝ) * (2/m:ℝ) = 2 := by field_simp
  rw [map_pow,map_inv₀,map_natCast,← div_pow,enorm_pow,← ENNReal.rpow_natCast_mul,he]
  rw [show (2:ℝ) = ↑(2:ℕ) by norm_num,ENNReal.rpow_natCast,← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _) ,← hY]
  congr 1
  simp only [norm_div,norm_inv,norm_natCast,norm_mul,Complex.norm_ofNat,norm_pow]
  ring_nf


/-- A nonzero rational family satisfies the literal archimedean mass condition in every degree. -/
theorem unitMass_four (m : ℕ) (hm : 0 < m) (σ : ℚ →+* ℂ) :
    HasUnitMass m A (algebraMap ℚ ℚ⸨X⸩ ((4:ℚ)⁻¹^m)*w^m) σ := by
  apply unitMass_of_x_integral
  let h := fun T : ℂ => ENNReal.ofReal ‖(T^3-2*T)⁻¹‖
  have hb (T : ℂ) : (∑' Y : {Y : ℂ // Y^2=T^3-2*T},
      ‖σ ((4:ℚ)⁻¹^m)/(2*Y.val)^m‖ₑ ^ (2/m:ℝ)) ≤ ENNReal.ofReal (1/32) * h T := by
    have term (Y : {Y : ℂ // Y^2=T^3-2*T}) := fiber_rpow m hm 4 σ T Y.val Y.property
    let a := ENNReal.ofReal ((4*(4:ℝ)^2)⁻¹ * ‖(T^3-2*T)⁻¹‖)
    calc
      _ = ∑' _ : {Y : ℂ // Y^2=T^3-2*T}, a := tsum_congr fun Y => term Y
      _ ≤ 2*a := fiber_tsum_le _ _
      _ = _ := by
        dsimp only [a]
        rw [ENNReal.ofReal_mul (by positivity)]
        dsimp only [h]
        rw [← mul_assoc,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
  calc
    _ ≤ ∫⁻ T : ℂ, ENNReal.ofReal (1/32) * h T := lintegral_mono hb
    _ = ENNReal.ofReal (1/32) * ∫⁻ T : ℂ, h T :=
      lintegral_const_mul'' _ (by dsimp [h]; fun_prop)
    _ ≤ ENNReal.ofReal (1/32) * ENNReal.ofReal (10*Real.pi) :=
      mul_le_mul_right cubic_integral_le _
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_d2])

/-- When two is a local unit the invariant generator itself is universally integral. -/
theorem integral_away_two (m : ℕ) (v : AbsoluteValue ℚ ℝ) (hv : v 2 = 1) :
    IsIntegralForm m A (w^m) v := by
  intro O hO
  let k := (5*m+3)/4
  obtain ⟨u,hu,H⟩ := integral_at_ceiling v m k (by dsimp [k]; omega) O hO
  have hi : (2:ℚ⸨X⸩)⁻¹ ∈ O := by
    have h := (hO ((2:ℚ)⁻¹)).2 (by rw [map_inv₀,hv,inv_one])
    simpa using h
  have h₂ : O.valuation 2 = 1 := by
    apply le_antisymm ((O.valuation_le_one_iff _).mpr (natCast_mem O 2))
    have h := (O.valuation_le_one_iff _).mpr hi
    rwa [map_inv₀,inv_le_one₀ (O.valuation.pos_iff.mpr (two_ne_zero : (2:ℚ⸨X⸩)≠0))] at h
  exact ⟨u,hu, by simpa only [map_mul,map_pow,h₂,one_pow,one_mul] using H⟩


/-- An admissible archimedean and finite family forces a numerical lower bound on every FormsLe height. -/
theorem formsLe_floor (m : ℕ) (hm : 0 < m) (h : ℝ) (hh : FormsLe m A h) :
    -((2*m+(5*m+3)/4 : ℕ):ℝ)*Real.log 2 ≤ h := by
  let k := (5*m+3)/4
  let c : ℚ := (4:ℚ)⁻¹^m
  let d : ℚ := 2^k
  have hd : d ≠ 0 := pow_ne_zero _ (by decide)
  have bound := (formsLe_iff_scalars m h).mp hh (fun _ => c) (fun _ => d)
    (fun _ => ⟨pow_ne_zero _ (inv_ne_zero (by decide)),fun σ _ => unitMass_four m hm σ⟩)
    (fun v => ⟨hd,by simpa [d] using integral_at_ceiling v.1 m k (by dsimp [k]; omega)⟩)
    (FinitePlace.hasFiniteMulSupport hd)
  have pf := NumberField.prod_abs_eq_one hd
  have hp := pf.trans_ne one_ne_zero
  have eq := congrArg Real.log pf
  rw [Real.log_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
    Real.log_prod (f := fun v : InfinitePlace ℚ => (v d)^v.mult)
      (fun v _ => pow_ne_zero _ ((map_ne_zero v.1).mpr hd)),
    Real.log_finprod (fun (v : FinitePlace ℚ) => FinitePlace.pos_iff.mpr hd),Real.log_one] at eq
  have htwo (v : InfinitePlace ℚ) : v (2:ℚ) = 2 := v.map_natCast 2
  have hc (v : InfinitePlace ℚ) : Real.log (v c) = -(2*m:ℝ)*Real.log 2 := by
    simp only [c,show (4:ℚ) = 2^2 by norm_num,map_pow,map_inv₀,Real.log_pow,Real.log_inv,htwo]
    push_cast
    ring
  simp only [Real.log_pow,d,map_pow,htwo] at eq
  simp only [hc] at bound
  simp only [← Finset.sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq,Module.finrank_self] at eq bound
  dsimp only [d] at bound
  simp only [map_pow,Real.log_pow] at bound
  change -((2*m+k : ℕ):ℝ)*Real.log 2 ≤ h
  push_cast at eq bound ⊢
  linarith

/-- Any divisibility count of a nonzero cleared determinant is bounded by its actual index and volume. -/
theorem carrying_ceiling (a : ℤ) (D : ℕ) (ha : a ≠ 0) (hD : 0 < D) (hd : (D:ℤ) ∣ a)
    (M V : ℝ) (hM : 0 < M) (hV : 0 < V) :
    Real.log D + Real.log V ≤ Real.log ((a.natAbs:ℝ)/M*V) + Real.log M := by
  have ht : D ≤ a.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (by
    simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hn : (0:ℝ) < a.natAbs := by exact_mod_cast Int.natAbs_pos.mpr ha
  rw [Real.log_mul (div_pos hn hM).ne' hV.ne',Real.log_div hn.ne' hM.ne']
  have he := Real.log_le_log (by exact_mod_cast hD : 0 < (D:ℝ)) (by exact_mod_cast ht : (D:ℝ) ≤ a.natAbs)
  linarith

end Wave10Core

#print axioms Wave10Core.window_square
#print axioms Wave10Core.curve_equation
#print axioms Wave10Core.window_initial
#print axioms Wave10Core.isDisc_of_catalan
#print axioms Wave10Core.pointed
#print axioms Wave10Core.heights
#print axioms Wave10Core.cubic_log_direction
#print axioms Wave10Core.cubic_wronskian
#print axioms Wave10Core.trace_gram
#print axioms Wave10Core.trace_index
#print axioms Wave10Core.change_logJacobian
#print axioms Wave10Core.monomial_log_matrix
#print axioms Wave10Core.moving_determinant
#print axioms Wave10Core.moving_valuation
#print axioms Wave10Core.residual_seven
#print axioms Wave10Core.w_initial
#print axioms Wave10Core.logarithmic_product
#print axioms Wave10Core.integral_at_ceiling
#print axioms Wave10Core.pluriform
#print axioms Wave10Core.pluriform_constant
#print axioms Wave10Core.classify_pluriform
#print axioms Wave10Core.formsLe_iff_scalars
#print axioms Wave10Core.trace_dual
#print axioms Wave10Core.trace_quotient_index
#print axioms Wave10Core.monomial_partials
#print axioms Wave10Core.rescaled_square
#print axioms Wave10Core.marked_point
#print axioms Wave10Core.integral_candidate
#print axioms Wave10Core.gram_determinant
#print axioms Wave10Core.unitMass_of_x_integral
#print axioms Wave10Core.gauss_equations
#print axioms Wave10Core.gauss_differentials
#print axioms Wave10Core.quartic_eisenstein
#print axioms Wave10Core.unitMass_four
#print axioms Wave10Core.integral_away_two
#print axioms Wave10Core.formsLe_floor
#print axioms Wave10Core.carrying_ceiling
