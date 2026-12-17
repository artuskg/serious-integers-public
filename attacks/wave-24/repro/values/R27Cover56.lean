import R27

noncomputable section
namespace Seat56
open Row27 Seat54 Filter Polynomial
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector

section Surface
open CategoryTheory AlgebraicGeometry NumberField UniqueFactorizationMonoid
open OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial

abbrev ground := (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
local instance groundNumber : NumberField ground := ⟨⟩

theorem degreeOne : Module.finrank ℚ ground = 1 := IntermediateField.finrank_bot

theorem noDisc : normalizedLogDiscriminant ground = 0 := by
  unfold normalizedLogDiscriminant
  rw [discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)),discr_rat]
  simp

variable {X : Scheme.{0}} {π : X ⟶ sp ℚ}

def geometric (y : Pt π ground) : AlgPt π :=
  ⟨spMap ground.val.toRingHom ≫ y.val, by
    rw [Category.assoc,y.property]
    unfold spMap
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,RingHom.ext_rat (ground.val.toRingHom.comp (algebraMap ℚ ground)) (algebraMap ℚ (AlgebraicClosure ℚ))]⟩

def minimal (y : Pt π ground) : FieldOfDefinition (geometric y) where
  F := ground
  num := groundNumber
  finite := inferInstance
  desc := y
  extends_eq := rfl
  minimal := fun _ _ _ => bot_le

def evalZ (z : Plane) : BinaryPolynomial →+* ℚ := MvPolynomial.eval ![(z.1:ℚ),(z.2:ℚ)]

def point (ι : sp BinaryPolynomial ⟶ X)
    (hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial)) (z : Plane) : Pt π ground :=
  ⟨spMap ((algebraMap ℚ ground).comp (evalZ z)) ≫ ι, by
    rw [Category.assoc,hι]
    unfold spMap
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,RingHom.ext_rat (((algebraMap ℚ ground).comp (evalZ z)).comp (algebraMap ℚ BinaryPolynomial)) (algebraMap ℚ ground)]⟩

theorem planeEquation (ι : sp BinaryPolynomial ⟶ X)
    (hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial)) (hd : DenseRange ι)
    {Z : Set X} (hc : IsClosed Z) (hp : Z ≠ Set.univ) :
    ∃ H : BinaryPolynomial, H ≠ 0 ∧ ∀ z, supp (geometric (point ι hι z)).val ∈ Z →
      integerEvaluation H z = 0 := by
  obtain ⟨S,hS⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus
    (ι ⁻¹' Z : Set (PrimeSpectrum BinaryPolynomial))).mp (hc.preimage ι.continuous)
  have hex : ∃ H ∈ S, H ≠ 0 := by
    by_contra! h
    apply hp
    refine Set.eq_univ_of_forall fun x => hd.induction_on (p := fun y => y ∈ Z) x hc ?_
    intro p
    apply Set.mem_of_mem_of_subset _ (le_of_eq hS.symm : PrimeSpectrum.zeroLocus S ⊆ _)
    apply (PrimeSpectrum.mem_zeroLocus (p : PrimeSpectrum BinaryPolynomial) S).mpr
    intro H hH
    rw [h H hH]
    exact Ideal.zero_mem _
  obtain ⟨H,hm,hn⟩ := hex
  refine ⟨H,hn,fun z hz => ?_⟩
  let f := (algebraMap ℚ ground).comp (evalZ z)
  let u := ground.val.toRingHom
  let q := IsLocalRing.closedPoint (AlgebraicClosure ℚ)
  have hx : PrimeSpectrum.comap f (PrimeSpectrum.comap u q) ∈ ι ⁻¹' Z := hz
  have hx' : PrimeSpectrum.comap f (PrimeSpectrum.comap u q) ∈ PrimeSpectrum.zeroLocus S :=
    (show _ ⊆ PrimeSpectrum.zeroLocus S from le_of_eq hS) hx
  have hy : u (f H) ∈ IsLocalRing.maximalIdeal (AlgebraicClosure ℚ) :=
    (PrimeSpectrum.mem_zeroLocus _ S).mp hx' hm
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot] at hy
  exact (algebraMap ℚ ground).injective
    (show algebraMap ℚ ground (evalZ z H) = algebraMap ℚ ground 0 by
      rw [map_zero]
      exact u.injective (hy.trans (map_zero u).symm))

theorem radicalMem {A : Type} [CommRing A] {I : Ideal A} [h : I.IsPrime]
    {n : ℕ} (hn : n ≠ 0) (hm : (n:A) ∈ I) : ((radical n : ℕ):A) ∈ I := by
  have aux (L : List ℕ) (hl : (L.prod:A) ∈ I) : ∃ p ∈ L, (p:A) ∈ I := by
    induction L with
    | nil =>
      rw [List.prod_nil,Nat.cast_one] at hl
      exact (h.ne_top (Ideal.eq_top_iff_one _ |>.mpr hl)).elim
    | cons a l ih =>
      rw [List.prod_cons,Nat.cast_mul] at hl
      rcases h.mem_or_mem hl with ha|hb
      · exact ⟨a,List.mem_cons_self,ha⟩
      obtain ⟨p,hp,hpi⟩ := ih hb
      exact ⟨p,List.mem_cons_of_mem _ hp,hpi⟩
  obtain ⟨p,hp,hpi⟩ := aux n.primeFactorsList (by rwa [Nat.prod_primeFactorsList hn])
  rw [Nat.radical_eq_prod_primeFactors,Nat.cast_prod]
  exact Ideal.IsPrime.prod_mem_iff.mpr ⟨p,Nat.mem_primeFactors.mpr
    ⟨((Nat.mem_primeFactorsList hn).mp hp).1,((Nat.mem_primeFactorsList hn).mp hp).2,hn⟩,hpi⟩

theorem logBudget (M : CountingModel π) (D : Set X) (y : Pt π ground)
    {d : ℕ} (hd : d ≠ 0)
    (localHit : ∀ w, OAI.NumberTheory.Vojta.Hit M D y w → (d:𝓞 ground) ∈ w.asIdeal) :
    count M D y ≤ Real.log d := by
  let J : Ideal (𝓞 ground) := Ideal.span {(d:𝓞 ground)}
  have hJ : J ≠ 0 := fun h => hd (Nat.cast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))
  let S := {w | OAI.NumberTheory.Vojta.Hit M D y w}
  have key (w : Primes ground) (hw : w ∈ S) : w.asIdeal ∣ J :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (localHit w hw))
  have hs : S.Finite := by
    have hi : Function.Injective (fun w : Primes ground => w.asIdeal) :=
      fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h
    apply ((Multiset.finite_toSet (normalizedFactors J)).preimage hi.injOn).subset
    exact fun w hw => (mem_normalizedFactors_iff hJ).mpr ⟨w.prime,key w hw⟩
  let T := hs.toFinset
  have ht (w : Primes ground) : w ∈ T ↔ OAI.NumberTheory.Vojta.Hit M D y w :=
    hs.mem_toFinset
  have hdiv : (∏ w ∈ T, w.asIdeal) ∣ J := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ w _ hne
      let _ := v.isMaximal
      let _ := w.isMaximal
      exact Ideal.isCoprime_of_isMaximal (fun h => hne (IsDedekindDomain.HeightOneSpectrum.ext h))
    exact fun w hw => key w ((ht w).mp hw)
  have hn := map_dvd Ideal.absNorm hdiv
  rw [map_prod,show Ideal.absNorm J = d by
    unfold J
    rw [Ideal.absNorm_span_singleton,Algebra.norm_natCast,RingOfIntegers.rank,degreeOne,pow_one,
      Int.natAbs_natCast]] at hn
  have pos (w : Primes ground) : (w.asIdeal.absNorm:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot)
  unfold count
  rw [degreeOne,Nat.cast_one,div_one,finsum_eq_sum_of_support_subset _ (s := T) (by
    intro w hw
    by_contra h
    exact hw (ite_eq_right (mt (ht w).mpr h)))]
  calc
    _ = ∑ w ∈ T, Real.log (w.asIdeal.absNorm:ℝ) :=
      Finset.sum_congr rfl fun w hw => ite_eq_left ((ht w).mp hw)
    _ = Real.log ((∏ w ∈ T, w.asIdeal.absNorm : ℕ):ℝ) := by
      rw [Nat.cast_prod,Real.log_prod (fun i _ => pos i)]
    _ ≤ _ := Real.log_le_log (by
      rw [Nat.cast_prod]
      exact Finset.prod_pos fun w _ => lt_of_le_of_ne (by positivity) (pos w).symm)
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hn))

def error (C : ℝ) (B d : ℕ) (j : ℕ) :=
  C / (2*(j:ℝ)) + Real.log (radical B : ℕ) + Real.log (radical d : ℕ)

theorem truncated (M : CountingModel π) (D : Set X) (y : Pt π ground)
    {B d n e : ℕ} (hB : B ≠ 0) (hd : d ≠ 0) (hn : 0 < n)
    (hit : ∀ w, OAI.NumberTheory.Vojta.Hit M D y w →
      (B:𝓞 ground) ∈ w.asIdeal ∨ ((d*n^e:ℕ):𝓞 ground) ∈ w.asIdeal) :
    count M D y ≤ Real.log (radical B : ℕ) + Real.log (radical d : ℕ) + Real.log n := by
  have hb : radical B ≠ 0 := radical_ne_zero
  have hc : radical d ≠ 0 := radical_ne_zero
  have h := logBudget M D y (d := radical B * radical d * n) (by positivity) (by
    intro w hw
    let _ := w.isPrime
    rw [Nat.cast_mul,Nat.cast_mul]
    rcases hit w hw with bad|good
    · exact w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _ (radicalMem hB bad))
    rw [Nat.cast_mul,Nat.cast_pow] at good
    rcases w.isPrime.mem_or_mem good with h|h
    · exact w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_left _ (radicalMem hd h))
    exact w.asIdeal.mul_mem_left _ (w.isPrime.mem_of_pow_mem _ h))
  rwa [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h

theorem excess {j e n r B d : ℕ} {C H T : ℝ} (hj : 0 < j) (hn : 0 < n)
    (low : Real.log (max 1 |(r:ℝ)+(n:ℝ)^e|) ≤ j * H + C)
    (up : T ≤ Real.log (radical B : ℕ) + Real.log (radical d : ℕ) + Real.log n) :
    ((e:ℝ)/(2*j)-1)*Real.log n - error C B d j ≤ H - (T+(1/2)*H) := by
  have l : (e:ℝ)*Real.log n ≤ j*H+C := by
    rw [← Real.log_pow]
    exact le_trans (Real.log_le_log (by positivity) ((le_add_of_nonneg_left
      (Nat.cast_nonneg r)).trans ((le_abs_self _).trans (le_max_right _ _)))) low
  have h : (e:ℝ)/(2*j)*Real.log n ≤ H/2+C/(2*j) := by
    have hp : 0 < (j:ℝ) := by positivity
    field_simp
    linarith
  unfold error
  linarith

theorem bothSlopes {j n e : ℕ} (hj : 0 < j) (hn : 0 < n) (he : 2*j < e) :
    1/(2*(j:ℝ))*Real.log n ≤ ((e:ℝ)/(2*j)-1)*Real.log n := by
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hn))
  have h : 2*(j:ℝ)+1 ≤ e := by exact_mod_cast he
  field_simp
  linarith

/-- Open geometric inputs, all fixed independently of the exponent and exceptional set. -/
def BigData (f H₀ : BinaryPolynomial) (r j : ℕ) : Prop :=
  ∃ (X : Scheme.{0}) (π : X ⟶ sp ℚ) (_ : Smooth π) (_ : IsProper π) (_ : IsIntegral X)
    (ι : sp BinaryPolynomial ⟶ X) (hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial))
    (_ : DenseRange ι) (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (_ : IsLine (logCanonicalBundle π D)) (_ : Big π (logCanonicalBundle π D))
    (M : CountingModel π) (B d : ℕ) (_ : B ≠ 0) (_ : d ≠ 0),
    (∀ z : Plane, ∀ m : ℕ, 0 < m → Row27.value (liftRat f) z = (r:ℝ) + m →
      ∀ w, OAI.NumberTheory.Vojta.Hit M D.support (point ι hι z) w →
        (B:𝓞 ground) ∈ w.asIdeal ∨ ((d*m:ℕ):𝓞 ground) ∈ w.asIdeal) ∧
    ∃ (h : AlgPt π → ℝ) (C : ℝ), Weil (logCanonicalBundle π D) h ∧
      ∀ z : Plane, integerEvaluation H₀ z ≠ 0 →
        Real.log (max 1 |Row27.value (liftRat f) z|) ≤ j*h (geometric (point ι hι z)) + C

def UniformOff (f H₀ H : BinaryPolynomial) (r j : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, 2*j < e → ∀ z : Plane,
    Row27.value (liftRat f) z = (r:ℝ) + (n:ℝ)^e →
      integerEvaluation H₀ z ≠ 0 → integerEvaluation H z = 0

set_option maxHeartbeats 1000000 in
theorem uniformOff {f H₀ : BinaryPolynomial} {r j : ℕ} (cap : Capture) (hj : 0 < j)
    (data : BigData f H₀ r j) : ∃ H, H ≠ 0 ∧ UniformOff f H₀ H r j := by
  obtain ⟨X,π,_,_,_,ι,hι,dense,D,nc,line,big,M,B,d,hB,hd,spread,heights⟩ := data
  obtain ⟨Z,hc,hp,_,hcpt⟩ := cap (K := ℚ) X π D nc (logCanonicalBundle π D) line big M
    (1/2) (by norm_num)
  obtain ⟨H,hH,pull⟩ := planeEquation ι hι dense hc hp
  obtain ⟨h,C,wh,lower⟩ := heights
  let u := fun (N : ℝ) (x : AlgPt π) => ∃ n e : ℕ, N = n ∧ 2*j < e ∧
    ∃ z : Plane, Row27.value (liftRat f) z = (r:ℝ) + (n:ℝ)^e ∧
      integerEvaluation H₀ z ≠ 0 ∧ x = geometric (point ι hι z)
  have tr : ∀ᶠ N : ℝ in atTop, ∀ x, u N x →
      ∃ F : FieldOfDefinition x, Module.finrank ℚ F.F ≤ 1 ∧
        1/(2*(j:ℝ))*Real.log N - error C B d j ≤ h x -
        (normalizedLogDiscriminant F.F + count M D.support F.desc + (1/2)*h x) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with N hn
    rintro _ ⟨n,e,rfl,he,z,hv,hz,rfl⟩
    have hn' : 0 < n := Nat.cast_pos.mp hn
    refine ⟨minimal (point ι hι z),degreeOne.le,?_⟩
    have lo := lower z hz
    rw [hv] at lo
    have up := truncated M D.support (point ι hι z) hB hd hn' (e := e)
      (spread z (n^e) (by positivity) (by rwa [Nat.cast_pow]))
    have bound := (sub_le_sub (bothSlopes hj hn' he) (le_refl (error C B d j))).trans
      (excess hj hn' lo up)
    rw [show normalizedLogDiscriminant (minimal (point ι hι z)).F = 0 from noDisc,zero_add]
    exact bound
  have hc' := hcpt h h wh wh u _ _ (by positivity) tr
  refine ⟨H,hH,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hc'] with n hn
  intro e he z hv hz
  exact pull z (hn _ ⟨n,e,rfl,he,z,hv,hz,rfl⟩)

end Surface

theorem sparseEmpty : Sparse ∅ := by
  simpa using sparseFinite ∅ (by simp)

theorem cutOfOff {s t : ℝ} {f H₀ H : BinaryPolynomial} {r j e : ℕ}
    (h₀ : H₀ ≠ 0) (h : H ≠ 0) (off : UniformOff f H₀ H r j) (he : 2*j < e)
    (pair : ArcPair s t (liftRat f)) : Cut s t f r e (H₀*H) := by
  refine ⟨mul_ne_zero h₀ h,∅,sparseEmpty,?_⟩
  filter_upwards [off] with n hn
  intro _
  have hr : (r:ℝ)+(n:ℝ)^e ∈ Set.range (Nat.cast : ℕ → ℝ) :=
    ⟨r+n^e,by push_cast; rfl⟩
  obtain ⟨z,hz,hv⟩ := pair.2.2 hr
  refine ⟨z,hz,hv,?_⟩
  change (evalZ z) (H₀*H) = 0
  rw [map_mul]
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hn e he z hv))

theorem allCuts {s t : ℝ} {f H₀ : BinaryPolynomial} {r j : ℕ}
    (cap : Capture) (hj : 0 < j) (h₀ : H₀ ≠ 0) (data : BigData f H₀ r j)
    (pair : ArcPair s t (liftRat f)) : ∃ K, K ≠ 0 ∧ ∀ e, 2*j < e → Cut s t f r e K := by
  obtain ⟨H,h,off⟩ := uniformOff cap hj data
  exact ⟨_,mul_ne_zero h₀ h,fun _ he => cutOfOff h₀ h off he pair⟩

theorem postCapture {s t : ℝ} {f H₀ : BinaryPolynomial} {r j : ℕ}
    (cap : Capture) (hj : 0 < j) (h₀ : H₀ ≠ 0) (data : BigData f H₀ r j)
    (hst : s < t) (pair : ArcPair s t (liftRat f))
    (res : ∀ K, K ≠ 0 → Resolution f r (2*j+1) K ∧ Resolution f r (2*j+2) K) :
    TwoCovers s t f := by
  obtain ⟨K,hK,cuts⟩ := allCuts cap hj h₀ data pair
  obtain ⟨ra,rb⟩ := res K hK
  obtain ⟨_,ha⟩ := resolveCut (cuts (2*j+1) (by omega)) ra
  obtain ⟨_,hb⟩ := resolveCut (cuts (2*j+2) (by omega)) rb
  exact commonStep hst (by omega) (by omega)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (2*j+1))) ha hb

def SurfaceInput : Prop :=
  ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, value (liftRat f) z = (a:ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (value (liftRat f)) → ArcPair s t (liftRat f) →
    ∃ (H₀ : BinaryPolynomial) (r j : ℕ), H₀ ≠ 0 ∧ 0 < j ∧ BigData f H₀ r j

theorem directCover (surf : SurfaceInput) (res : ResolvePlane) : CoverArithmetic := by
  intro cap s t f hst hd hi hu hs pair
  obtain ⟨H₀,r,j,h₀,hj,data⟩ := surf s t f hst hd hi hu hs pair
  exact postCapture cap hj h₀ data hst pair (fun K hk =>
    ⟨res f K r _ (by omega) hk,res f K r _ (by omega) hk⟩)

theorem directStatement (tv : TVSpec) (surf : SurfaceInput) (res : ResolvePlane)
    (cnt : RemainingCounts) : PolynomialValues.Statement :=
  fromSpec tv (countArrow cnt) (directCover surf res)

section Descent
open IntermediateField
attribute [local instance high] RatFunc.instAlgebraOfPolynomial

abbrev T : RatFunc ℚ := RatFunc.X
abbrev K (e : ℕ) : IntermediateField ℚ (RatFunc ℚ) := ℚ⟮T^e⟯
abbrev inc := algebraMap ℚ[X] (RatFunc ℚ)
def power (e : ℕ) : K e := ⟨T^e,mem_adjoin_simple_self _ _⟩

theorem expandRat (e : ℕ) (p : ℚ[X]) : inc (expand ℚ e p) = aeval (T^e) p := by
  rw [expand_eq_comp_X_pow,← RatFunc.aeval_X_left_eq_algebraMap,aeval_comp,aeval_X_pow]

theorem quotient {e : ℕ} {x : RatFunc ℚ} (hx : x ∈ K e) (hne : x ≠ 0) :
    ∃ p q : ℚ[X], q ≠ 0 ∧ x * inc (expand ℚ e q) = inc (expand ℚ e p) := by
  obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff ℚ x).mp hx
  have hq : aeval (T^e) q ≠ 0 := fun hz => hne (by rw [h,hz,div_zero])
  exact ⟨p,q,fun he => hq (by rw [he,map_zero]),by
    rw [expandRat,expandRat]
    exact (eq_div_iff hq).mp h⟩

theorem normDegree {e d : ℕ} (he : 0 < e) {x : RatFunc ℚ} (hx : x ∈ K e)
    (hpow : x^e = (T^e)^d) : e ∣ d := by
  have ht : T ≠ 0 := RatFunc.X_ne_zero
  have hne : x ≠ 0 := fun h => (pow_ne_zero d (pow_ne_zero e ht))
    (hpow.symm.trans (by rw [h,zero_pow he.ne']))
  obtain ⟨p,q,hq,h⟩ := quotient hx hne
  have hid : p^e = X^d * q^e := by
    apply expand_injective he
    apply RatFunc.algebraMap_injective ℚ
    change inc _ = inc _
    rw [map_pow,map_pow,← h,mul_pow,hpow,map_mul,map_mul,map_pow,map_pow,expand_X,
      map_pow,RatFunc.algebraMap_X,map_pow,map_pow]
  have eq := congrArg Polynomial.natDegree hid
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hq),
    natDegree_X_pow,natDegree_pow,natDegree_pow] at eq
  exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr (eq ▸ dvd_mul_right _ _)

theorem powerDegree {e : ℕ} (he : 0 < e) : Module.finrank (K e) (RatFunc ℚ) = e := by
  let _ : IsScalarTower ℚ (K e) (RatFunc ℚ) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have htop : (K e)⟮T⟯ = ⊤ := by
    apply (restrictScalars_eq_top_iff (K := ℚ)).mp
    apply top_unique
    rw [← RatFunc.adjoin_X]
    exact adjoin_simple_le_iff.mpr (mem_adjoin_simple_self (K e) T)
  have ha : aeval T (X^e - C (power e)) = 0 := by
    rw [map_sub,aeval_X_pow,aeval_C]
    exact sub_self _
  have hi : IsIntegral (K e) T :=
    IsAlgebraic.isIntegral ⟨_,X_pow_sub_C_ne_zero he _,ha⟩
  have hdeg := adjoin.finrank hi
  rw [htop,finrank_top'] at hdeg
  have hd : 0 < Module.finrank (K e) (RatFunc ℚ) := hdeg.symm ▸ minpoly.natDegree_pos hi
  let _ := Module.finite_of_finrank_pos hd
  apply le_antisymm
  · rw [hdeg]
    exact (natDegree_le_of_dvd (minpoly.dvd _ _ ha) (X_pow_sub_C_ne_zero he _)).trans_eq
      natDegree_X_pow_sub_C
  apply Nat.le_of_dvd hd
  let u := Algebra.norm (K e) T
  apply normDegree he u.property
  have h : u^e = power e ^ Module.finrank (K e) (RatFunc ℚ) := by
    unfold u
    rw [← map_pow,← Algebra.norm_algebraMap (S := RatFunc ℚ)]
    rfl
  have eq := congrArg (algebraMap (K e) (RatFunc ℚ)) h
  rw [map_pow,map_pow] at eq
  exact eq

theorem smallRoot {e : ℕ} (he : e.Prime) {P : Polynomial (K e)}
    (hp : P ≠ 0) (hd : P.natDegree < e) {x : RatFunc ℚ} (h : aeval x P = 0) :
    x ∈ K e := by
  have hi : IsIntegral (K e) x := IsAlgebraic.isIntegral ⟨_,hp,h⟩
  have dvd : Module.finrank (K e) (K e)⟮x⟯ ∣ e :=
    ⟨_,((Module.finrank_mul_finrank (K e) (K e)⟮x⟯ (RatFunc ℚ)).trans
      (powerDegree he.pos)).symm⟩
  have lt : Module.finrank (K e) (K e)⟮x⟯ < e := by
    rw [adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd _ _ h) hp).trans_lt hd
  have hb := finrank_eq_one_iff.mp ((he.eq_one_or_self_of_dvd _ dvd).resolve_right lt.ne)
  obtain ⟨y,hy⟩ := mem_bot.mp (adjoin_simple_eq_bot_iff.mp hb)
  rw [← hy]
  exact y.property

theorem polynomialPart {e : ℕ} (he : 0 < e) {g : ℚ[X]} (hg : inc g ∈ K e) :
    ∃ P, g = expand ℚ e P := by
  by_cases hz : g = 0
  · exact ⟨0,by rw [hz,map_zero]⟩
  have hn : inc g ≠ 0 := fun h => hz (RatFunc.algebraMap_injective ℚ (h.trans (map_zero inc).symm))
  obtain ⟨p,q,hq,h⟩ := quotient hg hn
  have eq : g * expand ℚ e q = expand ℚ e p :=
    RatFunc.algebraMap_injective ℚ (by rw [map_mul]; exact h)
  have hq' : expand ℚ e q ≠ 0 := fun h => hq (expand_injective he (h.trans (map_zero _).symm))
  have hm : p % q = 0 := by
    by_contra hne
    have hne' : expand ℚ e (p % q) ≠ 0 :=
      fun h => hne (expand_injective he (h.trans (map_zero _).symm))
    have hd : expand ℚ e q ∣ expand ℚ e (p % q) := by
      rw [EuclideanDomain.mod_eq_sub_mul_div,map_sub,map_mul,← eq]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_right _ _)
    have hle := natDegree_le_of_dvd hd hne'
    rw [natDegree_expand,natDegree_expand] at hle
    exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right
      (natDegree_lt_natDegree hne (degree_mod_lt _ hq)) he)) hle
  refine ⟨p/q,mul_right_cancel₀ hq' ?_⟩
  have hid := EuclideanDomain.mod_add_div p q
  rw [hm,zero_add] at hid
  rw [eq,← map_mul,mul_comm (p/q),hid]

abbrev Eliminant := Polynomial ℚ[X]
def shift (r e : ℕ) : ℚ[X] →+* ℚ[X] :=
  (expand ℚ e).toRingHom.comp (taylorEquiv (r:ℚ)).toRingHom

def intoPower (r e : ℕ) : ℚ[X] →+* K e :=
  (aeval (power e)).toRingHom.comp (taylorEquiv (r:ℚ)).toRingHom

theorem shiftSquare (r e : ℕ) :
    (algebraMap (K e) (RatFunc ℚ)).comp (intoPower r e) = inc.comp (shift r e) := by
  apply RingHom.ext
  intro p
  change (K e).val (aeval (power e) (taylorEquiv (r:ℚ) p)) =
    inc (expand ℚ e (taylorEquiv (r:ℚ) p))
  rw [expandRat]
  change algebraMap (K e) (RatFunc ℚ) (aeval (power e) (taylorEquiv (r:ℚ) p)) = _
  rw [aeval_def,aeval_def,hom_eval₂,RingHom.ext_rat
    ((algebraMap (K e) (RatFunc ℚ)).comp (algebraMap ℚ (K e))) (algebraMap ℚ (RatFunc ℚ))]
  rfl

theorem intoInjective (r : ℕ) {e : ℕ} (he : 0 < e) : Function.Injective (intoPower r e) := by
  intro p q h
  have eq := congrArg (algebraMap (K e) (RatFunc ℚ)) h
  change ((algebraMap (K e) (RatFunc ℚ)).comp (intoPower r e)) p =
    ((algebraMap (K e) (RatFunc ℚ)).comp (intoPower r e)) q at eq
  rw [shiftSquare] at eq
  exact (taylorEquiv (r:ℚ)).injective
    (expand_injective he (RatFunc.algebraMap_injective ℚ eq))

theorem descend {e r : ℕ} (he : e.Prime) {E : Eliminant} (hne : E ≠ 0)
    (hd : E.natDegree < e) {g : ℚ[X]} (h : E.eval₂ (shift r e) g = 0) :
    ∃ P, g = expand ℚ e P := by
  apply polynomialPart he.pos
  have inj := intoInjective r he.pos
  have ne : E.map (intoPower r e) ≠ 0 := fun hz =>
    hne (Polynomial.map_injective _ inj (hz.trans (by simp)))
  apply smallRoot he ne
  · rwa [natDegree_map_eq_of_injective inj]
  rw [aeval_def,eval₂_eq_eval_map,Polynomial.map_map,shiftSquare,eval_map,← hom_eval₂,h,map_zero]

def evE (E : Eliminant) (v u : ℚ) : ℚ := E.eval₂ (evalRingHom v) u

theorem shiftEval (r e : ℕ) (n : ℚ) :
    (evalRingHom n).comp (shift r e) = evalRingHom ((r:ℚ)+n^e) := by
  apply RingHom.ext
  intro p
  change (expand ℚ e (taylor (r:ℚ) p)).eval n = p.eval ((r:ℚ)+n^e)
  rw [expand_eval,taylor_apply,eval_comp,eval_add,eval_X,eval_C,add_comm]

theorem graphIdentity {E : Eliminant} {r e : ℕ} {g : ℚ[X]}
    (h : ∃ᶠ n : ℕ in atTop, evE E ((r:ℚ)+(n:ℚ)^e) (g.eval (n:ℚ)) = 0) :
    E.eval₂ (shift r e) g = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_forall_exists_gt
  intro x
  obtain ⟨n,hn,hn'⟩ :=
    (h.and_eventually (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x))).exists
  refine ⟨(n:ℚ),?_,hn'⟩
  change evalRingHom (n:ℚ) (E.eval₂ (shift r e) g) = evalRingHom (n:ℚ) 0
  rw [hom_eval₂,shiftEval,map_zero]
  exact hn

end Descent

theorem unPowerHits {s t : ℝ} {f : BinaryPolynomial} {r e : ℕ} {P Q : ℚ[X]}
    (he : 0 < e) (h : ∃ᶠ n in atTop, Seat54.Hit s t f r e (expand ℚ e P,expand ℚ e Q) n) :
    ∃ᶠ n in atTop, Seat54.Hit s t f r 1 (P,Q) n := by
  refine frequently_atTop.mpr fun b => ?_
  obtain ⟨n,⟨z,hz,hv,hp,hq⟩,hn⟩ := (h.and_eventually (eventually_ge_atTop b)).exists
  refine ⟨n^e,hn.trans (Nat.le_self_pow he.ne' _),z,hz,?_,?_,?_⟩
  · rw [pow_one,Nat.cast_pow]
    exact hv
  · simpa only [expand_eval,Nat.cast_pow] using hp
  · simpa only [expand_eval,Nat.cast_pow] using hq

theorem gridFromSample (P : ℚ[X]) {b : ℕ} {x : ℤ} (hx : P.eval (b:ℚ) = x) :
    ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, d ∣ m → ∃ z : ℤ, P.eval ((b+m:ℕ):ℚ) = z := by
  let p := P.comp (C (b:ℚ) + X)
  obtain ⟨d,hd,c⟩ := clearOne p
  have hi : p.eval (↑(0:ℕ):ℚ) = x := by simpa [p] using hx
  refine ⟨d,hd,fun m hm => ?_⟩
  simpa [p] using (integralGrid c (dvd_zero d) hi).2 m hm

theorem linearHits {s t : ℝ} {f : BinaryPolynomial} {r : ℕ} {P Q : ℚ[X]}
    (hst : s < t) (h : ∃ᶠ n in atTop, Seat54.Hit s t f r 1 (P,Q) n) :
    ProgressionSection (cone s t) (value (liftRat f)) := by
  have ident := hitIdentity h
  rw [pow_one] at ident
  let A := P.map (algebraMap ℚ ℝ)
  let B := Q.map (algebraMap ℚ ℝ)
  obtain ⟨N,hN⟩ := sector_tail A B hst
  obtain ⟨b,⟨w,hw,_,hx,hy⟩,hb⟩ :=
    (h.and_eventually (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N))).exists
  obtain ⟨d,hd,hp⟩ := gridFromSample P hx
  obtain ⟨u,hu,hq⟩ := gridFromSample Q hy
  have castEval (U : ℚ[X]) (n : ℕ) (z : ℤ) (hz : U.eval (n:ℚ) = z) :
      (U.map (algebraMap ℚ ℝ)).eval (n:ℝ) = z := by
    simpa only [hz,Rat.cast_natCast,Rat.cast_intCast] using real_eval U n
  have path : (A.eval (b:ℝ),B.eval (b:ℝ)) ∈ sector s t := by
    unfold A B
    rw [castEval P b _ hx,castEval Q b _ hy]
    exact hw
  refine ⟨d*u,r+b,A.comp (X-C (r:ℝ)),B.comp (X-C (r:ℝ)),by positivity,
    Eventually.of_forall fun n => ?_⟩
  let m := b+d*u*n
  obtain ⟨x,ex⟩ := hp (d*u*n) ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  obtain ⟨y,ey⟩ := hq (d*u*n) ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have ax : A.eval (m:ℝ) = x := castEval P m _ ex
  have by' : B.eval (m:ℝ) = y := castEval Q m _ ey
  have hv : value (liftRat f) (x,y) = (r:ℝ) + m := by
    have eh := congrArg (Polynomial.eval (m:ℚ)) ident
    change Polynomial.eval _ (MvPolynomial.eval₂ C ![P,Q] f) = _ at eh
    rw [specialize,ex,ey,eval_add,eval_C,eval_X] at eh
    rw [lifted_value,show integerEvaluation f (x,y) = (r:ℚ) + m from eh]
    push_cast
    rfl
  refine ⟨(x,y),?_,?_,?_,?_⟩
  · have hsec := hN b m hb (hb.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))) path
    rw [ax,by'] at hsec
    exact hsec
  · rw [hv]
    unfold m
    push_cast
    ring
  · rw [hv,eval_comp,eval_sub,eval_X,eval_C,add_sub_cancel_left]
    exact ax
  · rw [hv,eval_comp,eval_sub,eval_X,eval_C,add_sub_cancel_left]
    exact by'

def Eliminates (f H₀ : BinaryPolynomial) (A B : Eliminant) : Prop :=
  A ≠ 0 ∧ B ≠ 0 ∧ ∀ z : Plane, integerEvaluation H₀ z = 0 →
    evE A (integerEvaluation f z) z.1 = 0 ∧ evE B (integerEvaluation f z) z.2 = 0

def OnSupport (s t : ℝ) (f H₀ : BinaryPolynomial) (r e : ℕ) (P : Pair) (n : ℕ) : Prop :=
  ∃ z ∈ cone s t, value (liftRat f) z = (r:ℝ)+(n:ℝ)^e ∧ integerEvaluation H₀ z = 0 ∧
    P.1.eval (n:ℚ) = z.1 ∧ P.2.eval (n:ℚ) = z.2

theorem eventuallyNoGraph {s t : ℝ} {f H₀ : BinaryPolynomial} {r e : ℕ} {A B : Eliminant}
    (hst : s < t) (pair : ArcPair s t (liftRat f)) (el : Eliminates f H₀ A B)
    (he : e.Prime) (ha : A.natDegree < e) (hb : B.natDegree < e) (P : Pair) :
    ∀ᶠ n in atTop, ¬ OnSupport s t f H₀ r e P n := by
  by_contra h
  have hf : ∃ᶠ n in atTop, OnSupport s t f H₀ r e P n := h
  have hh : ∃ᶠ n : ℕ in atTop, Seat54.Hit s t f r e P n ∧
      evE A ((r:ℚ)+(n:ℚ)^e) (P.1.eval (n:ℚ)) = 0 ∧
      evE B ((r:ℚ)+(n:ℚ)^e) (P.2.eval (n:ℚ)) = 0 := by
    apply hf.mono
    rintro n ⟨z,hz,hv,h₀,hx,hy⟩
    refine ⟨⟨z,hz,hv,hx,hy⟩,?_⟩
    have hval : integerEvaluation f z = (r:ℚ)+(n:ℚ)^e := by
      rw [lifted_value] at hv
      apply Rat.cast_injective (α := ℝ)
      push_cast
      exact hv
    rw [hx,hy,← hval]
    exact el.2.2 z h₀
  obtain ⟨U,hU⟩ := descend he el.1 ha (graphIdentity (hh.mono fun _ h' => h'.2.1))
  obtain ⟨V,hV⟩ := descend he el.2.1 hb (graphIdentity (hh.mono fun _ h' => h'.2.2))
  have eq : P = (expand ℚ e U,expand ℚ e V) := Prod.ext hU hV
  apply no_section hst pair
  apply linearHits (P := U) (Q := V) (r := r) hst
  apply unPowerHits he.pos
  rw [← eq]
  exact hh.mono fun _ h' => h'.1

def touches (s t : ℝ) (f H₀ : BinaryPolynomial) (r e n : ℕ) : Prop :=
  ∃ z ∈ cone s t, value (liftRat f) z = (r:ℝ)+(n:ℝ)^e ∧ integerEvaluation H₀ z = 0

theorem sparsePrefix (b : ℕ) : Sparse {n | n < b} := by
  intro ε he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((b:ℝ)/ε))] with X hx
  intro S _ hi
  have sub : S ⊆ Finset.range b := fun n hn => Finset.mem_range.mpr (hi n hn)
  have le := Finset.card_le_card sub
  rw [Finset.card_range] at le
  rw [mul_comm]
  exact (Nat.cast_le.mpr le).trans_lt ((div_lt_iff₀ he).mp hx)

theorem supportSparse {s t : ℝ} {f H₀ : BinaryPolynomial} {r e : ℕ} {A B : Eliminant}
    (hst : s < t) (pair : ArcPair s t (liftRat f)) (el : Eliminates f H₀ A B)
    (he : e.Prime) (ha : A.natDegree < e) (hb : B.natDegree < e)
    (res : Resolution f r e H₀) : Sparse {n | touches s t f H₀ r e n} := by
  obtain ⟨L,G,rare,cover⟩ := res
  have tail : ∀ᶠ n : ℕ in atTop, ∀ R ∈ L, ∀ z : Plane, graphAt R.1 n z.1 →
      graphAt R.2 n z.2 → (quotPair R).1.eval (n:ℚ) = z.1 ∧ (quotPair R).2.eval (n:ℚ) = z.2 := by
    refine (eventually_all_finset L).mpr fun R _ => ?_
    filter_upwards [rationalTail R.1.1 R.1.2,rationalTail R.2.1 R.2.2] with n h₁ h₂
    exact fun z hx hy => ⟨h₁ _ hx.1 hx.2,h₂ _ hy.1 hy.2⟩
  have no : ∀ᶠ n in atTop, ∀ R ∈ L, ¬ OnSupport s t f H₀ r e (quotPair R) n :=
    (eventually_all_finset L).mpr fun R _ => eventuallyNoGraph hst pair el he ha hb _
  obtain ⟨b,hb'⟩ := eventually_atTop.mp (cover.and (tail.and no))
  have sp := sparseUnion (sparsePrefix b) (sparseFinite G rare)
  intro ε he'
  filter_upwards [sp ε he'] with X hx
  intro S hs hi
  refine hx S hs fun n hn => ?_
  by_cases h : n < b
  · exact Or.inl h
  obtain ⟨hc,ht,hn'⟩ := hb' n (le_of_not_gt h)
  obtain ⟨z,hz,hv,h₀⟩ := hi n hn
  right
  rcases hc z hv h₀ with ⟨R,hR,hx,hy⟩|h
  · exact (hn' R hR ⟨z,hz,hv,h₀,ht R hR z hx hy⟩).elim
  exact h

def PreSet (s t : ℝ) (f H₀ : BinaryPolynomial) (r a b : ℕ) : Set ℕ :=
  {n | touches s t f H₀ r a n} ∪ {n | touches s t f H₀ r b n}

theorem beforeCapture {s t : ℝ} {f H₀ : BinaryPolynomial} {A B : Eliminant}
    (hst : s < t) (pair : ArcPair s t (liftRat f)) (el : Eliminates f H₀ A B)
    (r j : ℕ) (res : ∀ e, 1 < e → Resolution f r e H₀) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a.Coprime b ∧ 2*j < a ∧
      A.natDegree < a ∧ B.natDegree < a ∧ Sparse (PreSet s t f H₀ r a b) := by
  obtain ⟨a,ha,pa⟩ := Nat.exists_infinite_primes (2*j+A.natDegree+B.natDegree+1)
  obtain ⟨b,hb,pb⟩ := Nat.exists_infinite_primes (a+1)
  refine ⟨a,b,pa,pb,by omega,(Nat.coprime_primes pa pb).mpr (by omega),by omega,
    by omega,by omega,sparseUnion ?_ ?_⟩
  · exact supportSparse hst pair el pa (by omega) (by omega) (res a pa.one_lt)
  exact supportSparse hst pair el pb (by omega) (by omega) (res b pb.one_lt)

theorem preCut {s t : ℝ} {f H₀ H : BinaryPolynomial} {r j e : ℕ} {E : Set ℕ}
    (pair : ArcPair s t (liftRat f)) (sp : Sparse E) (he : 2*j < e)
    (skip : ∀ n, touches s t f H₀ r e n → n ∈ E)
    (h : H ≠ 0) (off : UniformOff f H₀ H r j) : Cut s t f r e H := by
  refine ⟨h,E,sp,?_⟩
  filter_upwards [off] with n hn
  intro hE
  obtain ⟨z,hz,hv⟩ := pair.2.2 (show (r:ℝ)+(n:ℝ)^e ∈ Set.range (Nat.cast : ℕ → ℝ) from
    ⟨r+n^e,by push_cast; rfl⟩)
  exact ⟨z,hz,hv,hn e he z hv (fun heq => hE (skip n ⟨z,hz,hv,heq⟩))⟩

theorem preCapture {s t : ℝ} {f H₀ : BinaryPolynomial} {A B : Eliminant} {r j : ℕ}
    (hst : s < t) (pair : ArcPair s t (liftRat f)) (el : Eliminates f H₀ A B)
    (res : ∀ e, 1 < e → Resolution f r e H₀) (hj : 0 < j)
    (data : BigData f H₀ r j) (cap : Capture)
    (late : ∀ H, H ≠ 0 → ∀ e, 1 < e → Resolution f r e H) : TwoCovers s t f := by
  obtain ⟨a,b,pa,pb,hab,cop,ha,_,_,sp⟩ := beforeCapture hst pair el r j res
  obtain ⟨H,h,off⟩ := uniformOff cap hj data
  have ca := preCut pair sp ha (fun _ ht => Or.inl ht) h off
  have cb := preCut pair sp (ha.trans hab) (fun _ ht => Or.inr ht) h off
  obtain ⟨_,hl⟩ := resolveCut ca (late H h _ pa.one_lt)
  obtain ⟨_,hr⟩ := resolveCut cb (late H h _ pb.one_lt)
  exact commonStep hst pa.one_lt pb.one_lt cop hl hr

/-- The three functions H, U and f on a two-variable affine plane are dependent. -/
theorem relation (H U f : BinaryPolynomial) :
    ∃ W : Polynomial BinaryPolynomial, W ≠ 0 ∧ W.eval₂
      (MvPolynomial.aeval ![U,f]).toRingHom H = 0 := by
  let a := MvPolynomial.aeval (R := ℚ) ![U,f]
  let b := eval₂AlgHom a H (fun x => Commute.all _ _)
  let c := MvPolynomial.finSuccEquiv ℚ 2
  let v : Fin 3 → BinaryPolynomial := ![H,U,f]
  have hv : ¬ AlgebraicIndependent ℚ v := by
    intro hi
    have bad := hi.cardinalMk_le_trdeg
    unfold BinaryPolynomial at bad
    rw [MvPolynomial.trdeg_of_isDomain] at bad
    norm_num at bad
  rw [algebraicIndependent_iff] at hv
  push Not at hv
  obtain ⟨p,hp,hne⟩ := hv
  have he : b.comp c.toAlgHom = MvPolynomial.aeval v := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X,AlgHom.comp_apply]
    change b (MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X i)) = _
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [MvPolynomial.finSuccEquiv_X_zero,eval₂AlgHom_apply,eval₂_X]
      rfl
    rw [MvPolynomial.finSuccEquiv_X_succ,eval₂AlgHom_apply,eval₂_C]
    change MvPolynomial.aeval ![U,f] (MvPolynomial.X j) = _
    rw [MvPolynomial.aeval_X]
    fin_cases j <;> rfl
  refine ⟨c p,fun h => hne (c.injective (h.trans (map_zero c).symm)),?_⟩
  change (b.comp c.toAlgHom) p = 0
  rw [he,hp]

theorem stripVariable {H : BinaryPolynomial} (hh : H ≠ 0)
    (a : BinaryPolynomial →+* BinaryPolynomial) (W : Polynomial BinaryPolynomial)
    (hn : W ≠ 0) (h : W.eval₂ a H = 0) :
    ∃ Q : Polynomial BinaryPolynomial, Q.coeff 0 ≠ 0 ∧ Q.eval₂ a H = 0 := by
  by_cases hz : W.coeff 0 = 0
  · obtain ⟨Q,hq⟩ := X_dvd_iff.mpr hz
    have hne : Q ≠ 0 := fun hq' => hn (by rw [hq,hq',mul_zero])
    rw [hq,eval₂_mul,eval₂_X] at h
    exact stripVariable hh a Q hne ((mul_eq_zero.mp h).resolve_left hh)
  exact ⟨W,hz,h⟩
termination_by W.natDegree
decreasing_by rw [hq,natDegree_X_mul hne]; omega

def encode (p : BinaryPolynomial) : Eliminant :=
  (MvPolynomial.finSuccEquiv ℚ 1 p).map (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv.toRingHom

theorem encodeSpec (p : BinaryPolynomial) (u v : ℚ) :
    evE (encode p) v u = MvPolynomial.eval ![u,v] p := by
  let F := (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv.toRingHom
  have eq : (evalRingHom v).comp F = MvPolynomial.eval ![v] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ((MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)) (MvPolynomial.C r)).eval v = _
      rw [MvPolynomial.uniqueAlgEquiv_apply,MvPolynomial.eval₂_C,eval_C,MvPolynomial.eval_C]
    intro i
    change ((MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)) (MvPolynomial.X i)).eval v = _
    rw [MvPolynomial.uniqueAlgEquiv_apply,MvPolynomial.eval₂_X,eval_X,MvPolynomial.eval_X]
    fin_cases i
    rfl
  unfold evE encode
  rw [eval₂_eq_eval_map,Polynomial.map_map,eq]
  exact (MvPolynomial.eval_eq_eval_mv_eval' ![v] u p).symm

theorem elimination (f U : BinaryPolynomial) {H : BinaryPolynomial} (hh : H ≠ 0) :
    ∃ E : Eliminant, E ≠ 0 ∧ ∀ z : Plane, integerEvaluation H z = 0 →
      evE E (integerEvaluation f z) (integerEvaluation U z) = 0 := by
  obtain ⟨W,hn,hw⟩ := relation H U f
  let a := (MvPolynomial.aeval (R := ℚ) ![U,f]).toRingHom
  obtain ⟨Q,hq,h⟩ := stripVariable hh a W hn hw
  refine ⟨encode (Q.coeff 0),?_,fun z hz => ?_⟩
  · intro hzero
    have eq := Polynomial.map_injective _ (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).injective
      (show Polynomial.map (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv.toRingHom
        (MvPolynomial.finSuccEquiv ℚ 1 (Q.coeff 0)) = Polynomial.map _ 0 from hzero.trans (by simp))
    exact hq ((MvPolynomial.finSuccEquiv ℚ 1).injective (eq.trans (map_zero _).symm))
  have he : (evalZ z).comp a = MvPolynomial.eval ![integerEvaluation U z,integerEvaluation f z] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (evalZ z) (MvPolynomial.aeval ![U,f] (MvPolynomial.C r)) = _
      rw [MvPolynomial.aeval_C,MvPolynomial.eval_C]
      exact MvPolynomial.eval_C _
    intro i
    change (evalZ z) (MvPolynomial.aeval ![U,f] (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X,MvPolynomial.eval_X]
    fin_cases i <;> rfl
  have hh' := congrArg (evalZ z) h
  change (evalZ z) H = 0 at hz
  rw [hom_eval₂,hz,eval₂_at_zero,he,map_zero (evalZ z)] at hh'
  rw [encodeSpec]
  exact hh'

theorem eliminants (f : BinaryPolynomial) {H : BinaryPolynomial} (hh : H ≠ 0) :
    ∃ A B, Eliminates f H A B := by
  obtain ⟨A,ha,hx⟩ := elimination f (MvPolynomial.X 0) hh
  obtain ⟨B,hb,hy⟩ := elimination f (MvPolynomial.X 1) hh
  refine ⟨A,B,ha,hb,fun z hz => ?_⟩
  simpa [integerEvaluation,evaluation] using And.intro (hx z hz) (hy z hz)

theorem fixedThreshold {s t : ℝ} {f H₀ : BinaryPolynomial} (h₀ : H₀ ≠ 0)
    (hst : s < t) (pair : ArcPair s t (liftRat f)) :
    ∃ d : ℕ, ∀ r e : ℕ, e.Prime → d < e → Resolution f r e H₀ →
      Sparse {n | touches s t f H₀ r e n} := by
  obtain ⟨A,B,el⟩ := eliminants f h₀
  exact ⟨max A.natDegree B.natDegree,fun _ _ he hd =>
    supportSparse hst pair el he (lt_of_le_of_lt (le_max_left _ _) hd)
      (lt_of_le_of_lt (le_max_right _ _) hd)⟩

theorem repairedCover (surf : SurfaceInput) (res : ResolvePlane) : CoverArithmetic := by
  intro cap s t f hst hd hi hu hs pair
  obtain ⟨H₀,r,j,h₀,hj,data⟩ := surf s t f hst hd hi hu hs pair
  obtain ⟨A,B,el⟩ := eliminants f h₀
  exact preCapture hst pair el (fun e he => res f H₀ r e he h₀) hj data cap
    (fun H hh e he => res f H r e he hh)

end Seat56
end
