import R27Cover56

noncomputable section
namespace Seat57
open Row27 Seat54 Seat56
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector
open CategoryTheory AlgebraicGeometry NumberField
open OAI.NumberTheory.Vojta
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
local instance : NumberField ground := ⟨⟩
set_option maxHeartbeats 1600000

section Transport

theorem affineCancel {R K : Type} [CommRing R] [CommRing K] (i : R →+* K)
    (hi : Function.Injective i) {S : CommRingCat.{0}} (g h : sp R ⟶ Spec S)
    (he : spMap i ≫ g = spMap i ≫ h) : g = h := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective g
  obtain ⟨b,rfl⟩ := Spec.map_surjective h
  unfold spMap at he
  rw [← Spec.map_comp, ← Spec.map_comp] at he
  have hh := Spec.map_injective he
  congr 1
  apply CommRingCat.hom_ext
  ext x
  exact hi (congrArg (fun f => CommRingCat.Hom.hom f x) hh)

theorem dvrUnique {Y : Scheme.{0}} {S : CommRingCat.{0}} (p : Y ⟶ Spec S)
    [IsSeparated p] {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (g h : sp R ⟶ Y)
    (he : spMap (algebraMap R K) ≫ g = spMap (algebraMap R K) ≫ h) : g = h := by
  let i := spMap (algebraMap R K)
  have hb : g ≫ p = h ≫ p :=
    affineCancel _ (IsFractionRing.injective R K) _ _ (by rw [← Category.assoc,he,Category.assoc])
  let sq : ValuativeCommSq p := ⟨R,K,i ≫ g,g ≫ p,⟨Category.assoc _ _ _⟩⟩
  let a : sq.commSq.LiftStruct := ⟨g,rfl,rfl⟩
  let b : sq.commSq.LiftStruct := ⟨h,he.symm,hb.symm⟩
  exact congrArg (fun c : sq.commSq.LiftStruct => c.l)
    ((IsSeparated.valuativeCriterion p sq).elim a b)

theorem natDvr (w : Primes ground) (n : ℕ) :
    (n : dvr w) ∈ IsLocalRing.maximalIdeal (dvr w) ↔ (n : 𝓞 ground) ∈ w.asIdeal := by
  rw [Valuation.mem_maximalIdeal_iff, ← w.valuation_lt_one_iff_mem (K := ground)]
  change w.valuation ground ((dvr w).subtype n) < 1 ↔
    w.valuation ground (algebraMap (𝓞 ground) ground n) < 1
  rw [map_natCast (dvr w).subtype,map_natCast (algebraMap (𝓞 ground) ground)]

end Transport

abbrev ZPlane := MvPolynomial (Fin 2) ℤ
def toQ : ZPlane →+* BinaryPolynomial := MvPolynomial.map (Int.castRingHom ℚ)
def atZ (z : Plane) : ZPlane →+* ℤ := MvPolynomial.eval ![z.1,z.2]

theorem evalCompat (z : Plane) (p : ZPlane) : evalZ z (toQ p) = (atZ z p : ℚ) := by
  have e := MvPolynomial.map_eval (Int.castRingHom ℚ) ![z.1,z.2] p
  have h : (Int.castRingHom ℚ) ∘ ![z.1,z.2] = ![(z.1:ℚ),(z.2:ℚ)] := by
    funext i
    fin_cases i <;> rfl
  rw [h] at e
  exact e.symm

/-- A single cleared equation, on the whole plane. -/
theorem clearPoly (f : BinaryPolynomial) : ∃ d : ℕ, d ≠ 0 ∧ ∃ P : ZPlane, toQ P = d * f := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    refine ⟨q.den, q.den_ne_zero, MvPolynomial.C q.num, ?_⟩
    unfold toQ
    rw [MvPolynomial.map_C, Int.coe_castRingHom, ← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ℚ)) q.den, ← map_mul]
    congr 1
    rw [mul_comm, Rat.mul_den_eq_num]
  | add f g hf hg =>
    obtain ⟨a,ha,P,hP⟩ := hf
    obtain ⟨b,hb,Q,hQ⟩ := hg
    refine ⟨a*b,mul_ne_zero ha hb,b*P+a*Q,?_⟩
    rw [map_add,map_mul,map_mul,map_natCast,map_natCast,hP,hQ,Nat.cast_mul]
    ring
  | mul_X f i hf =>
    obtain ⟨a,ha,P,hP⟩ := hf
    refine ⟨a,ha,P*MvPolynomial.X i,?_⟩
    rw [map_mul,hP,mul_assoc]
    unfold toQ
    rw [MvPolynomial.map_X]

variable {X : Scheme.{0}} {π : X ⟶ sp ℚ} {A : Type} [CommRing A] [Algebra ZPlane A]
  {B : ℕ} {ι : sp BinaryPolynomial ⟶ X} {M : CountingModel π} {D : Set X}
  {f : BinaryPolynomial} {r : ℕ}

/-- Integral chart after one localization. The two set conditions concern only the generic
    fibre and which part of X meets the chart. No integral points or valuations occur. -/
structure Chart (M : CountingModel π) (ι : sp BinaryPolynomial ⟶ X)
    (D : Set X) (f : BinaryPolynomial) (r : ℕ) (A : Type) [CommRing A] [Algebra ZPlane A] where
  u : sp A ⟶ M.Y
  op : IsOpenImmersion u
  ρ : A →+* BinaryPolynomial
  coeff : ∀ p, ρ (algebraMap ZPlane A p) = toQ p
  square : spMap ρ ≫ u = ι ≫ M.j
  inside : ∀ x, M.j x ∈ Set.range u → x ∈ Set.range ι
  fibre : ∀ q : PrimeSpectrum BinaryPolynomial, ι q ∈ D → f - r ∈ q.asIdeal

theorem onChart (c : Chart M ι D f r A) {P : ZPlane} {d : ℕ}
    (hP : toQ P = d * (f - r)) {q : PrimeSpectrum A}
    (hq : c.u q ∈ closure (M.j '' D)) : algebraMap ZPlane A P ∈ q.asIdeal := by
  let _ := c.op
  let Z := PrimeSpectrum.zeroLocus {algebraMap ZPlane A P}
  have hi : c.u ⁻¹' (M.j '' D) ⊆ Z := by
    rintro t ⟨x,hx,he⟩
    obtain ⟨s,rfl⟩ := c.inside x ⟨t, he.symm⟩
    have hs : spMap c.ρ s = t := by
      apply c.u.isOpenEmbedding.injective
      change (spMap c.ρ ≫ c.u) s = _
      rw [c.square]
      exact he
    subst t
    apply (PrimeSpectrum.mem_zeroLocus _ _).mpr
    apply Set.singleton_subset_iff.mpr
    change c.ρ (algebraMap ZPlane A P) ∈ s.asIdeal
    rw [c.coeff,hP]
    exact s.asIdeal.mul_mem_left _ (c.fibre s hx)
  have hz : q ∈ Z := closure_minimal hi (PrimeSpectrum.isClosed_zeroLocus _)
    (c.u.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage
      (show q ∈ c.u ⁻¹' closure (M.j '' D) from hq))
  exact (PrimeSpectrum.mem_zeroLocus _ _).mp hz (Set.mem_singleton _)

def intoDvr (w : Primes ground) (z : Plane) : ZPlane →+* dvr w :=
  (Int.castRingHom (dvr w)).comp (atZ z)

theorem integralLift [IsLocalization.Away (B : ZPlane) A] (c : Chart M ι D f r A)
    (z : Plane) (w : Primes ground) (hw : (B:𝓞 ground) ∉ w.asIdeal) :
    ∃ t : A →+* dvr w, (∀ p, t (algebraMap ZPlane A p) = intoDvr w z p) ∧
      (dvr w).subtype.comp t = ((algebraMap ℚ ground).comp (evalZ z)).comp c.ρ := by
  have hu : IsUnit (intoDvr w z B) := by
    rw [map_natCast, ← IsLocalRing.notMem_maximalIdeal, natDvr]
    exact hw
  let t : A →+* dvr w := IsLocalization.Away.lift (B:ZPlane) hu
  have ht (p) : t (algebraMap ZPlane A p) = intoDvr w z p :=
    IsLocalization.Away.lift_eq _ hu _
  refine ⟨t,ht,?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers (B:ZPlane))
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, ht, c.coeff, evalCompat, intoDvr, Int.coe_castRingHom,
    map_intCast]

theorem chartHit [IsLocalization.Away (B : ZPlane) A] (c : Chart M ι D f r A)
    (hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial)) {P : ZPlane} {d : ℕ}
    (hP : toQ P = d * (f - r)) (z : Plane) (m : ℕ)
    (hz : Row27.value (liftRat f) z = (r:ℝ) + m)
    (w : Primes ground) (hit : OAI.NumberTheory.Vojta.Hit M D (point ι hι z) w) :
    (B:𝓞 ground) ∈ w.asIdeal ∨ ((d*m:ℕ):𝓞 ground) ∈ w.asIdeal := by
  by_cases hw : (B:𝓞 ground) ∈ w.asIdeal
  · exact Or.inl hw
  right
  obtain ⟨t,ht,htg⟩ := integralLift c z w hw
  obtain ⟨_,y,hy,hyD⟩ := hit
  let _ := M.proper
  have he : y = spMap t ≫ c.u := by
    apply dvrUnique (K := ground) M.model
    change spMap (dvr w).subtype ≫ y = _
    rw [hy]
    change (spMap ((algebraMap ℚ ground).comp (evalZ z)) ≫ ι) ≫ M.j =
      spMap (dvr w).subtype ≫ spMap t ≫ c.u
    rw [Category.assoc, ← c.square, ← Category.assoc, ← Category.assoc]
    unfold spMap
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, htg]
  rw [he] at hyD
  have hred : t (algebraMap ZPlane A P) ∈ IsLocalRing.maximalIdeal (dvr w) :=
    onChart c hP (q := PrimeSpectrum.comap t (IsLocalRing.closedPoint (dvr w))) hyD
  rw [lifted_value] at hz
  have hq : evalZ z f = (r:ℚ) + m := by
    change integerEvaluation f z = _
    exact_mod_cast hz
  have hpz : atZ z P = ((d*m:ℕ):ℤ) := by
    have e : (atZ z P:ℚ) = ((d*m:ℕ):ℚ) := by
      rw [← evalCompat,hP,map_mul,map_natCast,map_sub,map_natCast,hq,add_sub_cancel_left,
        Nat.cast_mul]
    exact_mod_cast e
  rw [ht,intoDvr,RingHom.comp_apply,hpz,map_natCast] at hred
  exact (natDvr w _).mp hred

theorem allHits [IsLocalization.Away (B : ZPlane) A] (c : Chart M ι D f r A)
    (hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial)) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ z : Plane, ∀ m : ℕ, 0 < m →
      Row27.value (liftRat f) z = (r:ℝ) + m → ∀ w,
      OAI.NumberTheory.Vojta.Hit M D (point ι hι z) w →
      (B:𝓞 ground) ∈ w.asIdeal ∨ ((d*m:ℕ):𝓞 ground) ∈ w.asIdeal := by
  obtain ⟨d,hd,P,hP⟩ := clearPoly (f - r)
  exact ⟨d,hd,fun z m _ => chartHit c hι hP z m⟩

section Heights
variable {L : X.Modules}

/-- Descent of equality to a field. Reduce to a common affine neighbourhood. -/
theorem pointCancel {E K : Type} [Field E] [Field K] (i : E →+* K) (g h : sp E ⟶ X)
    (he : spMap i ≫ g = spMap i ≫ h) : g = h := by
  let q := spMap i (IsLocalRing.closedPoint K)
  obtain ⟨S,u,hu,hg,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show g q ∈ (⊤ : X.Opens) from trivial)
  have heq : g q = h q := congrArg (fun k : sp K ⟶ X => k (IsLocalRing.closedPoint K)) he
  have ag : Set.range g ⊆ Set.range u := by
    rintro _ ⟨x,rfl⟩
    rwa [show x = q from Subsingleton.elim (α := PrimeSpectrum E) _ _]
  have ah : Set.range h ⊆ Set.range u := by
    rintro _ ⟨x,rfl⟩
    rwa [show x = q from Subsingleton.elim (α := PrimeSpectrum E) _ _, ← heq]
  have hl : IsOpenImmersion.lift u g ag = IsOpenImmersion.lift u h ah := by
    apply affineCancel i i.injective
    apply (cancel_mono u).mp
    rw [Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,IsOpenImmersion.lift_fac,he]
  simpa only [IsOpenImmersion.lift_fac] using congrArg (fun k => k ≫ u) hl

theorem uniqueDefinition (x : AlgPt π) (P Q : FieldOfDefinition x) : P = Q := by
  have he : P.F = Q.F := le_antisymm (P.minimal _ _ Q.extends_eq) (Q.minimal _ _ P.extends_eq)
  obtain ⟨E,hn,hf,g,hg,hmin⟩ := P
  obtain ⟨F,hn',hf',k,hk,hmin'⟩ := Q
  change E = F at he
  subst F
  have h : g = k := Subtype.ext (pointCancel E.val.toRingHom _ _ (hg.trans hk.symm))
  subst k
  rfl

def exactHeight (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b)
    (x : AlgPt π) : ℝ :=
  if h : Nonempty (FieldOfDefinition x) then formula m b H (Classical.choice h).desc 1 else 0

theorem exactFormula (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b)
    (x : AlgPt π) (P : FieldOfDefinition x) :
    exactHeight m b H x = formula m b H P.desc 1 := by
  have h : Nonempty (FieldOfDefinition x) := ⟨P⟩
  rw [exactHeight,dite_eq_left h]
  exact congrArg (fun T : FieldOfDefinition x => formula m b H T.desc 1)
    (uniqueDefinition x (Classical.choice h) P)

theorem exactWeil (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) :
    Weil L (exactHeight m b H) := by
  refine ⟨m,b,H,0,fun x P => ?_⟩
  rw [exactFormula m b H x P,sub_self,abs_zero]

variable {F : Type} [Field F] [NumberField F]
  {m : Model π L} {b : StalkCoordinates L} {x : Pt π F}

/-- A frame coordinate in the precise quantifiers of IsOrder. -/
def Frame (m : Model π L) (b : StalkCoordinates L) (x : Pt π F) (w : Primes F) (e : F) : Prop :=
  ∃ y, Extends m x w y ∧ ∃ U : m.Y.Opens, supp y ∈ U ∧
    ∃ s : Γ(m.ext, U), (∀ z hz, Generates m.ext s z hz) ∧
      ∃ hx, e = OAI.NumberTheory.Vojta.value b (restrictSection m s) x.val hx

/-- One reference frame at each finite place from a finite list of nonzero values.
    Every extension/frame has an invertible transition in the completed valuation ring. -/
structure Frames (m : Model π L) (b : StalkCoordinates L) (x : Pt π F) where
  e : Primes F → F
  finite : (Set.range e).Finite
  ne : ∀ w, e w ≠ 0
  ref : ∀ w, Frame m b x w (e w)
  changeBasis : ∀ w y, Extends m x w y → ∀ (U : m.Y.Opens), supp y ∈ U →
    ∀ (s : Γ(m.ext, U)), (∀ z hz, Generates m.ext s z hz) →
      ∃ hx, ∃ u : (Ov w)ˣ,
        algebraMap F (Kv w) (OAI.NumberTheory.Vojta.value b (restrictSection m s) x.val hx) =
          algebraMap F (Kv w) (e w) * (u.val : Kv w)

theorem atCompletion (w : Primes F) (a : F) :
    valV w (algebraMap F (Kv w) a) = w.valuation F a :=
  w.valuedAdicCompletion_eq_valuation' a

theorem unitValue (w : Primes F) (u : (Ov w)ˣ) : valV w (u.val : Kv w) = 1 := by
  have h := IsLocalRing.notMem_maximalIdeal.mpr u.isUnit
  rw [Valuation.mem_maximalIdeal_iff] at h
  exact le_antisymm u.val.property (not_lt.mp h)

theorem frameOrder (T : Frames m b x) (w : Primes F) {a : F} (ha : a ≠ 0) :
    ord m b x w a = - (w.valuation F (a / T.e w)).log := by
  let v := w.valuation F
  have hv : v (a / T.e w) ≠ 0 := (map_ne_zero v).mpr (div_ne_zero ha (T.ne w))
  have hs : IsOrder m b x w a (- (v (a / T.e w)).log) := by
    intro y hy U hU s hgen
    obtain ⟨hx,u,hu⟩ := T.changeBasis w y hy U hU s hgen
    refine ⟨hx,?_⟩
    rw [neg_neg,WithZero.exp_log hv,map_div₀,hu,Valuation.map_div,Valuation.map_mul,unitValue,
      mul_one,atCompletion,atCompletion,Valuation.map_div]
  have ho : IsOrder m b x w a (ord m b x w a) := Classical.epsilon_spec ⟨_,hs⟩
  obtain ⟨y,hy,U,hU,s,hgen,hx,he⟩ := T.ref w
  obtain ⟨_,heq⟩ := ho y hy U hU s hgen
  rw [← he,atCompletion] at heq
  rw [heq,WithZero.log_exp,neg_neg]

def place (w : Primes F) := (FinitePlace.equivHeightOneSpectrum (K := F)).symm w

theorem logPlace (w : Primes F) {a : F} (ha : a ≠ 0) :
    Real.log (place w a) = logAbsoluteNorm w * ((w.valuation F a).log : ℝ) := by
  have hn : w.valuation F a ≠ 0 := (map_ne_zero _).mpr ha
  rw [place,FinitePlace.equivHeightOneSpectrum_symm_apply,FinitePlace.norm_embedding']
  have he : ∀ (q : NNReal) (hq : q ≠ 0) (t : WithZero (Multiplicative ℤ)), t ≠ 0 →
      WithZeroMulInt.toNNReal hq t = q ^ t.log := by
    intro q hq t ht
    change (if h : t = 0 then 0 else q ^ (WithZero.unzero h).toAdd) = _
    rw [dite_eq_right ht]
    obtain ⟨n,rfl⟩ : ∃ n, t = WithZero.exp n := ⟨_,(WithZero.exp_log ht).symm⟩
    rw [WithZero.log_exp]
    rfl
  rw [he _ _ _ hn,NNReal.coe_zpow,NNReal.coe_natCast,Real.log_zpow,mul_comm]
  rfl

theorem finiteLogs {a : F} (ha : a ≠ 0) :
    Function.HasFiniteSupport (fun w : Primes F => Real.log (place w a)) := by
  have hs := FinitePlace.hasFiniteMulSupport ha
  apply (Set.Finite.preimage (FinitePlace.equivHeightOneSpectrum.symm.injective.injOn) hs).subset
  intro w hw
  change place w a ≠ 1
  intro h
  exact hw (congrArg Real.log h |>.trans Real.log_one)

theorem productLogs {a : F} (ha : a ≠ 0) :
    (∑ᶠ w : Primes F, Real.log (place w a)) =
    - ∑ v : InfinitePlace F, (v.mult:ℝ) * Real.log ‖v.embedding a‖ := by
  change (∑ᶠ w : Primes F, Real.log (FinitePlace.equivHeightOneSpectrum.symm w a)) = _
  rw [finsum_comp_equiv _ (f := fun v : FinitePlace F => Real.log (v a)),
      ← Real.log_finprod (f := fun v : FinitePlace F => v a)
        (fun _ => FinitePlace.pos_iff.mpr ha),FinitePlace.prod_eq_inv_abs_norm ha,
      Rat.cast_inv,Real.log_inv,← InfinitePlace.prod_eq_abs_norm,
      Real.log_prod (fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr ha).ne')]
  simp only [Real.log_pow,InfinitePlace.norm_embedding_eq]

theorem logOrder (T : Frames m b x) (w : Primes F) :
    logAbsoluteNorm w * (ord m b x w 1 : ℝ) = Real.log (place w (T.e w)) := by
  rw [frameOrder T w one_ne_zero,one_div,map_inv₀,WithZero.log_inv,neg_neg,logPlace w (T.ne w)]

theorem finiteFrames (T : Frames m b x) :
    Function.HasFiniteSupport (fun w => Real.log (place w (T.e w))) := by
  have h : (⋃ a ∈ Set.range T.e, Function.support
      (fun w => Real.log (place w a))).Finite := by
    apply T.finite.biUnion
    rintro _ ⟨w,rfl⟩
    exact finiteLogs (T.ne w)
  exact h.subset (fun w hw => Set.mem_iUnion₂.mpr ⟨T.e w,Set.mem_range_self _,hw⟩)

/-- Membership of the cleared section coefficient in the completed integral lattice. -/
theorem finiteBound (T : Frames m b x) {a : F} (ha : a ≠ 0) {j : ℕ}
    (reg : ∀ w e, Frame m b x w e → algebraMap F (Kv w) (a / e ^ j) ∈ Ov w) :
    - (∑ v : InfinitePlace F, (v.mult:ℝ) * Real.log ‖v.embedding a‖) ≤
      (j:ℝ) * ∑ᶠ w, logAbsoluteNorm w * (ord m b x w 1 : ℝ) := by
  rw [← productLogs ha, finsum_congr (logOrder T), mul_finsum]
  apply finsum_le_finsum (finiteLogs ha)
    (Function.HasFiniteSupport.mul_right (fun _ => (j:ℝ)) (finiteFrames T))
  intro w
  change Real.log (place w a) ≤ (j:ℝ) * Real.log (place w (T.e w))
  have h := reg w (T.e w) (T.ref w)
  rw [Ov,Valuation.mem_valuationSubring_iff,atCompletion,Valuation.map_div,Valuation.map_pow] at h
  have hp : 0 < w.valuation F (T.e w) := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr (T.ne w))
  have hl := (WithZero.log_le_log ((map_ne_zero _).mpr ha) (pow_pos hp j).ne').mpr
    (by simpa only [one_mul] using (div_le_iff₀ (pow_pos hp j)).mp h)
  rw [WithZero.log_pow,nsmul_eq_mul] at hl
  have hn : 0 ≤ logAbsoluteNorm w := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot)
  rw [logPlace w ha,logPlace w (T.ne w),mul_left_comm (j:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hn
  exact_mod_cast hl

theorem archBound (H : Hermitian π b) (x : Pt π ground) {a : ground} (ha : a ≠ 0)
    {j : ℕ} {q : ℚ} {K : ℝ}
    (h₀ : ∀ v : InfinitePlace ground,
      H.scale (spMap v.embedding ≫ x.val) ^ j * ‖v.embedding a‖ ≤ K)
    (h₁ : ∀ v : InfinitePlace ground,
      H.scale (spMap v.embedding ≫ x.val) ^ j *
        ‖v.embedding (a * algebraMap ℚ ground q)‖ ≤ K) :
    Real.log (max 1 |(q:ℝ)|) +
      (∑ v : InfinitePlace ground, (v.mult:ℝ) * Real.log ‖v.embedding a‖) +
      (j:ℝ) * (∑ v : InfinitePlace ground, (v.mult:ℝ) *
        Real.log (H.scale (spMap v.embedding ≫ x.val) * ‖v.embedding 1‖)) ≤ Real.log K := by
  have hw : ∑ v : InfinitePlace ground, (v.mult:ℝ) = 1 := by
    rw [← Nat.cast_sum,InfinitePlace.sum_mult_eq,degreeOne,Nat.cast_one]
  let t := max 1 |(q:ℝ)|
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have key (v : InfinitePlace ground) :
      (v.mult:ℝ) * Real.log t + (v.mult:ℝ) * Real.log ‖v.embedding a‖ +
        j * ((v.mult:ℝ) * Real.log (H.scale (spMap v.embedding ≫ x.val) * ‖v.embedding 1‖)) ≤
        (v.mult:ℝ) * Real.log K := by
    let s := H.scale (spMap v.embedding ≫ x.val)
    have hs : 0 < s := H.pos _
    have hp : 0 < ‖v.embedding a‖ := norm_pos_iff.mpr ((map_ne_zero _).mpr ha)
    have hb : s ^ j * ‖v.embedding a‖ * t ≤ K := by
      rcases max_choice (1:ℝ) |(q:ℝ)| with he|he
      · rw [show t = 1 from he,mul_one]
        exact h₀ v
      · rw [show t = |(q:ℝ)| from he,mul_assoc]
        have h := h₁ v
        rw [map_mul,norm_mul,show algebraMap ℚ ground q = (q:ground) by simp,
          map_ratCast,Complex.norm_ratCast] at h
        exact h
    have hl := Real.log_le_log (mul_pos (mul_pos (pow_pos hs j) hp) ht) hb
    rw [Real.log_mul (mul_pos (pow_pos hs j) hp).ne' ht.ne',
      Real.log_mul (pow_pos hs j).ne' hp.ne', Real.log_pow] at hl
    rw [map_one,norm_one,mul_one]
    change _ + _ + _ * (_ * Real.log s) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) v.mult)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => key v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
      ← Finset.sum_mul,hw,one_mul,one_mul] at h
  exact h

theorem comparison (H : Hermitian π b) {x : Pt π ground} (T : Frames m b x)
    {a : ground} (ha : a ≠ 0) {j : ℕ} {q : ℚ} {K : ℝ}
    (reg : ∀ w e, Frame m b x w e → algebraMap ground (Kv w) (a / e ^ j) ∈ Ov w)
    (h₀ : ∀ v : InfinitePlace ground,
      H.scale (spMap v.embedding ≫ x.val) ^ j * ‖v.embedding a‖ ≤ K)
    (h₁ : ∀ v : InfinitePlace ground,
      H.scale (spMap v.embedding ≫ x.val) ^ j *
        ‖v.embedding (a * algebraMap ℚ ground q)‖ ≤ K) :
    Real.log (max 1 |(q:ℝ)|) ≤ j * exactHeight m b H (geometric x) + Real.log K := by
  have hf := finiteBound T ha reg
  have hi := archBound H x ha h₀ h₁
  rw [exactFormula _ _ _ _ (minimal x)]
  change _ ≤ j * formula m b H x 1 + _
  rw [formula,degreeOne,Nat.cast_one,div_one]
  linarith only [hf,hi]

/-- Ground evaluation in coordinates of the tensor power. -/
def sectionAt {N : X.Modules} (β : StalkCoordinates N) (s : Γ(N, ⊤)) (p : Pt π ground) :=
  OAI.NumberTheory.Vojta.value β s p.val trivial

/-- Criteria for two actual, fixed sections of jL. The first is the cleared multiplier
    times the denominator of the pencil. No height, order, bound on f, or exceptional
    output of a height inequality is part of these data. -/
structure Sections (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b)
    (ι : sp BinaryPolynomial ⟶ X) (hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial))
    (f : BinaryPolynomial) (j : ℕ) where
  β : StalkCoordinates (tensorPow L j)
  s₀ : Γ(tensorPow L j, ⊤)
  s₁ : Γ(tensorPow L j, ⊤)
  Z : Set X
  closed : IsClosed Z
  proper : Z ≠ Set.univ
  zeros : ∀ p : Pt π ground, sectionAt β s₀ p = 0 → supp (geometric p).val ∈ Z
  ratio : ∀ z, sectionAt β s₁ (point ι hι z) =
    sectionAt β s₀ (point ι hι z) * algebraMap ℚ ground (evalZ z f)
  frames : ∀ p : Pt π ground, Frames m b p
  integral : ∀ p : Pt π ground, ∀ w e, Frame m b p w e →
    algebraMap ground (Kv w) (sectionAt β s₀ p / e ^ j) ∈ Ov w
  K : ℝ
  pos : 0 < K
  bounded : ∀ p : Pt π ground, ∀ v : InfinitePlace ground, ∀ s ∈ ({s₀,s₁} : Set _),
    H.scale (spMap v.embedding ≫ p.val) ^ j * ‖v.embedding (sectionAt β s p)‖ ≤ K

theorem sectionHeight {H : Hermitian π b} {j : ℕ}
    {hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial)}
    (hd : DenseRange ι) (S : Sections m b H ι hι f j) :
    ∃ H₀ : BinaryPolynomial, H₀ ≠ 0 ∧
      ∃ (h : AlgPt π → ℝ) (C : ℝ), Weil L h ∧
      ∀ z : Plane, integerEvaluation H₀ z ≠ 0 →
        Real.log (max 1 |Row27.value (liftRat f) z|) ≤ j * h (geometric (point ι hι z)) + C := by
  obtain ⟨P,hP,hzero⟩ := planeEquation ι hι hd S.closed S.proper
  refine ⟨P,hP,exactHeight m b H,Real.log S.K,exactWeil m b H,fun z hz => ?_⟩
  let p := point ι hι z
  have hne : sectionAt S.β S.s₀ p ≠ 0 := fun he => hz (hzero z (S.zeros p he))
  rw [lifted_value]
  apply comparison (q := evalZ z f) H (S.frames p) hne (S.integral p)
  · exact fun v => S.bounded p v S.s₀ (by simp)
  · intro v
    unfold p
    rw [← S.ratio]
    exact S.bounded _ v S.s₁ (by simp)

end Heights

/-- Full BigData binder on the described branch. Choose r, j and both models once.
    In particular neither the model nor H₀ can depend on a later exceptional locus. -/
theorem bigBranch {j : ℕ} (hB : B ≠ 0) (hj : 0 < j)
    [IsLocalization.Away (B : ZPlane) A] [Smooth π] [IsProper π] [IsIntegral X]
    {hι : ι ≫ π = spMap (algebraMap ℚ BinaryPolynomial)} (hd : DenseRange ι)
    {Δ : X.IdealSheafData} (nc : HasNormalCrossings Δ)
    (line : IsLine (logCanonicalBundle π Δ)) (big : Big π (logCanonicalBundle π Δ))
    (c : Chart M ι Δ.support f r A)
    {m : Model π (logCanonicalBundle π Δ)} {b : StalkCoordinates (logCanonicalBundle π Δ)}
    {H : Hermitian π b} (S : Sections m b H ι hι f j) :
    ∃ H₀ : BinaryPolynomial, H₀ ≠ 0 ∧ 0 < j ∧ BigData f H₀ r j := by
  obtain ⟨d,hpos,hit⟩ := allHits (B := B) c hι
  obtain ⟨H₀,h₀,low⟩ := sectionHeight hd S
  exact ⟨H₀,h₀,hj,X,π,inferInstance,inferInstance,inferInstance,ι,hι,hd,
    Δ,nc,line,big,M,B,d,hB,hpos,hit,low⟩

end Seat57
