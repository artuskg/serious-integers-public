import R27Rank70
import R27Germs70Origin

/-! Projection from the original plane and rank transfer with effective complements. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 IsLocalRing R27Trace70 R27Rank70
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] R27Intersection68.rat R27Trace70.baseField
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 5000
namespace R27Projection71
variable {f : R} {Y : Seat59.Fixed f} {e : Divisor Y → ℤ}

open EndCharts64 (atO)
open R27Refine69 (initial)
open R27Refine69.Paths (Chain origin see)
open R27Refine69.Differential (Site Arrow fieldMap atField atRead readPull planeRead rho)
open MvPolynomial (X C aeval)

abbrev site (Y : Seat59.Fixed f) : Site :=
  ⟨Y.G.X,Y.G.π,Y.G.smooth,Y.G.proper,Y.G.integral,Y.G.base.ι,Y.G.base.openPlane⟩

def embed (Y : Seat59.Fixed f) : R →ₐ[ℚ] FF Y :=
  let l := (fieldMap (site Y)).toRingHom.comp Seat58.inc
  { l with commutes' := fun q => DFunLike.congr_fun (RingHom.ext_rat
      (l.comp (algebraMap ℚ R)) (algebraMap ℚ (FF Y))) q }

theorem embedInj (Y : Seat59.Fixed f) : Function.Injective (embed Y) :=
  (fieldMap (site Y)).injective.comp R27Pencil59.inc_injective

abbrev xy (Y : Seat59.Fixed f) (i : Fin 2) := embed Y (X i)

theorem fieldRead (x : Y.G.X) (t : O x) (P : R)
    (h : atField (site Y) x t = Seat58.inc P) : atG (Y := Y) x t = embed Y P :=
  (RingEquiv.symm_apply_eq (fieldMap (site Y))).mp h

/-- At a boundary point a single projective denominator clears both axes.
One numerator is a unit, even at infinitely near points. -/
theorem atInfinity (past : Chain origin (see Y.G)) (x : Y.G.X)
    (out : x ∉ Set.range Y.G.base.ι) :
    ∃ (w a b : O x), atG (Y := Y) x a = xy Y 0 * atG (Y := Y) x w ∧
      atG (Y := Y) x b = xy Y 1 * atG (Y := Y) x w ∧ (IsUnit a ∨ IsUnit b) ∧ ¬ IsUnit w := by
  obtain ⟨g,hg⟩ := past.dom
  have off := mt (R27Germs70.Extension.plane (R27Germs70.Extension.extend past g hg) x).mp out
  have pl : Y.G.base.ι ≫ g = (Origin62.std (R := ℚ) 2).embed := hg.trans Origin62.actualOpen
  let m : Arrow R27Refine69.Graph.base (site Y) := ⟨g,pl⟩
  obtain ⟨i,h⟩ : ∃ i : Fin 3, g x ∈ R27Initial66.patchOf i := by
    obtain ⟨i,y,k⟩ := (Origin62.coordCover ℚ).exists_eq (g x)
    exact ⟨i,y,trivial,k⟩
  have ne : i ≠ 2 := by
    rintro rfl
    obtain ⟨p,_,hp⟩ := h
    apply off
    change _ ∈ Set.range Origin62.model.base.ι
    rw [Origin62.actualOpen]
    exact ⟨p,hp⟩
  let l := (g.stalkMap x).hom
  let w := l (atO _ _ h (R27Initial66.den i))
  let u (j : Fin 2) := l (atO _ _ h (R27Germs70.Projective.numerator i j))
  have eq (j : Fin 2) : atG (Y := Y) x (u j) = xy Y j * atG (Y := Y) x w := by
    apply (rho (site Y)).injective
    rw [map_mul,mul_comm]
    change atField (site Y) x (l _) = atField (site Y) x (l _) *
      (fieldMap (site Y)).symm (fieldMap (site Y) (Seat58.inc (X j)))
    rw [RingEquiv.symm_apply_apply]
    exact (readPull m x _).trans ((R27Germs70.Projective.generic i j _ h).symm.trans
      (congrArg (· * _) (readPull m x _).symm))
  have nw : ¬ IsUnit w := by
    intro unit
    have u0 := (isUnit_map_iff l _).mp unit
    have hz : g x ∈ R27Initial66.patchOf 2 := (R27Initial66.coverEq 2).ge
      ((Origin62.zOpen (Origin62.std i) _ h).mpr
        ((R27Initial66.Q.mem_basicOpen (R27Initial66.den i) _ h).mpr u0))
    obtain ⟨p,_,hp⟩ := hz
    apply off
    change _ ∈ Set.range Origin62.model.base.ι
    rw [Origin62.actualOpen]
    exact ⟨p,hp⟩
  refine ⟨w,u 0,u 1,eq 0,eq 1,?_,nw⟩
  have one (j : Fin 2) (eij : i = (2 : Fin 3).succAbove j) : IsUnit (u j) := by
    have num : R27Germs70.Projective.numerator i j = 1 := by
      unfold R27Germs70.Projective.numerator R27Initial66.coordOf
      rw [← eij]
      exact (congrArg (Origin62.onPatch (Origin62.std (R := ℚ) i).embed)
        (Origin62.std i).unit).trans (map_one _)
    unfold u
    rw [num,map_one]
    exact isUnit_one.map l
  fin_cases i
  · exact Or.inl (one 0 rfl)
  · exact Or.inr (one 1 rfl)
  exact (ne rfl).elim

attribute [local instance] Seat58.Base.openPlane

def readAt (Y : Seat59.Fixed f) (p : PrimeSpectrum R) : R →+* O (Y.G.base.ι p) :=
  (atO _ _ (show Y.G.base.ι p ∈ (Origin62.patch Y.G.base.ι).val from ⟨p,trivial,rfl⟩)).comp
    (Origin62.onPatch Y.G.base.ι).toRingHom

theorem affine (Y : Seat59.Fixed f) (p : PrimeSpectrum R) (P : R) :
    atG (Y := Y) (Y.G.base.ι p) (readAt Y p P) = embed Y P :=
  fieldRead (Y := Y) _ _ P ((atRead (site Y) _ _ (show Y.G.base.ι p ∈
    (Origin62.patch Y.G.base.ι).val from ⟨p,trivial,rfl⟩) (Origin62.onPatch Y.G.base.ι P)).trans
      (planeRead (site Y) P))

theorem unitAt (Y : Seat59.Fixed f) (p : PrimeSpectrum R) (P : R) :
    IsUnit (readAt Y p P) ↔ P ∉ p.asIdeal := by
  have h : Y.G.base.ι p ∈ (Origin62.patch Y.G.base.ι).val := ⟨p,trivial,rfl⟩
  rw [← MulEquiv.isUnit_map (Origin62.localEquiv Y.G.base.ι p)]
  unfold readAt
  rw [RingHom.comp_apply]
  change IsUnit (Origin62.localEquiv Y.G.base.ι p ((Y.G.X.presheaf.germ _ _ h).hom
    (Origin62.onPatch Y.G.base.ι P))) ↔ _
  erw [Origin62.compat Y.G.base.ι p h P]
  exact ⟨fun u k => (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (Localization.AtPrime p.asIdeal) p.asIdeal P).mpr k u,
    fun k => IsLocalization.map_units _ (⟨P,k⟩ : p.asIdeal.primeCompl)⟩

/-- A line through the origin, in one affine pencil of directions. -/
def line (c : ℚ) : R := X 0 + C c * X 1
def param (c : ℚ) : R →ₐ[ℚ] R := aeval ![-C c * (X 1 : R),X 1]
def point (c : ℚ) : PrimeSpectrum R := ⟨RingHom.ker (param c).toRingHom,RingHom.ker_isPrime _⟩

theorem lineKernel (c : ℚ) : (point c).asIdeal = Ideal.span {line c} := by
  have sub (P : R) : line c ∣ P - param c P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [param]
    | add P Q h k =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add h k
    | mul_X P i h =>
      have k : line c ∣ (X i : R) - param c (X i) := by
        fin_cases i
        · simp [param,line,neg_mul]
        simp [param]
      rw [map_mul,show P * X i - param c P * param c (X i) =
        (P - param c P) * X i + param c P * (X i - param c (X i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)
  apply le_antisymm
  · intro P h
    have z : param c P = 0 := h
    exact Ideal.mem_span_singleton.mpr (by simpa only [z,sub_zero] using sub P)
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change param c (line c) = 0
  simp [param,line]

theorem axisOff (c : ℚ) : (X 1 : R) ∉ (point c).asIdeal := by
  change ¬ param c (X 1) = 0
  simp [param]

theorem lineNe (c : ℚ) : line c ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval ![(1 : ℚ),0]) h
  simp [line] at this

theorem onLine (c : ℚ) : line c ∈ (point c).asIdeal := by
  rw [lineKernel]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem above (Y : Seat59.Fixed f) {p q : PrimeSpectrum R} (l : p.asIdeal ≤ q.asIdeal) :
    Y.G.base.ι q ≤ Y.G.base.ι p :=
  Scheme.le_iff_specializes.mpr (((PrimeSpectrum.le_iff_specializes p q).mp l).map
    Y.G.base.ι.continuous)

theorem lineDim (Y : Seat59.Fixed f) (c : ℚ) :
    ringKrullDim (O (Y.G.base.ι (point c))) = 1 := by
  let z : PrimeSpectrum R := ⟨RingHom.ker (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))),RingHom.ker_isPrime _⟩
  have rel : (point c).asIdeal ≤ z.asIdeal := by
    rw [lineKernel]
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change MvPolynomial.eval _ (line c) = 0
    simp [line]
  have lt : Y.G.base.ι z < Y.G.base.ι (point c) := by
    have le := above Y rel
    refine lt_of_le_not_ge le fun k => ?_
    have eq : z = point c := Y.G.base.ι.isOpenEmbedding.injective
      ((Scheme.le_iff_specializes.mp k).antisymm (Scheme.le_iff_specializes.mp le)).eq
    apply axisOff c
    rw [← eq]
    change MvPolynomial.eval _ (X 1) = 0
    simp
  have up : Order.coheight (Y.G.base.ι (point c)) ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le lt).trans (upper (Y := Y) _))
  have lo : Order.coheight (Y.G.base.ι (point c)) ≠ 0 := by
    intro h
    have l := above Y (p := ⊥) (q := point c) bot_le
    have k := Order.coheight_eq_zero.mp h l
    have eq : point c = ⊥ := Y.G.base.ι.isOpenEmbedding.injective
      ((Scheme.le_iff_specializes.mp k).antisymm (Scheme.le_iff_specializes.mp l)).eq
    have m := onLine c
    rw [eq] at m
    exact lineNe c m
  exact (ringKrullDim_stalk_eq_coheight _).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) (up.antisymm (Order.one_le_iff_ne_zero.mpr lo)))

def axis (Y : Seat59.Fixed f) (c : ℚ) : Divisor Y :=
  ⟨_,lineDim Y c⟩

theorem axisIdeal (Y : Seat59.Fixed f) (c : ℚ) :
    maximalIdeal (O (axis Y c).val) = Ideal.span {readAt Y (point c) (line c)} := by
  let p := point c
  let j := Origin62.localEquiv Y.G.base.ι p
  have iden : j (readAt Y p (line c)) = algebraMap R (Localization.AtPrime p.asIdeal) (line c) :=
    Origin62.compat Y.G.base.ι p _ _
  change maximalIdeal (O (Y.G.base.ι p)) = Ideal.span {readAt Y p (line c)}
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  swap
  · exact fun u => (unitAt Y p _).mp u (onLine c)
  intro t ht
  have m : j t ∈ maximalIdeal (Localization.AtPrime p.asIdeal) :=
    fun u => ht ((MulEquiv.isUnit_map j).mp u)
  have eq : maximalIdeal (Localization.AtPrime p.asIdeal) = Ideal.span {j (readAt Y p (line c))} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal,iden]
    exact (congrArg (Ideal.map (algebraMap R (Localization.AtPrime p.asIdeal)))
      (lineKernel c)).trans (by rw [Ideal.map_span,Set.image_singleton])
  rw [eq] at m
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp m
  have back := congrArg j.symm hq
  have a := (map_mul j.symm (j (readAt Y p (line c))) q)
  exact Ideal.mem_span_singleton.mpr ⟨j.symm q,(j.symm_apply_apply t).symm.trans
    (back.trans (a.trans (congrArg (· * j.symm q) (j.symm_apply_apply _))))⟩

/-- Avoid cancellation at every boundary generic point at once. -/
theorem direction (past : Chain origin (see Y.G)) :
    ∃ c : ℚ, ∀ D : Divisor Y, D.val ∉ Set.range Y.G.base.ι →
      regularAt D.val (embed Y (line c))⁻¹ ∧ regularAt D.val (xy Y 1 / embed Y (line c)) := by
  let Z := (Set.range Y.G.base.ι)ᶜ
  have fin := finiteCurves (Y := Y) Z Y.G.base.ι.isOpenEmbedding.isOpen_range.isClosed_compl
    (not_not.mpr (show genericPoint Y.G.X ∈ Set.range Y.G.base.ι from by
      obtain ⟨p,_,e⟩ := R27Refine69.Differential.inside (site Y)
        (R27Refine69.Differential.plane_ne (site Y))
      exact ⟨p,e⟩))
  let I := {D : Divisor Y // D.val ∈ Z}
  let _ : Finite I := fin.to_subtype
  choose w a b ha hb unit _ using fun i : I => atInfinity past i.val.val i.property
  let bad (i : I) := {c : ℚ | ¬ IsUnit (a i + ratAt Y i.val.val c * b i)}
  have small (i : I) : (bad i).Finite := by
    apply Set.Subsingleton.finite
    intro c hc d hd
    let l := IsLocalRing.residue (O i.val.val)
    have e (q) (h : q ∈ bad i) : l (a i) + (l.comp (ratAt Y i.val.val)) q * l (b i) = 0 := by
      rw [RingHom.comp_apply,← map_mul,← map_add]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr h
    have nz : l (b i) ≠ 0 := by
      intro zz
      have eq := e c hc
      rw [zz,mul_zero,add_zero] at eq
      exact (unit i).elim (fun u => (u.map l).ne_zero eq) (fun u => (u.map l).ne_zero zz)
    exact (l.comp (ratAt Y i.val.val)).injective
      (mul_right_cancel₀ nz (add_left_cancel ((e c hc).trans (e d hd).symm)))
  obtain ⟨c,hc⟩ := (Set.finite_iUnion small).exists_notMem
  refine ⟨c,fun D h => ?_⟩
  let i : I := ⟨D,h⟩
  let l := atG (Y := Y) D.val
  let s := a i + ratAt Y D.val c * b i
  have u : IsUnit s := not_not.mp (fun k => hc (Set.mem_iUnion.mpr ⟨i,k⟩))
  obtain ⟨t,ht⟩ := u.exists_right_inv
  have ratc : l (ratAt Y D.val c) = embed Y (C c) :=
    DFunLike.congr_fun (RingHom.ext_rat (l.comp (ratAt Y D.val))
      ((embed Y).toRingHom.comp MvPolynomial.C)) c
  have v : l s = embed Y (line c) * l (w i) := by
    unfold s line
    rw [map_add,map_mul,ratc,map_add,map_mul,add_mul,mul_assoc]
    exact congrArg₂ (· + ·) (ha i) (congrArg (embed Y (C c) * ·) (hb i))
  have nv : embed Y (line c) ≠ 0 := (map_ne_zero_iff _ (embedInj Y)).mpr (lineNe c)
  have one : l (w i * t) = (embed Y (line c))⁻¹ := by
    apply mul_left_cancel₀ nv
    rw [mul_inv_cancel₀ nv,map_mul,← mul_assoc,← v,← map_mul,ht,map_one]
  refine ⟨⟨_,one⟩,b i * t,?_⟩
  change l _ = _
  rw [div_eq_mul_inv,← one,map_mul,map_mul,← mul_assoc]
  exact congrArg (· * l t) (hb i)

def good (Y : Seat59.Fixed f) (c : ℚ) : Prop :=
  ∀ D : Divisor Y, D.val ∉ Set.range Y.G.base.ι →
    regularAt D.val (embed Y (line c))⁻¹ ∧ regularAt D.val (xy Y 1 / embed Y (line c))

theorem simplePole (T : Divisor Y) (q : FF Y) (off : ∀ D : Divisor Y, D ≠ T → regularAt D.val q)
    (t u : O T.val) (ht : maximalIdeal (O T.val) = Ideal.span {t}) (hu : IsUnit u)
    (h : atG (Y := Y) T.val u = q * atG (Y := Y) T.val t) :
    q ∈ sections (unitCurve T) ∧ ∃ A : Effective Y, A T = 0 ∧ ScalarShift A (unitCurve T) q := by
  have test : q ∈ sections (unitCurve T) := by
    rw [← one_smul ℕ (unitCurve T),← poles_eq]
    change poleBound _ _ q
    intro D a ha
    by_cases d : D = T
    · subst D
      rw [unitCurve,Finsupp.single_eq_same,one_mul,pow_one,ht] at ha
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨u*z,by rw [map_mul,h,map_mul,mul_assoc]⟩
    obtain ⟨v,hv⟩ := off D d
    exact ⟨v*a,by rw [map_mul,hv]⟩
  have nz : q ≠ 0 := fun z => (hu.map (atG (Y := Y) T.val)).ne_zero (by rw [h,z,zero_mul])
  obtain ⟨A,s⟩ := zeros _ q test nz
  refine ⟨test,A,?_,s⟩
  have e := sectionIdeal s T.val (a := u) (b := t) (by rw [lineSingle,atCurve,ht]) h
  rw [lineAt,Ideal.span_singleton_eq_top.mpr hu] at e
  by_contra n
  exact (maximalIdeal.isMaximal _).ne_top
    (top_unique (e ▸ Ideal.pow_le_self n : (⊤ : Ideal (O T.val)) ≤ _))

theorem pairSections (c : ℚ) (hc : good Y c) :
    let T := axis Y c
    let q := embed Y (line c)
    q⁻¹ ∈ sections (unitCurve T) ∧ xy Y 1 / q ∈ sections (unitCurve T) ∧
      ∃ A B : Effective Y, A T = 0 ∧ B T = 0 ∧
        ScalarShift A (unitCurve T) q⁻¹ ∧ ScalarShift B (unitCurve T) (xy Y 1 / q) := by
  intro T q
  have nq : q ≠ 0 := (map_ne_zero_iff _ (embedInj Y)).mpr (lineNe c)
  have away (D : Divisor Y) (ne : D ≠ T) : regularAt D.val q⁻¹ ∧ regularAt D.val (xy Y 1 / q) := by
    by_cases h : D.val ∈ Set.range Y.G.base.ι
    · obtain ⟨p,hp⟩ := h
      have notin : line c ∉ (show PrimeSpectrum R from p).asIdeal := by
        intro mem
        have l := above Y (p := point c) (q := p)
          (by rw [lineKernel];exact (Ideal.span_singleton_le_iff_mem _).mpr mem)
        apply ne
        exact sameCurve D T (hp ▸ l)
      rw [← hp]
      obtain ⟨v,hv⟩ := ((unitAt Y p _).mpr notin).exists_right_inv
      have e : atG (Y := Y) (Y.G.base.ι p) v = q⁻¹ := by
        apply mul_left_cancel₀ nq
        rw [mul_inv_cancel₀ nq,show q = _ from (affine Y p (line c)).symm]
        let l := atG (Y := Y) (Y.G.base.ι p)
        exact (map_mul l _ _).symm.trans ((congrArg l hv).trans (map_one l))
      exact ⟨⟨v,e⟩,readAt Y p (X 1)*v,by
        rw [div_eq_mul_inv]
        exact (map_mul (atG (Y := Y) (Y.G.base.ι p)) _ _).trans
          (congrArg₂ (· * ·) (affine Y p (X 1)) e)⟩
    exact hc D h
  have read (P : R) : atG (Y := Y) T.val (readAt Y (point c) P) = embed Y P :=
    affine Y (point c) P
  obtain ⟨ha,A,ma,sa⟩ := simplePole T q⁻¹ (fun D ne => (away D ne).1) _ 1 (axisIdeal Y c)
    isUnit_one (by rw [map_one,read];exact (inv_mul_cancel₀ nq).symm)
  obtain ⟨hb,B,mb,sb⟩ := simplePole T _ (fun D ne => (away D ne).2) _ _ (axisIdeal Y c)
    ((unitAt Y _ _).mpr (axisOff c)) (by rw [read,read];exact (div_mul_cancel₀ _ nq).symm)
  exact ⟨ha,hb,A,B,ma,mb,sa,sb⟩


/-- Wherever the inverse is regular the corresponding zero divisor is absent. -/
theorem inverseOpen {A : Effective Y} {T : Divisor Y} {q : FF Y}
    (s : ScalarShift A (unitCurve T) q) (m : A T = 0)
    (x : Y.G.X) (h : regularAt x q⁻¹) : lineIdeal A x = ⊤ := by
  obtain ⟨v,hv⟩ := h
  rw [lineIdeal,Finsupp.prod,← Ideal.one_eq_top]
  apply Finset.prod_eq_one
  intro D hd
  have d := Finsupp.mem_support_iff.mp hd
  have ne : T ≠ D := fun e => d (e ▸ m)
  have off : ¬ x ≤ D.val := by
    intro hx
    obtain ⟨a,b,ha,hb,eq⟩ := s.2 D
    have e : specialize x D hx v * a = b := by
      apply atGinj (Y := Y) D.val
      unfold R27Trace70.specialize
      rw [map_mul,fieldSpec,hv,eq,inv_mul_cancel_left₀ s.1]
    have un : IsUnit b := Ideal.span_singleton_eq_top.mp
      (by rw [hb,unitCurve,Finsupp.single_eq_of_ne ne.symm,pow_zero,Ideal.one_eq_top])
    have ma : a ∈ maximalIdeal (O D.val) :=
      Ideal.pow_le_self d (ha ▸ Ideal.subset_span (Set.mem_singleton a))
    exact ma (isUnit_of_mul_isUnit_right (e.symm ▸ un))
  rw [branch,dite_eq_right off,← Ideal.one_eq_top,one_pow]

theorem noBase (past : Chain origin (see Y.G)) (c : ℚ)
    {A B : Effective Y} (ma : A (axis Y c) = 0) (mb : B (axis Y c) = 0)
    (sa : ScalarShift A (unitCurve (axis Y c)) (embed Y (line c))⁻¹)
    (sb : ScalarShift B (unitCurve (axis Y c)) (xy Y 1 / embed Y (line c)))
    (x : Y.G.X) (hx : x ≤ (axis Y c).val) :
    lineIdeal A x = ⊤ ∨ lineIdeal B x = ⊤ := by
  by_cases h : x ∈ Set.range Y.G.base.ι
  · obtain ⟨p,rfl⟩ := h
    exact Or.inl (inverseOpen sa ma _ (by rw [inv_inv];exact ⟨_,affine Y p _⟩))
  obtain ⟨w,a,b,ha,hb,u,_⟩ := atInfinity past x h
  let l := atG (Y := Y) x
  let q := embed Y (line c)
  let t := a + ratAt Y x c * b
  have nz : q ≠ 0 := (map_ne_zero_iff _ (embedInj Y)).mpr (lineNe c)
  have k : l (ratAt Y x c) = embed Y (C c) := DFunLike.congr_fun
    (RingHom.ext_rat (l.comp (ratAt Y x)) ((embed Y).toRingHom.comp MvPolynomial.C)) c
  have e : l t = q * l w := by
    unfold t q line
    rw [map_add,map_mul,k,map_add,map_mul,add_mul,mul_assoc]
    exact congrArg₂ (· + ·) ha (congrArg (embed Y (C c) * ·) hb)
  have nt : ¬ IsUnit t := by
    intro ut
    obtain ⟨v,hv⟩ := ut.exists_right_inv
    have g : l (w*v) * q = 1 := by
      rw [mul_comm,map_mul,← mul_assoc,← e,← map_mul,hv,map_one]
    let T := axis Y c
    let u : O T.val := readAt Y (point c) (line c)
    have z : R27Trace70.specialize x T hx (w*v) * u = 1 := by
      apply atGinj (Y := Y) T.val
      have j : atG (Y := Y) T.val u = q := affine Y _ _
      unfold R27Trace70.specialize
      erw [map_mul,fieldSpec,j,map_one]
      exact g
    have un : IsUnit u := isUnit_of_mul_isUnit_right (z.symm ▸ isUnit_one)
    exact (unitAt Y _ _).mp un (onLine c)
  have ub : IsUnit b := by
    by_contra nb
    have mt : t ∈ maximalIdeal (O x) := nt
    have m := (maximalIdeal (O x)).sub_mem mt
      ((maximalIdeal (O x)).mul_mem_left (ratAt Y x c) (show b ∈ maximalIdeal (O x) from nb))
    rw [show t - ratAt Y x c * b = a from add_sub_cancel_right _ _] at m
    exact m (u.resolve_right nb)
  obtain ⟨v,hv⟩ := ub.exists_right_inv
  apply Or.inr
  apply inverseOpen sb mb
  rw [inv_div]
  refine ⟨t*v,(eq_div_iff ((map_ne_zero_iff _ (embedInj Y)).mpr (MvPolynomial.X_ne_zero _))).mpr ?_⟩
  change l (t*v) * xy Y 1 = q
  have j : l b = xy Y 1 * l w := hb
  rw [map_mul,e,show q * l w * l v * xy Y 1 = q * (xy Y 1 * l w * l v) by ring,
    ← j,← map_mul,hv,map_one,mul_one]

/-- Restriction without any missing branches or rational-point assumption. -/
theorem countDegree (T : Divisor Y) (A B : Effective Y) (ma : A T = 0) (mb : B T = 0)
    (sep : ∀ x : Y.G.X, x ≤ T.val → lineIdeal A x = ⊤ ∨ lineIdeal B x = ⊤)
    (r : ResidueField (O T.val)) (nr : r ≠ 0)
    (read : ∀ (x : Y.G.X) (hx : x ≤ T.val), ∃ a b : O x,
      lineIdeal A x = Ideal.span {a} ∧ lineIdeal B x = Ideal.span {b} ∧
      genericRead T x hx b = r * genericRead T x hx a) :
    weight T B = layers Y (normalizedOrder T r) := by
  funext x
  by_cases hx : x ≤ T.val
  · obtain ⟨a,b,ha,hb,eq⟩ := read x hx
    have na := readNonzero T A ma x hx ha
    have nb := readNonzero T B mb x hx hb
    have rel := orderBranches T x hx nb na
      (normalizedBranches T (finiteNormalization T) r nr x hx b a nb na eq)
    rw [weightEq T B x hb,layers]
    apply congrArg (· * residueDegree Y x)
    rcases sep x hx with l|l
    · have u := Ideal.span_singleton_eq_top.mp (ha.symm.trans l)
      have z : R27Trace70.ord T x a = 0 := by
        rw [R27Trace70.ord,← ha,l,sup_top_eq,Module.length_eq_zero]; rfl
      have k : normalizedOrder T r⁻¹ x = 0 := by
        apply noZero T _ (inv_ne_zero nr)
        rintro V v ⟨_,ov⟩
        apply v.2.2
        rw [inv_inv]
        obtain ⟨y,hy⟩ := u.exists_right_inv
        have er : genericRead T x hx (b*y) = r := by
          rw [map_mul,eq,mul_assoc,← map_mul,hy,map_one,mul_one]
        exact er ▸ ov _
      omega
    have u := Ideal.span_singleton_eq_top.mp (hb.symm.trans l)
    have z : R27Trace70.ord T x b = 0 := by rw [R27Trace70.ord,← hb,l,sup_top_eq,Module.length_eq_zero]; rfl
    rw [z]
    symm
    apply noZero T _ nr
    rintro V v ⟨_,ov⟩
    apply v.2.2
    obtain ⟨y,hy⟩ := u.exists_right_inv
    have er : genericRead T x hx (a*y) = r⁻¹ := by
      rw [map_mul,show genericRead T x hx a = r⁻¹ * genericRead T x hx b by
        rw [eq,inv_mul_cancel_left₀ nr],mul_assoc,← map_mul,hy,map_one,mul_one]
    exact er ▸ ov _
  rw [outside T B x hx,layers,normalizedOrder,dite_eq_right hx,zero_mul]


open IntermediateField

theorem residualLine (Y : Seat59.Fixed f) (c : ℚ) :
    let T := axis Y c
    let r := IsLocalRing.residue (O T.val) (readAt Y (point c) (X 1))
    r ≠ 0 ∧ Transcendental ℚ r ∧ Module.finrank ℚ⟮r⟯ (ResidueField (O T.val)) = 1 := by
  intro T r
  let p := point c
  let F := ResidueField (O T.val)
  let res := IsLocalRing.residue (O T.val)
  let j : R →+* F := res.comp (readAt Y p)
  have ker (P) : j P = 0 ↔ P ∈ p.asIdeal := by
    change res (readAt Y p P) = 0 ↔ _
    exact (IsLocalRing.residue_eq_zero_iff _).trans ((not_congr (unitAt Y p P)).trans not_not)
  have jc (d : ℚ) : j (C d) = algebraMap ℚ F d :=
    DFunLike.congr_fun (RingHom.ext_rat (j.comp MvPolynomial.C) (algebraMap ℚ F)) d
  refine ⟨mt (ker _).mp (axisOff c),?_,?_⟩
  · let l := atBase (X 1)
    let k : R →+* Polynomial ℚ := MvPolynomial.eval₂Hom Polynomial.C ![0,Polynomial.X]
    have eq : j.comp l = (Polynomial.aeval (R := ℚ) r).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro d
        simp [l,jc]
      simp [l];rfl
    have back : k.comp ((param c).toRingHom.comp l) = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro d
        simp [k,param,l]
      simp [k,param,l]
    apply transcendental_iff_injective.mpr
    change Function.Injective (Polynomial.aeval (R := ℚ) r).toRingHom
    rw [← eq]
    apply (injective_iff_map_eq_zero _).mpr
    intro P h
    have z : param c (l P) = 0 := (ker _).mp h
    exact (DFunLike.congr_fun back P).symm.trans ((congrArg k z).trans (map_zero _))
  let K := ℚ⟮r⟯
  have one : j (X 1) ∈ K := mem_adjoin_simple_self _ _
  have zero : j (X 0) ∈ K := by
    have z := (ker _).mpr (onLine c)
    rw [line,map_add,map_mul,jc] at z
    rw [eq_neg_of_add_eq_zero_left z]
    exact K.neg_mem (K.mul_mem (K.algebraMap_mem _) one)
  have mem (P : R) : j P ∈ K := by
    induction P using MvPolynomial.induction_on with
    | C d => rw [jc];exact K.algebraMap_mem _
    | add P Q hp hq => rw [map_add];exact K.add_mem hp hq
    | mul_X P i hp =>
      rw [map_mul]
      apply K.mul_mem hp
      fin_cases i
      · exact zero
      exact one
  have all : K = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨u,rfl⟩ := IsLocalRing.residue_surjective (R := O T.val) z
    let g := Origin62.localEquiv Y.G.base.ι p
    obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj p.asIdeal.primeCompl (g u)
    have read (P) : g (readAt Y p P) = algebraMap R (Localization.AtPrime p.asIdeal) P :=
      Origin62.compat Y.G.base.ι p _ _
    have clear : u * (show O T.val from readAt Y p b.val) = (show O T.val from readAt Y p a) := by
      apply g.injective
      exact (map_mul g _ _).trans
        ((congrArg (g u * ·) (read b.val)).trans (e.trans (read a).symm))
    have eq : res u * j b.val = j a := (map_mul res _ _).symm.trans (congrArg res clear)
    rw [show IsLocalRing.residue (O T.val) u = j a / j b.val from
      (eq_div_iff (mt (ker _).mp b.property)).mpr eq]
    exact K.div_mem (mem _) (mem _)
  rw [show ℚ⟮r⟯ = ⊤ from all]
  exact IntermediateField.finrank_top


/-- The degree is computed on the chosen prime, including every residue weight. -/
theorem squareOne (he : Balanced e) (past : Chain origin (see Y.G))
    (c : ℚ) (hc : good Y c) : e (axis Y c) = 1 := by
  let T := axis Y c
  let y : O T.val := readAt Y (point c) (X 1)
  let r := IsLocalRing.residue (O T.val) y
  obtain ⟨nr,tr,dim⟩ := residualLine Y c
  obtain ⟨u,v,A,B,ma,mb,sa,sb⟩ := pairSections c hc
  have w : weight T B = layers Y (normalizedOrder T r) := by
    apply countDegree T A B ma mb (noBase past c ma mb sa sb) r nr
    intro x hx
    obtain ⟨t,_,ht⟩ := lineGenerator (unitCurve T) x
    have mt : t ∈ lineIdeal (unitCurve T) x := ht.symm ▸ Ideal.subset_span (Set.mem_singleton t)
    obtain ⟨a,ha⟩ := u x t mt
    obtain ⟨b,hb⟩ := v x t mt
    refine ⟨a,b,sectionIdeal sa x ht ha,sectionIdeal sb x ht hb,?_⟩
    have eq : R27Trace70.specialize x T hx b = y * R27Trace70.specialize x T hx a := by
      apply atGinj (Y := Y) T.val
      have j : atG (Y := Y) T.val y = xy Y 1 := affine Y _ _
      unfold R27Trace70.specialize
      rw [map_mul,j,fieldSpec,fieldSpec,ha,hb,div_eq_mul_inv,mul_assoc]
    exact (congrArg (IsLocalRing.residue (O T.val)) eq).trans (map_mul _ _ _)
  have deg := (principalDegree T r nr).2.2.1
  rw [ite_eq_right (show ¬ IsAlgebraic ℚ r from tr),
    show Module.finrank ℚ⟮r⟯ (ResidueField (O T.val)) = 1 from dim] at deg
  have val := (weightedData T B mb).2.2
  rw [w,deg] at val
  have h := he B (unitCurve T) ⟨_,sb⟩ T
  have away0 : away (unitCurve T) T = 0 := by simp [away,unitCurve]
  rw [diff,gap,away0,val,mb,unitCurve,Finsupp.single_eq_same] at h
  change e T = 1
  norm_num at h
  omega

def coords (Y : Seat59.Fixed f) (c : ℚ) : Fin 2 → FF Y :=
  ![(embed Y (line c))⁻¹,xy Y 1 / embed Y (line c)]

theorem coordMem (c : ℚ) (hc : good Y c) (i : Fin 2) :
    coords Y c i ∈ sections (unitCurve (axis Y c)) := by
  obtain ⟨a,b,_⟩ := pairSections c hc
  fin_cases i
  · exact a
  exact b

theorem clearPair (P : R) : ∃ (n : ℕ) (Q : R), ∀ x y : FF Y, x ≠ 0 →
    x^n * aeval ![x⁻¹,y/x] P = aeval ![x,y] Q := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0,C a,fun x y _ => by simp⟩
  | add P S h k =>
    obtain ⟨n,Q,h⟩ := h
    obtain ⟨m,U,k⟩ := k
    refine ⟨n+m,X 0^m * Q + X 0^n * U,fun x y nx => ?_⟩
    rw [pow_add,map_add,map_add,map_mul,map_mul,map_pow,map_pow,MvPolynomial.aeval_X,
        ← h x y nx,← k x y nx]
    simp only [Matrix.cons_val_zero]
    ring
  | mul_X P i h =>
    obtain ⟨n,Q,h⟩ := h
    fin_cases i
    · refine ⟨n+1,Q,fun x y nx => ?_⟩
      rw [pow_succ,map_mul,MvPolynomial.aeval_X,← h x y nx]
      simp only [Fin.zero_eta,Matrix.cons_val_zero]
      field_simp
    refine ⟨n+1,Q * X 1,fun x y nx => ?_⟩
    rw [pow_succ,map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X,← h x y nx]
    simp
    field_simp

theorem coordInj (Y : Seat59.Fixed f) (c : ℚ) :
    Function.Injective (aeval (R := ℚ) (coords Y c)) := by
  let q := embed Y (line c)
  let y := xy Y 1
  have nq : q ≠ 0 := (map_ne_zero_iff _ (embedInj Y)).mpr (lineNe c)
  let shear (d : ℚ) : R →ₐ[ℚ] R := aeval ![line d, X 1]
  have back : (shear (-c)).comp (shear c) = AlgHom.id ℚ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [shear,line]
  have inj : Function.Injective (aeval (R := ℚ) ![q,y]) := by
    have eq : aeval (R := ℚ) ![q,y] = (embed Y).comp (shear c) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [shear,q,y,xy]
    rw [eq]
    intro P S h
    exact (DFunLike.congr_fun back P).symm.trans
      ((congrArg (shear (-c)) (embedInj Y h)).trans (DFunLike.congr_fun back S))
  apply (injective_iff_map_eq_zero _).mpr
  intro P h
  obtain ⟨n,Q,clear⟩ := clearPair (Y := Y) P
  have z : Q = 0 := inj (by
    rw [map_zero,← clear q y nq]
    change q^n * aeval (coords Y c) P = 0
    rw [h,mul_zero])
  have eq := clear q⁻¹ (y/q) (inv_ne_zero nq)
  rw [inv_inv,div_inv_eq_mul,div_mul_cancel₀ _ nq,z,map_zero] at eq
  exact inj (((mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (inv_ne_zero nq))).trans
    (map_zero _).symm)

theorem fieldOne (Y : Seat59.Fixed f) (c : ℚ) :
    Module.finrank (IntermediateField.adjoin ℚ (Set.range (coords Y c))) (FF Y) = 1 := by
  let K := IntermediateField.adjoin ℚ (Set.range (coords Y c))
  have mem (i) : coords Y c i ∈ K := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  let q := embed Y (line c)
  have nq : q ≠ 0 := (map_ne_zero_iff _ (embedInj Y)).mpr (lineNe c)
  have mq : q ∈ K := inv_inv q ▸ K.inv_mem (show q⁻¹ ∈ K from mem 0)
  have my : xy Y 1 ∈ K := div_mul_cancel₀ (xy Y 1) nq ▸
    K.mul_mem (show xy Y 1 / q ∈ K from mem 1) mq
  have mc (d : ℚ) : embed Y (C d) ∈ K := by
    rw [show embed Y (C d) = algebraMap ℚ (FF Y) d from (embed Y).commutes d]
    exact K.algebraMap_mem _
  have mx : xy Y 0 ∈ K := by
    have eq : q - embed Y (C c) * xy Y 1 = xy Y 0 := by
      simp [q,xy,line]
    exact eq ▸ K.sub_mem mq (K.mul_mem (mc c) my)
  have em (P) : embed Y P ∈ K := by
    induction P using MvPolynomial.induction_on with
    | C d => exact mc d
    | add P Q hp hq => rw [map_add];exact K.add_mem hp hq
    | mul_X P i hp =>
      rw [map_mul]
      apply K.mul_mem hp
      fin_cases i
      · exact mx
      exact my
  have full : K = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨P,Q,_,rel⟩ := IsFractionRing.div_surjective R ((fieldMap (site Y)).symm z)
    have eq : embed Y P / embed Y Q = z :=
      (map_div₀ (fieldMap (site Y)) _ _).symm.trans
        ((congrArg (fieldMap (site Y)) rel).trans ((fieldMap (site Y)).apply_symm_apply z))
    exact eq ▸ K.div_mem (em P) (em Q)
  change Module.finrank K (FF Y) = 1
  rw [full]
  exact IntermediateField.finrank_top

theorem oneFrame (c : ℚ) (hc : good Y c) : Frame (unitCurve (axis Y c)) 1 0 := by
  refine ⟨coords Y c,fun _ => 1,coordMem c hc,fun _ x t _ => ⟨t,by rw [one_mul]⟩,?_⟩
  intro p h i
  rw [Fin.sum_univ_one,one_mul] at h
  rw [Subsingleton.elim i 0]
  exact coordInj Y c (h.trans (map_zero _).symm)

/-- Residue dependence is on the prime in question, not on an affine surrogate. -/
theorem vanish (D : Divisor Y) (a : Fin 2 → FF Y) (reg : ∀ i, regularAt D.val (a i)) :
    ∃ (P : R) (u : O D.val), P ≠ 0 ∧ ¬ IsUnit u ∧
      atG (Y := Y) D.val u = aeval a P := by
  let A := O D.val
  let F := ResidueField A
  let _ : Algebra ℚ A := (ratAt Y D.val).toAlgebra
  let l : A →ₐ[ℚ] F := { IsLocalRing.residue A with commutes' := fun _ => rfl }
  let g := atG (Y := Y) D.val
  let j : A →ₐ[ℚ] (FF Y)  :=
    { g with commutes' := fun q => DFunLike.congr_fun (RingHom.ext_rat (g.comp (algebraMap ℚ A)) (algebraMap ℚ (FF Y))) q }
  let m := (fieldMap (site Y)).symm
  let v := m.toRingHom.comp g
  let w : A →ₐ[ℚ] Seat58.Kxy  :=
    { v with commutes' := fun q => DFunLike.congr_fun (RingHom.ext_rat (v.comp (algebraMap ℚ A)) (algebraMap ℚ Seat58.Kxy)) q }
  have dim : Algebra.trdeg ℚ A ≤ 2 :=
    (trdeg_le_of_injective w (m.injective.comp (atGinj D.val))).trans Origin62.Integral.trdeg
  have := Extension.regularSurface Y D.val
  have := R27Intersection68.dvr D.property
  have nm : maximalIdeal A ≠ ⊥ := mt isField_iff_maximalIdeal_eq.mpr
    (IsDiscreteValuationRing.not_isField A)
  obtain ⟨t,ht,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nm
  choose b hb using reg
  have dep : ¬ AlgebraicIndependent ℚ (l ∘ b) :=
    R27Trace70.drop l t nt ((IsLocalRing.residue_eq_zero_iff t).mpr ht) dim b
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨P,hP,np⟩ := dep
  have eq : l.comp (aeval b) = aeval (l ∘ b) := by ext i; simp
  have eq' : j.comp (aeval b) = aeval a := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact hb i
  refine ⟨P,aeval b P,np,(IsLocalRing.residue_eq_zero_iff _).mp ?_, DFunLike.congr_fun eq' P⟩
  exact (DFunLike.congr_fun eq P).trans hP

theorem addPrime (Z : Effective Y) (D : Divisor Y) (m : Z D ≠ 0) :
    unitCurve D + (Z - unitCurve D) = Z := by
  apply add_tsub_cancel_of_le
  intro i
  by_cases h : i = D
  · subst i
    simpa [unitCurve] using Nat.one_le_iff_ne_zero.mpr m
  simp [unitCurve,h]

/-- All shifts with an effective complement, including the entire vanishing multiplicity. -/
theorem effectiveShift {T : Divisor Y} (a : Fin 2 → FF Y)
    (mem : ∀ i, a i ∈ sections (unitCurve T))
    (inj : Function.Injective (aeval (R := ℚ) a)) (D : Divisor Y) :
    ∃ (S : Effective Y) (m : ℕ), Shift (unitCurve D + S) (m • unitCurve T) := by
  by_cases h : D = T
  · subst D
    refine ⟨0,1,?_⟩
    rw [add_zero,one_smul]
    refine ⟨1,one_ne_zero,fun C => ?_⟩
    obtain ⟨u,_,e⟩ := lineGenerator (unitCurve T) C.val
    rw [lineAt] at e
    exact ⟨u,u,e.symm,e.symm,by rw [one_mul]⟩
  have gen (n : ℕ) : lineIdeal (n • unitCurve T) D.val = Ideal.span {(1 : O D.val)} := by
    simp [lineAt,unitCurve,h]
  have reg (i) : regularAt D.val (a i) := by
    have top := gen 1
    rw [one_smul] at top
    obtain ⟨u,hu⟩ := mem i D.val 1 (top.symm ▸ Ideal.subset_span (Set.mem_singleton _))
    rw [map_one,mul_one] at hu
    exact ⟨_,hu⟩
  obtain ⟨P,u,np,nu,hu⟩ := vanish D a reg
  let n := P.totalDegree
  have bound := coordinates a mem n ⟨P,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
  obtain ⟨Z,s⟩ := zeros _ (aeval a P) bound ((map_ne_zero_iff _ inj).mpr np)
  have z : Z D ≠ 0 := by
    intro zero
    have h := sectionIdeal s D.val (a := u) (gen n) (by rw [map_one,mul_one,hu])
    rw [lineAt,zero,pow_zero,Ideal.one_eq_top] at h
    exact nu (Ideal.span_singleton_eq_top.mp h.symm)
  exact ⟨Z - unitCurve D,n,by rw [addPrime Z D z];exact ⟨_,s⟩⟩


/-- A positive test exists on every prime, including negative curves. -/
theorem everyTest (C : Divisor Y) : ∃ k, Test C k := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.G.π
  obtain ⟨x,hx,cl⟩ := (isClosed_closure (s := {C.val})).exists_closed_singleton
    ⟨C.val,subset_closure (Set.mem_singleton _)⟩
  have h : x ≤ C.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hx)
  have ne : x ≠ C.val := by
    rintro rfl
    have eq := (R27Refine69.Closed.atClosed (initial Y) C.val cl).symm.trans C.property
    norm_num at eq
  have pr := (branchData C x h).1
  have lt : branch C x < maximalIdeal (O x) := by
    apply lt_of_le_of_ne (le_maximalIdeal pr.ne_top)
    intro eq
    have eq' : (lifts C x h).choose = closedPoint (O x) := by
      apply PrimeSpectrum.ext
      rw [branch,dite_eq_left h] at eq
      exact eq
    exact ne (Scheme.fromSpecStalk_closedPoint.symm.trans
      ((congrArg (Y.G.X.fromSpecStalk x) eq'.symm).trans (lifts C x h).choose_spec))
  obtain ⟨t,ht,nt⟩ := SetLike.exists_of_lt lt
  let J := branch C x ⊔ Ideal.span {t}
  have sub : J ≤ maximalIdeal (O x) := sup_le lt.le ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  have : Nontrivial (O x ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top sub)
  refine ⟨_,x,h,t,cl,mt (readZero C x h t).mp nt,?_,rfl⟩
  exact Nat.mul_pos (ENat.toNat_pos (Module.length_pos (R := O x) (M := O x ⧸ J)).ne'
    (finiteOrder C x h nt)) (degreePos x cl)


/-- A jet bound for arbitrary diagonal, with the negative degree truncated. -/
theorem dropAny {e : Divisor Y → ℤ} (he : Balanced e)
    (D : Effective Y) (C : Divisor Y) {k : ℕ} (probe : Test C k) :
    rank (D+unitCurve C) ≤ rank D + max 0 (dot e (D+unitCurve C) (unitCurve C)) + k := by
  let A := D+unitCurve C
  let d := max 0 (dot e A (unitCurve C))
  have nn : 0 ≤ d := le_max_left _ _
  have kp : 0 < k := by obtain ⟨_,_,_,_,_,p,_⟩ := probe; exact p
  let n := d.toNat / k + 1
  have lo : d < (n : ℤ)*k := by
    have h : d.toNat < n*k := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
    zify at h
    rwa [Int.toNat_of_nonneg nn] at h
  have hi : ((n*k : ℕ) : ℤ) ≤ d + k := by
    have h : n*k ≤ d.toNat+k := by
      unfold n
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    zify at h
    rwa [Int.toNat_of_nonneg nn] at h
  obtain ⟨J,ker⟩ := jetMap he D C probe n (lt_of_le_of_lt (le_max_right _ _) lo)
  change (Module.finrank ℚ (sections A) : ℤ) ≤ (Module.finrank ℚ (sections D) : ℤ) + d + k
  by_cases z : Module.finrank ℚ (sections A) = 0
  · omega
  have fd : Module.Finite ℚ (sections A) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero z)
  have sub : sections D ≤ sections A := by
    intro r hr x t ht
    rw [show A = D + unitCurve C from rfl,lineAdd] at ht
    exact hr x t (Ideal.mul_le_left ht)
  have : Module.Finite ℚ (sections D) := Module.Finite.of_injective
    (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
  let i : J.ker →ₗ[ℚ] ↥(sections D) :=
    ((sections A).subtype.comp J.ker.subtype).codRestrict (sections D) (fun r => ker r r.property)
  have inj : Function.Injective i := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : ↥(sections D) => t.val) h))
  have u := LinearMap.finrank_le_finrank_of_injective inj
  have b := Submodule.finrank_le J.range
  rw [Module.finrank_pi,Fintype.card_fin] at b
  have h : Module.finrank ℚ J.range + Module.finrank ℚ J.ker = Module.finrank ℚ (sections A) :=
    J.finrank_range_add_finrank_ker
  omega


theorem anyStep (he : Balanced e) (D : Effective Y) (C : Divisor Y)
    (nn : 0 ≤ dot e D (unitCurve C)) {k : ℕ} (probe : Test C k) :
    slack e (D+unitCurve C) ≤ slack e D + (|e C| + 2*k) := by
  have h := dropAny he D C probe
  have sq : dot e (unitCurve C) (unitCurve C) = e C := by simp [unitCurve,dot,entry]
  unfold R27Rank70.slack
  simp only [map_add,AddMonoidHom.add_apply,R27Intersection68.symm e (unitCurve C) D,sq] at h ⊢
  rcases le_total 0 (dot e D (unitCurve C) + e C) with l|l
  · rw [max_eq_right l] at h
    linarith [le_abs_self (e C)]
  rw [max_eq_left l] at h
  linarith [neg_le_abs (e C)]

def Nef (e : Divisor Y → ℤ) (D : Effective Y) : Prop :=
  ∀ C, 0 ≤ dot e D (unitCurve C)

theorem zeroCoeff (e : Divisor Y → ℤ) (D : Effective Y) (C : Divisor Y)
    (z : D C = 0) : 0 ≤ dot e D (unitCurve C) := by
  rw [unitCurve,R27Intersection68.column,z,Nat.cast_zero,zero_mul,add_zero]
  unfold away Finsupp.sum
  apply Finset.sum_nonneg
  intro i _
  dsimp only
  split <;> positivity

/-- Schedule the next prime by least fraction already used. -/
theorem least (P U : Effective Y) (ne : U ≠ 0) :
    ∃ i : Divisor Y, U i ≠ 0 ∧ (P i) • (P+U) ≤ ((P+U) i) • P := by
  let S := P+U
  have ne' : U.support.Nonempty := Finsupp.support_nonempty_iff.mpr ne
  obtain ⟨i,mi,low⟩ := Finset.exists_min_image U.support
    (fun j => (P j : ℚ) / S j) ne'
  have ni := Finsupp.mem_support_iff.mp mi
  have pi : 0 < S i := by simp only [S,Finsupp.add_apply];omega
  refine ⟨i,ni,?_⟩
  intro j
  simp only [Finsupp.smul_apply,smul_eq_mul]
  change P i * S j ≤ S i * P j
  by_cases h : U j = 0
  · rw [show S j = P j by simp [S,h]]
    exact Nat.mul_le_mul_right _ (by simp [S])
  have pj : 0 < S j := by simp only [S,Finsupp.add_apply];omega
  have rel := (div_le_div_iff₀ (by exact_mod_cast pi : 0 < (S i : ℚ))
    (by exact_mod_cast pj : 0 < (S j : ℚ))).mp (low j (Finsupp.mem_support_iff.mpr h))
  rw [mul_comm (S i)]
  exact_mod_cast rel

theorem stepNef (D P U : Effective Y) (i : Divisor Y) (ni : U i ≠ 0)
    (low : P i • (P+U) ≤ (P+U) i • P) (a : Nef e D) (b : Nef e (D+(P+U))) :
    0 ≤ dot e (D+P) (unitCurve i) := by
  let S := P+U
  let A := P i • S
  let B := S i • P
  have eq : A + (B-A) = B := add_tsub_cancel_of_le low
  have z : (B-A) i = 0 := by
    rw [Finsupp.tsub_apply]
    simp [B,A,mul_comm]
  have pos := zeroCoeff e _ _ z
  have dotle : dot e A (unitCurve i) ≤ dot e B (unitCurve i) := by
    rw [← eq,map_add,AddMonoidHom.add_apply]
    exact le_add_of_nonneg_right pos
  unfold A B at dotle
  rw [map_nsmul,map_nsmul,AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,nsmul_eq_mul,
    nsmul_eq_mul] at dotle
  have pi : P i < S i := by simp [S,Nat.pos_of_ne_zero ni]
  have total : 0 ≤ dot e (D+S) (unitCurve i) := b i
  rw [map_add,AddMonoidHom.add_apply] at total ⊢
  have w : (0 : ℤ) < S i := by omega
  apply nonneg_of_mul_nonneg_right _ w
  have h := mul_nonneg (show (0 : ℤ) ≤ P i by omega) total
  have g := mul_nonneg (show (0 : ℤ) ≤ (S i : ℤ) - P i by omega) (a i)
  linarith


theorem linearPlus (l : Divisor Y → ℤ) (A B : Effective Y) :
    linearTerm l (A+B) = linearTerm l A + linearTerm l B := by
  unfold linearTerm
  apply Finsupp.sum_add_index'
  · simp
  intro i a b
  simp [add_mul]

def sizeE (D : Effective Y) : ℕ := (linearTerm (fun _ => 1) D).toNat

theorem inc (D : Effective Y) (C : Divisor Y) :
    sizeE (D+unitCurve C) = sizeE D + 1 := by
  have nn : 0 ≤ linearTerm (fun _ => 1) D := by
    unfold linearTerm Finsupp.sum
    exact Finset.sum_nonneg fun i _ => by dsimp only;positivity
  unfold sizeE
  rw [linearStep]
  omega

/-- Negative summands are allowed. Only the two ends need to be nef. -/
theorem bridge (he : Balanced e) (k : Divisor Y → ℕ) (test : ∀ i, Test i (k i))
    (D : Effective Y) (a : Nef e D) (P U : Effective Y) (b : Nef e (D+(P+U))) :
    slack e (D+(P+U)) ≤ slack e (D+P) + linearTerm (fun i => |e i| + 2*k i) U := by
  by_cases h : U = 0
  · simp [h,linearTerm]
  obtain ⟨i,ni,low⟩ := least P U h
  have step := anyStep he (D+P) i (stepNef D P U i ni low a b) (test i)
  let V := U - unitCurve i
  have eq : V + unitCurve i = U := (add_comm _ _).trans (addPrime U i ni)
  have same : P + unitCurve i + V = P + U := by
    rw [add_assoc,add_comm (unitCurve i),eq]
  have later := bridge he k test D a (P+unitCurve i) V (by rw [same];exact b)
  rw [same,← add_assoc D P (unitCurve i)] at later
  have charge := linearStep (fun i => |e i| + 2*k i) V i
  rw [eq] at charge
  rw [charge]
  linarith
termination_by sizeE U
decreasing_by
  have hh := inc V i
  rw [eq] at hh
  exact hh.symm ▸ Nat.lt_succ_self _

theorem invariant (he : Balanced e) {A B : Effective Y} (h : Shift A B) (C : Divisor Y) :
    dot e A (unitCurve C) = dot e B (unitCurve C) := by
  simpa only [index,zero_add] using (index (fun _ => 0) e he).invariant C A B h

/-- A negative intersection forces a fixed component in every nonzero section. -/
theorem fixed (he : Balanced e) (D : Effective Y) (C : Divisor Y)
    (neg : dot e (D+unitCurve C) (unitCurve C) < 0) :
    sections (D+unitCurve C) = sections D := by
  apply le_antisymm
  · intro r hr
    by_cases z : r = 0
    · rw [z];exact Submodule.zero_mem _
    obtain ⟨B,s⟩ := zeros _ _ hr z
    apply dropFixed D C s
    intro m
    exact neg.not_ge ((invariant he ⟨_,s⟩ C) ▸ zeroCoeff e B C m)
  intro r hr x t ht
  rw [lineAdd] at ht
  exact hr x t (Ideal.mul_le_left ht)

/-- Reduce to two nef endpoints at a uniform additional cost per prime. -/
theorem peel (he : Balanced e) (price : Divisor Y → ℤ)
    (low : ∀ D, Nef e D → 0 ≤ slack e D + linearTerm price D)
    (D : Effective Y) : 0 ≤ slack e D + linearTerm (fun i => |price i| + |e i|) D := by
  by_cases h : Nef e D
  · have cmp : linearTerm price D ≤ linearTerm (fun i => |price i| + |e i|) D := by
      unfold linearTerm Finsupp.sum
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
        (Int.natCast_nonneg _)
    exact (low D h).trans (add_le_add_right cmp _)
  unfold Nef at h
  push Not at h
  obtain ⟨C,neg⟩ := h
  have m : D C ≠ 0 := fun z => neg.not_ge (zeroCoeff e D C z)
  let A := D - unitCurve C
  have eq : A + unitCurve C = D := (add_comm _ _).trans (addPrime D C m)
  have recu := peel he price low A
  rw [← eq] at neg ⊢
  have rk : rank (A+unitCurve C) = rank A := by rw [rank,rank,fixed he A C neg]
  have sq : dot e (unitCurve C) (unitCurve C) = e C := by simp [unitCurve,dot,entry]
  rw [linearStep]
  unfold R27Rank70.slack at recu ⊢
  rw [rk]
  simp only [map_add,AddMonoidHom.add_apply,R27Intersection68.symm e (unitCurve C) A,sq] at neg ⊢
  linarith [neg_le_abs (e C),abs_nonneg (price C)]
termination_by sizeE D
decreasing_by
  have hh := inc A C
  rw [eq] at hh
  exact hh.symm ▸ Nat.lt_succ_self _

/-- One ray and simultaneous complement choices. No sign condition on any component of S. -/
def Plane (e : Divisor Y → ℤ) : Prop :=
  ∃ T : Divisor Y, e T = 1 ∧ Frame (unitCurve T) 1 0 ∧
    ∀ C : Divisor Y, ∃ (S : Effective Y) (m : ℕ), Shift (unitCurve C + S) (m • unitCurve T)

theorem plane (he : Balanced e) (past : Chain origin (see Y.G)) : Plane e := by
  obtain ⟨c,hc⟩ := direction past
  exact ⟨axis Y c,squareOne he past c hc,oneFrame c hc,
    effectiveShift _ (coordMem c hc) (coordInj Y c)⟩

theorem sumTransfer (he : Balanced e) (h : Plane e) : Envelope e := by
  obtain ⟨T,one,frame,sh⟩ := h
  have pos : 0 < e T := by omega
  choose S m shift using sh
  choose k test using everyTest (Y := Y)
  let fee (i : Divisor Y) := |e i| + 2*k i
  let price (i : Divisor Y) := linearTerm fee (S i)
  have multi (D : Effective Y) : ∃ (U : Effective Y) (n : ℕ),
      Shift (D+U) (n • unitCurve T) ∧ linearTerm fee U = linearTerm price D := by
    induction D using byCurve with
    | zero =>
      refine ⟨0,0,?_,by simp [linearTerm]⟩
      rw [zero_smul,zero_add]
      refine ⟨1,one_ne_zero,fun C => ?_⟩
      exact ⟨1,1,by simp,by simp,by simp⟩
    | step D C ih =>
      obtain ⟨U,n,s,eq⟩ := ih
      refine ⟨U+S C,n+m C,?_,?_⟩
      · rw [add_smul,add_add_add_comm D (unitCurve C) U (S C)]
        exact shiftSum s (shift C)
      rw [linearPlus,linearStep,eq]
  have low (D : Effective Y) (a : Nef e D) : 0 ≤ slack e D + linearTerm price D := by
    obtain ⟨U,n,s,eq⟩ := multi D
    have b : Nef e (D+U) := by
      intro i
      rw [invariant he s i,map_nsmul,AddMonoidHom.smul_apply,nsmul_eq_mul,
        R27Intersection68.symm e (unitCurve T)]
      exact mul_nonneg (Int.natCast_nonneg _) (nonnegative T pos.le _)
    have bound := bridge he k test D a 0 U (by rw [zero_add];exact b)
    rw [zero_add,add_zero,show linearTerm (fun i => |e i| + 2*k i) U = _ from eq] at bound
    have ray := rayBound he T pos (d := 1) (by simpa using one) frame n
    unfold R27Rank70.slack at bound ⊢
    rw [shiftRank s,shiftSquare he s] at bound
    simp only [mul_zero,Nat.cast_zero,zero_mul,add_zero] at ray
    linarith
  let cost (i : Divisor Y) := |price i| + |e i|
  refine ⟨fun i => -cost i,0,fun D => ?_⟩
  have neg : linearTerm (fun i => -cost i) D = -linearTerm cost D := by
    simp [linearTerm,Finsupp.sum,Finset.sum_neg_distrib]
  have bound : 0 ≤ slack e D + linearTerm cost D := peel he price low D
  rw [neg]
  change _ ≤ 2 * rank D + 2 * (↑(0 : ℕ) : ℤ)
  unfold R27Rank70.slack at bound
  linarith


/-- The surface-level package uses a single balanced diagonal throughout. -/
theorem surface (Y : Seat59.Fixed f) (past : Chain origin (see Y.G)) :
    ∃ e : Divisor Y → ℤ, Balanced e ∧ (∀ g, Balanced g → g = e) ∧
      (∀ C : Divisor Y, ProperTrace C) ∧
      (∀ p : R27Transverse67.Pair Y, Reciprocity (members p).first (members p).second ∧
        diagonal (members p).first (members p).second e = e) ∧ Plane e ∧ Envelope e := by
  obtain ⟨e,he,un,pairs⟩ := allPairs Y
  have pl := plane he past
  exact ⟨e,he,un,properTrace,pairs,pl,sumTransfer he pl⟩

theorem selectedPlane (tails : Tails) :
    Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
      ∀ e : Divisor Y → ℤ, Balanced e → Plane e := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb e he
  obtain ⟨b,_,un,_,_,pl,_⟩ := surface z.fixed (R27Refine69.Paths.oldTrace z.valid)
  exact (un e he).symm ▸ pl

theorem ranks (tails : Tails) : RankWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb e he
  obtain ⟨b,_,un,_,_,_,lo⟩ := surface z.fixed (R27Refine69.Paths.oldTrace z.valid)
  exact (un e he).symm ▸ lo

theorem rankSelected : RankWork R27Transverse67.tails67 := ranks _

/-! General simple projections. Work with the actual residue field, and
lift an entire basis in one chart before clearing a common denominator. -/

section
variable {L F A : Type} [Field L] [Field F] [CommRing A]
  [Algebra ℚ L] [Algebra ℚ F] [Algebra ℚ A]

theorem atZero (r : F) (tr : Transcendental ℚ r) (P : R) :
    aeval ![0,r] P ∈ ℚ⟮r⟯ ∧ (aeval ![0,r] P = 0 → X 0 ∣ P) := by
  let k : R →+* Polynomial ℚ := MvPolynomial.eval₂Hom Polynomial.C ![0,Polynomial.X]
  have split : (atBase (X 1)).comp k = (param 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [k,param,atBase]
    intro i
    fin_cases i <;> simp [k,param,atBase]
  have ev : (Polynomial.aeval (R := ℚ) r).toRingHom.comp k =
      (aeval (R := ℚ) ![0,r]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [k]
    intro i
    fin_cases i <;> simp [k]
  have eq : Polynomial.aeval r (k P) = aeval ![0,r] P := DFunLike.congr_fun ev P
  rw [← eq]
  constructor
  · exact (IntermediateField.mem_adjoin_simple_iff ℚ _).mpr ⟨k P,1,by simp⟩
  intro h
  have z := (transcendental_iff_injective.mp tr) (h.trans (map_zero _).symm)
  have m : P ∈ (point 0).asIdeal :=
    (DFunLike.congr_fun split P).symm.trans
      ((congrArg (atBase (X 1)) z).trans (map_zero _))
  rw [lineKernel,Ideal.mem_span_singleton] at m
  simpa [line] using m

def FreePoly {d : ℕ} (a : Fin 2 → L) (b : Fin d → L) : Prop :=
  ∀ p : Fin d → R, (∑ i, b i * aeval a (p i)) = 0 → ∀ i, p i = 0

theorem liftFree {d : ℕ} (g : A →ₐ[ℚ] L) (ig : Function.Injective g)
    (l : A →ₐ[ℚ] F) (u v : A) (nu : u ≠ 0) (zero : l u = 0)
    (tr : Transcendental ℚ (l v)) (b : Fin d → A) (li : LinearIndependent ℚ⟮l v⟯ (l ∘ b)) :
    FreePoly ![g u,g v] (g ∘ b) := by
  let a : Fin 2 → A := ![u,v]
  have ge : g.comp (aeval a) = aeval ![g u,g v] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [a]
  have le : l.comp (aeval a) = aeval ![0,l v] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [a,zero]
  have div (p : Fin d → R) (h : ∑ i, (g ∘ b) i * aeval ![g u,g v] (p i) = 0) :
      ∀ i, X 0 ∣ p i := by
    have core : ∑ i, b i * aeval a (p i) = 0 := by
      apply ig
      rw [map_sum,map_zero,← ge] at *
      simpa only [map_mul,AlgHom.comp_apply,Function.comp_apply] using h
    have red := congrArg l core
    rw [map_sum,map_zero] at red
    let w (i) : ℚ⟮l v⟯ := ⟨_,(atZero _ tr (p i)).1⟩
    have van : ∑ i, w i • (l ∘ b) i = 0 := by
      refine (Finset.sum_congr rfl (fun i _ => ?_)).trans red
      change aeval ![0,l v] (p i) * l (b i) = _
      rw [← le,AlgHom.comp_apply,mul_comm,map_mul]
    intro i
    exact (atZero _ tr _).2 (congrArg Subtype.val ((Fintype.linearIndependent_iff.mp li w van) i))
  intro p h i
  by_contra bad
  suffices ∀ n : ℕ, ∀ q : Fin d → R, q i ≠ 0 → (q i).totalDegree < n →
      (∑ j, (g ∘ b) j * aeval ![g u,g v] (q j)) = 0 → False from
    this _ p bad (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro q nq bound van
    choose Q hQ using div q van
    have nz : Q i ≠ 0 := fun z => nq (by rw [hQ,z,mul_zero])
    rw [hQ,MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero _) nz,
      MvPolynomial.totalDegree_X] at bound
    apply ih Q nz (by omega)
    apply mul_left_cancel₀ ((map_ne_zero_iff _ ig).mpr nu)
    rw [mul_zero,Finset.mul_sum]
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans van
    rw [hQ,map_mul,MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_zero]
    ring

theorem fieldFree {d : ℕ} (a : Fin 2 → L) (b : Fin d → L) (free : FreePoly a b)
    (K : IntermediateField ℚ L) (le : K ≤ IntermediateField.adjoin ℚ (Set.range a)) :
    LinearIndependent K b := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h
  let ev := aeval (R := ℚ) a
  have frac (i : Fin d) : ∃ P Q : R, ev Q ≠ 0 ∧ (g i).val * ev Q = ev P := by
    by_cases z : (g i).val = 0
    · exact ⟨0,1,by simp,by simp [z]⟩
    obtain ⟨P,Q,eq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ a _).mp (le (g i).property)
    have ne : ev Q ≠ 0 := fun t => z (eq.trans (by change _ / ev Q = _;rw [t,div_zero]))
    exact ⟨P,Q,ne,(eq_div_iff ne).mp eq⟩
  choose P Q ne eq using frac
  let p (i) := P i * ∏ j ∈ Finset.univ.erase i, Q j
  let den := ∏ j, ev (Q j)
  have nz : den ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ne i)
  have scaled (i) : (g i).val * den = ev (p i) := by
    unfold den p
    rw [map_mul,map_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← mul_assoc,eq]
  have z : ∑ i, b i * aeval a (p i) = 0 := by
    rw [← mul_zero den,← h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change b i * ev (p i) = den * ((g i).val * b i)
    rw [← scaled]
    ring
  intro i
  exact Subtype.ext ((mul_eq_zero.mp ((scaled i).trans
    ((congrArg ev (free p z i)).trans (map_zero _)))).resolve_right nz)
end

/-- An actual pole bound for an arbitrary rational function on the supplied X. -/
theorem bounded (q : FF Y) : ∃ D : Effective Y, q ∈ sections D := by
  let η := genericPoint Y.G.X
  obtain ⟨U,hU,w,hw⟩ := Y.G.X.presheaf.exists_germ_eq (x := η) q
  have fin := finiteCurves (Y := Y) (U : Set Y.G.X)ᶜ U.isOpen.isClosed_compl
    (not_not.mpr hU)
  have ind (C : Divisor Y) : ∃ n : ℕ, (C.val ∈ U → n = 0) ∧
      ∀ t ∈ maximalIdeal (O C.val) ^ n, regularAt C.val (q * atG (Y := Y) C.val t) := by
    by_cases m : C.val ∈ U
    · refine ⟨0,fun _ => rfl,fun t _ => ⟨(Y.G.X.presheaf.germ U _ m).hom w * t,?_⟩⟩
      rw [map_mul,atGerm,hw]
    obtain ⟨a,b,hb,eq⟩ := IsFractionRing.div_surjective (O C.val) q
    have nb := mem_nonZeroDivisors_iff_ne_zero.mp hb
    obtain ⟨n,hn⟩ := orderExists C b nb
    have rel := (div_eq_iff ((map_ne_zero_iff _ (atGinj C.val)).mpr nb)).mp eq
    refine ⟨n,fun h => (m h).elim,fun t ht => ?_⟩
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp (hn.symm ▸ ht : t ∈ Ideal.span {b})
    exact ⟨a*z,by rw [map_mul,rel,map_mul,mul_assoc]⟩
  choose n hn ok using ind
  have sf : (Function.support n).Finite := fin.subset fun C h m => h (hn C m)
  let D := Finsupp.ofSupportFinite n sf
  refine ⟨D,?_⟩
  rw [← one_smul ℕ D,← poles_eq]
  change poleBound D 1 q
  intro C t ht
  rw [one_mul] at ht
  exact ok C t ht

theorem enlarge {A : Effective Y} (B : Effective Y) {a : FF Y} (h : a ∈ sections A) :
    a ∈ sections (A+B) := by
  intro x t ht
  rw [lineAdd] at ht
  exact h x t (Ideal.mul_le_left ht)


theorem simultaneous {T : Divisor Y} (a : Fin 2 → FF Y)
    (mem : ∀ i, a i ∈ sections (unitCurve T)) (inj : Function.Injective (aeval (R := ℚ) a))
    {d : ℕ} (b : Fin d → FF Y) :
    ∃ (q : FF Y) (c : ℕ), q ≠ 0 ∧ ∀ i, b i * q ∈ sections (c • unitCurve T) := by
  choose D reg using fun i => bounded (b i)
  let A := ∑ i, D i
  have all (i) : b i ∈ sections A := by
    unfold A
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact enlarge _ (reg i)
  have shift (B : Effective Y) : ∃ (S : Effective Y) (n : ℕ), Shift (B+S) (n • unitCurve T) := by
    induction B using byCurve with
    | zero =>
      refine ⟨0,0,?_⟩
      rw [zero_smul,zero_add]
      exact ⟨1,one_ne_zero,fun C => ⟨1,1,by simp,by simp,by simp⟩⟩
    | step B C ih =>
      obtain ⟨U,n,s⟩ := ih
      obtain ⟨V,m,t⟩ := effectiveShift a mem inj C
      refine ⟨U+V,n+m,?_⟩
      rw [add_smul,add_add_add_comm B (unitCurve C) U V]
      exact shiftSum s t
  obtain ⟨U,c,s⟩ := shift A
  obtain ⟨q,nq,spec⟩ := scaleSections s
  exact ⟨q,c,nq,fun i => (spec _).mp (enlarge _ (all i))⟩

abbrev fieldOf (a : Fin 2 → FF Y) := IntermediateField.adjoin ℚ (Set.range a)

def FrameAt {T : Divisor Y} (a : Fin 2 → FF Y) (d c : ℕ) : Prop :=
  ∃ b : Fin d → FF Y, (∀ i, a i ∈ sections (unitCurve T)) ∧
    (∀ i, b i ∈ sections (c • unitCurve T)) ∧ FreePoly a b

theorem forget {T : Divisor Y} {a : Fin 2 → FF Y} {d c : ℕ}
    (h : FrameAt (T := T) a d c) : Frame (unitCurve T) d c := ⟨a,h⟩

theorem fromIndependent {T : Divisor Y} (a : Fin 2 → FF Y)
    (mem : ∀ i, a i ∈ sections (unitCurve T)) (inj : Function.Injective (aeval (R := ℚ) a))
    {d : ℕ} (b : Fin d → FF Y) (li : LinearIndependent (fieldOf a) b) :
    ∃ c : ℕ, FrameAt (T := T) a d c := by
  obtain ⟨q,c,nq,reg⟩ := simultaneous a mem inj b
  refine ⟨c,fun i => b i * q,mem,reg,fun p h => ?_⟩
  let K := fieldOf a
  have m (P : R) : aeval a P ∈ K :=
    (IntermediateField.mem_adjoin_range_iff ℚ a _).mpr ⟨P,1,by simp⟩
  let v (i) : K := ⟨_,m (p i)⟩
  have vanish : ∑ i, v i • b i = 0 := by
    apply mul_right_cancel₀ nq
    rw [zero_mul,Finset.sum_mul]
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans h
    change aeval a (p i) * b i * q = _
    ring
  intro i
  exact inj ((congrArg Subtype.val ((Fintype.linearIndependent_iff.mp li v vanish) i)).trans
    (map_zero _).symm)

theorem quadratic {a b c : ℤ} (bound : ∀ n : ℕ, a * (n : ℤ)^2 ≤ b*n + c) : a ≤ 0 := by
  by_contra! h
  let n := (|b| + |c| + 1).toNat
  have eq : (n : ℤ) = |b| + |c| + 1 := Int.toNat_of_nonneg (by positivity)
  have pn : 1 ≤ (n : ℤ) := by rw [eq];linarith [abs_nonneg b,abs_nonneg c]
  have nn : 0 < (n : ℤ) := by omega
  have v := mul_le_mul_of_nonneg_right (le_abs_self b) nn.le
  have w := mul_le_mul_of_nonneg_left pn (abs_nonneg c)
  have x := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (sq_nonneg (n : ℤ))
  have y := congrArg (· * (n : ℤ)) eq
  linarith [bound n,le_abs_self c]

/-- A second jet count bounds the size of every polynomially free family. -/
theorem upperFrame (he : Balanced e) (T : Divisor Y) (pos : 0 < e T)
    {d c : ℕ} (fr : Frame (unitCurve T) d c) : (d : ℤ) ≤ e T := by
  let H := unitCurve T
  obtain ⟨k,probe⟩ := everyTest T
  let fee := e T + 2*k
  let base := slack e 0
  have pay (n : ℕ) : slack e (n • H) ≤ base + n*fee := by
    induction n with
    | zero => simp [base]
    | succ n ih =>
      rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (slackStep he _ T pos.le probe).trans (add_le_add_left ih _)
  have win (m : ℕ) : m^2 ≤ 2 * Module.finrank ℚ (R27Composed67.window ℚ m) := by
    induction m with
    | zero => simp
    | succ m ih => nlinarith [R27Composed67.windowStep ℚ m]
  apply sub_nonpos.mp
  apply quadratic (b := 2 * c * e T + fee) (c := (c : ℤ)^2 * e T + base + c*fee)
  intro n
  obtain ⟨g,inj⟩ := windowInjection fr n
  have fd := finiteRay he T pos (n+c)
  have low := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at low
  have l : (d : ℤ) * (n : ℤ)^2 ≤ 2 * rank ((n+c) • H) := by
    unfold rank H
    exact_mod_cast (show d * n^2 ≤ 2 * Module.finrank ℚ (sections ((n+c) • unitCurve T)) by
      nlinarith [Nat.mul_le_mul_left d (win n)])
  have sq : dot e H H = e T := by simp [H,unitCurve,dot,entry]
  have u := pay (n+c)
  rw [R27Rank70.slack,map_nsmul,nsmul_eq_mul,map_nsmul,AddMonoidHom.smul_apply,
    nsmul_eq_mul,sq,Nat.cast_add] at u
  linarith

theorem compare (he : Balanced e) (T : Divisor Y) (pos : 0 < e T)
    (a : Fin 2 → FF Y) (mem : ∀ i, a i ∈ sections (unitCurve T))
    (inj : Function.Injective (aeval (R := ℚ) a)) {d : ℕ} (hd : e T = d)
    (b : Fin d → FF Y) (li : LinearIndependent (fieldOf a) b) :
    Module.Finite (fieldOf a) (FF Y) ∧ Module.finrank (fieldOf a) (FF Y) = d ∧
    ∃ c, FrameAt (T := T) a d c := by
  have span : ⊤ ≤ Submodule.span (fieldOf a) (Set.range b) := by
    intro x _
    by_contra hx
    obtain ⟨_,fr⟩ := fromIndependent a mem inj _ (li.finCons hx)
    have u := upperFrame he T pos (forget fr)
    omega
  let B := Module.Basis.mk li span
  exact ⟨Module.Finite.of_basis B,(Module.finrank_eq_card_basis B).trans (Fintype.card_fin _),
    fromIndependent a mem inj _ li⟩


def Simple (T : Divisor Y) : Prop :=
  ∃ A B : Effective Y, A T = 0 ∧ B T = 0 ∧
    Shift A (unitCurve T) ∧ Shift B (unitCurve T) ∧
    ∀ x : Y.G.X, x ≤ T.val → lineIdeal A x = ⊤ ∨ lineIdeal B x = ⊤

theorem lineSimple (past : Chain origin (see Y.G)) (c : ℚ) (hc : good Y c) :
    Simple (axis Y c) := by
  obtain ⟨_,_,A,B,ma,mb,sa,sb⟩ := pairSections c hc
  exact ⟨A,B,ma,mb,⟨_,sa⟩,⟨_,sb⟩,noBase past c ma mb sa sb⟩

theorem moveMem {A H : Effective Y} {q : FF Y} (s : ScalarShift A H q) :
    q ∈ sections H := by
  intro x t ht
  obtain ⟨a,b,_,e,h⟩ := localEquations s x
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp (e ▸ ht)
  exact ⟨a*z,by rw [map_mul,h,map_mul,mul_assoc]⟩

theorem chart {T : Divisor Y} {A B : Effective Y} {p q : FF Y} (ma : A T = 0)
    (mb : B T = 0) (sa : ScalarShift A (unitCurve T) p) (sb : ScalarShift B (unitCurve T) q) :
    ∃ u v : O T.val, u ≠ 0 ∧ IsLocalRing.residue (O T.val) u = 0 ∧
      IsLocalRing.residue (O T.val) v ≠ 0 ∧
      p = (atG (Y := Y) T.val u)⁻¹ ∧ q = atG (Y := Y) T.val v / atG (Y := Y) T.val u := by
  obtain ⟨t,nt,ht⟩ := lineGenerator (unitCurve T) T.val
  have mt : t ∈ lineIdeal (unitCurve T) T.val := ht.symm ▸ Ideal.subset_span (Set.mem_singleton t)
  obtain ⟨a,ha⟩ := moveMem sa T.val t mt
  obtain ⟨b,hb⟩ := moveMem sb T.val t mt
  have ea := sectionIdeal sa T.val ht ha
  have eb := sectionIdeal sb T.val ht hb
  rw [lineAt,ma,pow_zero,Ideal.one_eq_top] at ea
  rw [lineAt,mb,pow_zero,Ideal.one_eq_top] at eb
  obtain ⟨w,hw⟩ := (Ideal.span_singleton_eq_top.mp ea.symm).exists_right_inv
  have uw : IsUnit w := isUnit_of_mul_isUnit_right (hw.symm ▸ isUnit_one)
  have nw := mul_ne_zero nt uw.ne_zero
  rw [lineSingle,atCurve] at mt
  let g := atG (Y := Y) T.val
  refine ⟨t*w,b*w,nw,(IsLocalRing.residue_eq_zero_iff _).mpr (Ideal.mul_mem_right _ _ mt),
    (((Ideal.span_singleton_eq_top.mp eb.symm).mul uw).map _).ne_zero,?_,?_⟩
  · apply mul_right_cancel₀ ((map_ne_zero_iff g (atGinj T.val)).mpr nw)
    rw [inv_mul_cancel₀ ((map_ne_zero_iff g (atGinj T.val)).mpr nw),map_mul,← mul_assoc,
      ← ha,← map_mul,hw,map_one]
  exact (eq_div_iff ((map_ne_zero_iff g (atGinj T.val)).mpr nw)).mpr (by
    rw [map_mul,map_mul,hb,mul_assoc])

/-- No projection formula is assumed. The degree on the distinguished prime
is the sum of the actual normalized zero orders with residue degrees. -/
theorem chartDegreeEq (he : Balanced e) {T : Divisor Y} (pos : 0 < e T)
    (simple : Simple T) :
    ∃ u v : O T.val, u ≠ 0 ∧ IsLocalRing.residue (O T.val) u = 0 ∧
      Transcendental ℚ (IsLocalRing.residue (O T.val) v) ∧
      e T = (Module.finrank ℚ⟮IsLocalRing.residue (O T.val) v⟯ (ResidueField (O T.val)) : ℤ) ∧
      ∀ i : Fin 2, (![(atG (Y := Y) T.val u)⁻¹,
        atG (Y := Y) T.val v / atG (Y := Y) T.val u] i) ∈ sections (unitCurve T) := by
  obtain ⟨A,B,ma,mb,⟨p,sa⟩,⟨q,sb⟩,sep⟩ := simple
  obtain ⟨u,v,nu,zero,nv,ep,eq⟩ := chart ma mb sa sb
  let r := IsLocalRing.residue (O T.val) v
  have w : weight T B = layers Y (normalizedOrder T r) := by
    apply countDegree T A B ma mb sep r nv
    intro x hx
    obtain ⟨t,_,ht⟩ := lineGenerator (unitCurve T) x
    have mt : t ∈ lineIdeal (unitCurve T) x := ht.symm ▸ Ideal.subset_span (Set.mem_singleton t)
    obtain ⟨a,ha⟩ := moveMem sa x t mt
    obtain ⟨b,hb⟩ := moveMem sb x t mt
    refine ⟨a,b,sectionIdeal sa x ht ha,sectionIdeal sb x ht hb,?_⟩
    have rel : R27Trace70.specialize x T hx b = v * R27Trace70.specialize x T hx a := by
      apply atGinj (Y := Y) T.val
      unfold R27Trace70.specialize
      rw [map_mul,fieldSpec,fieldSpec,ha,hb,ep,eq,div_eq_mul_inv,mul_assoc]
    exact (congrArg (IsLocalRing.residue (O T.val)) rel).trans (map_mul _ _ _)
  have val := (weightedData T B mb).2.2
  rw [w,(principalDegree T r nv).2.2.1] at val
  have h := invariant he ⟨_,sb⟩ T
  have sq : dot e (unitCurve T) (unitCurve T) = e T := by simp [unitCurve,dot,entry]
  rw [sq,unitCurve,R27Intersection68.column,mb,Nat.cast_zero,zero_mul,add_zero] at h
  have tr : Transcendental ℚ r := by
    intro bad
    rw [ite_eq_left bad, Nat.cast_zero,h] at val
    omega
  rw [ite_eq_right tr,h] at val
  refine ⟨u,v,nu,zero,tr,val,fun i => ?_⟩
  rw [← ep,← eq]
  fin_cases i
  · exact moveMem sa
  exact moveMem sb

theorem simpleFrame (he : Balanced e) {T : Divisor Y} (pos : 0 < e T) (simple : Simple T) :
    ∃ (a : Fin 2 → FF Y) (d c : ℕ), e T = d ∧ (∀ i, a i ∈ sections (unitCurve T)) ∧
      Function.Injective (aeval (R := ℚ) a) ∧ Module.Finite (fieldOf a) (FF Y) ∧
      Module.finrank (fieldOf a) (FF Y) = d ∧ FrameAt (T := T) a d c := by
  obtain ⟨u,v,nu,zero,tr,hd,mem⟩ := chartDegreeEq he pos simple
  let A := O T.val
  let F := ResidueField A
  let _ : Algebra ℚ A := (ratAt Y T.val).toAlgebra
  let l : A →ₐ[ℚ] F := { IsLocalRing.residue A with commutes' := fun _ => rfl }
  let g : A →ₐ[ℚ] (FF Y) :=
    { atG (Y := Y) T.val with commutes' := fun q => DFunLike.congr_fun (RingHom.ext_rat ((atG (Y := Y) T.val).comp (algebraMap ℚ A)) (algebraMap ℚ (FF Y))) q }
  let d := Module.finrank ℚ⟮l v⟯ F
  have := finiteCurveField T _ tr
  let B := Module.finBasis ℚ⟮l v⟯ F
  choose b hb using fun i => IsLocalRing.residue_surjective (R := A) (B i)
  have li : LinearIndependent ℚ⟮l v⟯ (l ∘ b) := by
    rw [show l ∘ b = ⇑B from funext hb]
    exact B.linearIndependent
  have free : FreePoly ![g u,g v] (g ∘ b) := liftFree g (atGinj T.val) l u v nu zero tr b li
  let a := ![(g u)⁻¹,g v / g u]
  let k := IntermediateField.adjoin ℚ (Set.range ![g u,g v])
  have le : fieldOf a ≤ k := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have mu : g u ∈ k := IntermediateField.subset_adjoin ℚ _ ⟨0,rfl⟩
    have mv : g v ∈ k := IntermediateField.subset_adjoin ℚ _ ⟨1,rfl⟩
    fin_cases i
    · exact k.inv_mem mu
    exact k.div_mem mv mu
  have ind := fieldFree _ _ free (fieldOf a) le
  have non : (0 : ℤ) < d := hd ▸ pos
  have inj0 (P : R) (z : aeval ![g u,g v] P = 0) : P = 0 := by
    have all := free (fun _ => P) (by simp [z])
    exact all ⟨0,by omega⟩
  have nz : g u ≠ 0 := (map_ne_zero_iff g (atGinj T.val)).mpr nu
  have inj : Function.Injective (aeval (R := ℚ) a) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro P h
    obtain ⟨n,Q,clear⟩ := clearPair (Y := Y) P
    have z : Q = 0 := inj0 Q (by
      rw [← clear _ _ nz]
      change g u ^ n * aeval a P = 0
      rw [h,mul_zero])
    have rel := clear (g u)⁻¹ (g v / g u) (inv_ne_zero nz)
    rw [inv_inv,div_inv_eq_mul,div_mul_cancel₀ _ nz,z,map_zero] at rel
    exact inj0 _ ((mul_eq_zero.mp rel).resolve_left (pow_ne_zero _ (inv_ne_zero nz)))
  obtain ⟨finite,deg,c,fr⟩ := compare he T pos a mem inj (d := d) hd _ ind
  exact ⟨a,d,c,hd,mem,inj,finite,deg,fr⟩


def Complements (e : Divisor Y → ℤ) (T : Divisor Y) : Prop :=
  ∀ C : Divisor Y, ∃ (E : Divisor Y) (m : ℕ), 0 < e E ∧
    Shift (unitCurve C + unitCurve E) (m • unitCurve T)

/-- A contracted prime met by another prime prevents the requested positive shifts. -/
theorem contracted (he : Balanced e) {T C D : Divisor Y}
    (zero : dot e (unitCurve T) (unitCurve D) = 0)
    (meets : 0 < dot e (unitCurve C) (unitCurve D)) : ¬ Complements e T := by
  intro all
  obtain ⟨E,m,pos,s⟩ := all C
  have eq := invariant he s D
  rw [map_add,AddMonoidHom.add_apply,map_nsmul,AddMonoidHom.smul_apply,nsmul_eq_mul,
    zero,mul_zero] at eq
  have nn := nonnegative E pos.le (unitCurve D)
  rw [R27Intersection68.symm] at nn
  linarith

/-- An unbounded supply of prime representatives suffices without assuming
the degree, the sign of any self-intersection, or a frame. -/
def AmpleTest (Y : Seat59.Fixed f) : Prop :=
  ∃ T : Divisor Y, Simple T ∧ ∀ (C : Divisor Y) (N : ℕ),
    ∃ (E : Divisor Y) (m : ℕ), N < m ∧ Shift (unitCurve C + unitCurve E) (m • unitCurve T)

theorem complementSquare (he : Balanced e) {C E T : Divisor Y} {m : ℕ}
    (s : Shift (unitCurve C + unitCurve E) (m • unitCurve T)) :
    e E = (m : ℤ)^2 * e T - 2 * m * dot e (unitCurve T) (unitCurve C) + e C := by
  have sq (D : Divisor Y) : dot e (unitCurve D) (unitCurve D) = e D :=
    by simp [unitCurve,dot,entry]
  have a := shiftSquare he s
  have b := invariant he s C
  simp only [map_nsmul,nsmul_eq_mul,AddMonoidHom.smul_apply,map_add,AddMonoidHom.add_apply,
    R27Intersection68.symm e (unitCurve C) (unitCurve E),sq] at a b
  linarith


theorem largeSquare {a b z : ℤ} (pos : 0 < a) :
    ∃ N : ℕ, ∀ m : ℕ, N < m → 0 < (m : ℤ)^2 * a - 2 * m * b + z := by
  refine ⟨(2 * |b| + |z|).toNat,fun m big => ?_⟩
  have eq : 2*|b| + |z| < (m : ℤ) := by omega
  have hm : 1 ≤ (m : ℤ) := by omega
  have h := mul_lt_mul_of_pos_left eq (show (0 : ℤ) < m by omega)
  have u := mul_le_mul_of_nonneg_left (le_abs_self b) (show (0 : ℤ) ≤ m by omega)
  have v := mul_le_mul_of_nonneg_right hm (abs_nonneg z)
  have w := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) (sq_nonneg (m : ℤ))
  linarith [neg_le_abs z]

theorem positiveFromShift (he : Balanced e) {C T E : Divisor Y}
    (pos : 0 < e C) (simple : Simple T) {m : ℕ}
    (s : Shift (unitCurve C + unitCurve E) (m • unitCurve T)) : 0 < e T := by
  obtain ⟨A,_,ma,_,sa,_⟩ := simple
  have sq (D : Divisor Y) : dot e (unitCurve D) (unitCurve D) = e D :=
    by simp [unitCurve,dot,entry]
  have nn := zeroCoeff e A T ma
  rw [invariant he sa T,sq] at nn
  have u := invariant he s C
  have v := invariant he s T
  rw [map_add,AddMonoidHom.add_apply,sq,map_nsmul,AddMonoidHom.smul_apply,nsmul_eq_mul] at u
  rw [map_add,AddMonoidHom.add_apply,map_nsmul,AddMonoidHom.smul_apply,nsmul_eq_mul,
    sq,R27Intersection68.symm e (unitCurve C) (unitCurve T)] at v
  have p : 0 < dot e (unitCurve T) (unitCurve C) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h
    linarith [nonnegative C pos.le (unitCurve E)]
  by_contra! h
  linarith [nonnegative T nn (unitCurve E),mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h]

theorem testProjection (he : Balanced e) (past : Chain origin (see Y.G))
    (w : AmpleTest Y) : Projection e := by
  obtain ⟨T,simple,sh⟩ := w
  obtain ⟨C,one,_,_⟩ := plane he past
  obtain ⟨_,_,_,rel⟩ := sh C 0
  have pos := positiveFromShift he (by omega : 0 < e C) simple rel
  obtain ⟨_,d,c,hd,_,_,_,_,fr⟩ := simpleFrame he pos simple
  refine ⟨T,d,c,pos,hd,forget fr,fun D => ?_⟩
  obtain ⟨N,ok⟩ := largeSquare (b := dot e (unitCurve T) (unitCurve D)) (z := e D) pos
  obtain ⟨E,m,big,h⟩ := sh D N
  exact ⟨E,m,by rw [complementSquare he h];exact ok m big,h⟩

theorem testEnvelope (he : Balanced e) (past : Chain origin (see Y.G))
    (w : AmpleTest Y) : Envelope e := projected he (testProjection he past w)

def AmpleWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big → AmpleTest Y

theorem projection (tails : Tails) (w : AmpleWork tails) : ProjectionWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb e he
  exact testProjection he (R27Refine69.Paths.oldTrace z.valid)
    (w s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb)

theorem viaProjection (tails : Tails) (w : AmpleWork tails) : RankWork tails :=
  fromProjection tails (projection tails w)


/-! Reduction of every class to divisors on the finite plane boundary. -/
theorem planeIdeal (Y : Seat59.Fixed f) (p : PrimeSpectrum R) (P : R)
    (hp : p.asIdeal = Ideal.span {P}) :
    maximalIdeal (O (Y.G.base.ι p)) = Ideal.span {readAt Y p P} := by
  let j := Origin62.localEquiv Y.G.base.ι p
  have iden : j (readAt Y p P) = algebraMap R (Localization.AtPrime p.asIdeal) P :=
    Origin62.compat Y.G.base.ι p _ _
  change maximalIdeal (O (Y.G.base.ι p)) = Ideal.span {readAt Y p P}
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  swap
  · exact fun u => (unitAt Y p _).mp u (hp.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  intro t ht
  have m : j t ∈ maximalIdeal (Localization.AtPrime p.asIdeal) :=
    fun u => ht ((MulEquiv.isUnit_map j).mp u)
  have eq : maximalIdeal (Localization.AtPrime p.asIdeal) = Ideal.span {j (readAt Y p P)} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal,iden]
    exact (congrArg (Ideal.map (algebraMap R (Localization.AtPrime p.asIdeal)))
      hp).trans (by rw [Ideal.map_span,Set.image_singleton])
  rw [eq] at m
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp m
  have back := congrArg j.symm hq
  have a := (map_mul j.symm (j (readAt Y p P)) q)
  exact Ideal.mem_span_singleton.mpr ⟨j.symm q,(j.symm_apply_apply t).symm.trans
    (back.trans (a.trans (congrArg (· * j.symm q) (j.symm_apply_apply _))))⟩


def Boundary (A : Effective Y) : Prop :=
  ∀ D : Divisor Y, D.val ∈ Set.range Y.G.base.ι → A D = 0

theorem affinePrime (C : Divisor Y) (inside : C.val ∈ Set.range Y.G.base.ι) :
    ∃ P : R, P ≠ 0 ∧ ∀ D : Divisor Y, D.val ∈ Set.range Y.G.base.ι →
      ∃ a : O D.val, Ideal.span {a} = maximalIdeal (O D.val) ^ (unitCurve C) D ∧
        atG (Y := Y) D.val a = embed Y P := by
  obtain ⟨p,hp⟩ := inside
  change PrimeSpectrum R at p
  have lo (z : PrimeSpectrum R) (l : z.asIdeal ≤ p.asIdeal) (nz : z.asIdeal ≠ ⊥) :
      z = p := by
    have a := above Y l
    have b := above Y (p := ⊥) (q := z) bot_le
    have strict := lt_of_le_not_ge b (fun k => nz (congrArg PrimeSpectrum.asIdeal
      (Y.G.base.ι.isOpenEmbedding.injective
        ((Scheme.le_iff_specializes.mp k).antisymm (Scheme.le_iff_specializes.mp b)).eq)))
    have one : Order.coheight (Y.G.base.ι p) = 1 := by rw [hp];exact R27Intersection68.height C
    by_contra bad
    have lt := lt_of_le_not_ge a (fun k => bad (Y.G.base.ι.isOpenEmbedding.injective
      ((Scheme.le_iff_specializes.mp a).antisymm (Scheme.le_iff_specializes.mp k)).eq))
    have low := (add_le_add_left (Order.coheight_add_one_le strict) 1).trans
      (Order.coheight_add_one_le lt)
    rw [one] at low
    have hh : (0 : ℕ∞) + 1 + 1 ≤ 1 := (add_le_add_left (add_le_add_left zero_le 1) 1).trans low
    norm_num at hh
  have nb : p.asIdeal ≠ ⊥ := by
    intro h
    have z := planeIdeal Y p 0 (h.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm)
    rw [map_zero,Ideal.span_singleton_eq_bot.mpr rfl,hp] at z
    have := Extension.regularSurface Y C.val
    have := R27Intersection68.dvr C.property
    exact IsDiscreteValuationRing.not_isField (O C.val) (isField_iff_maximalIdeal_eq.mpr z)
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
  have sub : ∃ P : R, Prime P ∧ P ∈ p.asIdeal := by
    induction u using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => contradiction
    | h₂ _ unit => exact (p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hu unit)).elim
    | h₃ x r nx pr ih =>
      rcases p.isPrime.mem_or_mem hu with m|m
      · exact ⟨r,pr,m⟩
      exact ih m nx
  obtain ⟨P,ir,mem⟩ := sub
  let z : PrimeSpectrum R := ⟨Ideal.span {P},(Ideal.span_singleton_prime ir.ne_zero).mpr ir⟩
  have eq := lo z ((Ideal.span_singleton_le_iff_mem _).mpr mem)
    (mt Ideal.span_singleton_eq_bot.mp ir.ne_zero)
  have gen : p.asIdeal = Ideal.span {P} := congrArg PrimeSpectrum.asIdeal eq.symm
  refine ⟨P,ir.ne_zero,fun D hD => ?_⟩
  obtain ⟨q,hq⟩ := hD
  change PrimeSpectrum R at q
  have id : ∃ a : O (Y.G.base.ι q), Ideal.span {a} =
      maximalIdeal (O (Y.G.base.ι q)) ^ (unitCurve C) D ∧
      atG (Y := Y) (Y.G.base.ι q) a = embed Y P := by
    refine ⟨readAt Y q P,?_,affine Y _ _⟩
    by_cases same : D = C
    · have qp := Y.G.base.ι.isOpenEmbedding.injective (hq.trans
        ((congrArg Subtype.val same).trans hp.symm))
      rw [same,unitCurve,Finsupp.single_eq_same,pow_one]
      change q = p at qp
      subst q
      exact (planeIdeal Y p P gen).symm
    have notin : P ∉ q.asIdeal := by
      intro m
      have up := above Y (p := p) (q := q) (by
        rw [gen];exact (Ideal.span_singleton_le_iff_mem _).mpr m)
      rw [hp,hq] at up
      exact same (sameCurve D C up)
    rw [unitCurve,Finsupp.single_eq_of_ne same,pow_zero,Ideal.one_eq_top]
    exact Ideal.span_singleton_eq_top.mpr ((unitAt Y q P).mpr notin)
  rw [hq] at id
  exact id


theorem reduceBoundary (C : Divisor Y) :
    ∃ U V : Effective Y, Boundary U ∧ Boundary V ∧ Shift (unitCurve C + V) U := by
  by_cases h : C.val ∈ Set.range Y.G.base.ι
  swap
  · refine ⟨unitCurve C,0,fun D hd => ?_,fun _ _ => rfl,?_⟩
    · exact Finsupp.single_eq_of_ne (show D ≠ C from fun e => h (e ▸ hd))
    rw [add_zero]
    exact ⟨1,one_ne_zero,fun D => by
      obtain ⟨a,_,e⟩ := lineGenerator (unitCurve C) D.val
      rw [lineAt] at e
      exact ⟨a,a,e.symm,e.symm,by rw [one_mul]⟩⟩
  obtain ⟨P,np,aff⟩ := affinePrime C h
  obtain ⟨D,reg⟩ := bounded (embed Y P)
  obtain ⟨Z,s⟩ := zeros _ _ reg ((map_ne_zero_iff _ (embedInj Y)).mpr np)
  let off (i : Divisor Y) := i.val ∉ Set.range Y.G.base.ι
  have bd (A : Effective Y) : Boundary (A.filter off) :=
    fun i hi => Finsupp.filter_apply_neg _ _ (not_not.mpr hi)
  refine ⟨D.filter off,Z.filter off,bd _,bd _,_,s.1,fun i => ?_⟩
  by_cases hi : i.val ∈ Set.range Y.G.base.ι
  · obtain ⟨a,ha,eq⟩ := aff i hi
    rw [Finsupp.add_apply,bd Z i hi,bd D i hi,add_zero]
    exact ⟨a,1,ha,by simp,by rw [eq,map_one,mul_one]⟩
  have ne : i ≠ C := fun e => hi (e.symm ▸ h)
  rw [Finsupp.add_apply,unitCurve,Finsupp.single_eq_of_ne ne,zero_add,
    Finsupp.filter_apply_pos off Z hi,Finsupp.filter_apply_pos off D hi]
  exact s.2 i


theorem cancelShift {A B U : Effective Y} (s : Shift (A+U) (B+U)) : Shift A B := by
  obtain ⟨q,nq,hq⟩ := s
  refine ⟨q,nq,fun D => ?_⟩
  have := Extension.regularSurface Y D.val
  have := dvr D.property
  obtain ⟨a,_,ha⟩ := lineGenerator A D.val
  obtain ⟨b,_,hb⟩ := lineGenerator B D.val
  obtain ⟨t,nt,ht⟩ := lineGenerator U D.val
  rw [lineAt] at ha hb ht
  obtain ⟨v,w,hv,hw,eq⟩ := hq D
  rw [Finsupp.add_apply,pow_add,ha,ht,Ideal.span_singleton_mul_span_singleton] at hv
  rw [Finsupp.add_apply,pow_add,hb,ht,Ideal.span_singleton_mul_span_singleton] at hw
  obtain ⟨i,hi⟩ := Ideal.span_singleton_eq_span_singleton.mp hv.symm
  obtain ⟨j,hj⟩ := Ideal.span_singleton_eq_span_singleton.mp hw.symm
  refine ⟨a*i,b*j,?_,?_,?_⟩
  · exact (Ideal.span_singleton_eq_span_singleton.mpr (show Associated a (a*i) from ⟨i,rfl⟩).symm).trans ha.symm
  · exact (Ideal.span_singleton_eq_span_singleton.mpr (show Associated b (b*j) from ⟨j,rfl⟩).symm).trans hb.symm
  apply mul_right_cancel₀ ((map_ne_zero_iff _ (atGinj D.val)).mpr nt)
  rw [← map_mul,mul_assoc q,← map_mul,mul_right_comm a,mul_right_comm b,hi,hj,eq]

theorem composeShift {A B D : Effective Y} (s : Shift A B) (t : Shift B D) : Shift A D := by
  have h := shiftSum s t
  rw [add_comm B D] at h
  exact cancelShift h

theorem reverseShift {A B : Effective Y} (s : Shift A B) : Shift B A := by
  obtain ⟨q,nq,k⟩ := s
  refine ⟨q⁻¹,inv_ne_zero nq,fun D => ?_⟩
  obtain ⟨a,b,ha,hb,e⟩ := k D
  exact ⟨b,a,hb,ha,by rw [e,inv_mul_cancel_left₀ nq]⟩

/-- The shifts can instead be tested on integral differences supported
on the finite boundary. The shifts themselves are still by primes. -/
def BoundaryTest (Y : Seat59.Fixed f) : Prop :=
  ∃ T : Divisor Y, Simple T ∧ ∀ U V : Effective Y, Boundary U → Boundary V → ∀ N : ℕ,
    ∃ (E : Divisor Y) (m : ℕ), N < m ∧ Shift (U + unitCurve E) (V + m • unitCurve T)

theorem boundaryAmple (test : BoundaryTest Y) : AmpleTest Y := by
  obtain ⟨T,simple,test⟩ := test
  refine ⟨T,simple,fun C N => ?_⟩
  obtain ⟨U,V,u,v,s⟩ := reduceBoundary C
  obtain ⟨E,m,big,k⟩ := test U V u v N
  refine ⟨E,m,big,?_⟩
  have h := shiftAdd s (unitCurve E)
  rw [add_comm (unitCurve E) U] at h
  have t := composeShift h k
  rw [← add_assoc,add_comm (unitCurve E),add_comm V] at t
  exact cancelShift t

def BoundaryWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big → BoundaryTest Y

theorem projectionOfBoundary (tails : Tails) (w : BoundaryWork tails) : ProjectionWork tails := by
  apply projection
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb
  exact boundaryAmple (w s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb)


/-- Local parameter curve as in the inherited two-curve control. -/
theorem through (x : Y.G.X) (dim : ringKrullDim (O x) = 2) {u v : O x}
    (gen : maximalIdeal (O x) = Ideal.span {u,v}) :
    ∃ C : Divisor Y, x < C.val ∧ branch C x = Ideal.span {u} := by
  have := Extension.regularSurface Y x
  let z : PrimeSpectrum (O x) := ⟨_,Successor63.branch_prime dim gen⟩
  let y := Y.G.X.fromSpecStalk x z
  have np : ¬ z.asIdeal.IsMaximal := by
    intro mx
    have m : v ∈ z.asIdeal := by rw [eq_maximalIdeal mx,gen]; exact Ideal.subset_span (by simp)
    exact Successor63.not_power dim gen 1 (by rw [pow_one]; exact Ideal.mem_span_singleton.mp m)
  have lt : x < y := strictAbove x z np
  have hi : Order.coheight y ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le lt).trans (upper (Y := Y) x))
  have lo : Order.coheight y ≠ 0 := by
    intro zero
    let z₀ := (⊥ : PrimeSpectrum (O x))
    let y₀ := Y.G.X.fromSpecStalk x z₀
    have sp : y₀ ⤳ y := ((PrimeSpectrum.le_iff_specializes z₀ z).mp bot_le).map
      (Y.G.X.fromSpecStalk x).continuous
    have rev := (Order.coheight_eq_zero.mp zero) (Scheme.le_iff_specializes.mpr sp)
    have eq : z₀ = z := (Y.G.X.fromSpecStalk x).isEmbedding.injective
      (sp.antisymm (Scheme.le_iff_specializes.mp rev)).eq
    have bot : Ideal.span {u} = ⊥ := congrArg PrimeSpectrum.asIdeal eq.symm
    exact (Successor63.regular_pair dim gen).1 (Ideal.span_singleton_eq_bot.mp bot)
  let C : Divisor Y := ⟨y,(ringKrullDim_stalk_eq_coheight y).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) (hi.antisymm (Order.one_le_iff_ne_zero.mpr lo)))⟩
  refine ⟨C,lt,?_⟩
  rw [branch,dite_eq_left lt.le]
  have eq : (lifts C x lt.le).choose = z :=
    (Y.G.X.fromSpecStalk x).isEmbedding.injective (lifts C x lt.le).choose_spec
  exact congrArg PrimeSpectrum.asIdeal eq


theorem meetsSome (D : Divisor Y) : ∃ C, 0 < dot e (unitCurve C) (unitCurve D) := by
  obtain ⟨_,x,hx,_,cl,_⟩ := everyTest D
  have dim := R27Refine69.Closed.atClosed (initial Y) x cl
  obtain ⟨u,v,gen⟩ := parameters (Y := Y) x dim
  have := Extension.regularSurface Y x
  obtain ⟨C,hC,gC⟩ := through (Y := Y) x dim gen
  obtain ⟨B,hB,gB⟩ := through (Y := Y) x dim (gen.trans Ideal.span_pair_comm)
  have ne : C ≠ B := by
    rintro rfl
    exact Successor63.not_power dim gen 1 (by
      rw [pow_one]
      exact Ideal.span_singleton_le_span_singleton.mp (gB.symm.trans gC).le)
  obtain ⟨L,hl,n⟩ : ∃ L : Divisor Y, x ≤ L.val ∧ L ≠ D := by
    by_cases n : C = D
    · exact ⟨B,hB.le,n ▸ ne.symm⟩
    exact ⟨C,hC.le,n⟩
  exact ⟨L,by simpa [unitCurve,dot,entry,n] using meetPos L D x n hl hx⟩

theorem required (he : Balanced e) {T : Divisor Y} (pos : 0 < e T)
    (all : Complements e T) (D : Divisor Y) : 0 < dot e (unitCurve D) (unitCurve T) := by
  apply lt_of_le_of_ne (nonnegative T pos.le _)
  intro eq
  obtain ⟨C,m⟩ := meetsSome (e := e) D
  exact contracted he ((R27Intersection68.symm e (unitCurve T) (unitCurve D)).trans eq.symm) m all

/-- The entire boundary, not just its strict transform, is the support of
the infinity member of the line system. -/
theorem infinityMember (past : Chain origin (see Y.G)) (c : ℚ) (hc : good Y c) :
    ∃ A : Effective Y, Boundary A ∧ Shift A (unitCurve (axis Y c)) ∧
      ∀ D : Divisor Y, D.val ∉ Set.range Y.G.base.ι → A D ≠ 0 := by
  obtain ⟨_,_,A,_,ma,_,sa,_⟩ := pairSections c hc
  refine ⟨A,fun D h => ?_,⟨_,sa⟩,fun D h zero => ?_⟩
  · have top : lineIdeal A D.val = ⊤ := by
      apply inverseOpen sa ma
      obtain ⟨p,hp⟩ := h
      rw [inv_inv,← hp]
      exact ⟨_,affine Y p _⟩
    rw [lineAt] at top
    by_contra n
    exact (maximalIdeal.isMaximal _).ne_top
      (top_unique (top ▸ Ideal.pow_le_self n : (⊤ : Ideal (O D.val)) ≤ _))
  let T := axis Y c
  let q := embed Y (line c)
  let l := atG (Y := Y) D.val
  have nq : q ≠ 0 := (map_ne_zero_iff _ (embedInj Y)).mpr (lineNe c)
  have ne : D ≠ T := fun k => h (k.symm ▸ (show T.val ∈ Set.range Y.G.base.ι from ⟨point c,rfl⟩))
  obtain ⟨i,j,hi,hj,eq⟩ := sa.2 D
  rw [zero,pow_zero,Ideal.one_eq_top] at hi
  rw [unitCurve,Finsupp.single_eq_of_ne ne,pow_zero,Ideal.one_eq_top] at hj
  obtain ⟨z,hz⟩ := (Ideal.span_singleton_eq_top.mp hi).exists_right_inv
  have e : l (j*z) = q := by
    apply mul_left_cancel₀ (inv_ne_zero nq)
    rw [inv_mul_cancel₀ nq,map_mul,← mul_assoc,← eq,← map_mul,hz,map_one]
  obtain ⟨y,hy⟩ := (hc D h).2
  have by1 : l (y*(j*z)) = xy Y 1 := by rw [map_mul,hy,e,div_mul_cancel₀ _ nq]
  have ratc : l (ratAt Y D.val c) = embed Y (C c) :=
    DFunLike.congr_fun (RingHom.ext_rat (l.comp (ratAt Y D.val))
      ((embed Y).toRingHom.comp MvPolynomial.C)) c
  have by0 : l (j*z - ratAt Y D.val c * (y*(j*z))) = xy Y 0 := by
    rw [map_sub,map_mul l (ratAt Y D.val c),ratc,by1,e]
    simp [q,line,xy]
  obtain ⟨w,a,b,ha,hb,u,nw⟩ := atInfinity past D.val h
  have non (r t : O D.val) (p : FF Y) (hr : l r = p) (ht : l t = p*l w) : ¬ IsUnit t := by
    have z : t = r*w := atGinj D.val (ht.trans ((congrArg (· * l w) hr.symm).trans
      (map_mul l _ _).symm))
    rw [z]
    exact fun h => nw (isUnit_of_mul_isUnit_right h)
  exact u.elim (non _ _ _ by0 ha) (non _ _ _ by1 hb)

def OneBoundary (Y : Seat59.Fixed f) : Prop :=
  ∃ D : Divisor Y, ∀ B : Divisor Y, B.val ∉ Set.range Y.G.base.ι → B = D

theorem necessary (he : Balanced e) (past : Chain origin (see Y.G)) (c : ℚ) (hc : good Y c)
    (all : Complements e (axis Y c)) : OneBoundary Y := by
  let T := axis Y c
  have one : e T = 1 := squareOne he past c hc
  obtain ⟨A,_,s,sup⟩ := infinityMember past c hc
  have deg : dot e A (unitCurve T) = 1 := (invariant he s _).trans
    (by simpa [unitCurve,dot,entry,T] using one)
  have nz : A ≠ 0 := fun h => by simp [h] at deg
  obtain ⟨D,hd⟩ := Finsupp.support_nonempty_iff.mpr nz
  have nd := Finsupp.mem_support_iff.mp hd
  let U := A - unitCurve D
  have eq : unitCurve D + U = A := addPrime _ _ nd
  refine ⟨D,fun B out => ?_⟩
  by_contra ne
  have nb : U B ≠ 0 := by
    have k := sup B out
    rw [← eq,Finsupp.add_apply,unitCurve,Finsupp.single_eq_of_ne ne,zero_add] at k
    exact k
  have eb := addPrime U B nb
  rw [← eq,← eb,map_add,map_add,AddMonoidHom.add_apply,AddMonoidHom.add_apply] at deg
  have pos : 0 < e T := by omega
  have d := required he pos all D
  have b := required he pos all B
  have nn := nonnegative T pos.le (U - unitCurve B)
  omega


theorem onBoundary {D : Divisor Y}
    (single : ∀ B : Divisor Y, B.val ∉ Set.range Y.G.base.ι → B = D)
    {A : Effective Y} (bd : Boundary A) : A = A D • unitCurve D := by
  ext B
  by_cases h : B = D
  · subst B
    simp [unitCurve]
  have m : B.val ∈ Set.range Y.G.base.ι := not_not.mp (mt (single B) h)
  simp [bd B m,unitCurve,h]

theorem singleShifts (he : Balanced e) (past : Chain origin (see Y.G))
    (c : ℚ) (hc : good Y c) (single : OneBoundary Y) (C : Divisor Y) :
    ∃ m : ℕ, Shift (unitCurve C) (m • unitCurve (axis Y c)) := by
  let T := axis Y c
  obtain ⟨D,hD⟩ := single
  have one : e T = 1 := squareOne he past c hc
  have sq : dot e (unitCurve T) (unitCurve T) = 1 := by simpa [unitCurve,dot,entry] using one
  have pos : 0 < e T := by omega
  obtain ⟨A,bd,s,_⟩ := infinityMember past c hc
  have h : dot e A (unitCurve T) = 1 := (invariant he s _).trans sq
  have ad := onBoundary hD bd
  have n : A D = 1 := by
    let a := A D
    have eq : (a : ℤ) * dot e (unitCurve D) (unitCurve T) = 1 := by
      rw [ad,map_nsmul,AddMonoidHom.smul_apply,nsmul_eq_mul] at h
      exact h
    have b := nonnegative T pos.le (unitCurve D)
    have ap : 0 < (a : ℤ) := by
      by_contra! l
      linarith [mul_nonpos_of_nonpos_of_nonneg l b]
    have dp : 0 < dot e (unitCurve D) (unitCurve T) := by
      by_contra! l
      linarith [mul_nonpos_of_nonneg_of_nonpos ap.le l]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ dot e (unitCurve D) (unitCurve T) by omega) ap.le
    change a = 1
    omega
  rw [n,one_smul] at ad
  rw [ad] at s
  obtain ⟨U,V,u,v,sh⟩ := reduceBoundary C
  rw [onBoundary hD u,onBoundary hD v] at sh
  have t := composeShift (shiftAdd (reverseShift (shiftPower s (V D))) (unitCurve C))
    (composeShift sh (shiftPower s (U D)))
  have eq := invariant he t T
  change Shift (unitCurve C + V D • unitCurve T) (U D • unitCurve T) at t
  change dot e (unitCurve C + V D • unitCurve T) (unitCurve T) =
    dot e (U D • unitCurve T) (unitCurve T) at eq
  simp only [map_add,AddMonoidHom.add_apply,map_nsmul,AddMonoidHom.smul_apply,nsmul_eq_mul,
    sq,mul_one] at eq
  have le : V D ≤ U D := by have := nonnegative T pos.le (unitCurve C);omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
  rw [hm,add_comm (V D) m,add_smul] at t
  exact ⟨m,cancelShift t⟩

/-- Sharp criterion for the line, with the very same positive prime usable
as the complement of every curve in the one-boundary case. -/
theorem axisCriterion (he : Balanced e) (past : Chain origin (see Y.G)) (c : ℚ)
    (hc : good Y c) : Complements e (axis Y c) ↔ OneBoundary Y := by
  refine ⟨necessary he past c hc,fun single C => ?_⟩
  obtain ⟨m,s⟩ := singleShifts he past c hc single C
  refine ⟨axis Y c,m+1,by rw [squareOne he past c hc];decide,?_⟩
  rw [succ_nsmul,add_comm (unitCurve C),add_comm (m • unitCurve (axis Y c))]
  exact shiftAdd s _

theorem singleProjection (he : Balanced e) (past : Chain origin (see Y.G))
    (single : OneBoundary Y) : Projection e := by
  obtain ⟨c,hc⟩ := direction past
  have one := squareOne he past c hc
  exact ⟨axis Y c,1,0,by omega,by simpa using one,oneFrame c hc,
    (axisCriterion he past c hc).mpr single⟩

def SingleWork (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big → OneBoundary Y

theorem projectionOfSingle (tails : Tails) (w : SingleWork tails) : ProjectionWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb e he
  exact singleProjection he (R27Refine69.Paths.oldTrace z.valid)
    (w s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb)


/-- The sole remaining construction on the multi-boundary branch can be
posed entirely in terms of members and integral shifts. -/
def Remaining (tails : Tails) : Prop :=
  Work tails fun _ _ _ Y _ => ¬Composed Y → RigidPole Y → ¬Y.big →
    ¬ OneBoundary Y → BoundaryTest Y

theorem reduce (tails : Tails) (h : Remaining tails) : ProjectionWork tails := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb e he
  have past := R27Refine69.Paths.oldTrace z.valid
  by_cases b : OneBoundary z.fixed
  · exact singleProjection he past b
  exact testProjection he past (boundaryAmple
    (h s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb b))

end R27Projection71
end
