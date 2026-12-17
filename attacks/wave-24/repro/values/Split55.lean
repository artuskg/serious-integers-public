import R27

noncomputable section
namespace Split55
open Polynomial Polynomial.Bivariate Filter
open PolynomialValues.Arithmetic.Deduction.BinaryValues

abbrev Bi := ℚ[X][Y]

theorem eliminate (F H : Bi) (h : H ≠ 0) :
    ∃ P : Bi, P ≠ 0 ∧ H ∣ P.comp F := by
  have alg : IsAlgebraic ℚ[X] (AdjoinRoot.mk H F) := by
    induction F using Polynomial.induction_on' with
    | add p q a b => rw [map_add]; exact a.add b
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,
        ← AdjoinRoot.algebraMap_eq]
      exact (isAlgebraic_algebraMap a).mul ((AdjoinRoot.isAlgebraic_root h).pow i)
  obtain ⟨P,hP,hv⟩ := alg
  refine ⟨P,hP,AdjoinRoot.mk_eq_zero.mp ?_⟩
  rw [← AdjoinRoot.aeval_eq,aeval_comp,AdjoinRoot.aeval_eq]
  exact hv

theorem evBinary (F : BinaryPolynomial) (x y : ℚ) :
    evalEval x y ((equivMvPolynomial ℚ).symm F) = evaluation F (x,y) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [evaluation,evalEval]
  | add p q a b => rw [map_add,evalEval_add,a,b]; exact MvPolynomial.eval_add.symm
  | mul_X p i a =>
    rw [map_mul,evalEval_mul,a]
    fin_cases i <;> simp [evaluation,evalEval]

theorem evSwap (x y : ℚ) (P : Bi) : evalEval x y (swap P) = evalEval y x P := by
  induction P using Polynomial.induction_on' with
  | add p q a b => rw [map_add,evalEval_add,a,b,evalEval_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,swap_Y,evalEval_mul,evalEval_mul,
      evalEval_pow,evalEval_pow,evalEval_X,evalEval_C,eval_X,evalEval_C]
    congr 1
    induction a using Polynomial.induction_on' with
    | add p q a b => rw [map_add,map_add,evalEval_add,a,b,eval_add]
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,swap_C_C,swap_X,
        evalEval_mul,evalEval_pow,evalEval_X,evalEval_C,eval_C,eval_mul,eval_C,eval_pow,eval_X]

theorem evComp (x y : ℚ) (P Q : Bi) :
    evalEval x y (P.comp Q) = evalEval x (evalEval x y Q) P := by
  induction P using Polynomial.induction_on' with
  | add p q a b => rw [add_comp,evalEval_add,a,b,evalEval_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,pow_comp,C_comp,X_comp,
      evalEval_mul,evalEval_pow,evalEval_C,evalEval_mul,evalEval_pow,evalEval_X,evalEval_C]

theorem projection (F H : Bi) (h : H ≠ 0) (r e : ℕ) (he : 0 < e) :
    ∃ P : Bi, P ≠ 0 ∧ ∀ x y n : ℚ, evalEval x y H = 0 →
      evalEval x y F = r + n^e → evalEval n x P = 0 := by
  obtain ⟨P,hP,W,hW⟩ := eliminate F H h
  let B : Bi := C (C (r:ℚ)) + Y^e
  have hb : B.natDegree = e := by
    rw [show B = _ from rfl,natDegree_add_eq_right_of_natDegree_lt,natDegree_X_pow]
    simpa only [natDegree_C,natDegree_X_pow] using he
  refine ⟨swap (P.comp B),?_,?_⟩
  · rw [EmbeddingLike.map_ne_zero_iff]
    intro heq
    have hd := congrArg natDegree heq
    rw [natDegree_comp,hb,natDegree_zero] at hd
    have hp := eq_C_of_natDegree_eq_zero ((Nat.mul_eq_zero.mp hd).resolve_right he.ne')
    rw [hp,C_comp,← hp] at heq
    exact hP heq
  intro x y n hH hF
  have hb' : evalEval x n B = evalEval x y F := by
    rw [hF]; simp [B,evalEval]
  rw [evSwap,evComp,hb',← evComp,hW,evalEval_mul,hH,zero_mul]

theorem bothProjections (F H : BinaryPolynomial) (h : H ≠ 0) (r e : ℕ) (he : 0 < e) :
    ∃ P Q : Bi, P ≠ 0 ∧ Q ≠ 0 ∧ ∀ (n : ℕ) (z : ℤ × ℤ),
      integerEvaluation H z = 0 → integerEvaluation F z = r + (n:ℚ)^e →
        evalEval (n:ℚ) z.1 P = 0 ∧ evalEval (n:ℚ) z.2 Q = 0 := by
  let d := (equivMvPolynomial ℚ).symm
  have hd : d H ≠ 0 := (map_ne_zero_iff d d.injective).mpr h
  obtain ⟨P,hP,hx⟩ := projection (d F) (d H) hd r e he
  obtain ⟨Q,hQ,hy⟩ := projection (swap (d F)) (swap (d H))
    ((map_ne_zero_iff _ swap.injective).mpr hd) r e he
  refine ⟨P,Q,hP,hQ,fun n z hH hF => ?_⟩
  have ea : evalEval (z.1:ℚ) z.2 (d H) = 0 := (evBinary ..).trans hH
  have eb : evalEval (z.1:ℚ) z.2 (d F) = r + (n:ℚ)^e := (evBinary ..).trans hF
  exact ⟨hx _ _ _ ea eb,hy _ _ _ ((evSwap ..).trans ea) ((evSwap ..).trans eb)⟩


open Set Topology
set_option maxHeartbeats 1800000

abbrev RB := ℝ[X][X]
abbrev Fn := ℝ → ℝ
abbrev Tail := Germ (atTop : Filter ℝ) ℝ
def atY (P : RB) (x y : ℝ) : ℝ := eval₂ (evalRingHom x) y P
def along (P : RB) (f : Fn) : Fn := fun x => atY P x (f x)
def tau : ℝ[X] →+* Tail := (Germ.coeRingHom atTop).comp
  (RingHom.pi (f := fun _ : ℝ => ℝ) evalRingHom)
local instance : Algebra ℝ[X] Tail := tau.toAlgebra

theorem evaluateGerm (P : RB) (f : Fn) :
    aeval (f : Tail) P = (along P f : Tail) := by
  induction P using Polynomial.induction_on' with
  | add p q a b =>
    rw [map_add,a,b,← Germ.coe_add]
    apply congrArg (fun g : Fn => (g : Tail))
    ext x
    simp [along,atY]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    change (↑(fun x : ℝ => a.eval x) : Tail) * (f : Tail)^i = _
    rw [← Germ.coe_pow,← Germ.coe_mul]
    apply congrArg (fun g : Fn => (g : Tail))
    ext x
    simp [along,atY]

structure Sheet (f : Fn) : Prop where
  alg : IsAlgebraic ℝ[X] (f : Tail)
  ct : ∀ᶠ x in atTop, ContinuousAt f x

theorem definedBy (P : RB) (f : Fn) :
    aeval (f : Tail) P = 0 ↔ ∀ᶠ x in atTop, atY P x (f x) = 0 := by
  rw [evaluateGerm,← Germ.coe_zero,Germ.coe_eq]
  rfl

theorem contEval (P : RB) {x : ℝ} {f : Fn} (h : ContinuousAt f x) :
    ContinuousAt (along P f) x := by
  induction P using Polynomial.induction_on' with
  | add p q a b => unfold along at *; simp only [atY,eval₂_add] at *; exact a.add b
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial]
    unfold along; simp only [atY,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
    exact (a.hasDerivAt x).continuousAt.mul (h.pow i)

theorem polySheet (P : ℝ[X]) : Sheet (fun x => P.eval x) :=
  ⟨isAlgebraic_algebraMap (R := ℝ[X]) (A := Tail) P,
    Eventually.of_forall fun x => (P.hasDerivAt x).continuousAt⟩

variable {f g : Fn}
theorem Sheet.sub (a : Sheet f) (b : Sheet g) : Sheet (fun x => f x - g x) :=
  ⟨a.alg.sub b.alg,(a.ct.and b.ct).mono fun _ h => h.1.sub h.2⟩

theorem Sheet.applyPoly (a : Sheet f) (P : RB) : Sheet (along P f) := by
  refine ⟨?_,a.ct.mono fun _ h => contEval _ h⟩
  rw [← evaluateGerm]
  induction P using Polynomial.induction_on' with
  | add p q h k => rw [map_add]; exact h.add k
  | monomial i u =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    exact (isAlgebraic_algebraMap u).mul (a.alg.pow i)

theorem Sheet.ratio (a : Sheet f) (b : Sheet g) (h : ∀ᶠ x in atTop, g x ≠ 0) :
    Sheet (fun x => f x / g x) := by
  have unit : IsUnit (g : Tail) := by
    have inv : (g : Tail) * ((fun x => (g x)⁻¹) : Tail) = 1 := by
      rw [← Germ.coe_mul,← Germ.coe_one,Germ.coe_eq]
      exact h.mono fun _ hx => mul_inv_cancel₀ hx
    exact ⟨⟨_,_,inv,(mul_comm ..).trans inv⟩,rfl⟩
  refine ⟨IsAlgebraic.of_mul unit.mem_nonZeroDivisors b.alg ?_,?_⟩
  · have eq : (g : Tail) * ((fun x => f x / g x) : Tail) = (f : Tail) := by
      rw [← Germ.coe_mul,Germ.coe_eq]
      exact h.mono fun _ hx => mul_div_cancel₀ _ hx
    rw [eq]
    exact a.alg
  · filter_upwards [a.ct,b.ct,h] with x ha hb hx
    exact ha.div hb hx

theorem lowCoeff {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c ≤ |p.eval x| := by
  by_cases h : p.natDegree = 0
  · have hh := eq_C_of_natDegree_eq_zero h
    have hn : p.coeff 0 ≠ 0 := fun e => hp (by rw [hh,e,map_zero])
    exact ⟨_,abs_pos.mpr hn,Eventually.of_forall fun x => by conv_rhs => rw [hh,eval_C]⟩
  have lim := p.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h))
    (z := fun x : ℝ => x) tendsto_norm_atTop_atTop
  exact ⟨1,one_pos,by simpa [Real.norm_eq_abs] using lim.eventually (eventually_ge_atTop 1)⟩

theorem stays {p : ℝ[X]} (hp : p ≠ 0) : ∀ᶠ x : ℝ in atTop, p.eval x ≠ 0 := by
  obtain ⟨_,hc,h⟩ := lowCoeff hp
  exact h.mono fun _ h' => abs_pos.mp (hc.trans_le h')

theorem Sheet.stable (a : Sheet f) (R : ℝ → Prop)
    (loc : ∀ x : ℝ, x ≠ 0 → ∀ᶠ y in 𝓝 x, R x ↔ R y) :
    (∀ᶠ x in atTop, R (f x)) ∨ (∀ᶠ x in atTop, ¬R (f x)) := by
  obtain ⟨P,hp,hf⟩ := a.alg
  obtain ⟨Q,e,hq⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero,sub_zero,X_dvd_iff] at e hq
  have dich : ∀ᶠ x in atTop, f x = 0 ∨ along Q f x = 0 := by
    filter_upwards [(definedBy P f).mp hf] with x h
    rw [e,atY,eval₂_mul,eval₂_pow,eval₂_X,mul_eq_zero] at h
    exact h.imp_left (fun h' => by_contra fun hne => pow_ne_zero _ hne h')
  obtain ⟨T,ht⟩ := eventually_atTop.mp ((a.ct.and (stays hq)).and dich)
  have same (x y : ℝ) (hx : T ≤ x) (hy : T ≤ y) : R (f x) ↔ R (f y) := by
    refine isPreconnected_Ici.induction₂ (fun x y => R (f x) ↔ R (f y)) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy
    intro t h
    obtain ⟨⟨hc,hn⟩,_⟩ := ht t h
    by_cases hz : f t = 0
    · have hne : along Q f t ≠ 0 := by
        unfold along atY; rw [hz,eval₂_at_zero]; exact hn
      filter_upwards [((contEval Q hc).eventually_ne hne).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with u hu hu'
      rw [(ht u hu').2.resolve_right hu,hz]
    exact (hc.eventually (loc _ hz)).filter_mono nhdsWithin_le_nhds
  by_cases h : R (f T)
  · exact Or.inl (eventually_atTop.mpr ⟨T,fun x hx => (same T x le_rfl hx).mp h⟩)
  exact Or.inr (eventually_atTop.mpr ⟨T,fun x hx => mt (same T x le_rfl hx).mpr h⟩)

theorem Sheet.zero (a : Sheet f) : (∀ᶠ x in atTop, f x = 0) ∨ (∀ᶠ x in atTop, f x ≠ 0) := by
  refine a.stable (· = 0) fun x hx => ?_
  filter_upwards [continuousAt_id.eventually_ne hx] with y hy
  exact iff_of_false hx hy

theorem Sheet.lt (a : Sheet f) (b : Sheet g) :
    (∀ᶠ x in atTop, f x < g x) ∨ (∀ᶠ x in atTop, ¬f x < g x) := by
  suffices h : (∀ᶠ x in atTop, f x - g x < 0) ∨ (∀ᶠ x in atTop, ¬ f x - g x < 0) by
    simpa only [sub_neg] using h
  refine (a.sub b).stable (· < 0) fun x hx => ?_
  rcases hx.lt_or_gt with h|h
  · exact (gt_mem_nhds h : ∀ᶠ y in 𝓝 x, y < 0).mono fun _ hy => iff_of_true h hy
  · exact (lt_mem_nhds h : ∀ᶠ y in 𝓝 x, 0 < y).mono fun _ hy => iff_of_false h.not_gt hy.not_gt

theorem sliceY (P : RB) (x y : ℝ) : atY P x y = (P.eval (C y)).eval x := by
  induction P using Polynomial.induction_on' with
  | add p q a b => unfold atY at *; rw [eval₂_add,a,b,eval_add,eval_add]
  | monomial i u =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [atY]

theorem horiz (P : RB) : ∃ W : RB, ∀ y : ℝ, W.eval (C y) = derivative (P.eval (C y)) := by
  induction P using Polynomial.induction_on' with
  | add p q a b =>
    obtain ⟨A,hA⟩ := a
    obtain ⟨B,hB⟩ := b
    exact ⟨A+B,fun y => by rw [eval_add,hA,hB,eval_add,map_add]⟩
  | monomial i u =>
    refine ⟨C (derivative u) * X^i,fun y => ?_⟩
    rw [← C_mul_X_pow_eq_monomial]
    simp [← map_pow]

theorem simpleDeriv (P W : RB) (hw : ∀ y : ℝ, W.eval (C y) = derivative (P.eval (C y)))
    {x : ℝ} (h : ∀ᶠ t in 𝓝 x, along P f t = 0) (hc : ContinuousAt f x)
    (hn : along (derivative P) f x ≠ 0) :
    HasDerivAt f ((0 - along W f x) / along (derivative P) f x) x := by
  let u := C (f x)
  let p := P.eval u
  have dvd : X - C u ∣ P - C p := dvd_iff_isRoot.mpr (by simp [IsRoot,p])
  obtain ⟨Q,hQ⟩ := dvd
  have de := congrArg (Polynomial.eval u) (congrArg derivative hQ)
  simp only [map_sub,derivative_C,sub_zero,derivative_mul,derivative_X,eval_add,eval_mul,
    one_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at de
  have eq : along (derivative P) f x = along Q f x := by
    unfold along
    rw [sliceY,sliceY]
    exact congrArg (Polynomial.eval x) de
  rw [eq] at hn ⊢
  have wd : along W f x = (derivative p).eval x := by
    unfold along; rw [sliceY,hw]
  rw [wd]
  have px : p.eval x = 0 := (sliceY P x (f x)).symm.trans h.self_of_nhds
  have t := (contEval Q hc).continuousWithinAt (s := {x}ᶜ)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((tendsto_const_nhds (x := (0:ℝ)) |>.sub (p.hasDerivAt x).tendsto_slope).div t hn).congr'
  filter_upwards [(contEval Q hc |>.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
    h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy' ne
  have d := congrArg (fun A => atY A y (f y)) hQ
  change atY P y (f y) = 0 at hy'
  change y ≠ x at ne
  change atY _ _ _ = atY _ _ _ at d
  rw [atY,eval₂_sub,eval₂_C,atY,eval₂_mul,eval₂_sub,eval₂_X,eval₂_C] at d
  change atY P y (f y) - p.eval y = (f y - (C (f x)).eval y) * along Q f y at d
  rw [hy',eval_C] at d
  simp only [Pi.div_apply,slope_def_field,px,sub_zero]
  field_simp [sub_ne_zero.mpr ne,hy]
  linarith

theorem Sheet.smooth (a : Sheet f) :
    Sheet (deriv f) ∧ ∀ᶠ x in atTop, HasDerivAt f (deriv f x) x := by
  classical
  have ex : ∃ n, ∃ P : RB, P ≠ 0 ∧ aeval (f : Tail) P = 0 ∧ P.natDegree = n := by
    obtain ⟨P,h,h'⟩ := a.alg
    exact ⟨_,_,h,h',rfl⟩
  obtain ⟨P,hP,ha,hd⟩ := Nat.find_spec ex
  have h0 : P.natDegree ≠ 0 := by
    intro h
    have hp := eq_C_of_natDegree_eq_zero h
    have hn : P.coeff 0 ≠ 0 := fun e => hP (by rw [hp,e,map_zero])
    obtain ⟨x,hx,hy⟩ := (((definedBy P f).mp ha).and (stays hn)).exists
    rw [hp,atY,eval₂_C] at hx
    exact hy hx
  have hD : ∀ᶠ x in atTop, along (derivative P) f x ≠ 0 := by
    refine (a.applyPoly _).zero.resolve_left fun bad => ?_
    have m := Nat.find_min' ex ⟨derivative P,derivative_ne_zero.mpr h0,
      (definedBy _ _).mpr bad,rfl⟩
    exact (natDegree_derivative_lt h0).not_ge (hd ▸ m)
  obtain ⟨W,hw⟩ := horiz P
  let u : Fn := fun x => (0 - along W f x) / along (derivative P) f x
  have k : ∀ᶠ x in atTop, HasDerivAt f (u x) x := by
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((definedBy P f).mp ha)
    filter_upwards [a.ct,hD,eventually_gt_atTop T] with x hc hn hx
    exact simpleDeriv P W hw ((le_mem_nhds hx : ∀ᶠ t in 𝓝 x, T ≤ t).mono fun t ht => hT t ht) hc hn
  have e : deriv f =ᶠ[atTop] u := k.mono fun _ h => h.deriv
  have s : Sheet u := ((show Sheet (fun _ => (0:ℝ)) by simpa using polySheet 0).sub
    (a.applyPoly W)).ratio (a.applyPoly _) hD
  refine ⟨⟨?_,?_⟩,k.mono fun _ h => h.deriv ▸ h⟩
  · rw [Germ.coe_eq.mpr e]; exact s.alg
  · obtain ⟨T,hT⟩ := eventually_atTop.mp e
    filter_upwards [s.ct,eventually_gt_atTop T] with x hx ht
    exact hx.congr ((le_mem_nhds ht : ∀ᶠ y in 𝓝 x, T ≤ y).mono fun y hy => (hT y hy).symm)

theorem grows {P : RB} (hp : P ≠ 0) :
    ∃ D : ℕ, ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, atY P x y = 0 → |y| < x^D := by
  let S := Finset.range P.natDegree
  let d := S.sup (fun i => (P.coeff i).natDegree) + 1
  obtain ⟨c,hc,h⟩ := lowCoeff (leadingCoeff_ne_zero.mpr hp)
  have upper : ∀ᶠ x : ℝ in atTop, ∀ i ∈ S, |(P.coeff i).eval x| ≤ c*x^d := by
    refine (eventually_all_finset S).mpr fun i hi => ?_
    have hd : (P.coeff i).degree < ((X:ℝ[X])^d).degree := by
      apply degree_lt_degree
      rw [natDegree_X_pow]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (P.coeff j).natDegree) hi)
    have lim : Tendsto (fun x : ℝ => x) atTop (Bornology.cobounded ℝ) :=
      tendsto_norm_atTop_iff_cobounded.mp tendsto_norm_atTop_atTop
    filter_upwards [lim.eventually ((isLittleO_cobounded_of_degree_lt hd).bound hc),
      eventually_ge_atTop (0:ℝ)] with x hx h0
    simpa only [Real.norm_eq_abs,eval_pow,eval_X,abs_of_nonneg (pow_nonneg h0 d)] using hx
  refine ⟨d+1,?_⟩
  filter_upwards [upper,h,eventually_ge_atTop (2:ℝ)] with x hx hl h2
  have hx0 : 0 < x := by linarith
  have ln : evalRingHom x P.leadingCoeff ≠ 0 := abs_pos.mp (hc.trans_le hl)
  let p := P.map (evalRingHom x)
  have ld : p.leadingCoeff = P.leadingCoeff.eval x := leadingCoeff_map_of_leadingCoeff_ne_zero _ ln
  have pn : p ≠ 0 := leadingCoeff_ne_zero.mp (ld ▸ ln)
  have ub : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤
      (NNReal.mk (c*x^d) (by positivity)) := by
    apply Finset.sup_le_iff.mpr
    intro i hi
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm,Real.norm_eq_abs,NNReal.coe_mk]
    unfold p
    rw [coeff_map]
    exact hx i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le natDegree_map_le))
  intro y hy
  rw [atY,eval₂_eq_eval_map] at hy
  have root : p.IsRoot y := hy
  have r := NNReal.coe_lt_coe.mpr (root.norm_lt_cauchyBound pn)
  rw [coe_nnnorm,Real.norm_eq_abs,cauchyBound,NNReal.coe_add,NNReal.coe_one,NNReal.coe_div,
    coe_nnnorm,Real.norm_eq_abs,ld] at r
  apply r.trans_le
  have k := NNReal.coe_le_coe.mpr ub
  rw [NNReal.coe_mk] at k
  have hd : 1 ≤ x^d := one_le_pow₀ (by linarith)
  calc
    _ ≤ x^d + 1 := add_le_add_left ((div_le_iff₀ (hc.trans_le hl)).mpr
      (k.trans (by nlinarith))) _
    _ ≤ x^(d+1) := by rw [pow_succ x d]; nlinarith

theorem Sheet.mul (a : Sheet f) (b : Sheet g) : Sheet (fun x => f x * g x) :=
  ⟨a.alg.mul b.alg,(a.ct.and b.ct).mono fun _ h => h.1.mul h.2⟩

theorem yDeriv (P : RB) (x y : ℝ) :
    HasDerivAt (atY P x) (atY (derivative P) x y) y := by
  simp only [show atY P x = (fun y => eval y (P.map (evalRingHom x))) from
    funext (fun _ => eval₂_eq_eval_map _),atY,eval₂_eq_eval_map,← derivative_map]
  exact Polynomial.hasDerivAt _ _

theorem yCont (P : RB) (x : ℝ) : Continuous (atY P x) :=
  continuous_iff_continuousAt.mpr fun _ => (yDeriv P x _).continuousAt

theorem regularGap {P : RB} {x a b : ℝ}
    (h : ∀ y ∈ Ioo a b, atY (derivative P) x y ≠ 0) : InjOn (atY P x) (Icc a b) := by
  have neq (u v : ℝ) (ha : a ≤ u) (hb : v ≤ b) (hu : u < v) (he : atY P x u = atY P x v) :
      False := by
    obtain ⟨c,hc,hz⟩ := exists_hasDerivAt_eq_zero (f' := atY (derivative P) x) hu
      (yCont P x).continuousOn he (fun t _ => yDeriv P x t)
    exact h c ⟨ha.trans_lt hc.1,hc.2.trans_le hb⟩ hz
  intro u hu v hv e
  exact le_antisymm (le_of_not_gt fun l => neq _ _ hv.1 hu.2 l e.symm)
    (le_of_not_gt fun l => neq _ _ hu.1 hv.2 l e)

theorem crosses {P : RB} {x a b z : ℝ} (hz : z ∈ Ioo a b) (he : atY P x z = 0)
    (h : InjOn (atY P x) (Icc a b)) : atY P x a * atY P x b < 0 := by
  have ab := hz.1.trans hz.2
  have hz' := Ioo_subset_Icc_self hz
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' ab.le (yCont P x).continuousOn h with u|u
  · have ha := u (left_mem_Icc.mpr ab.le) hz' hz.1
    have hb := u hz' (right_mem_Icc.mpr ab.le) hz.2
    rw [he] at ha hb
    exact mul_neg_of_neg_of_pos ha hb
  · have ha := u (left_mem_Icc.mpr ab.le) hz' hz.1
    have hb := u hz' (right_mem_Icc.mpr ab.le) hz.2
    rw [he] at ha hb
    exact mul_neg_of_pos_of_neg ha hb

theorem findRoot {P : RB} {x a b : ℝ} (h : a < b) (hc : atY P x a * atY P x b < 0) :
    ∃ z ∈ Ioo a b, atY P x z = 0 := by
  rcases mul_neg_iff.mp hc with k|k
  · exact intermediate_value_Ioo' h.le (yCont P x).continuousOn ⟨k.2,k.1⟩
  · exact intermediate_value_Ioo h.le (yCont P x).continuousOn k

theorem contRoot {P : RB} {a b u : Fn} {x : ℝ} (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (ht : ∀ᶠ t in 𝓝 x, u t ∈ Ioo (a t) (b t) ∧ atY P t (u t) = 0 ∧
      InjOn (atY P t) (Icc (a t) (b t))) : ContinuousAt u x := by
  obtain ⟨hx,hz,hi⟩ := ht.self_of_nhds
  have small (l r : ℝ) (hl : l < u x) (hr : u x < r) : ∀ᶠ t in 𝓝 x, u t ∈ Ioo l r := by
    obtain ⟨v,lv,vu⟩ := exists_between (max_lt hl hx.1)
    obtain ⟨w,uw,wr⟩ := exists_between (lt_min hr hx.2)
    have gap := crosses (P := P) (show u x ∈ Ioo v w from ⟨vu,uw⟩) hz
      (hi.mono (Icc_subset_Icc (le_max_right _ _ |>.trans lv.le) (wr.le.trans (min_le_right _ _))))
    have h : ContinuousAt (fun t => atY P t v * atY P t w) x :=
      (contEval P (f := fun _ => v) continuousAt_const).mul
        (contEval P (f := fun _ => w) continuousAt_const)
    filter_upwards [ht,ha.eventually_lt_const (lt_of_le_of_lt (le_max_right _ _) lv),
      hb.eventually_const_lt (wr.trans_le (min_le_right _ _)),h.eventually_lt_const gap]
      with t h' av wb cr
    obtain ⟨z,hzz,hz'⟩ := findRoot (P := P) (x := t) (a := v) (b := w) (vu.trans uw) cr
    rw [h'.2.2 (Ioo_subset_Icc_self h'.1)
      ⟨(av.trans hzz.1).le,(hzz.2.trans wb).le⟩ (h'.2.1.trans hz'.symm)]
    exact ⟨(lt_of_le_of_lt (le_max_left _ _) lv).trans hzz.1,
      hzz.2.trans (wr.trans_le (min_le_left _ _))⟩
  exact tendsto_order.mpr ⟨fun l hl =>
    (small l _ hl (lt_add_one _)).mono fun _ h => h.1,fun r hr =>
    (small _ r (sub_one_lt _) hr).mono fun _ h => h.2⟩

theorem persist {A : ℝ → Prop} (h : (∀ᶠ x in atTop, A x) ∨ (∀ᶠ x in atTop, ¬A x))
    (k : ∃ᶠ x in atTop, A x) : ∀ᶠ x in atTop, A x := h.resolve_right k

def GapHit (P : RB) (L : Finset Fn) (a b : Fn) (x : ℝ) : Prop :=
  (∀ v ∈ L, v x ∉ Ioo (a x) (b x)) ∧ ∃ z ∈ Ioo (a x) (b x), atY P x z = 0

theorem gapBranch {P : RB} (hp : P ≠ 0) (L : Finset Fn) (hs : ∀ v ∈ L, Sheet v)
    (hr : ∀ᶠ x in atTop, ∀ y, atY (derivative P) x y = 0 → ∃ v ∈ L, v x = y)
    {a b : Fn} (ha : Sheet a) (hb : Sheet b) :
    ∃ u : Fn, Sheet u ∧ ∀ᶠ x in atTop, GapHit P L a b x →
      ∀ y ∈ Ioo (a x) (b x), atY P x y = 0 → u x = y := by
  by_cases recurs : ∃ᶠ x in atTop, GapHit P L a b x
  case neg =>
    exact ⟨a,ha,(not_frequently.mp recurs).mono fun _ h h' => (h h').elim⟩
  have ab := persist (ha.lt hb) (recurs.mono fun _ h => by
    obtain ⟨z,hz,_⟩ := h.2; exact hz.1.trans hz.2)
  have empty : ∀ᶠ x in atTop, ∀ v ∈ L, v x ∉ Ioo (a x) (b x) := by
    refine (eventually_all_finset L).mpr fun v hv => ?_
    rcases ha.lt (hs v hv) with p|p
    · rcases (hs v hv).lt hb with q|q
      · obtain ⟨x,h,h₁,h₂⟩ := (recurs.and_eventually (p.and q)).exists
        exact (h.1 v hv ⟨h₁,h₂⟩).elim
      exact q.mono fun _ h hh => h hh.2
    exact p.mono fun _ h hh => h hh.1
  have inj : ∀ᶠ x in atTop, InjOn (atY P x) (Icc (a x) (b x)) := by
    filter_upwards [empty,hr] with x h k
    apply regularGap
    intro y hy he
    obtain ⟨v,hv,rfl⟩ := k y he
    exact h v hv hy
  have cr : ∀ᶠ x in atTop, atY P x (a x) * atY P x (b x) < 0 := by
    have z : Sheet (fun _ => (0:ℝ)) := by simpa using polySheet 0
    refine persist (((ha.applyPoly P).mul (hb.applyPoly P)).lt z) ?_
    apply (recurs.and_eventually inj).mono
    rintro x ⟨⟨_,y,hy,e⟩,h⟩
    exact crosses hy e h
  have ex : ∀ᶠ x in atTop, ∃ z ∈ Ioo (a x) (b x), atY P x z = 0 := by
    filter_upwards [ab,cr] with x hx hc
    exact findRoot hx hc
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ex.and inj)
  choose! u hu using fun (x : ℝ) (h : T ≤ x) => (hT x h).1
  refine ⟨u,⟨⟨P,hp,(definedBy _ _).mpr (eventually_atTop.mpr
    ⟨T,fun x hx => (hu x hx).2⟩)⟩,?_⟩,?_⟩
  · filter_upwards [ha.ct,hb.ct,eventually_gt_atTop T] with x ax bx hx
    exact contRoot (P := P) ax bx ((le_mem_nhds hx).mono fun y hy =>
      ⟨(hu y hy).1,(hu y hy).2,(hT y hy).2⟩)
  · filter_upwards [eventually_ge_atTop T] with x hx
    exact fun _ _ hy he => (hT x hx).2 (Ioo_subset_Icc_self (hu x hx).1)
      (Ioo_subset_Icc_self hy) ((hu x hx).2.trans he.symm)

def Sheets (P : RB) : Prop := ∃ L : Finset Fn, (∀ g ∈ L, Sheet g) ∧
    ∀ᶠ x in atTop, ∀ y, atY P x y = 0 → ∃ g ∈ L, g x = y

theorem allSheets (P : RB) (hp : P ≠ 0) : Sheets P := by
  classical
  by_cases hd : P.natDegree = 0
  · have he := eq_C_of_natDegree_eq_zero hd
    have hn : P.coeff 0 ≠ 0 := fun e => hp (by rw [he,e,map_zero])
    refine ⟨∅,by simp,?_⟩
    filter_upwards [stays hn] with x hx
    intro y hy
    rw [he,atY,eval₂_C] at hy
    exact (hx hy).elim
  obtain ⟨D,hD⟩ := grows hp
  obtain ⟨S,hS,hs⟩ := allSheets (derivative P) (derivative_ne_zero.mpr hd)
  let l : Fn := fun x => -(x^D)
  let r : Fn := fun x => x^D
  let L := insert l (insert r S)
  have hl : Sheet l := by simpa [l] using polySheet (-(X^D))
  have hr : Sheet r := by simpa [r] using polySheet (X^D)
  have hL : ∀ g ∈ L, Sheet g := by simp only [L,Finset.forall_mem_insert]; exact ⟨hl,hr,hS⟩
  have h' : ∀ᶠ x in atTop, ∀ y, atY (derivative P) x y = 0 → ∃ g ∈ L, g x = y := by
    filter_upwards [hs] with x hx
    intro y hy
    obtain ⟨g,hg,e⟩ := hx y hy
    exact ⟨g,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg),e⟩
  let B := L ×ˢ L
  have each (p : Fn × Fn) (h : p ∈ B) := gapBranch hp L hL h'
    (hL _ (Finset.mem_product.mp h).1) (hL _ (Finset.mem_product.mp h).2)
  choose! u hu using each
  have all : ∀ᶠ x in atTop, ∀ p ∈ B, GapHit P L p.1 p.2 x →
      ∀ y ∈ Ioo (p.1 x) (p.2 x), atY P x y = 0 → u p x = y :=
    (eventually_all_finset B).mpr fun p h => (hu p h).2
  refine ⟨L ∪ B.image u,?_,?_⟩
  · intro g hg
    rcases Finset.mem_union.mp hg with h|h
    · exact hL _ h
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp h
    exact (hu p hp').1
  filter_upwards [all,hD] with x hx h
  intro y hy
  by_cases he : ∃ g ∈ L, g x = y
  · obtain ⟨g,hg,eq⟩ := he
    exact ⟨g,Finset.mem_union_left _ hg,eq⟩
  have b := abs_lt.mp (h y hy)
  obtain ⟨a,ha,ma⟩ := (L.filter fun g => g x < y).exists_max_image (fun g => g x)
    ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,b.1⟩⟩
  obtain ⟨v,hv,mv⟩ := (L.filter fun g => y < g x).exists_min_image (fun g => g x)
    ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),b.2⟩⟩
  obtain ⟨ha',ay⟩ := Finset.mem_filter.mp ha
  obtain ⟨hv',yv⟩ := Finset.mem_filter.mp hv
  have bp : (a,v) ∈ B := Finset.mem_product.mpr ⟨ha',hv'⟩
  refine ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ bp),
    hx _ bp ⟨?_,y,⟨ay,yv⟩,hy⟩ y ⟨ay,yv⟩ hy⟩
  intro g hg hgv
  rcases lt_trichotomy (g x) y with hlt|e|hlt
  · exact hgv.1.not_ge (ma _ (Finset.mem_filter.mpr ⟨hg,hlt⟩))
  · exact he ⟨g,hg,e⟩
  · exact hgv.2.not_ge (mv _ (Finset.mem_filter.mpr ⟨hg,hlt⟩))
termination_by P.natDegree
decreasing_by exact natDegree_derivative_lt hd

theorem Sheet.mono (a : Sheet f) : ∃ T : ℝ, MonotoneOn f (Ici T) ∨ AntitoneOn f (Ici T) := by
  obtain ⟨b,k⟩ := a.smooth
  have z : Sheet (fun _ => (0:ℝ)) := by simpa using polySheet 0
  rcases b.lt z with h|h
  · obtain ⟨T,hT⟩ := eventually_atTop.mp (k.and h)
    exact ⟨T,Or.inr (antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun x hx => (hT x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hT x (interior_subset hx)).1.differentiableAt.differentiableWithinAt)
      (fun x hx => (hT x (interior_subset hx)).2.le))⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp (k.and h)
  exact ⟨T,Or.inl (monotoneOn_of_deriv_nonneg (convex_Ici T)
    (fun x hx => (hT x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hT x (interior_subset hx)).1.differentiableAt.differentiableWithinAt)
    (fun x hx => le_of_not_gt (hT x (interior_subset hx)).2))⟩

theorem Sheet.step (a : Sheet f) {d : ℕ} {C : ℝ} (hc : 0 < C)
    (bd : ∀ᶠ x in atTop, |f x| ≤ C*x^d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in atTop, |deriv f x| *x ≤ B*x^d := by
  obtain ⟨b,k⟩ := a.smooth
  obtain ⟨M,hm⟩ := b.mono
  obtain ⟨T,hT⟩ := eventually_atTop.mp (bd.and k)
  refine ⟨4*C*2^d,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*M),eventually_ge_atTop (2*T)]
    with x hx hM ht
  have h (y : ℝ) (hl : x/2 ≤ y) (hu : y ≤ 2*x) : |f y| ≤ C*(2*x)^d :=
    (hT y (by linarith)).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hu _) hc.le)
  have mv (l r : ℝ) (hl : x/2 ≤ l) (hu : r ≤ 2*x) (hr : x/2 ≤ r-l) :
      ∃ c ∈ Ioo l r, |deriv f c| *x ≤ 4*C*2^d*x^d := by
    have lt : l < r := by linarith
    obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope f (deriv f) lt
      (fun y hy => (hT y (by linarith [hy.1])).2.continuousAt.continuousWithinAt)
      (fun y hy => (hT y (by linarith [hy.1])).2)
    have w := congrArg abs ((eq_div_iff (sub_pos.mpr lt).ne').mp he)
    rw [abs_mul,abs_of_pos (sub_pos.mpr lt)] at w
    have ub := (abs_sub _ _).trans (add_le_add (h r (by linarith) hu) (h l hl (by linarith)))
    rw [← w,mul_pow] at ub
    refine ⟨c,hc',?_⟩
    linarith [mul_le_mul_of_nonneg_left hr (abs_nonneg (deriv f c))]
  obtain ⟨u,hu,wu⟩ := mv (x/2) x le_rfl (by linarith) (by linarith)
  obtain ⟨v,hv,wv⟩ := mv x (2*x) (by linarith) le_rfl (by linarith)
  have iu : u ∈ Ici M := by exact (show M ≤ u by linarith [hu.1])
  have iv : v ∈ Ici M := by exact (show M ≤ v by linarith [hv.1])
  have ix : x ∈ Ici M := by exact (show M ≤ x by linarith)
  have sandwich (p q : ℝ) (hp : deriv f p ≤ deriv f x) (hq : deriv f x ≤ deriv f q)
      (wp : |deriv f p| *x ≤ 4*C*2^d*x^d) (wq : |deriv f q| *x ≤ 4*C*2^d*x^d) :
      |deriv f x| *x ≤ 4*C*2^d*x^d := by
    rcases le_total 0 (deriv f x) with s|s
    · rw [abs_of_nonneg s]
      exact (mul_le_mul_of_nonneg_right (hq.trans (le_abs_self _)) hx.le).trans wq
    rw [abs_of_nonpos s]
    exact (mul_le_mul_of_nonneg_right ((neg_le_neg hp).trans (neg_le_abs _)) hx.le).trans wp
  rcases hm with h'|h'
  · exact sandwich u v (h' iu ix hu.2.le) (h' ix iv hv.1.le) wu wv
  exact sandwich v u (h' ix iv hv.1.le) (h' iu ix hu.2.le) wv wu

theorem primitive (P : ℝ[X]) : ∃ Q : ℝ[X], derivative Q = P := by
  induction P using Polynomial.induction_on' with
  | add p q a b =>
    obtain ⟨A,hA⟩ := a
    obtain ⟨B,hB⟩ := b
    exact ⟨A+B,by rw [map_add,hA,hB]⟩
  | monomial i a =>
    refine ⟨C (a/((i:ℝ)+1)) * X^(i+1),?_⟩
    rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_X_pow,Nat.add_sub_cancel,
      ← mul_assoc,← map_mul,Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ (by positivity),
      C_mul_X_pow_eq_monomial]

def Pol (f : Fn) : Prop := ∃ P : ℝ[X], ∀ᶠ x in atTop, f x = P.eval x

theorem Sheet.integrate (a : Sheet f) (h : Pol (deriv f)) : Pol f := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := primitive P
  obtain ⟨T,hT⟩ := eventually_atTop.mp (a.smooth.2.and hP)
  let g := fun t : ℝ => f t - Q.eval t
  have hg (x : ℝ) (hx : T ≤ x) : HasDerivAt g 0 x := by
    have d := (hT x hx).1.sub (Q.hasDerivAt x)
    rw [hQ,(hT x hx).2,sub_self] at d
    exact d
  refine ⟨Q + C (g T),?_⟩
  filter_upwards [eventually_gt_atTop T] with x hx
  obtain ⟨y,_,hy⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hx
    (fun y hy => (hg y hy.1).continuousAt.continuousWithinAt) (fun y hy => hg y hy.1.le)
  have he := (eq_div_iff (sub_pos.mpr hx).ne').mp hy
  rw [zero_mul] at he
  rw [eval_add,eval_C,← sub_eq_zero.mp he.symm]
  unfold g
  ring

def Small (f : Fn) : Prop := ∃ k : ℕ, 0 < k ∧ ∃ B : ℝ, 0 < B ∧
  ∀ᶠ x in atTop, (deriv^[k] f) x ≠ 0 ∧ |(deriv^[k] f) x| * x ≤ B

theorem Sheet.decay (a : Sheet f) (d : ℕ) {C : ℝ} (hc : 0 < C)
    (bd : ∀ᶠ x in atTop, |f x| ≤ C*x^d) : Pol f ∨ Small f := by
  induction d generalizing f C with
  | zero =>
    obtain ⟨B,hB,h⟩ := a.step hc bd
    rcases a.smooth.1.zero with z|z
    · exact Or.inl (a.integrate ⟨0,by simpa using z⟩)
    refine Or.inr ⟨1,one_pos,B,hB,?_⟩
    simpa using z.and h
  | succ d ih =>
    obtain ⟨B,hB,h⟩ := a.step hc bd
    have hd : ∀ᶠ x in atTop, |deriv f x| ≤ B*x^d := by
      filter_upwards [h,eventually_gt_atTop 0] with x hx h'
      rw [pow_succ,← mul_assoc] at hx
      exact le_of_mul_le_mul_right hx h'
    rcases ih a.smooth.1 hB hd with p|⟨k,hk,K,hK,h'⟩
    · exact Or.inl (a.integrate p)
    exact Or.inr ⟨k+1,by omega,K,hK,by simpa only [Function.iterate_succ_apply] using h'⟩

theorem Sheet.classify (a : Sheet f) : Pol f ∨ Small f := by
  obtain ⟨P,hp,hf⟩ := a.alg
  obtain ⟨D,hD⟩ := grows hp
  apply a.decay D (show (0:ℝ) < 1 by norm_num)
  filter_upwards [(definedBy _ _).mp hf,hD] with x h k
  rw [one_mul]; exact (k _ h).le

theorem castEval (p : ℚ[X]) (n : ℕ) :
    (p.map (algebraMap ℚ ℝ)).eval (n:ℝ) = ((p.eval (n:ℚ) : ℚ) : ℝ) := by
  rw [eval_map]
  simp

theorem rationalInterp (h : Pol f) :
    ∃ P : ℚ[X], ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, f n = z → P.eval (n:ℚ) = z := by
  classical
  obtain ⟨A,hA⟩ := h
  by_cases hz : ∃ᶠ n : ℕ in atTop, ∃ z : ℤ, f n = z
  case neg =>
    refine ⟨0,(not_frequently.mp hz).mono fun n hn z h => ?_⟩
    exact (hn ⟨z,h⟩).elim
  have ht := tendsto_natCast_atTop_atTop.eventually hA
  let S := {n : ℕ | ∃ z : ℤ, A.eval (n:ℝ) = z}
  have hi : S.Infinite := by
    refine infinite_of_forall_exists_gt fun n => ?_
    obtain ⟨m,⟨z,e⟩,em,hg⟩ := (hz.and_eventually (ht.and (eventually_gt_atTop n))).exists
    exact ⟨m,⟨z,em.symm.trans e⟩,hg⟩
  obtain ⟨T,hT,ct⟩ := hi.exists_subset_card_eq (A.natDegree+1)
  choose! z he using fun i (h : i ∈ T) => hT h
  let P := Lagrange.interpolate T (Nat.cast : ℕ → ℚ) (fun i => (z i:ℚ))
  have inj : InjOn (Nat.cast : ℕ → ℚ) T := Nat.cast_injective.injOn
  have hp : P.degree < T.card := Lagrange.degree_interpolate_lt _ inj
  have eq : P.map (algebraMap ℚ ℝ) = A := by
    refine eq_of_degrees_lt_of_eval_index_eq T (Nat.cast_injective (R := ℝ)).injOn
      (degree_map_le.trans_lt hp) ((degree_le_natDegree (p := A)).trans_lt (by rw [ct]; exact_mod_cast Nat.lt_succ_self A.natDegree)) ?_
    intro i hi'
    have e : P.eval (i:ℚ) = z i := Lagrange.eval_interpolate_at_node _ inj hi'
    rw [castEval,he _ hi',e, Rat.cast_intCast]
  refine ⟨P,ht.mono fun n hn i he' => ?_⟩
  apply Rat.cast_injective (α := ℝ)
  rw [← castEval,eq,Rat.cast_intCast,← hn,he']

theorem iterSheet (a : Sheet f) (k : ℕ) : Sheet (deriv^[k] f) := by
  induction k with
  | zero => exact a
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.smooth.1

theorem strictTower (a : Sheet f) (h : Small f) :
    ∃ (k : ℕ) (F : ℕ → Fn) (C : ℝ), 0 < k ∧ F 0 = f ∧
      ∀ᶠ T in atTop, ∀ U : ℝ,
      (∀ j < k, ∀ x ∈ Icc T U, HasDerivAt (F j) (F (j+1) x) x) ∧
      ∀ x ∈ Icc T U, F k x ≠ 0 ∧ |F k x| ≤ C/T := by
  obtain ⟨k,hk,B,_,hb⟩ := h
  let F := fun i => deriv^[i] f
  have ht : ∀ᶠ t in atTop, ∀ j ∈ Finset.range k, HasDerivAt (F j) (F (j+1) t) t := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    unfold F
    rw [Function.iterate_succ_apply']
    exact (iterSheet a j).smooth.2
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ht.and hb)
  refine ⟨k,F,B,hk,rfl,?_⟩
  filter_upwards [eventually_ge_atTop A,eventually_gt_atTop 0] with T hT ht'
  intro U
  refine ⟨fun j hj x hx => (hA x (hT.trans hx.1)).1 _ (Finset.mem_range.mpr hj),?_⟩
  intro x hx
  obtain ⟨hn,hb'⟩ := (hA x (hT.trans hx.1)).2
  exact ⟨hn,(le_div_iff₀ ht').mpr
    ((mul_le_mul_of_nonneg_left hx.1 (abs_nonneg _)).trans hb')⟩

def RootLists (P : Bi) : Prop :=
  ∃ (L : Finset ℚ[X]) (G : Finset Fn), (∀ g ∈ G, Sheet g ∧ Small g) ∧
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, evalEval (n:ℚ) z P = 0 →
      (∃ p ∈ L, p.eval (n:ℚ) = z) ∨ (∃ g ∈ G, ∃ i : ℤ, g n = i)

theorem oneList (a : Sheet f) :
    ∃ (L : Finset ℚ[X]) (G : Finset Fn), (∀ g ∈ G, Sheet g ∧ Small g) ∧
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, f n = z →
      (∃ p ∈ L, p.eval (n:ℚ) = z) ∨ (∃ g ∈ G, ∃ i : ℤ, g n = i) := by
  rcases a.classify with p|s
  · obtain ⟨q,hq⟩ := rationalInterp p
    exact ⟨{q},∅,by simp,hq.mono fun n h z hz => Or.inl ⟨q,Finset.mem_singleton_self _,h z hz⟩⟩
  exact ⟨∅,{f},by simpa using And.intro a s,Eventually.of_forall fun n z hz =>
    Or.inr ⟨f,Finset.mem_singleton_self _,z,hz⟩⟩

def castBi (P : Bi) : RB := P.map (mapRingHom (algebraMap ℚ ℝ))

theorem castBiEval (P : Bi) (n : ℕ) (z : ℤ) :
    atY (castBi P) n z = ((evalEval (n:ℚ) z P : ℚ) : ℝ) := by
  rw [sliceY]
  induction P using Polynomial.induction_on' with
  | add p q a b =>
    unfold castBi at *
    rw [Polynomial.map_add,eval_add,eval_add,a,b,evalEval_add,Rat.cast_add]
  | monomial i u =>
    rw [← C_mul_X_pow_eq_monomial,evalEval_mul,evalEval_C,evalEval_pow,evalEval_X]
    simp only [castBi,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      eval_mul,eval_pow,eval_X,eval_C,Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast]
    exact congrArg (fun t : ℝ => t * (z:ℝ)^i) (castEval u n)

theorem lists (P : Bi) (hp : P ≠ 0) : RootLists P := by
  classical
  have h : castBi P ≠ 0 := by
    have inj : Function.Injective (mapRingHom (algebraMap ℚ ℝ)) :=
      map_injective _ (algebraMap ℚ ℝ).injective
    intro e
    apply hp
    apply Polynomial.map_injective _ inj
    rw [Polynomial.map_zero]; exact e
  obtain ⟨S,hS,hs⟩ := allSheets _ h
  choose! L G spec using fun f (hf : f ∈ S) => oneList (hS f hf)
  refine ⟨S.biUnion L,S.biUnion G,?_,?_⟩
  · intro g hg
    obtain ⟨u,hu,eg⟩ := Finset.mem_biUnion.mp hg
    exact (spec u hu).1 g eg
  have t : ∀ᶠ n : ℕ in atTop, ∀ f ∈ S, ∀ z : ℤ, f n = z →
      (∃ p ∈ L f, p.eval (n:ℚ) = z) ∨ (∃ g ∈ G f, ∃ i : ℤ, g n = i) :=
    (eventually_all_finset _).mpr fun f hf => (spec f hf).2
  filter_upwards [t,tendsto_natCast_atTop_atTop.eventually hs] with n hn he
  intro z hZ
  obtain ⟨g,hg,e⟩ := he z (by rw [castBiEval,hZ,Rat.cast_zero])
  rcases hn g hg z e with ⟨p,hp',ev⟩|⟨u,hu,ev⟩
  · exact Or.inl ⟨p,Finset.mem_biUnion.mpr ⟨g,hg,hp'⟩,ev⟩
  exact Or.inr ⟨u,Finset.mem_biUnion.mpr ⟨g,hg,hu⟩,ev⟩

end Split55
end
noncomputable section
namespace Split55
open Polynomial Filter Row27 Seat54
open PolynomialValues.Arithmetic.Deduction.BinaryValues

def embedPair (p : ℚ[X] × ℚ[X]) : FractionPair := ((p.1,1),(p.2,1))

theorem positiveResolution (f H : BinaryPolynomial) (r e : ℕ) (he : 0 < e) (hH : H ≠ 0) :
    Resolution f r e H := by
  classical
  obtain ⟨P,Q,hP,hQ,proj⟩ := bothProjections f H hH r e he
  obtain ⟨L,G,hG,hL⟩ := lists P hP
  obtain ⟨R,K,hK,hR⟩ := lists Q hQ
  refine ⟨(L ×ˢ R).image embedPair,G ∪ K,?_,?_⟩
  · intro g hg
    have z : Sheet g ∧ Small g :=
      (Finset.mem_union.mp hg).elim (hG _) (hK _)
    exact strictTower z.1 z.2
  filter_upwards [hL,hR] with n hl hr
  intro z hv hh
  rw [lifted_value] at hv
  have h : integerEvaluation f z = r + (n:ℚ)^e := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hv
  obtain ⟨hx,hy⟩ := proj n z hh h
  rcases hl z.1 hx with ⟨p,hp,hp'⟩|⟨g,hg,hi⟩
  · rcases hr z.2 hy with ⟨q,hq,hq'⟩|⟨g,hg,hi⟩
    · exact Or.inl ⟨_,Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩,
        by simp [embedPair,graphAt,hp'],by simp [embedPair,graphAt,hq']⟩
    exact Or.inr ⟨g,Finset.mem_union_right _ hg,hi⟩
  exact Or.inr ⟨g,Finset.mem_union_left _ hg,hi⟩

theorem resolvePlane : ResolvePlane :=
  fun f H r e he hh => positiveResolution f H r e (by omega) hh

theorem finiteAt (f H : BinaryPolynomial) (r e : ℕ) (h : Resolution f r e H) :
    ∃ᶠ n : ℕ in atTop, {z : Plane | value (liftRat f) z = (r:ℝ)+(n:ℝ)^e ∧
      integerEvaluation H z = 0}.Finite := by
  obtain ⟨L,G,hG,ht⟩ := h
  apply ((multiples (sparseFinite G hG) (show 0 < 1 by decide)).and_eventually ht).mono
  rintro n ⟨⟨_,hn⟩,h'⟩
  let v := fun (p : Seat54.Pair) => p.1.eval (n:ℚ) / p.2.eval (n:ℚ)
  let a := fun (p : FractionPair) => (v p.1,v p.2)
  let i := fun z : Plane => ((z.1:ℚ),(z.2:ℚ))
  have inj : Function.Injective i := by
    intro z w eq
    exact Prod.ext (Int.cast_injective (congrArg Prod.fst eq)) (Int.cast_injective (congrArg Prod.snd eq))
  have ev (p : Seat54.Pair) (x : ℤ) (h : graphAt p n x) : v p = x :=
    (div_eq_iff h.1).mpr (h.2.trans (mul_comm ..))
  apply (((L.finite_toSet.image a).preimage inj.injOn)).subset
  intro z hz
  obtain ⟨p,hp,ex,ey⟩ := (h' z hz.1 hz.2).resolve_right hn
  exact ⟨p,hp,Prod.ext (ev _ _ ex) (ev _ _ ey)⟩

theorem noVertical (f H : BinaryPolynomial) (r e : ℕ)
    (v : ∀ n : ℕ, ∃ x : ℤ, ∀ y : ℤ, value (liftRat f) (x,y) = (r:ℝ)+(n:ℝ)^e ∧
        integerEvaluation H (x,y) = 0) : ¬Resolution f r e H := by
  intro h
  obtain ⟨n,hn⟩ := (finiteAt f H r e h).exists
  obtain ⟨x,hx⟩ := v n
  exact (Set.infinite_range_of_injective (f := fun y : ℤ => (x,y))
    (fun _ _ eq => congrArg Prod.snd eq)) (hn.subset (by rintro _ ⟨y,rfl⟩; exact hx y))

theorem noZeroCut (e : ℕ) : ¬Resolution (MvPolynomial.X 0) 0 e 0 := by
  apply noVertical
  exact fun n => ⟨(n:ℤ)^e,by simp [value,liftRat,integerEvaluation,evaluation]⟩

theorem noZeroPower : ¬Resolution (MvPolynomial.X 0) 0 0 (MvPolynomial.X 0 - 1) := by
  apply noVertical
  exact fun _ => ⟨1,by simp [value,liftRat,integerEvaluation,evaluation]⟩

end Split55
end

noncomputable section
namespace Split55
open Polynomial Filter Row27 Seat54
open PolynomialValues.Arithmetic.Deduction.BinaryValues
set_option maxHeartbeats 1500000

def Thin (E : Set ℕ) : Prop :=
  ∃ K b : ℝ, 0 ≤ K ∧ 0 ≤ b ∧ b < 1 ∧ ∀ᶠ N : ℝ in atTop, ∀ T : Finset ℕ,
    (∀ n ∈ T, n ∈ E ∧ (n:ℝ) ≤ N) → (T.card:ℝ) ≤ K*N^b

theorem thinUnion {E F : Set ℕ} (a : Thin E) (b : Thin F) : Thin (E ∪ F) := by
  classical
  obtain ⟨K,u,hK,hu,hu',a⟩ := a
  obtain ⟨L,v,hL,hv,hv',b⟩ := b
  refine ⟨K+L,max u v,by positivity,le_max_of_le_left hu,max_lt hu' hv',?_⟩
  filter_upwards [a,b,eventually_ge_atTop 1] with N p q hn
  intro T ht
  have i := p (T.filter fun n => n ∈ E) fun n h =>
    ⟨(Finset.mem_filter.mp h).2,(ht n (Finset.mem_filter.mp h).1).2⟩
  have j := q (T.filter fun n => n ∉ E) fun n h =>
    ⟨(ht n (Finset.mem_filter.mp h).1).1.resolve_left (Finset.mem_filter.mp h).2,
      (ht n (Finset.mem_filter.mp h).1).2⟩
  rw [← Finset.card_filter_add_card_filter_not (s := T) (fun n => n ∈ E),Nat.cast_add,add_mul]
  exact add_le_add (i.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (le_max_left ..)) hK))
    (j.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (le_max_right ..)) hL))

theorem thinTail {E F : Set ℕ} (b : Thin F) (h : ∀ᶠ n in atTop, n ∈ E → n ∈ F) : Thin E := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  have a : Thin {n | n < K} := by
    refine ⟨K,0,by positivity,le_rfl,zero_lt_one,Eventually.of_forall fun N T ht => ?_⟩
    have sub : T ⊆ Finset.range K := fun n hn => Finset.mem_range.mpr (ht n hn).1
    rw [Real.rpow_zero,mul_one]
    exact Nat.cast_le.mpr ((Finset.card_le_card sub).trans_eq (Finset.card_range K))
  obtain ⟨L,v,hl,hv,hv',q⟩ := thinUnion a b
  refine ⟨L,v,hl,hv,hv',q.mono fun N p T ht => p T fun n hn => ?_⟩
  exact ⟨(lt_or_ge n K).imp_right fun e => hK _ e (ht n hn).1,(ht n hn).2⟩

theorem rareThin {g : Fn} (h : Rare g) : Thin (integerTimes g) := by
  obtain ⟨k,F,C,hk,rfl,h⟩ := h
  let d := (k:ℝ)*(k+1)
  have hd : 0 < d := by unfold d; positivity
  let b := d/(d+1)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1 := (div_lt_one (by positivity : 0 < d+1)).mpr (by linarith)
  have hb'' : b * (1/d) = 1-b := by unfold b; field_simp; ring
  refine ⟨2+3*k,b,by positivity,hb.le,hb',?_⟩
  filter_upwards [(tendsto_rpow_atTop hb).eventually (h.and (eventually_gt_atTop (C^2))),
    eventually_ge_atTop (1:ℝ)] with N hN hn
  intro S hs
  let X := ⌊N⌋₊+1
  have h0 : 0 < N := by linarith
  have hx : (X:ℝ) ≤ 2*N := by
    unfold X; rw [Nat.cast_add,Nat.cast_one]; linarith [Nat.floor_le h0.le]
  have sub : S ⊆ Finset.range X := fun n hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hs n hi).2))
  apply (blockCount hk (by positivity : 0 < N^b) hN.2 (hN.1 X).1 (hN.1 X).2
    S sub (fun n hi => (hs n hi).1)).trans
  have aux : (X:ℝ)/(N^b)^(1/d) ≤ 2*N^b := by
    rw [div_le_iff₀ (by positivity : 0 < (N^b)^(1/d)),mul_assoc,← Real.rpow_mul h0.le,
      hb'',← Real.rpow_add h0,add_sub_cancel,Real.rpow_one]
    exact hx
  change N^b + 1 + ((X:ℝ)/(N^b)^(1/d)+1)*k ≤ _
  have w := Real.one_le_rpow hn hb.le
  linarith [mul_le_mul_of_nonneg_right aux (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α := ℝ) k)]

theorem rareListThin (G : Finset Fn) (h : ∀ g ∈ G, Rare g) :
    Thin {n | ∃ g ∈ G, n ∈ integerTimes g} := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    refine ⟨0,0,le_rfl,le_rfl,zero_lt_one,Eventually.of_forall fun N T ht => ?_⟩
    have e : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun n hn => by simpa using (ht n hn).1)
    simp [e]
  | @insert g G _ ih =>
    have e : {n | ∃ f ∈ insert g G, n ∈ integerTimes f} =
        integerTimes g ∪ {n | ∃ f ∈ G, n ∈ integerTimes f} := by ext; simp
    rw [e]
    exact thinUnion (rareThin (h _ (Finset.mem_insert_self _ _)))
      (ih fun f hf => h f (Finset.mem_insert_of_mem hf))

theorem noLinearGraph (f : BinaryPolynomial) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (P Q : ℚ[X]) : ∀ᶠ n : ℕ in atTop, ∀ z : Plane, integerEvaluation f z = n →
      P.eval (n:ℚ) = z.1 → Q.eval (n:ℚ) = z.2 → False := by
  by_contra h
  have fr : ∃ᶠ n : ℕ in atTop, ∃ z : Plane, integerEvaluation f z = n ∧
      P.eval (n:ℚ) = z.1 ∧ Q.eval (n:ℚ) = z.2 := by
    intro bad
    apply h
    filter_upwards [bad] with n hn
    exact fun z hv hx hy => hn ⟨z,hv,hx,hy⟩
  have iden : MvPolynomial.eval₂ C ![P,Q] f = X := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_forall_exists_gt
    intro x
    obtain ⟨n,⟨z,hz,ex,ey⟩,hx⟩ :=
      (fr.and_eventually (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x))).exists
    refine ⟨(n:ℚ),?_,hx⟩
    change Polynomial.eval _ _ = Polynomial.eval _ _
    rw [specialize,ex,ey,eval_X]
    exact hz
  obtain ⟨n,z,_,ex,ey⟩ := fr.exists
  let R := C (n:ℚ) - X
  obtain ⟨a,ha,aa⟩ := clearOne (P.comp R)
  obtain ⟨b,hb,bb⟩ := clearOne (Q.comp R)
  let m := a*b*(n+1)
  have mn : n < m := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by positivity))
  have A : (P.comp R).eval (0:ℚ) = z.1 := by simpa [R] using ex
  have B : (Q.comp R).eval (0:ℚ) = z.2 := by simpa [R] using ey
  obtain ⟨i,hi⟩ := aa m ((dvd_mul_right a b).trans (dvd_mul_right _ _))
  obtain ⟨j,hj⟩ := bb m ((dvd_mul_left b a).trans (dvd_mul_right _ _))
  rw [A,eval_comp,← Int.cast_add] at hi
  rw [B,eval_comp,← Int.cast_add] at hj
  have hv := congrArg (Polynomial.eval (R.eval (m:ℚ))) iden
  rw [specialize,hi,hj,eval_X] at hv
  have nn : 0 ≤ R.eval (m:ℚ) := hv ▸ (hf (z.1+i,z.2+j))
  simp only [R,eval_sub,eval_C,eval_X] at nn
  exact (sub_neg.mpr (Nat.cast_lt.mpr mn)).not_ge nn

def cutLevels (f H : BinaryPolynomial) : Set ℕ :=
  {n | ∃ z, integerEvaluation f z = n ∧ integerEvaluation H z = 0}

theorem cutThin (f H : BinaryPolynomial) (hf : ∀ z, 0 ≤ integerEvaluation f z) (hH : H ≠ 0) :
    Thin (cutLevels f H) := by
  obtain ⟨L,G,hg,h⟩ := positiveResolution f H 0 1 one_pos hH
  apply thinTail (rareListThin G hg)
  have tail : ∀ᶠ n : ℕ in atTop, ∀ p ∈ L, ∀ z : Plane, integerEvaluation f z = n →
      graphAt p.1 n z.1 → graphAt p.2 n z.2 → False := by
    refine (eventually_all_finset L).mpr fun p _ => ?_
    filter_upwards [noLinearGraph f hf (quotPair p).1 (quotPair p).2,rationalTail p.1.1 p.1.2,
      rationalTail p.2.1 p.2.2] with n hn hx hy
    exact fun z hz a b => hn z hz (hx _ a.1 a.2) (hy _ b.1 b.2)
  filter_upwards [tail,h] with n hn hh
  rintro ⟨z,hz,he⟩
  have hv : value (liftRat f) z = ((0:ℕ):ℝ)+(n:ℝ)^1 := by simp [lifted_value,hz]
  apply (hh z hv he).resolve_left
  rintro ⟨p,hp,hx,hy⟩
  exact hn p hp z hz hx hy

def Boxed (f : BinaryPolynomial) (E : Set ℕ) : Prop :=
  ∃ K a b : ℝ, 1 ≤ K ∧ 0 ≤ a ∧ 0 ≤ b ∧ a+b < 1 ∧
    ∀ᶠ N : ℝ in atTop, ∃ w : ℤ → ℤ, ∀ n ∈ E, (n:ℝ) ≤ N →
      ∃ x y : ℤ, |((x-w y:ℤ):ℝ)| ≤ K*N^a ∧ |(y:ℝ)| ≤ K*N^b ∧
        integerEvaluation f (x,y) = n

theorem boxedThin {f : BinaryPolynomial} {E : Set ℕ} (h : Boxed f E) : Thin E := by
  classical
  obtain ⟨K,a,b,hk,ha,hb,hs,h⟩ := h
  have hk' : 0 < K := by linarith
  refine ⟨9*K^2,a+b,by positivity,by positivity,hs,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N hn hN
  obtain ⟨w,hw⟩ := hn
  intro S hS
  let u := K*N^a
  let v := K*N^b
  let F := fun z : Plane => integerEvaluation f (z.1+w z.2,z.2)
  have sub : S.image (Nat.cast : ℕ → ℚ) ⊆ (grid u ×ˢ grid v).image F := by
    intro r hr
    obtain ⟨n,hn',rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨x,y,hx,hy,he⟩ := hw n (hS n hn').1 (hS n hn').2
    exact Finset.mem_image.mpr ⟨(x-w y,y),Finset.mem_product.mpr ⟨gridMem hx,gridMem hy⟩,
      by simpa [F] using he⟩
  have card := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_product] at card
  have hu := one_le_mul_of_one_le_of_one_le hk (Real.one_le_rpow hN ha)
  have hv := one_le_mul_of_one_le_of_one_le hk (Real.one_le_rpow hN hb)
  apply (Nat.cast_le (α := ℝ) |>.mpr card).trans
  rw [Nat.cast_mul]
  refine (mul_le_mul (gridBound hu) (gridBound hv) (by positivity) (by linarith)).trans_eq ?_
  rw [Real.rpow_add (by linarith : 0 < N)]
  ring

def attained (f : BinaryPolynomial) : Set ℕ := {n | ∃ z, integerEvaluation f z = n}
def scaledForm (D : ℕ) (f : BinaryPolynomial) := MvPolynomial.C (D:ℚ) * f

theorem scaleEval (D : ℕ) (f : BinaryPolynomial) (z : Plane) :
    integerEvaluation (scaledForm D f) z = (D:ℚ) * integerEvaluation f z := by
  simp [scaledForm,integerEvaluation,evaluation]

theorem scaledThin {f : BinaryPolynomial} (hf : ∀ z, 0 ≤ integerEvaluation f z) (D : ℕ) :
    ∀ z, 0 ≤ integerEvaluation (scaledForm D f) z := fun z => by
  rw [scaleEval]; exact mul_nonneg (Nat.cast_nonneg _) (hf z)

def Clears (f : BinaryPolynomial) (D : ℕ) : Prop :=
  0 < D ∧ ∀ z, ∃ a : ℤ, (D:ℚ) * integerEvaluation f z = a

def BoundOn (f : BinaryPolynomial) (U : Set Plane) : Prop :=
  ∃ K δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ T : Finset ℚ,
    (∀ r ∈ T, (∃ z ∈ U, integerEvaluation f z = r) ∧ |(r:ℝ)| ≤ N) →
      (T.card:ℝ) ≤ K * N^(1-δ)

theorem transfer {f : BinaryPolynomial} (hf : ∀ z, 0 ≤ integerEvaluation f z)
    {U : Set Plane} {D : ℕ} (hc : Clears f D)
    (h : Thin {n | ∃ z ∈ U, integerEvaluation (scaledForm D f) z = n}) :
    BoundOn f U := by
  obtain ⟨hd,cl⟩ := hc
  obtain ⟨K,b,_,_,hb,eq⟩ := h
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  refine ⟨K*D^b,1-b,by linarith,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop hp).eventually eq,eventually_ge_atTop 1]
    with N hn hN
  intro T ht
  have ex (r) (hr : r ∈ T) : ∃ n : ℕ, (D:ℚ)*r = n := by
    obtain ⟨⟨z,_,rfl⟩,_⟩ := ht _ hr
    obtain ⟨a,ha⟩ := cl z
    have h₀ : (0:ℚ) ≤ a := ha ▸ mul_nonneg (Nat.cast_nonneg D) (hf z)
    have h₁ : (0:ℤ) ≤ a := by exact_mod_cast h₀
    exact ⟨a.toNat,ha.trans (by exact_mod_cast (Int.toNat_of_nonneg h₁).symm)⟩
  choose! j hj using ex
  have inj : Set.InjOn j T := by
    intro p hq q hr e
    apply mul_left_cancel₀ (by positivity : (D:ℚ) ≠ 0)
    rw [hj p hq,hj q hr,e]
  have H := hn (T.image j) (by
    intro n hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨z,hz,e⟩,hu⟩ := ht r hr
    refine ⟨⟨z,hz,by rw [scaleEval,e,hj r hr]⟩,?_⟩
    have eq' := congrArg (Rat.cast : ℚ → ℝ) (hj r hr)
    push_cast at eq'
    rw [← eq']
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) hp.le)
  rw [Finset.card_image_of_injOn inj] at H
  change (T.card:ℝ) ≤ K*((D:ℝ)*N)^b at H
  rw [Real.mul_rpow hp.le (by linarith : 0 ≤ N),← mul_assoc] at H
  rw [show 1-(1-b) = b by ring]; exact H

theorem fixedCurve (f H : BinaryPolynomial) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (hH : H ≠ 0) : BoundOn f {z | integerEvaluation H z = 0} := by
  obtain ⟨D,hD⟩ := clearBinary f
  refine transfer hf (D := D) hD (thinTail (cutThin _ H (scaledThin hf D) hH) ?_)
  exact Eventually.of_forall fun _ ⟨z,hz,he⟩ => ⟨z,he,hz⟩

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial

def Eligible (f : BinaryPolynomial) (E : Set ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (X : Scheme.{0}) (π : X ⟶ sp K) (_ : Smooth π) (_ : IsProper π) (_ : IsIntegral X)
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (ε : ℝ) (_ : 0 < ε)
    (h B : AlgPt π → ℝ) (_ : Weil (logCanonicalBundle π D) h) (_ : Weil A B)
    (a b : ℝ) (_ : 0 < a) (P : ℕ → AlgPt π) (z : ℕ → Plane),
      (∀ᶠ n in atTop, n ∈ attained f → n ∉ E →
        integerEvaluation f (z n) = n ∧
        ∃ F : FieldOfDefinition (P n), Module.finrank K F.F ≤ 1 ∧
          a * Real.log n - b ≤ h (P n) -
            (normalizedLogDiscriminant F.F + count M D.support F.desc + ε * B (P n))) ∧
      ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → (D.support : Set X) ⊆ Z →
        ∃ H : BinaryPolynomial, H ≠ 0 ∧ ∀ᶠ n in atTop, n ∈ attained f → n ∉ E →
          supp (P n).val ∈ Z → integerEvaluation H (z n) = 0

theorem eligibleCut {f : BinaryPolynomial} {E : Set ℕ} (cap : Capture) (h : Eligible f E) :
    ∃ H : BinaryPolynomial, H ≠ 0 ∧ ∀ᶠ n in atTop, n ∈ attained f → n ∈ E ∪ cutLevels f H := by
  obtain ⟨K,_,_,X,π,_,_,_,D,hD,A,hA,hb,M,ε,hε,l,B,hl,hB,a,b,ha,P,z,exc,pull⟩ := h
  obtain ⟨Z,cl,pr,sub,c⟩ := cap (K := K) X π D hD A hA hb M ε hε
  obtain ⟨H,hH,hp⟩ := pull Z cl pr sub
  let u := fun (t : ℝ) (x : AlgPt π) => ∃ n : ℕ, t = n ∧ n ∈ attained f ∧ n ∉ E ∧ x = P n
  have tr : ∀ᶠ t : ℝ in atTop, ∀ x, u t x →
      ∃ F : FieldOfDefinition x, Module.finrank K F.F ≤ 1 ∧ a * Real.log t - b ≤ l x -
        (normalizedLogDiscriminant F.F + count M D.support F.desc + ε * B x) := by
    obtain ⟨T,hT⟩ := eventually_atTop.mp exc
    filter_upwards [eventually_ge_atTop (T:ℝ)] with t ht
    rintro x ⟨n,rfl,hn,he,rfl⟩
    exact (hT n (Nat.cast_le.mp ht) hn he).2
  refine ⟨H,hH,?_⟩
  filter_upwards [hp,exc,tendsto_natCast_atTop_atTop.eventually (c l B hl hB u a b ha tr)]
    with n h₁ h₂ h₃
  intro hn
  by_cases he : n ∈ E
  · exact Or.inl he
  exact Or.inr ⟨z n,(h₂ hn he).1,h₁ hn he (h₃ (P n) ⟨n,rfl,hn,he,rfl⟩)⟩
end

def Mixed (f : BinaryPolynomial) : Prop :=
  ∃ (D : ℕ) (E : Set ℕ), Clears f D ∧ Boxed (scaledForm D f) E ∧
    Eligible (scaledForm D f) E

theorem mixedSaving (cap : Capture) (f : BinaryPolynomial)
    (hf : ∀ z, 0 ≤ integerEvaluation f z) (h : Mixed f) : Saving f := by
  obtain ⟨D,E,cl,box,e⟩ := h
  obtain ⟨H,hH,cut⟩ := eligibleCut cap e
  have th := thinTail (thinUnion (boxedThin box) (cutThin _ H (scaledThin hf D) hH)) cut
  have bound := transfer hf (U := Set.univ) cl (thinTail th
    (Eventually.of_forall fun _ ⟨z,_,hz⟩ => ⟨z,hz⟩))
  obtain ⟨K,δ,hδ,b⟩ := bound
  refine ⟨K,δ,hδ,b.mono fun N p T ht => p T fun r hr => ?_⟩
  obtain ⟨⟨z,hz⟩,hu⟩ := ht r hr
  exact ⟨⟨z,Set.mem_univ _,hz⟩,hu⟩

end Split55
end

noncomputable section
namespace Split55
open Polynomial Filter Row27 Seat54
open PolynomialValues.Arithmetic.Deduction.BinaryValues
set_option maxHeartbeats 1500000

theorem gridFrom (P : ℚ[X]) {i : ℕ} {a : ℤ} (h : P.eval (i:ℚ) = a) :
    ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, q ∣ n → ∃ z : ℤ, P.eval ((i+n:ℕ):ℚ) = z := by
  obtain ⟨q,hq,k⟩ := clearOne (P.comp (C (i:ℚ)+X))
  refine ⟨q,hq,fun n hn => ?_⟩
  obtain ⟨j,hj⟩ := k n hn
  simp only [eval_comp,eval_add,eval_X,eval_C,add_zero,h] at hj
  exact ⟨a+j,by rw [Nat.cast_add,Int.cast_add,hj]⟩

theorem noArcGraph {s t : ℝ} {f : BinaryPolynomial} (hs : s < t)
    (h : ArcPair s t (liftRat f)) (P : Seat54.Pair) :
    ∀ᶠ n : ℕ in atTop, ¬Hit s t f 0 1 P n := by
  by_contra h'
  have fr : ∃ᶠ n : ℕ in atTop, Hit s t f 0 1 P n := h'
  have eq := hitIdentity fr
  simp only [Nat.cast_zero,map_zero,zero_add,pow_one] at eq
  let A := P.1.map (algebraMap ℚ ℝ)
  let B := P.2.map (algebraMap ℚ ℝ)
  obtain ⟨N,hN⟩ := sector_tail A B hs
  obtain ⟨i,⟨z,hz,_,hx,hy⟩,hi⟩ := (fr.and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N))).exists
  have path : (A.eval (i:ℝ),B.eval (i:ℝ)) ∈
      PolynomialValues.Arithmetic.Deduction.AnySector.sector s t := by
    unfold A B
    rw [castEval,castEval,hx,hy,Rat.cast_intCast,Rat.cast_intCast]
    exact hz
  obtain ⟨a,ha,ax⟩ := gridFrom _ hx
  obtain ⟨b,hb,ay⟩ := gridFrom _ hy
  refine no_section hs h ⟨a*b,i,A,B,by positivity,Eventually.of_forall fun n => ?_⟩
  let m := i+a*b*n
  obtain ⟨x,ex⟩ := ax (a*b*n) ((dvd_mul_right a b).trans (dvd_mul_right _ _))
  obtain ⟨y,ey⟩ := ay (a*b*n) ((dvd_mul_left b a).trans (dvd_mul_right _ _))
  have hv := congrArg (Polynomial.eval (m:ℚ)) eq
  rw [specialize,ex,ey,eval_X] at hv
  have vl : value (liftRat f) (x,y) = m := by
    rw [lifted_value,show integerEvaluation f (x,y) = (m:ℚ) from hv,Rat.cast_natCast]
  have xa : A.eval (m:ℝ) = x := by unfold A; rw [castEval,ex,Rat.cast_intCast]
  have ya : B.eval (m:ℝ) = y := by unfold B; rw [castEval,ey,Rat.cast_intCast]
  have cm := hN (i:ℝ) (m:ℝ) hi (hi.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))) path
  rw [xa,ya] at cm
  exact ⟨(x,y),cm,by rw [vl]; unfold m; push_cast; rfl,by rw [vl]; exact xa,by rw [vl]; exact ya⟩

def arcLevels (s t : ℝ) (f H : BinaryPolynomial) : Set ℕ :=
  {n | ∃ z ∈ cone s t, integerEvaluation f z = n ∧ integerEvaluation H z = 0}

theorem arcCutThin {s t : ℝ} {f : BinaryPolynomial} (hs : s < t)
    (h : ArcPair s t (liftRat f)) (H : BinaryPolynomial) (hH : H ≠ 0) :
    Thin (arcLevels s t f H) := by
  obtain ⟨L,G,hg,hh⟩ := positiveResolution f H 0 1 one_pos hH
  apply thinTail (rareListThin G hg)
  have tail : ∀ᶠ n : ℕ in atTop, ∀ p ∈ L, ∀ z : Plane, z ∈ cone s t →
      value (liftRat f) z = ((0:ℕ):ℝ)+(n:ℝ)^1 → graphAt p.1 n z.1 → graphAt p.2 n z.2 → False := by
    refine (eventually_all_finset L).mpr fun p _ => ?_
    filter_upwards [noArcGraph hs h (quotPair p),rationalTail p.1.1 p.1.2,
      rationalTail p.2.1 p.2.2] with n hn hx hy
    exact fun z hz hv a b => hn ⟨z,hz,hv,hx _ a.1 a.2,hy _ b.1 b.2⟩
  filter_upwards [tail,hh] with n hn h'
  rintro ⟨z,hz,he,hv⟩
  have hw : value (liftRat f) z = ((0:ℕ):ℝ)+(n:ℝ)^1 := by simp [lifted_value,he]
  apply (h' z hw hv).resolve_left
  rintro ⟨p,hp,hx,hy⟩
  exact hn p hp z hz hw hx hy

theorem twoCuts {s t : ℝ} {f H J : BinaryPolynomial} {r a b : ℕ}
    (hs : s < t) (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    (h : Cut s t f r a H) (j : Cut s t f r b J) :
    TwoCovers s t f ∧ ¬ArcPair s t (liftRat f) := by
  obtain ⟨L,hL⟩ := resolveCut h (resolvePlane _ _ _ _ ha h.1)
  obtain ⟨R,hR⟩ := resolveCut j (resolvePlane _ _ _ _ hb j.1)
  exact ⟨commonStep hs ha hb hc hL hR, excludeArc hs ha hb hc hL hR⟩

theorem modelObstruction {s t : ℝ} {f : BinaryPolynomial} {r a b : ℕ} (cap : Capture)
    (hs : s < t) (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    (m : Incidence s t f r a) (n : Incidence s t f r b) : ¬ArcPair s t (liftRat f) := by
  intro h
  obtain ⟨_,p⟩ := captureCut cap m h
  obtain ⟨_,q⟩ := captureCut cap n h
  exact (twoCuts hs ha hb hc p q).2 h

theorem nonlinear (e : ℕ) (he : 0 < e) :
    Resolution ((MvPolynomial.X 0)^2) 0 e (MvPolynomial.X 1 - MvPolynomial.X 0^3) := by
  apply positiveResolution _ _ _ _ he
  intro bad
  have h := congrArg (fun p => integerEvaluation p (0,1)) bad
  norm_num [integerEvaluation,evaluation] at h

theorem nontrivialCut (m : ℕ) : Cut 0 (Real.arctan 1) (MvPolynomial.X 1)
    0 m (MvPolynomial.X 0 - MvPolynomial.X 1^3) := by
  obtain ⟨E,hE,_⟩ := wideExample m
  refine ⟨?_,E,hE,(eventually_ge_atTop (1:ℕ)).mono fun n hn _ => ⟨(((n:ℤ)^m)^3,(n:ℤ)^m),?_,?_,?_⟩⟩
  · intro bad
    have h := congrArg (fun p => integerEvaluation p (1,0)) bad
    norm_num [integerEvaluation,evaluation] at h
  · apply (slopeArc 1 _ _ one_pos).mpr
    push_cast
    have hn' : 1 ≤ (n:ℝ)^m := one_le_pow₀ (by exact_mod_cast hn)
    exact ⟨by positivity,by positivity,by rw [one_mul]; exact le_self_pow₀ hn' (by decide)⟩
  · simp [value,liftRat]
  · simp [integerEvaluation,evaluation]

end Split55
end

noncomputable section
namespace Split55
open Polynomial Filter Row27 Seat54
open PolynomialValues.Arithmetic.Deduction.BinaryValues

def BoxesOnly (f : BinaryPolynomial) : Prop :=
  ∃ D : ℕ, Clears f D ∧ Boxed (scaledForm D f) (attained (scaledForm D f))

theorem boxesSaving (f : BinaryPolynomial) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (h : BoxesOnly f) : Saving f := by
  obtain ⟨D,hD,b⟩ := h
  have q := transfer hf (U := Set.univ) hD (thinTail (boxedThin b)
    (Eventually.of_forall fun _ ⟨z,_,hz⟩ => ⟨z,hz⟩))
  obtain ⟨K,δ,hδ,p⟩ := q
  refine ⟨K,δ,hδ,p.mono fun N u T ht => u T fun r hr => ?_⟩
  obtain ⟨⟨z,hz⟩,hu⟩ := ht r hr
  exact ⟨⟨z,Set.mem_univ _,hz⟩,hu⟩

def OpenCounts : Prop :=
  Capture → ∀ f : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬SingleParameter Set.univ (value (liftRat f)) →
    (∀ g h : BinaryPolynomial, f ≠ g^2+h^4) → ¬ParityLevels f →
    ¬BoxesOnly f → ¬Mixed f → Saving f

theorem reducedCounts (h : OpenCounts) : RemainingCounts := by
  intro cap f hf hs hg hp
  by_cases b : BoxesOnly f
  · exact boxesSaving f hf b
  by_cases m : Mixed f
  · exact mixedSaving cap f hf m
  exact h cap f hf hs hg hp b m

theorem cover (geo : Geometry) : CoverArithmetic := coverArrow geo resolvePlane

theorem conditional (tv : TVSpec) (geo : Geometry) (cnt : RemainingCounts) :
    PolynomialValues.Statement := conditionalStatement tv geo resolvePlane cnt

theorem reduced (tv : TVSpec) (geo : Geometry) (cnt : OpenCounts) :
    PolynomialValues.Statement := conditional tv geo (reducedCounts cnt)

end Split55
end
