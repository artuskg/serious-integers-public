import R27Surface59

noncomputable section
namespace Blowup60
open Module Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-! The additive index is used only with finite cokernel. All dimensions are
over the ground field, even for a non-rational centre. -/
section Index
variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℚ U] [Module ℚ V] [Module ℚ W]

abbrev Coker (f : U →ₗ[ℚ] V) := V ⧸ f.range
def col (f : U →ₗ[ℚ] V) := finrank ℚ (Coker f)
def Good (f : U →ₗ[ℚ] V) : Prop := Function.Injective f ∧ Module.Finite ℚ (Coker f)

/-- For g injective the first map is [v] ↦ [g v], and the second is
[w] ↦ [w]. Identify the kernel of the second by the image of the first. -/
theorem composition (f : U →ₗ[ℚ] V) (g : V →ₗ[ℚ] W) (hg : Function.Injective g) :
    (Module.Finite ℚ (Coker (g.comp f)) ↔
      Module.Finite ℚ (Coker f) ∧ Module.Finite ℚ (Coker g)) ∧
    (Module.Finite ℚ (Coker (g.comp f)) → col (g.comp f) = col g + col f) := by
  let A := (g.comp f).range
  let h := A.mkQ.comp g
  have ker : h.ker = f.range := by
    dsimp only [h,A]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, LinearMap.range_comp,
      Submodule.comap_map_eq_of_injective hg]
  let e : Coker f ≃ₗ[ℚ] h.range :=
    (Submodule.quotEquivOfEq _ _ ker.symm).trans h.quotKerEquivRange
  let q : ((W ⧸ A) ⧸ h.range) ≃ₗ[ℚ] Coker g :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_comp g A.mkQ)).trans
      (Submodule.quotientQuotientEquivQuotient A g.range (LinearMap.range_comp_le_range f g))
  change (Module.Finite ℚ (W ⧸ A) ↔ _) ∧ (Module.Finite ℚ (W ⧸ A) → _)
  refine ⟨⟨fun _ => ⟨Module.Finite.equiv e.symm, Module.Finite.equiv q⟩, ?_⟩, ?_⟩
  · rintro ⟨hf,hg'⟩
    let := Module.Finite.equiv e
    let := Module.Finite.equiv q.symm
    exact Module.Finite.of_submodule_quotient h.range
  · intro _
    unfold col
    rw [← q.finrank_eq, e.finrank_eq]
    exact (Submodule.finrank_quotient_add_finrank h.range).symm

theorem Good.comp {f : U →ₗ[ℚ] V} {g : V →ₗ[ℚ] W} (hg : Good g) (hf : Good f) :
    Good (g.comp f) ∧ col (g.comp f) = col g + col f := by
  have h := composition f g hg.1
  have c := h.1.mpr ⟨hf.2,hg.2⟩
  exact ⟨⟨hg.1.comp hf.1,c⟩,h.2 c⟩

theorem finiteOuter {f : U →ₗ[ℚ] V} {g : V →ₗ[ℚ] W}
    (h : Good (g.comp f)) : Module.Finite ℚ (Coker g) := by
  let := h.2
  exact Module.Finite.equiv (Submodule.quotientQuotientEquivQuotient _ _
    (LinearMap.range_comp_le_range f g))

theorem factorLeft {f : U →ₗ[ℚ] V} {g : V →ₗ[ℚ] W}
    (h : Good (g.comp f)) (hg : Function.Injective g) :
    Good f ∧ col (g.comp f) = col g + col f :=
  ⟨⟨fun _ _ e => h.1 (congrArg g e),((composition f g hg).1.mp h.2).1⟩,
    (composition f g hg).2 h.2⟩
end Index

section Parameters
variable {R B : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
  [CommRing B] [Algebra ℚ B] [Algebra R B] [IsScalarTower ℚ R B]
  {K : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K] {k : ℕ}

/-- A parameter with a specified residue field, including the completed
local case and the affine parameter on the initial chart. -/
structure Parameter (R K : Type) [CommRing R] [Algebra ℚ R] [Field K] [Algebra ℚ K] where
  u : R
  ne : u ≠ 0
  red : R →ₗ[ℚ] K
  onto : Function.Surjective red
  kernel : ∀ x, red x = 0 ↔ u ∣ x

def series (K : Type) [Field K] [Algebra ℚ K] : Parameter (PowerSeries K) K where
  u := PowerSeries.X
  ne := PowerSeries.X_ne_zero
  red := (PowerSeries.coeff 0).restrictScalars ℚ
  onto := fun x => ⟨PowerSeries.C x,by
    change PowerSeries.coeff 0 _ = _
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]⟩
  kernel x := by
    change PowerSeries.coeff 0 x = 0 ↔ _
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.X_dvd_iff]

abbrev times (b : B) := LinearMap.mulLeft ℚ b

theorem unitIndex (B : Type) [CommRing B] [Algebra ℚ B] :
    Good (times (1 : B)) ∧ col (times (1 : B)) = 0 := by
  unfold Good col Coker times
  rw [LinearMap.mulLeft_one, LinearMap.range_id]
  exact ⟨⟨Function.injective_id, inferInstance⟩,finrank_zero_of_subsingleton⟩

theorem parameterIndex (P : Parameter R K) (b : Basis (Fin k) R B) :
    Good (times (algebraMap R B P.u)) ∧
    col (times (algebraMap R B P.u)) = finrank ℚ K * k := by
  let t := times (algebraMap R B P.u)
  let s := (P.red.compLeft (Fin k)).comp (b.equivFun.restrictScalars ℚ).toLinearMap
  have app (x : B) (i : Fin k) : s x i = P.red (b.equivFun x i) := rfl
  have surj : Function.Surjective s := by
    intro y
    choose z hz using fun i => P.onto (y i)
    refine ⟨b.equivFun.symm z,?_⟩
    funext i
    rw [app,LinearEquiv.apply_symm_apply,hz]
  have act (x : B) : t x = P.u • x := (Algebra.smul_def _ _).symm
  have ker : s.ker = t.range := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      have he (i : Fin k) : P.u ∣ b.equivFun x i :=
        (P.kernel _).mp ((app x i).symm.trans (congrFun h i))
      choose z hz using he
      refine ⟨b.equivFun.symm z,b.equivFun.injective ?_⟩
      rw [act,map_smul,LinearEquiv.apply_symm_apply]
      exact funext fun i => (hz i).symm
    · rintro ⟨y,rfl⟩
      funext i
      rw [app, act, map_smul]
      exact (P.kernel _).mpr ⟨_,rfl⟩
  let e : Coker t ≃ₗ[ℚ] (Fin k → K) :=
    (Submodule.quotEquivOfEq _ _ ker.symm).trans (s.quotKerEquivOfSurjective surj)
  let := b.isTorsionFree
  refine ⟨⟨?_,Module.Finite.equiv e.symm⟩, e.finrank_eq.trans ?_⟩
  · intro x y h
    apply smul_right_injective B P.ne
    exact (act x).symm.trans (h.trans (act y))
  · simp [finrank_pi_fintype,mul_comm]

theorem powerIndex (P : Parameter R K) (b : Basis (Fin k) R B) (n : ℕ) :
    Good (times (algebraMap R B (P.u ^ n))) ∧
    col (times (algebraMap R B (P.u ^ n))) = finrank ℚ K * k * n := by
  induction n with
  | zero => simpa using unitIndex B
  | succ n ih =>
    have h := parameterIndex P b
    have e : times (algebraMap R B (P.u ^ (n+1))) =
        (times (algebraMap R B (P.u ^ n))).comp (times (algebraMap R B P.u)) := by
      ext x
      simp [times,pow_succ]
    rw [e]
    obtain ⟨g,t⟩ := ih.1.comp h.1
    exact ⟨g,by rw [t,ih.2,h.2,Nat.mul_succ]⟩
end Parameters

section Lattice
variable {R B D : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
  [CommRing B] [Algebra ℚ B] [Algebra R B] [IsScalarTower ℚ R B]
  [CommRing D] [Algebra ℚ D] [Algebra R D] [IsScalarTower ℚ R D]
  {K : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K] {k : ℕ}

omit [Module.Finite ℚ K] in
/-- Finite colength forces a non-zero-divisor. A nonzero scalar in
the principal ideal is obtained by restricting the quotient map to R. -/
theorem regularOfFinite (P : Parameter R K) (b : Basis (Fin k) R B) (z : B)
    (h : Module.Finite ℚ (Coker (times z))) : Function.Injective (times z) := by
  let L := (times z).range.mkQ.comp (IsScalarTower.toAlgHom ℚ R B).toLinearMap
  have notinj : ¬ Function.Injective L := by
    intro hinj
    have := Module.Finite.of_injective L hinj
    have s := LinearMap.surjective_of_injective (f := times P.u)
      (show Function.Injective (times P.u) from fun _ _ e => mul_left_cancel₀ P.ne e)
    obtain ⟨x,hx⟩ := P.onto 1
    obtain ⟨y,hy⟩ := s x
    exact one_ne_zero (hx.symm.trans ((P.kernel x).mpr ⟨y,hy.symm⟩))
  obtain ⟨r,hr,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.ker_eq_bot.mp notinj)
  have mem : algebraMap R B r ∈ (times z).range := by
    rw [← Submodule.ker_mkQ (times z).range]
    exact hr
  obtain ⟨a,ha⟩ := mem
  change z * a = algebraMap R B r at ha
  let := b.isTorsionFree
  intro x y e
  change z*x = z*y at e
  apply smul_right_injective B ne
  change r • x = r • y
  rw [Algebra.smul_def, Algebra.smul_def, ← ha, mul_comm z, mul_assoc,mul_assoc,e]

/-- The reverse lattice map need only be linear. Its two composites
are multiplication by a nonzero conductor. -/
theorem lattice (P : Parameter R K) (b : Basis (Fin k) R B) (c : Basis (Fin k) R D)
    (i : B →ₐ[R] D) (diag : ∀ j, i (b j) = P.u ^ (j : ℕ) • c j) :
    Good (i.toLinearMap.restrictScalars ℚ) := by
  let j := b
  let v : D →ₗ[R] B := c.constr R (fun l => P.u ^ (k-l.val) • j l)
  have a : v.comp i.toLinearMap = P.u^k • (LinearMap.id : B →ₗ[R] B) := by
    apply b.ext
    intro l
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,diag,map_smul,
      LinearMap.smul_apply,LinearMap.id_apply]
    dsimp only [v,j]
    rw [Basis.constr_basis,smul_smul,← pow_add,Nat.add_sub_of_le l.isLt.le]
  have d : i.toLinearMap.comp v = P.u^k • (LinearMap.id : D →ₗ[R] D) := by
    apply c.ext
    intro l
    dsimp only [v,j,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply]
    rw [Basis.constr_basis,map_smul,AlgHom.toLinearMap_apply,diag,smul_smul,
      ← pow_add,Nat.sub_add_cancel l.isLt.le]
  have eq : (i.toLinearMap.restrictScalars ℚ).comp (v.restrictScalars ℚ) =
      times (algebraMap R D (P.u^k)) := by
    ext x
    exact (DFunLike.congr_fun d x).trans (Algebra.smul_def _ _)
  refine ⟨?_,finiteOuter (f := v.restrictScalars ℚ) (by rw [eq]; exact (powerIndex P c k).1)⟩
  let := b.isTorsionFree
  intro x y h
  apply smul_right_injective B (pow_ne_zero k P.ne)
  exact (DFunLike.congr_fun a x).symm.trans ((congrArg v h).trans (DFunLike.congr_fun a y))

/-- Comparison in the two Cartier divisors. No assumption of flatness
of the finite base scheme or of equal orders of the two sections. -/
theorem divisorDrop (P : Parameter R K) (b : Basis (Fin k) R B) (c : Basis (Fin k) R D)
    (i : B →ₐ[R] D) (diag : ∀ j, i (b j) = P.u ^ (j : ℕ) • c j) (z : B) (w : D)
    (transform : i z = algebraMap R D (P.u^k) * w)
    (finite : Module.Finite ℚ (Coker (times z))) :
    Good (times w) ∧ col (times w) + finrank ℚ K * k^2 = col (times z) := by
  let l := i.toLinearMap.restrictScalars ℚ
  have hi : Good l := lattice P b c i diag
  have orig : Good (times z) := ⟨regularOfFinite P b z finite,finite⟩
  obtain ⟨h,e⟩ := hi.comp orig
  have square : l.comp (times z) = (times (i z)).comp l := by
    ext x
    exact map_mul i z x
  rw [square] at h e
  have fin := finiteOuter h
  have inj := regularOfFinite P c (i z) fin
  have lhs := (composition l (times (i z)) inj).2 h.2
  have g : Good (times (i z)) := ⟨inj,fin⟩
  have fac : times (i z) = (times (algebraMap R D (P.u^k))).comp (times w) := by
    ext x
    simp only [transform,times,LinearMap.comp_apply,LinearMap.mulLeft_apply,mul_assoc]
  rw [fac] at g lhs e
  obtain ⟨a,t⟩ := powerIndex P c k
  obtain ⟨u,v⟩ := factorLeft g a.1
  refine ⟨u,?_⟩
  rw [v,t] at lhs
  rw [pow_two,← mul_assoc]
  omega
end Lattice

section Common
variable {R : Type} [CommRing R] [Algebra ℚ R]

abbrev Common (p z : R[X]) := Coker (times (AdjoinRoot.mk p z))

def projection (p z : R[X]) : R[X] →ₗ[ℚ] Common p z :=
  (times (AdjoinRoot.mk p z)).range.mkQ.comp
    ((AdjoinRoot.mkₐ p).toLinearMap.restrictScalars ℚ)

theorem projection_onto (p z : R[X]) : Function.Surjective (projection p z) :=
  (Submodule.mkQ_surjective _).comp AdjoinRoot.mk_surjective

theorem projection_kernel (p z f : R[X]) :
    projection p z f = 0 ↔ f ∈ Ideal.span {p,z} := by
  change (times (AdjoinRoot.mk p z)).range.mkQ (AdjoinRoot.mk p f) = 0 ↔ _
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ,LinearMap.mem_range,Ideal.mem_span_pair]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective x
    change AdjoinRoot.mk p z * AdjoinRoot.mk p b = _ at hx
    rw [← map_mul] at hx
    obtain ⟨a,ha⟩ := AdjoinRoot.mk_eq_mk.mp hx.symm
    exact ⟨a,b,by rw [mul_comm a,mul_comm b,← ha,sub_add_cancel]⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨AdjoinRoot.mk p b,by simp [times,AdjoinRoot.mk_self,mul_comm]⟩

/-- The additive quotient just measured is the common scheme's coordinate
algebra as a rational vector space. -/
def commonEquiv (p z : R[X]) :
    (R[X] ⧸ Ideal.span {p,z}) ≃ₗ[ℚ] Common p z := by
  let m := (Ideal.Quotient.mkₐ ℚ (Ideal.span {p,z})).toLinearMap
  have eq : m.ker = (projection p z).ker := by
    ext f
    rw [LinearMap.mem_ker,LinearMap.mem_ker,projection_kernel]
    exact Ideal.Quotient.eq_zero_iff_mem
  exact ((m.quotKerEquivOfSurjective Ideal.Quotient.mk_surjective).symm.trans
    (Submodule.quotEquivOfEq _ _ eq)).trans
    ((projection p z).quotKerEquivOfSurjective (projection_onto p z))

def powers {p : R[X]} (h : p.Monic) {k : ℕ} (e : p.natDegree = k) :
    Basis (Fin k) R (AdjoinRoot p) :=
  (AdjoinRoot.powerBasis' h).basis.reindex (finCongr ((AdjoinRoot.powerBasis'_dim h).trans e))

omit [Algebra ℚ R] in
theorem powers_apply {p : R[X]} (h : p.Monic) {k : ℕ} (e : p.natDegree = k) (i : Fin k) :
    powers h e i = AdjoinRoot.root p ^ i.val := by
  rw [powers,Basis.reindex_apply,PowerBasis.basis_eq_pow,AdjoinRoot.powerBasis'_gen]
  rfl

variable [IsDomain R] {K : Type} [Field K] [Algebra ℚ K] {k : ℕ} {p q z w : R[X]}

def chart (u : R) (p : R[X]) := p.comp (C u * X)

theorem strict (P : Parameter R K) (hp : p.Monic) (deg : p.natDegree = k)
    (e : chart P.u p = C (P.u^k) * q) :
    q.Monic ∧ q.natDegree = k ∧ ¬ C P.u ∣ q := by
  have n : (C P.u * X).natDegree = 1 := by rw [natDegree_C_mul P.ne,natDegree_X]
  have d := congrArg natDegree e
  rw [chart,natDegree_comp,n,deg,mul_one,natDegree_C_mul (pow_ne_zero k P.ne)] at d
  have t := congrArg leadingCoeff e
  rw [chart,leadingCoeff_comp (by omega),hp,deg,leadingCoeff_mul,leadingCoeff_C,
    leadingCoeff_X,mul_one,one_mul,leadingCoeff_mul,leadingCoeff_C] at t
  have hq : q.Monic := by
    apply mul_left_cancel₀ (pow_ne_zero k P.ne)
    rwa [mul_one,eq_comm]
  refine ⟨hq,d.symm,?_⟩
  intro div
  have hu := (C_dvd_iff_dvd_coeff _ _).mp div q.natDegree
  rw [hq.coeff_natDegree] at hu
  obtain ⟨r,hr⟩ := P.onto 1
  exact one_ne_zero (hr.symm.trans ((P.kernel r).mpr (dvd_trans hu (one_dvd r))))

def substitution (P : Parameter R K) (e : chart P.u p = C (P.u^k) * q) :
    AdjoinRoot p →ₐ[R] AdjoinRoot q :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId R _) (algebraMap R _ P.u * AdjoinRoot.root q)
    (by
      change aeval (algebraMap R _ P.u * AdjoinRoot.root q) p = 0
      have h := congrArg (aeval (AdjoinRoot.root q)) e
      rw [chart,aeval_comp,map_mul,aeval_C,aeval_X,map_mul,
        AdjoinRoot.aeval_eq q, AdjoinRoot.mk_self,mul_zero] at h
      exact h)

omit [IsDomain R] in
theorem substitution_mk (P : Parameter R K) (e : chart P.u p = C (P.u^k) * q) (f : R[X]) :
    substitution P e (AdjoinRoot.mk p f) = AdjoinRoot.mk q (chart P.u f) := by
  rw [← AdjoinRoot.aeval_eq,← AdjoinRoot.aeval_eq,chart,aeval_comp,map_mul,aeval_C,aeval_X,
    ← Polynomial.aeval_algHom_apply]
  simp only [substitution,AdjoinRoot.liftAlgHom_root]

variable [Module.Finite ℚ K]

/-- Actual one-chart length formula. The input divisor is monic of
degree equal to its order after choosing a transverse projection. -/
theorem closedDrop (P : Parameter R K) (hp : p.Monic) (deg : p.natDegree = k)
    (a : chart P.u p = C (P.u^k) * q) (b : chart P.u z = C (P.u^k) * w)
    (h : Module.Finite ℚ (Common p z)) :
    Module.Finite ℚ (Common q w) ∧
    finrank ℚ (Common q w) + finrank ℚ K * k^2 = finrank ℚ (Common p z) := by
  obtain ⟨hq,d,_⟩ := strict P hp deg a
  have diag (j : Fin k) : substitution P a (powers hp deg j) =
      P.u ^ j.val • powers hq d j := by
    rw [powers_apply,powers_apply,map_pow,Algebra.smul_def,map_pow]
    simp only [substitution,AdjoinRoot.liftAlgHom_root,mul_pow]
  have fac : substitution P a (AdjoinRoot.mk p z) =
      algebraMap R _ (P.u^k) * AdjoinRoot.mk q w := by
    rw [substitution_mk,b,map_mul,AdjoinRoot.mk_C]
    rfl
  obtain ⟨g,t⟩ := divisorDrop P _ _ _ diag _ _ fac h
  exact ⟨g.2,t⟩

theorem horizontal (P : Parameter R K) (hp : p.Monic) (deg : p.natDegree = k) (n : ℕ) :
    Module.Finite ℚ (Common p (C (P.u^n))) ∧
    finrank ℚ (Common p (C (P.u^n))) = finrank ℚ K * k * n := by
  obtain ⟨g,t⟩ := powerIndex P (powers hp deg) n
  unfold Common
  rw [AdjoinRoot.mk_C]
  exact ⟨g.2,t⟩

def affine : Parameter ℚ[X] ℚ where
  u := X
  ne := X_ne_zero
  red := lcoeff ℚ 0
  onto := fun x => ⟨C x,coeff_C_zero⟩
  kernel _ := X_dvd_iff.symm

theorem initial {p : ℚ[X][X]} (hp : p.Monic) (n : ℕ) (deg : p.natDegree = n) :
    Module.Finite ℚ (Common p (C (X^n))) ∧ finrank ℚ (Common p (C (X^n))) = n^2 := by
  simpa only [affine,finrank_self,one_mul,pow_two] using! horizontal affine hp deg n
end Common

section Centre
variable {R : Type} [CommRing R]

def centre (u : R) := Ideal.span ({C u, X} : Set R[X])

theorem divide {u : R} {k : ℕ} {p : R[X]} (hp : p ∈ centre u ^ k) :
    C (u^k) ∣ chart u p := by
  let m := compRingHom (C u * X)
  have a : Ideal.map m (centre u) ≤ Ideal.span {C u} := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro f (rfl|h)
    · change (C u).comp (C u * X) ∈ Ideal.span {C u}
      rw [C_comp,Ideal.mem_span_singleton]
    · have : f = X := h
      subst f
      change X.comp (C u * X) ∈ Ideal.span {C u}
      rw [X_comp,Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
  have d := Ideal.mem_map_of_mem m hp
  rw [Ideal.map_pow] at d
  have e := (show (Ideal.map m (centre u))^k ≤ (Ideal.span {C u})^k from pow_le_pow_left' a k) d
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,← map_pow] at e
  exact e

variable [Algebra ℚ R] [IsDomain R] {K : Type} [Field K] [Algebra ℚ K]
  {k : ℕ} {p q z : R[X]}

theorem exactOrder (P : Parameter R K) (hp : p.Monic) (deg : p.natDegree = k)
    (h : p ∈ centre P.u ^ k) : p ∉ centre P.u ^ (k+1) := by
  obtain ⟨q,a⟩ := divide h
  intro extra
  obtain ⟨s,t⟩ := divide extra
  apply (strict P hp deg a).2.2
  refine ⟨s,?_⟩
  apply mul_left_cancel₀ (show C (P.u^k) ≠ 0 from C_ne_zero.mpr (pow_ne_zero k P.ne))
  rw [← a,t,pow_succ,map_mul,mul_assoc]

/-- Both transforms are constructed from membership in the actual
centre power. The first cannot vanish identically on the exceptional. -/
theorem advance [Module.Finite ℚ K] (P : Parameter R K) (hp : p.Monic) (deg : p.natDegree = k)
    (a : p ∈ centre P.u ^ k) (b : z ∈ centre P.u ^ k)
    (finite : Module.Finite ℚ (Common p z)) :
    p ∉ centre P.u ^ (k+1) ∧ ∃ q w : R[X],
      chart P.u p = C (P.u^k) * q ∧ chart P.u z = C (P.u^k) * w ∧
      q.Monic ∧ q.natDegree = k ∧ ¬ C P.u ∣ q ∧ Module.Finite ℚ (Common q w) ∧
      finrank ℚ (Common q w) + finrank ℚ K * k^2 = finrank ℚ (Common p z) := by
  obtain ⟨q,e⟩ := divide a
  obtain ⟨w,t⟩ := divide b
  obtain ⟨hq,d,s⟩ := strict P hp deg e
  exact ⟨exactOrder P hp deg a,q,w,e,t,hq,d,s,closedDrop P hp deg e t finite⟩
end Centre

section Second
variable {R B : Type} [CommRing R] [CommRing B] {p z w : R[X]} {k : ℕ}

theorem chartCoeff (u : R) (p : R[X]) (i : ℕ) :
    (chart u p).coeff i = p.coeff i * u^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [chart,add_comp,coeff_add,add_mul] at *; rw [hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,chart,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← mul_assoc,
      ← map_pow,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst i
      rfl
    · exact (zero_mul _).symm

theorem lowerCoeff [IsDomain R] {u : R} (ne : u ≠ 0)
    (a : C (u^k) ∣ chart u p) {i : ℕ} (h : i ≤ k) : u^(k-i) ∣ p.coeff i := by
  have e := (C_dvd_iff_dvd_coeff _ _).mp a i
  rw [chartCoeff] at e
  apply (mul_dvd_mul_iff_right (pow_ne_zero i ne)).mp
  rwa [← pow_add,Nat.sub_add_cancel h]

/-- In the second chart u = vs. The normalized first equation is
1 modulo s, so the missing direction s = 0 contributes nothing.
The equation is valid without inverting v, including on the exceptional. -/
theorem secondChart [IsDomain R] {u : R} (ne : u ≠ 0)
    (hp : p.Monic) (deg : p.natDegree = k) (a : C (u^k) ∣ chart u p)
    (f : R →+* B) (v s : B) (rel : f u = v*s) :
    ∃ r : B, eval₂ f v p = v^k * (1 + s*r) := by
  have D : v^k * s ∣ ∑ i ∈ Finset.range k, f (p.coeff i) * v^i := by
    apply Finset.dvd_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    obtain ⟨b,hb⟩ := lowerCoeff ne a h.le
    obtain ⟨c,hc⟩ := dvd_pow_self s (Nat.sub_pos_of_lt h).ne'
    refine ⟨c * f b,?_⟩
    rw [hb,map_mul,map_pow,rel,mul_pow,hc]
    calc
      _ = v^(k-i+i) * s * (c*f b) := by rw [pow_add]; ring
      _ = _ := by rw [Nat.sub_add_cancel h.le]
  obtain ⟨r,hr⟩ := D
  refine ⟨r,?_⟩
  conv => lhs; arg 3; rw [p.as_sum_range_C_mul_X_pow]
  rw [eval₂_finsetSum,Finset.sum_range_succ,hp.coeff_natDegree,deg]
  simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,map_one,one_mul,hr]
  ring

theorem secondDivide {u : R} (hz : z ∈ centre u ^ k)
    (f : R →+* B) (v s : B) (rel : f u = v*s) :
    v^k ∣ eval₂ f v z := by
  let m := eval₂RingHom f v
  have a : Ideal.map m (centre u) ≤ Ideal.span {v} := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro b (rfl|h)
    · change eval₂ f v (C u) ∈ Ideal.span {v}
      rw [eval₂_C,rel,Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    · have : b = X := h
      subst b
      change eval₂ f v X ∈ Ideal.span {v}
      rw [eval₂_X,Ideal.mem_span_singleton]
  have d := Ideal.mem_map_of_mem m hz
  rw [Ideal.map_pow] at d
  have e := (show (Ideal.map m (centre u))^k ≤ (Ideal.span {v})^k from pow_le_pow_left' a k) d
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at e
  exact e

theorem transition [IsDomain B] (v s r t : B) (nv : v ≠ 0)
    (e : v^k*r = (v*s)^k*t) : r = s^k*t := by
  apply mul_left_cancel₀ (pow_ne_zero k nv)
  rwa [mul_pow,mul_assoc] at e
end Second

section Integral
open Seat58 Seat59 OAI.NumberTheory.Vojta CategoryTheory AlgebraicGeometry
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

variable (A : Subring Kxy)

abbrev points (I : Ideal A) : Set Kxy := Subtype.val '' (I : Set A)
abbrev contract (J : Ideal (rationalize A)) : Ideal A :=
  J.comap (Subring.inclusion (base_le A))

theorem contraction (J : Ideal (rationalize A)) :
    points A (contract A J) = points (rationalize A) J ∩ (A : Set Kxy) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨Subring.inclusion (base_le A) y,hy,rfl⟩,y.property⟩
  · rintro ⟨⟨y,hy,rfl⟩,h⟩
    exact ⟨⟨_,h⟩,hy,rfl⟩

theorem scalars (I : Ideal A) (n : ℕ) (z : Kxy) (hz : z ∈ points A I) :
    n*z ∈ points A I := by
  obtain ⟨a,ha,rfl⟩ := hz
  exact ⟨n*a,I.mul_mem_left _ ha,by simp⟩

theorem inside (I : Ideal A) : points A I ⊆ (A : Set Kxy) := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

abbrev patch (I : Ideal A) (d : Kxy) := rees A (points A I) d

/-- A genuine pullback of affine schemes for each contraction chart. -/
theorem fibre (J : Ideal (rationalize A)) (d : Kxy) :
    let U := patch A (contract A J) d
    let V := patch (rationalize A) J d
    ∃ (ρ : U →+* V) (q : ℚ →+* V), Function.Injective ρ ∧ (∀ x, (ρ x : Kxy) = (x : Kxy)) ∧
      IsPullback (spMap ρ) (spMap q) (spMap (integersMap U))
        (spMap (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) := by
  dsimp only [patch]
  rw [contraction]
  exact reesFibre A _ (inside _ J) (scalars _ J) d

/-- On an open avoiding the support the contraction already contains 1,
including at primes dividing the denominators of generators elsewhere. -/
theorem away : contract A ⊤ = ⊤ ∧ patch A (contract A ⊤) 1 = A := by
  refine ⟨rfl,unchanged A _ _ (inside _ _) ?_⟩
  simp

theorem exceptional (I : Ideal A) {d : Kxy} (hd : d ∈ points A I) (ne : d ≠ 0)
    {z : Kxy} (hz : z ∈ points A I) :
    d ∈ patch A I d ∧ ∃ a ∈ patch A I d, z = d * a :=
  ⟨(show A ≤ patch A I d from le_sup_left) (inside A I hd),
    z/d,reesFraction _ _ _ hz,(mul_div_cancel₀ z ne).symm⟩

variable {A}

theorem clearBase {h : Kxy} (hh : h ∈ A) : A ≤ cleared A h hh :=
  fun _ hx => ⟨0,by simpa⟩

theorem clearLeast {B : Subring Kxy} {h : Kxy} (hh : h ∈ A)
    (ne : h ≠ 0) (a : A ≤ B) (b : h⁻¹ ∈ B) : cleared A h hh ≤ B := by
  rintro z ⟨n,hn⟩
  have t := B.mul_mem (a hn) (B.pow_mem b n)
  rwa [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero n ne)] at t

theorem clearLocalization {h : Kxy} (hh : h ∈ A) (ne : h ≠ 0) :
    letI := (Subring.inclusion (clearBase hh)).toAlgebra
    IsLocalization.Away (⟨h,hh⟩ : A) (cleared A h hh) := by
  let _ := (Subring.inclusion (clearBase hh)).toAlgebra
  apply IsLocalization.Away.mk
  · refine isUnit_iff_exists_inv.mpr ⟨⟨h⁻¹,1,by rw [pow_one,inv_mul_cancel₀ ne];exact A.one_mem⟩,
      Subtype.ext (mul_inv_cancel₀ ne)⟩
  · intro x
    obtain ⟨n,hn⟩ := x.property
    exact ⟨n,⟨_,hn⟩,Subtype.ext (by simp only [Subring.coe_mul,Subring.coe_pow];rfl)⟩
  · intro x y e
    obtain rfl := Subring.inclusion_injective (clearBase hh) e
    exact ⟨0,rfl⟩

/-- Ordered overlap, with both maps in the common function field.
Exchanging d and e gives the second localization by commutativity. -/
theorem overlap (I : Ideal A) {d e : Kxy} (hd : d ∈ points A I) (he : e ∈ points A I)
    (nd : d ≠ 0) (ne : e ≠ 0) :
    cleared (patch A I d) (e/d) (reesFraction _ _ _ he) = patch A I d ⊔ patch A I e := by
  let h := reesFraction A (points A I) d he
  apply le_antisymm
  · apply clearLeast h (div_ne_zero ne nd) le_sup_left
    rw [inv_div]
    exact (show patch A I e ≤ _ from le_sup_right) (reesFraction _ _ _ hd)
  · refine sup_le (clearBase h) (sup_le (le_sup_left.trans (clearBase h)) (Subring.closure_le.mpr ?_))
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨1,by
      change z/e*(e/d)^1 ∈ patch A I d
      rw [pow_one,div_mul_div_cancel₀ ne]
      exact reesFraction _ _ _ hz⟩

theorem overlapOpen (I : Ideal A) {d e : Kxy} (hd : d ∈ points A I) (he : e ∈ points A I)
    (nd : d ≠ 0) (ne : e ≠ 0) :
    IsOpenImmersion (spMap (Subring.inclusion
      (show patch A I d ≤ patch A I d ⊔ patch A I e from le_sup_left))) := by
  let h := reesFraction A (points A I) d he
  have op : IsOpenImmersion (spMap (Subring.inclusion (clearBase h))) := by
    let _ := (Subring.inclusion (clearBase h)).toAlgebra
    let _ := clearLocalization h (div_ne_zero ne nd)
    exact IsOpenImmersion.of_isLocalization (⟨e/d,h⟩ : patch A I d)
  have transport (T : Subring Kxy) (eq : cleared (patch A I d) (e/d) h = T)
      (l : patch A I d ≤ T) : IsOpenImmersion (spMap (Subring.inclusion l)) := by
    subst T
    exact op
  exact transport _ (overlap I hd he nd ne) le_sup_left

theorem rationalJoin (A B : Subring Kxy) :
    rationalize (A ⊔ B) = rationalize A ⊔ rationalize B := by
  refine le_antisymm ?_ (sup_le (rat_le le_sup_left) (rat_le le_sup_right))
  rintro x ⟨n,hn,h⟩
  have l : A ⊔ B ≤ rationalize A ⊔ rationalize B := sup_le_sup (base_le A) (base_le B)
  have i : (n : Kxy)⁻¹ ∈ rationalize A :=
    ⟨n,hn,by rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]; exact A.one_mem⟩
  have t := (rationalize A ⊔ rationalize B).mul_mem
    ((show rationalize A ≤ _ from le_sup_left) i) (l h)
  rwa [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)] at t

theorem overlapGeneric (A : Subring Kxy) (J : Ideal (rationalize A)) (d e : Kxy) :
    rationalize (patch A (contract A J) d ⊔ patch A (contract A J) e) =
      patch (rationalize A) J d ⊔ patch (rationalize A) J e := by
  unfold patch
  rw [rationalJoin,contraction,reesGeneric A _ (inside _ J) (scalars _ J),
    reesGeneric A _ (inside _ J) (scalars _ J)]

/-- All restriction composites, including both paths on a triple
intersection, are the same inclusion. -/
theorem restrictions {B T : Subring Kxy} (h : A ≤ B) (g : B ≤ T) :
    spMap (Subring.inclusion g) ≫ spMap (Subring.inclusion h) =
      spMap (Subring.inclusion (h.trans g)) := by
  unfold spMap
  rw [← Spec.map_comp]
  rfl

/-- Degree-zero Rees fractions with the power of the ideal retained. -/
def fractions (I : Ideal A) (d : A) (hd : d ∈ I) : Subring Kxy where
  carrier := {z | ∃ (n : ℕ) (a : A), a ∈ I^n ∧ z*d.val^n = a.val}
  zero_mem' := ⟨0,0,zero_mem _,by simp⟩
  one_mem' := ⟨0,1,by simp,by simp⟩
  neg_mem' := by
    rintro z ⟨n,a,h,e⟩
    exact ⟨n,-a,neg_mem h,by rw [neg_mul,e];rfl⟩
  mul_mem' := by
    rintro x y ⟨n,a,h,e⟩ ⟨m,b,g,t⟩
    exact ⟨n+m,a*b,by rw [pow_add]; exact Ideal.mul_mem_mul h g,
      by rw [pow_add,mul_mul_mul_comm,e,t];rfl⟩
  add_mem' := by
    rintro x y ⟨n,a,h,e⟩ ⟨m,b,g,t⟩
    refine ⟨n+m,a*d^m+d^n*b,?_,?_⟩
    · rw [pow_add]
      exact add_mem (Ideal.mul_mem_mul h (Ideal.pow_mem_pow hd m))
        (Ideal.mul_mem_mul (Ideal.pow_mem_pow hd n) g)
    · simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_pow,pow_add,add_mul,← e,← t]
      ring

theorem saturated (I : Ideal A) (d : A) (hd : d ∈ I) (ne : d.val ≠ 0) :
    patch A I d = fractions I d hd := by
  apply le_antisymm
  · refine sup_le ?_ (Subring.closure_le.mpr ?_)
    · intro x hx
      exact ⟨0,⟨x,hx⟩,by simp,by simp⟩
    · rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨1,a,by simpa,by rw [pow_one,div_mul_cancel₀ _ ne]⟩
  · have mem (n : ℕ) (a : A) (ha : a ∈ I^n) : a.val / d.val^n ∈ patch A I d := by
      induction n generalizing a with
      | zero =>
        rw [pow_zero,div_one]
        exact (show A ≤ patch A I d from le_sup_left) a.property
      | succ n ih =>
        rw [pow_succ] at ha
        refine Submodule.mul_induction_on ha ?_ ?_
        · intro x hx y hy
          rw [Subring.coe_mul,pow_succ,← div_mul_div_comm]
          exact (patch A I d).mul_mem (ih x hx) (reesFraction A (points A I) _ ⟨y,hy,rfl⟩)
        · intro x y hx hy
          rw [Subring.coe_add,add_div]
          exact (patch A I d).add_mem hx hy
    rintro z ⟨n,a,ha,e⟩
    rw [(eq_div_iff (pow_ne_zero n ne)).mpr e]
    exact mem n a ha
end Integral

open Seat58 Seat59 OAI.NumberTheory.Vojta CategoryTheory AlgebraicGeometry
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.op

section Plane
open CategoryTheory.Limits
variable {X Y U : Scheme.{0}}

/-- Universal property with the unit-ideal case written separately. -/
structure Blows (I : X.IdealSheafData) (p : Y ⟶ X) : Prop where
  cartier : IsEffectiveCartier (I.comap p)
  universal : ∀ {T : Scheme.{0}} (g : T ⟶ X), I.comap g = ⊤ ∨ IsEffectiveCartier (I.comap g) →
    ∃! h : T ⟶ Y, h ≫ p = g

theorem unchangedOpen {I : X.IdealSheafData} {p : Y ⟶ X} (b : Blows I p)
    (u : U ⟶ X) [IsOpenImmersion u] (unit : I.comap u = ⊤) :
    ∃ v : U ⟶ Y, IsOpenImmersion v ∧ IsPullback (𝟙 U) v u p := by
  obtain ⟨v,h,_⟩ := b.universal u (.inl unit)
  have eq : 𝟙 U ≫ u = v ≫ p := by rw [h,Category.id_comp]
  have pb : IsPullback (𝟙 U) v u p := by
    refine ⟨⟨eq⟩,⟨PullbackCone.IsLimit.mk eq (fun s => s.fst)
      (fun s => Category.comp_id _) ?_ ?_⟩⟩
    · intro s
      have t : I.comap (s.fst ≫ u) = ⊤ := by
        rw [Scheme.IdealSheafData.comap_comp,unit,Scheme.IdealSheafData.comap_top]
      exact (b.universal _ (.inl t)).unique (by rw [Category.assoc,h]) s.condition.symm
    · intro s m hm _
      rwa [Category.comp_id] at hm
  exact ⟨v,IsOpenImmersion.of_isPullback pb inferInstance,pb⟩

/-- The schematic closure of a reduced point has the reduced closure
ideal. Its support cannot gain points in the open in any characteristic. -/
theorem closureAway (G : IntegralPlane) (x : G.X) (hx : x ∉ Set.range G.base.ι) :
    (vanishing {G.j x}).comap G.u = ⊤ := by
  have out : G.j x ∉ Set.range G.u := fun h => hx (G.base.inside x h)
  have away : closure ({G.j x} : Set G.Y) ⊆ (Set.range G.u)ᶜ :=
    closure_minimal (Set.singleton_subset_iff.mpr out) G.u.isOpenEmbedding.isOpen_range.isClosed_compl
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  apply bot_unique
  intro y hy
  have m : G.u y ∈ ((vanishing {G.j x}).support : Set G.Y) := hy
  rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal] at m
  exact (away m ⟨y,rfl⟩).elim

theorem keepPlane (G : IntegralPlane) (x : G.X) (hx : x ∉ Set.range G.base.ι)
    {p : Y ⟶ G.Y} (b : Blows (vanishing {G.j x}) p) :
    ∃ v : sp (OpenPlane G.B) ⟶ Y, IsOpenImmersion v ∧ IsPullback (𝟙 _) v G.u p :=
  unchangedOpen b G.u (closureAway G x hx)

/-- Compose on the actual model, keeping the very same open and
obtaining the generic square by pasting. -/
theorem nextPlane (G : IntegralPlane) (x : G.X) (hx : x ∉ Set.range G.base.ι)
    {p : Y ⟶ G.Y} [IsProper p] (b : Blows (vanishing {G.j x}) p)
    (j : X ⟶ Y) (a : X ⟶ G.X) [Smooth (a ≫ G.π)] [IsIntegral X] [IsProper (a ≫ G.π)]
    (sq : IsPullback j a p G.j) :
    ∃ v : sp (OpenPlane G.B) ⟶ Y, IsPullback (𝟙 _) v G.u p ∧
      ∃ H : IntegralPlane, H.X = X ∧ H.Y = Y ∧ H.B = G.B ∧ HEq H.u v ∧ HEq H.j j := by
  let _ := G.project
  obtain ⟨v,hv,h⟩ := keepPlane G x hx b
  let H : IntegralPlane := ⟨X,a ≫ G.π,inferInstance,inferInstance,inferInstance,Y,
    p ≫ G.p,inferInstance,j,sq.paste_vert G.generic,G.B,G.pos,v,hv⟩
  exact ⟨v,h,H,rfl,rfl,rfl,HEq.rfl,HEq.rfl⟩
end Plane

section Models
attribute [local instance] MvPolynomial.gradedAlgebra
variable {f : BinaryPolynomial}

/-- Coordinates of the actual finite common scheme. -/
structure FiniteRing where
  A : Type
  ring : CommRing A
  alg : Algebra ℚ A
  fin : Module.Finite ℚ A
attribute [local instance] FiniteRing.ring FiniteRing.alg FiniteRing.fin

/-- One simultaneous model, its full integral plane, boundary, generating
pair and scheme of common zeros. The order test uses the stalk ideal. -/
structure State (f : BinaryPolynomial) where
  G : IntegralPlane
  full : G.B = 1
  total : IsIntegral G.Y
  dim : topologicalKrullDim G.X = 2
  snc : HasSimpleNormalCrossings (vanishing (Set.range G.base.ι)ᶜ)
  L : G.X.Modules
  line : IsLine L
  s : Fin 2 → Γ(L,⊤)
  Z : G.X.IdealSheafData
  ideal : ∀ x : G.X, ∃ e : stalk L x ≃ₗ[O x] O x,
    idealAt Z x = Ideal.span (Set.range (fun i => e (germ L (s i) x trivial)))
  closed : ∀ x ∈ Z.support, IsClosed ({x} : Set G.X)
  infinity : ∀ x ∈ Z.support, x ∉ Set.range G.base.ι
  affine : IsAffine Z.subscheme
  base : FiniteRing
  coord : base.A ≃+* Γ(Z.subscheme,⊤)
  ratio : let ι : sp BinaryPolynomial ⟶ G.X := G.base.ι
    ∀ y : sp BinaryPolynomial, ∃ e : stalk L (ι y) ≃ₗ[O (ι y)] O (ι y),
    let read := fun i => (ι.stalkMap y).hom (e (germ L (s i) (ι y) trivial))
    IsUnit (read 1) ∧ read 0 =
      ((sp BinaryPolynomial).presheaf.germ ⊤ y trivial).hom
        ((Scheme.ΓSpecIso (.of BinaryPolynomial)).inv.hom f) * read 1

def mass (x : State f) := finrank ℚ x.base.A
def free (x : State f) := (x.Z.support : Set x.G.X) = ∅

abbrev pairRing {R : Type} [CommRing R] (p z : R[X]) :=
  R[X] ⧸ Ideal.span {p,z}

/-- Chart Y-cX=1. The nonzero leading scalar normalizes only the first
equation of the common ideal. -/
structure Origin (x : State f) where
  rational : x.G.X ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ)
  integral : x.G.Y ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) ℤ)
  c : ℚ
  scale : ℚ
  ne : scale ≠ 0
  p : ℚ[X][X]
  polynomial : ∀ u v : ℚ, u ≠ 0 →
    scale * eval₂ (evalRingHom u) v p =
    u ^ f.totalDegree * evaluation f (v/u,(1+c*v)/u)
  monic : p.Monic
  degree : p.natDegree = f.totalDegree
  common : x.base.A ≃ₐ[ℚ] pairRing p (C (X^f.totalDegree))

theorem startMass {x : State f} (h : Origin x) : mass x = f.totalDegree^2 :=
  (h.common.toLinearEquiv.trans (commonEquiv _ _)).finrank_eq.trans
    (initial h.monic _ h.degree).2

structure Centre (x : State f) where
  pt : x.G.X
  mem : pt ∈ x.Z.support
  K : Type
  field : Field K
  alg : Algebra ℚ K
  fin : Module.Finite ℚ K
  residue : K ≃+* x.G.X.residueField pt
  k : ℕ
  pos : 0 < k
  order : idealAt x.Z pt ≤ IsLocalRing.maximalIdeal (O pt) ^ k
  sharp : ¬ idealAt x.Z pt ≤ IsLocalRing.maximalIdeal (O pt) ^ (k+1)
attribute [local instance] Centre.field Centre.alg Centre.fin

variable {x y : State f}

/-- A geometric step, with no numerical condition on either mass. -/
structure Modification (a : Centre x) (y : State f) where
  p : y.G.Y ⟶ x.G.Y
  project : IsProper p
  overBase : p ≫ x.G.p = y.G.p
  blow : Blows (vanishing {x.G.j a.pt}) p
  g : y.G.X ⟶ x.G.X
  fibre : IsPullback y.G.j g p x.G.j
  ground : g ≫ x.G.π = y.G.π
  generic : Blows (vanishing {a.pt}) g
  plane : y.G.base.ι ≫ g = x.G.base.ι
  whole : ∃ v : sp (OpenPlane x.G.B) ⟶ y.G.Y, HEq y.G.u v ∧ v ≫ p = x.G.u
  dividePair : ∀ z : y.G.X,
    ∃ (e : O z) (b : stalk x.L (g z) ≃ₗ[O (g z)] O (g z)) (c : stalk y.L z ≃ₗ[O z] O z),
      idealAt ((vanishing {a.pt}).comap g) z = Ideal.span {e} ∧
      ∀ i, (g.stalkMap z).hom (b (germ x.L (x.s i) _ trivial)) =
        e^a.k * c (germ y.L (y.s i) _ trivial)

theorem intact {a : Centre x} (m : Modification a y) :
    ∃ v : sp (OpenPlane x.G.B) ⟶ y.G.Y, HEq y.G.u v ∧ IsPullback (𝟙 _) v x.G.u m.p := by
  obtain ⟨v,eq,h⟩ := m.whole
  obtain ⟨w,_,pb⟩ := keepPlane x.G a.pt (x.infinity a.pt a.mem) m.blow
  have e := m.blow.universal x.G.u (.inl (closureAway x.G a.pt (x.infinity a.pt a.mem)))
  have ew : w ≫ m.p = x.G.u := pb.w.symm.trans (Category.id_comp _)
  have vw : v = w := e.unique h ew
  exact ⟨w,vw ▸ eq,pb⟩

/-- Remaining comparison on the very same two schemes. W represents
all untouched factors, including the zero ring for empty complement. -/
structure Presentation (a : Centre x) {y : State f} (_m : Modification a y) where
  W : FiniteRing
  p : (PowerSeries a.K)[X]
  z : (PowerSeries a.K)[X]
  q : (PowerSeries a.K)[X]
  w : (PowerSeries a.K)[X]
  monic : p.Monic
  degree : p.natDegree = a.k
  first : chart PowerSeries.X p = C (PowerSeries.X^a.k) * q
  second : chart PowerSeries.X z = C (PowerSeries.X^a.k) * w
  before : x.base.A ≃ₐ[ℚ] pairRing p z × W.A
  after : y.base.A ≃ₐ[ℚ] pairRing q w × W.A

theorem geometricDrop {a : Centre x} {m : Modification a y} (h : Presentation a m) :
    mass y + finrank ℚ a.K * a.k^2 = mass x := by
  let b := h.before.toLinearEquiv.trans
    ((commonEquiv h.p h.z).prodCongr (LinearEquiv.refl ℚ h.W.A))
  let c := h.after.toLinearEquiv.trans
    ((commonEquiv h.q h.w).prodCongr (LinearEquiv.refl ℚ h.W.A))
  have := Module.Finite.equiv b
  have fin : Module.Finite ℚ (Common h.p h.z) :=
    Module.Finite.of_surjective (LinearMap.fst ℚ _ h.W.A) LinearMap.fst_surjective
  obtain ⟨fin',drop⟩ := closedDrop (series a.K) h.monic h.degree h.first h.second fin
  unfold mass
  rw [b.finrank_eq,c.finrank_eq,finrank_prod,finrank_prod,← drop]
  omega
end Models

section Tower
attribute [local instance] Centre.field Centre.alg Centre.fin
open Row27 Seat54 Seat57
open PolynomialValues.Arithmetic.Deduction.AnySector
variable {f : BinaryPolynomial}

/-- The labels record the actual closed point and smaller stalk order.
Neither a decrease nor an upper bound occurs in this relation. -/
def step (x y : State f) (d k : ℕ) : Prop :=
  ∃ (a : Centre x) (m : Modification a y), Nonempty (Presentation a m) ∧
    d = finrank ℚ a.K ∧ k = a.k

theorem stepLaw {x y : State f} {d k : ℕ} (h : step x y d k) :
    0 < d ∧ 0 < k ∧ mass y + d*k^2 = mass x ∧
    ∃ (v : sp (OpenPlane x.G.B) ⟶ y.G.Y) (p : y.G.Y ⟶ x.G.Y),
      HEq y.G.u v ∧ IsPullback (𝟙 _) v x.G.u p := by
  obtain ⟨a,m,⟨t⟩,rfl,rfl⟩ := h
  obtain ⟨v,hv,hp⟩ := intact m
  exact ⟨finrank_pos,a.pos,geometricDrop t,v,m.p,hv,hp⟩

structure Terminal (x : State f) where
  D : Boundary
  bad : Fin 3 → Set ℕ
  finite : ∀ i, (bad i).Finite
  charts : ∀ r : ℕ, (∀ i, r ∉ bad i) → f - r ≠ 0 → Nonempty (Charts x.G D f r)

def Terminal.resolved {x : State f} (t : Terminal x) : Resolved f :=
  ⟨x.G,t.D,t.bad,t.finite,t.charts⟩

/-- Closure and local comparison are outstanding geometric obligations.
The terminal family is requested only on reachable states. -/
structure Tower (f : BinaryPolynomial) where
  start : State f
  origin : Origin start
  valid : State f → Prop
  begins : valid start
  produce : ∀ x, valid x → (x.Z.support : Set x.G.X).Nonempty →
    ∃ (y : State f) (_ : valid y) (a : Centre x) (m : Modification a y),
      Nonempty (Presentation a m)
  endCharts : ∀ y, valid y → free y →
    Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) start y → Nonempty (Terminal y)

namespace Tower
variable (T : Tower f)

abbrev Model := {x : State f // T.valid x}

def move (x y : T.Model) := step x.val y.val

theorem advance (x : T.Model) (h : ¬ free x.val) :
    ∃ (y : T.Model) (d k : ℕ), T.move x y d k ∧ 0 < d ∧ 0 < k ∧
      mass y.val + d*k^2 = mass x.val := by
  obtain ⟨y,v,a,m,t⟩ := T.produce x.val x.property (Set.nonempty_iff_ne_empty.mpr h)
  have st : T.move x ⟨y,v⟩ (finrank ℚ a.K) a.k := ⟨a,m,t,rfl,rfl⟩
  obtain ⟨d,k,e,_⟩ := stepLaw st
  exact ⟨⟨y,v⟩,_,_,st,d,k,e⟩

def pencil : PencilData f where
  State := T.Model
  start := ⟨T.start,T.begins⟩
  free x := free x.val
  mass x := mass x.val
  initial := startMass T.origin
  step := T.move
  advance := T.advance
  terminal := by
    intro y h path
    have reach : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) T.start y.val := by
      clear h
      induction path with
      | refl => exact .refl
      | tail _ last ih => exact .tail ih last
    obtain ⟨t⟩ := T.endCharts y.val y.property h reach
    exact ⟨t.resolved⟩

include T in
theorem finish : Nonempty (Resolved f) := T.pencil.finish

abbrev fixed := T.pencil.fix

theorem simultaneous (h : Triangle T.fixed.adj) :
    ∃ b : T.fixed.big, (T.fixed.fibre b).chart = T.fixed.chart ∧
      Nonempty (Area58.LogFrame (T.fixed.surface b)) ∧ Area58.Coordinates (T.fixed.surface b) := by
  have b := T.fixed.growth.mpr h
  exact ⟨b,T.fixed.same b,⟨T.fixed.strip b⟩,T.fixed.coordinates b⟩
end Tower

def SectorTowers :=
  ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, Row27.value (liftRat f) z = (a:ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (Row27.value (liftRat f)) → ArcPair s t (liftRat f) →
    Tower f

def PlaneTowers :=
  Capture → ∀ f : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬SingleParameter Set.univ (Row27.value (liftRat f)) →
    (∀ g h : BinaryPolynomial, f ≠ g^2+h^4) → ¬ParityLevels f →
    ¬Split55.BoxesOnly f → ¬Split55.Mixed f → Tower f

def sectors (U : SectorTowers) : Seat59.Sectors :=
  fun s t f a b c d e h => (U s t f a b c d e h).pencil

def planes (V : PlaneTowers) : Seat59.Planes :=
  fun cap f a b c d e h => (V cap f a b c d e h).pencil

def Test (U : SectorTowers) : Prop :=
  ∀ s t f a b c d e h, Triangle (U s t f a b c d e h).fixed.adj

theorem growth (U : SectorTowers) : Test U ↔ Seat59.Growth (sectors U) := by
  constructor
  · intro g s t f a b c d e h
    exact (U s t f a b c d e h).fixed.growth.mpr (g s t f a b c d e h)
  · intro g s t f a b c d e h
    exact (U s t f a b c d e h).fixed.growth.mp (g s t f a b c d e h)

theorem application (tv : TVSpec) (U : SectorTowers) (test : Test U) (V : PlaneTowers)
    (work : Seat59.LocalWork (planes V)) : PolynomialValues.Statement :=
  Seat59.assembled tv (sectors U) ((growth U).mp test) (planes V) work
end Tower

section Controls

theorem ladder (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K] (k b : ℕ) :
    let u := (series K).u
    let p := (X^k : (PowerSeries K)[X])
    let z := C (u^(k+b))
    let w := C (u^b)
    p ∈ centre u ^ k ∧ p ∉ centre u ^ (k+1) ∧
    z ∈ centre u ^ (k+b) ∧ chart u p = C (u^k) * p ∧ chart u z = C (u^k) * w ∧
    ¬ C u ∣ p ∧ Module.Finite ℚ (Common p w) ∧
    finrank ℚ (Common p w) + finrank ℚ K * k^2 = finrank ℚ (Common p z) := by
  intro u p z w
  have hp : p.Monic := monic_X_pow k
  have deg : p.natDegree = k := natDegree_X_pow k
  have a : p ∈ centre u ^ k := Ideal.pow_mem_pow (Ideal.subset_span (by simp)) k
  have c : z ∈ centre u ^ (k+b) := by
    unfold z
    rw [map_pow]
    exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _
  have e : chart u p = C (u^k) * p := by simp [chart,p,pow_comp,mul_pow]
  have t : chart u z = C (u^k) * w := by simp [chart,z,w,pow_add]
  have h := horizontal (series K) hp deg (k+b)
  exact ⟨a,exactOrder (series K) hp deg a,c,e,t,(strict (series K) hp deg e).2.2,
    closedDrop (series K) hp deg e t h.1⟩

def quadratic : ℚ[X] := X^2 + C 1

theorem irreducible : Irreducible quadratic := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [quadratic,natDegree_X_pow_add_C]
    decide
  intro x h
  simp [IsRoot,quadratic] at h
  nlinarith [sq_nonneg x]

local instance : Fact (Irreducible quadratic) := ⟨irreducible⟩
abbrev QI := AdjoinRoot quadratic

theorem degreeTwo : finrank ℚ QI = 2 := by
  rw [(AdjoinRoot.powerBasis irreducible.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim,quadratic,natDegree_X_pow_add_C]

/-- The quartic (X²+Y²)² with a degree-two point, a second centre,
and unequal orders 2 and 4 at the first. -/
theorem twice :
    let u := (series QI).u
    let p := (X^2 : (PowerSeries QI)[X])
    let m := fun n : ℕ => finrank ℚ (Common p (C (u^n)))
    chart u p = C (u^2) * p ∧ chart u (C (u^4)) = C (u^2) * C (u^2) ∧
    chart u (C (u^2)) = C (u^2) * 1 ∧
    m 4 = 16 ∧ m 2 = 8 ∧ m 0 = 0 ∧ m 2 + 2^2 ≠ m 4 ∧
    ¬ (C (u^3) ∣ chart u p) := by
  intro u p m
  obtain ⟨_,_,_,a,b,nd,_,first⟩ := ladder QI 2 2
  obtain ⟨_,_,_,_,c,_,_,second⟩ := ladder QI 2 0
  have z : m 0 = 0 := (horizontal (series QI) (monic_X_pow 2) (natDegree_X_pow 2) 0).2.trans
    (Nat.mul_zero _)
  change m 2 + finrank ℚ QI * 2^2 = m 4 at first
  change m 0 + finrank ℚ QI * 2^2 = m 2 at second
  rw [degreeTwo] at first second
  refine ⟨a,b,by simpa only [pow_zero,map_one] using c,by omega,by omega,z,by omega,?_⟩
  rintro ⟨q,hq⟩
  apply nd
  refine ⟨q,?_⟩
  apply mul_left_cancel₀ (show C (u^2) ≠ 0 from C_ne_zero.mpr (pow_ne_zero _ (series QI).ne))
  change C (u^2) * p = C (u^2) * (C u * q)
  rw [← show chart u p = C (u^2) * p from a,hq,show 3 = 2+1 by rfl,pow_succ,map_mul,mul_assoc]

/-- If the ideal is (2,2T) then the naive relation 2(S-T) vanishes
modulo 2. S-T survives there, but vanishes in the saturated chart. -/
theorem unsaturated {R : Type} [CommRing R] [Nontrivial R] [CharP R 2] (t : R) :
    (2 : R[X]) * (X - C t) = 0 ∧ X - C t ≠ 0 := by
  constructor
  · have e : (2 : R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
    rw [show (2 : R[X]) = 0 by simpa only [map_ofNat,map_zero] using congrArg C e,zero_mul]
  · intro h
    have e := congrArg natDegree (sub_eq_zero.mp h)
    simp at e
end Controls
end Blowup60
