import R27Connected71

/-! A plane equation as a uniformizer at a rational hit, and division at
the sole puncture. The final consumer keeps the log bound explicit. -/
noncomputable section
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta
open R27Sector65 R27Sector66 R27Canonical64 R27Transverse67 R27Intersection68
open R27Balance69 Polynomial IntermediateField
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] Extension.op Extension.sep Seat58.Base.openPlane
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4000

namespace R27Connected71
local notation "F" => R27Pencil59.K
variable {f : R} {Y : Seat59.Fixed f}
open R27Smooth62 (pencil Reached)
open R27Terminal63 (target)
namespace Division

/-- The affine algebra inside the function field. -/
def plane (i : T →+* F) := Subring.closure (Set.range inc ∪ Set.range i)
theorem coord (i : T →+* F) (u : R) : inc u ∈ plane i :=
  Subring.subset_closure (Or.inl ⟨_,rfl⟩)
theorem scalarMem (i : T →+* F) (x : T) : i x ∈ plane i :=
  Subring.subset_closure (Or.inr ⟨_,rfl⟩)

local notation "Z" => (rationalInc X)
structure SectionAt (i : T →+* F) where
  eval : R →+* T
  a : R
  b : R
  bez : IsCoprime a b
  gen : inc a = i Z * inc b
  residue : eval a = Z * eval b
  h : R
  ne : h ≠ 0
  zero : eval h = 0
  divides : ∀ x, eval x = 0 → h ∣ x

variable {i : T →+* F} (s : SectionAt i)
theorem denUnit : s.eval s.b ≠ 0 ∧ (inc s.b)⁻¹ ∈ plane i := by
  obtain ⟨u,v,e⟩ := s.bez
  constructor
  · intro bad
    have q := congrArg s.eval e
    rw [map_add,map_mul,map_mul,s.residue,bad,mul_zero,mul_zero,mul_zero,add_zero,map_one] at q
    exact zero_ne_one q
  have q := congrArg inc e
  rw [map_add,map_mul,map_mul,s.gen,← mul_assoc,← add_mul,map_one] at q
  rw [inv_eq_of_mul_eq_one_left q]
  exact (plane i).add_mem ((plane i).mul_mem (coord _ u) (scalarMem _ _)) (coord _ v)

theorem clear (H : ℚ[X]) :
    ∃ (n : ℕ) (p : R), inc p = i (rationalInc H) * inc s.b ^ n ∧
      s.eval p = rationalInc H * s.eval s.b ^ n := by
  induction H using Polynomial.induction_on' with
  | add H J j k =>
    obtain ⟨n,u,l,r⟩ := j
    obtain ⟨m,v,a,b⟩ := k
    refine ⟨n+m,u*s.b^m+v*s.b^n,?_,?_⟩
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,l,a,map_add,map_add,pow_add]; ring
    rw [map_add,map_mul,map_mul,map_pow,map_pow,r,b,map_add,pow_add]; ring
  | monomial n c =>
    have l : inc.comp MvPolynomial.C = i.comp (rationalInc.comp C) := RingHom.ext_rat _ _
    have r : s.eval.comp MvPolynomial.C = rationalInc.comp C := RingHom.ext_rat _ _
    refine ⟨n,MvPolynomial.C c*s.a^n,?_,?_⟩
    · rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,s.gen,
        show inc (MvPolynomial.C c) = i (rationalInc (C c)) from DFunLike.congr_fun l c,
        map_mul,map_pow,map_mul,map_pow,mul_pow,mul_assoc]
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,s.residue,
      show s.eval (MvPolynomial.C c) = rationalInc (C c) from DFunLike.congr_fun r c,
      map_mul,map_pow,mul_pow,mul_assoc]

include s in
theorem fraction (c : T) :
    ∃ u v : R, s.eval v ≠ 0 ∧ (inc v)⁻¹ ∈ plane i ∧
      inc u = i c * inc v ∧ s.eval u = c * s.eval v := by
  obtain ⟨A,B,nb,e⟩ := IsFractionRing.div_surjective ℚ[X] c
  have nz : rationalInc B ≠ 0 := RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp nb)
  have eq : c * rationalInc B = rationalInc A := (eq_div_iff nz).mp e.symm
  obtain ⟨n,u,l,r⟩ := clear s A
  obtain ⟨m,v,a,b⟩ := clear s B
  obtain ⟨ne,iv⟩ := denUnit s
  refine ⟨u*s.b^m,v*s.b^n,?_,?_,?_,?_⟩
  · rw [map_mul,map_pow,b]
    exact mul_ne_zero (mul_ne_zero nz (pow_ne_zero _ ne)) (pow_ne_zero _ ne)
  · rw [map_mul,map_pow,a,mul_inv_rev,mul_inv_rev,← inv_pow,← inv_pow,← map_inv₀ i]
    exact (plane i).mul_mem ((plane i).pow_mem iv _)
      ((plane i).mul_mem ((plane i).pow_mem iv _) (scalarMem _ _))
  · rw [map_mul,map_mul,map_pow,map_pow,l,a,← eq,map_mul]; ring
  rw [map_mul,map_mul,map_pow,map_pow,r,b,← eq]; ring

theorem nonconstant (c : T) : i c ≠ inc s.h := by
  intro same
  obtain ⟨u,v,nv,_,e,f⟩ := fraction s c
  have he : u = s.h*v := inc_injective (by rw [e,same,map_mul])
  rw [he,map_mul,s.zero,zero_mul] at f
  have z := (mul_eq_zero.mp f.symm).resolve_right nv
  exact Seat59.inc_ne s.ne (by rw [← same,z,map_zero])

/-- Modulo h every affine element is a scalar. Divisibility in the
original plane suffices after clearing the actual scalar denominator. -/
theorem divide (w : F) (hw : w ∈ plane i) :
    ∃ c : T, ∃ y ∈ plane i, w = i c + inc s.h * y := by
  induction hw using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨p,rfl⟩|⟨c,rfl⟩
    · obtain ⟨u,v,nv,iv,e,k⟩ := fraction s (s.eval p)
      obtain ⟨z,hz⟩ := s.divides (p*v-u) (by rw [map_sub,map_mul,k,sub_self])
      have eq := congrArg inc hz
      rw [map_sub,map_mul,e,map_mul] at eq
      have ne := Seat59.inc_ne (show v ≠ 0 from fun he => nv (by rw [he,map_zero]))
      refine ⟨s.eval p,inc z * (inc v)⁻¹,(plane i).mul_mem (coord _ _) iv,?_⟩
      apply mul_right_cancel₀ ne
      rw [add_mul,mul_assoc (inc s.h),inv_mul_cancel_right₀ ne,← eq]; ring
    exact ⟨c,0,(plane i).zero_mem,by rw [mul_zero,add_zero]⟩
  | zero => exact ⟨0,0,(plane i).zero_mem,by simp⟩
  | one => exact ⟨1,0,(plane i).zero_mem,by simp⟩
  | add x y _ _ a b =>
    obtain ⟨u,p,hp,e⟩ := a
    obtain ⟨v,q,hq,k⟩ := b
    exact ⟨u+v,p+q,(plane i).add_mem hp hq,by rw [e,k,map_add]; ring⟩
  | neg x _ a =>
    obtain ⟨u,p,hp,e⟩ := a
    exact ⟨-u,-p,(plane i).neg_mem hp,by rw [e,map_neg]; ring⟩
  | mul x y _ hy a b =>
    obtain ⟨u,p,hp,e⟩ := a
    obtain ⟨v,q,hq,k⟩ := b
    exact ⟨u*v,p*y+i u*q,(plane i).add_mem ((plane i).mul_mem hp hy)
      ((plane i).mul_mem (scalarMem _ _) hq),by rw [e,k,map_mul]; ring⟩

/-- Divide at the hit, induct at the puncture. No a priori simple
pole order, genus formula or curve classification is required. -/
theorem polynomials (v : Seat59.Place)
    (constant : ∀ w ∈ plane i, w ∈ v.R → ∃ c : T, i c = w)
    (w : F) (hw : w ∈ plane i) :
    letI := i.toAlgebra
    ∃ p : T[X], aeval (inc s.h) p = w := by
  let _ := i.toAlgebra
  have bad : inc s.h ∉ v.R := by
    intro h
    obtain ⟨c,hc⟩ := constant _ (coord _ _) h
    exact nonconstant s c hc
  have nz : inc s.h ≠ 0 := Seat59.inc_ne s.ne
  have neg : v.v (inc s.h) < 0 := lt_of_not_ge (fun e => bad ((v.regular _).mpr (.inr e)))
  have allowed (c : T) (nc : i c ≠ 0) : 0 ≤ v.v (i c) := by
    by_contra! lt
    let a := i c⁻¹
    have inv : i c * a = 1 := by unfold a; rw [map_inv₀,mul_inv_cancel₀ nc]
    have na : a ≠ 0 := right_ne_zero_of_mul_eq_one inv
    have sum := v.product nc na
    rw [inv,v.one] at sum
    let n := (-v.v (inc s.h)).toNat
    have ok : inc s.h * a^n ∈ v.R := by
      apply (v.regular _).mpr
      right
      rw [v.product nz (pow_ne_zero _ na),v.power na]
      have b : (n : ℤ) ≤ n * v.v a := le_mul_of_one_le_right (by omega) (by omega)
      unfold n at *
      omega
    obtain ⟨b,hb⟩ := constant _ ((plane i).mul_mem (coord _ _)
      ((plane i).pow_mem (scalarMem _ _) n)) ok
    apply nonconstant s (b*c^n)
    rw [map_mul,map_pow,hb,mul_assoc,← mul_pow,mul_comm a,inv,one_pow,mul_one]
  have step (n : ℕ) (x : F) (hx : x ∈ plane i) (lo : -(n : ℤ) ≤ v.v x) :
      ∃ p : T[X], aeval (inc s.h) p = x := by
    by_cases ok : x ∈ v.R
    · obtain ⟨c,hc⟩ := constant x hx ok
      exact ⟨C c,(aeval_C _ _).trans hc⟩
    induction n generalizing x with
    | zero => exact (ok ((v.regular _).mpr (.inr (by simpa using lo)))).elim
    | succ n ih =>
      obtain ⟨c,y,hy,e⟩ := divide s x hx
      have nx : x ≠ 0 := fun z => ok (z.symm ▸ v.R.zero_mem)
      by_cases zy : y = 0
      · exact ⟨C c,(aeval_C _ _).trans (by rw [e,zy,mul_zero,add_zero]; rfl)⟩
      have bound : -(n:ℤ) ≤ v.v y := by
        have ne := mul_ne_zero nz zy
        have eq : x + i (-c) = inc s.h*y := by rw [e,map_neg]; ring
        have lower : -((n:ℤ)+1) ≤ v.v (inc s.h*y) := by
          by_cases z : i (-c) = 0
          · rw [← eq,z,add_zero]; simpa using lo
          have l := v.sum nx z (by rw [eq]; exact ne)
          rw [eq] at l
          exact le_trans (le_min (by simpa using lo) (by have := allowed (-c) z; omega)) l
        rw [v.product nz zy] at lower
        omega
      have poly : ∃ p : T[X], aeval (inc s.h) p = y := by
        by_cases reg : y ∈ v.R
        · obtain ⟨b,hb⟩ := constant y hy reg
          exact ⟨C b,(aeval_C _ _).trans hb⟩
        exact ih y hy bound reg
      obtain ⟨p,hp⟩ := poly
      exact ⟨C c + X*p,by rw [map_add,map_mul,aeval_C,aeval_X,hp]; exact e.symm⟩
  exact step (-v.v w).toNat w hw (by omega)

theorem param (v : Seat59.Place)
    (constant : ∀ w ∈ plane i, w ∈ v.R → ∃ c : T, i c = w)
    (cl : letI := i.toAlgebra
          ∀ w : F, IsAlgebraic T w → ∃ c, i c = w) :
    ∃ φ : R →+* T[X], Function.Injective φ ∧ φ s.a = C Z * φ s.b := by
  let _ := i.toAlgebra
  have tr : Transcendental T (inc s.h) := by
    intro h
    obtain ⟨c,hc⟩ := cl _ h
    exact nonconstant s c hc
  let H := (aeval (R := T) (inc s.h)).toRingHom
  have inj : Function.Injective H := transcendental_iff_injective.mp tr
  obtain ⟨φ,e⟩ := through H inj inc (fun p => polynomials s v constant _ (coord _ p))
  have eq (p : R) : H (φ p) = inc p := DFunLike.congr_fun e p
  refine ⟨φ,fun a b h => inc_injective (by rw [← eq,← eq,h]),inj ?_⟩
  rw [map_mul,eq,eq,s.gen]
  exact congrArg (· * inc s.b) (aeval_C (R := T) (A := F) (x := inc s.h) Z).symm

section Point
variable {p : R27Transverse67.Pair Y} {P : Extension Y} (d : Connected.Data p P)
local notation "L" => genericLeaf P d.map
local notation "l" => pullback.fst d.map (eta P)
local notation "r" => pullback.snd d.map (eta P)

/-- A rational level point, with the original affine-plane inclusion. -/
theorem sectionPoint (x : L) (hx : x ∈ level d) (one : closedDegree d x = 1) :
    ∃ e : R →+* T, spMap e ≫ Y.G.base.ι ≫ d.map = eta P ∧
      Y.G.base.ι (PrimeSpectrum.comap e ⊥) = l x := by
  let k := ((L).residueField x : Type)
  let _ := (res d x).toAlgebra
  have : Module.Finite T k := finiteResidue d x hx.1
  let m := Algebra.linearMap T k
  have sur : Function.Surjective (res d x) := by
    change Function.Surjective m
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (show Function.Injective m from (res d x).injective),
      Module.finrank_self]
    exact one.symm
  let b := RingEquiv.ofBijective (res d x) ⟨(res d x).injective,sur⟩
  let u := spMap b.symm.toRingHom ≫ (L).fromSpecResidueField x
  have eq : u ≫ r = 𝟙 (sp T) := by
    have e : b.symm.toRingHom.comp (res d x) = RingHom.id T :=
      RingHom.ext fun _ => b.symm_apply_apply _
    have z : (L).fromSpecResidueField x ≫ r = spMap (res d x) := (Spec.map_preimage _).symm
    unfold u
    rw [Category.assoc,z,Chart.specComp,e]
    exact Spec.map_id _
  have atx (a : PrimeSpectrum T) : u a = x :=
    Scheme.fromSpecResidueField_apply x (spMap b.symm.toRingHom a)
  have le : Set.range (u ≫ l) ⊆ Set.range Y.G.base.ι := by
    rintro _ ⟨a,rfl⟩
    erw [Scheme.Hom.comp_apply,atx a]
    exact not_not.mp hx.2
  obtain ⟨e,he⟩ := Spec.map_surjective (IsOpenImmersion.lift Y.G.base.ι (u ≫ l) le)
  have j : spMap e.hom ≫ Y.G.base.ι = u ≫ l :=
    (congrArg (· ≫ Y.G.base.ι) he).trans (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨e.hom,?_,?_⟩
  · erw [← Category.assoc,j,Category.assoc,pullback.condition,← Category.assoc,eq,Category.id_comp]
  exact (congrArg (fun g : sp T ⟶ Y.G.X => g (⊥ : PrimeSpectrum T)) j).trans
    (congrArg (l) (atx _))

theorem principal (x : L) (hx : x ∈ level d) (e : R →+* T)
    (point : Y.G.base.ι (PrimeSpectrum.comap e ⊥) = l x) :
    ∃ h : R, h ≠ 0 ∧ e h = 0 ∧ ∀ u, e u = 0 → h ∣ u := by
  let M := PrimeSpectrum.comap e ⊥
  have mem : f - (Y.r:R) ∈ M.asIdeal := by
    apply (Seat59.traceIff _ _ _ M).mp
    rw [show Y.G.base.ι M = _ from point]
    exact hx.1
  have fac (a : R) (na : a ≠ 0) (mem : a ∈ M.asIdeal) : ∃ h ∈ M.asIdeal, Prime h := by
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (na rfl).elim
    | h₂ u hu => exact (M.isPrime.ne_top (M.asIdeal.eq_top_of_isUnit_mem mem hu)).elim
    | h₃ u v nu pr ih =>
      rcases M.isPrime.mem_or_mem mem with hv|hu
      · exact ⟨v,hv,pr⟩
      exact ih nu hu
  obtain ⟨h,mh,pr⟩ := fac _ Y.genuine mem
  let J : PrimeSpectrum R := ⟨Ideal.span {h},(Ideal.span_singleton_prime pr.ne_zero).mpr pr⟩
  have sub : J ≤ M := (Ideal.span_singleton_le_iff_mem _).mpr mh
  have sp := ((PrimeSpectrum.le_iff_specializes J M).mp sub).map Y.G.base.ι.continuous
  have eq : J = M := by
    by_contra bad
    have lt : Y.G.base.ι M < Y.G.base.ι J := lt_of_le_not_ge
      (Scheme.le_iff_specializes.mpr sp) fun rev =>
        bad (Y.G.base.ι.isOpenEmbedding.injective (sp.antisymm (Scheme.le_iff_specializes.mp rev)).eq)
    have up := Order.coheight_add_one_le lt
    have ht := R27Intersection68.height (⟨l x,cutCurve d x hx.1⟩ : Divisor Y)
    change Order.coheight (l x) = 1 at ht
    erw [show Y.G.base.ι M = _ from point,ht] at up
    have zero : Order.coheight (Y.G.base.ι J) = 0 :=
      bot_unique ((ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp (by simpa using up))
    have a := ((PrimeSpectrum.le_iff_specializes (⊥ : PrimeSpectrum R) J).mp bot_le).map
      Y.G.base.ι.continuous
    have rev := (Order.coheight_eq_zero.mp zero) (Scheme.le_iff_specializes.mpr a)
    have bot : J = ⊥ := Y.G.base.ι.isOpenEmbedding.injective
      (a.antisymm (Scheme.le_iff_specializes.mp rev)).eq.symm
    exact pr.ne_zero (Ideal.span_singleton_eq_bot.mp (congrArg PrimeSpectrum.asIdeal bot))
  refine ⟨h,pr.ne_zero,mh,fun u hu => Ideal.mem_span_singleton.mp ?_⟩
  change u ∈ J.asIdeal
  rw [eq]
  exact hu
end Point

section Evaluation
attribute [local instance] R27Smooth62.Line.op
theorem evalLocal {A : Type} [CommRing A] (j : R →+* A)
    (i₁ : A →+* F) (i₂ : A →+* T) (inj : Function.Injective i₁)
    (e : R →+* T) (j₁ : i₁.comp j = inc) (j₂ : i₂.comp j = e)
    (u : sp R ⟶ target.T) (t : F) (ht : spMap inc ≫ u = reading target t)
    (t₀ : spMap i₂ ≫ spMap j ≫ u = spMap rationalInc ≫ target.chart false)
    (le : Set.range (spMap j ≫ u) ⊆ Set.range (target.chart false))
    (a b : R) (eq : inc a = t * inc b) : e a = Z * e b := by
  let v := spMap j ≫ u
  obtain ⟨g,hg⟩ := Spec.map_surjective (IsOpenImmersion.lift (target.chart false) v le)
  have hv : spMap g.hom ≫ target.chart false = v :=
    (congrArg (· ≫ target.chart false) hg).trans (IsOpenImmersion.lift_fac _ _ _)
  have te : i₁.comp g.hom = (aeval (R := ℚ) t).toRingHom := by
    have same : spMap (i₁.comp g.hom) ≫ target.chart false = reading target t := by
      rw [← Chart.specComp,Category.assoc,hv]
      unfold v
      rw [← Category.assoc,Chart.specComp,j₁,ht]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (target.chart false)).mp same))
  have ze : i₂.comp g.hom = rationalInc := by
    have same : spMap (i₂.comp g.hom) ≫ target.chart false = spMap rationalInc ≫ target.chart false := by
      rw [← Chart.specComp,Category.assoc,hv]; unfold v; rw [t₀]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (target.chart false)).mp same))
  have rel : j a = g.hom X * j b := by
    apply inj
    rw [map_mul,show i₁ (j a) = _ from DFunLike.congr_fun j₁ a,
      show i₁ (j b) = _ from DFunLike.congr_fun j₁ b,
      show i₁ (g.hom X) = t from (DFunLike.congr_fun te X).trans (aeval_X _),eq]
  have q := congrArg i₂ rel
  rw [map_mul,show i₂ (j a) = _ from DFunLike.congr_fun j₂ a,
    show i₂ (j b) = _ from DFunLike.congr_fun j₂ b,
    show i₂ (g.hom X) = Z from DFunLike.congr_fun ze X] at q
  exact q

/-- Generic and residue maps out of the same local ring. -/
theorem localPair {A K k : Type} [CommRing A] [Field K] [Field k]
    (φ : A →+* K) (inj : Function.Injective φ) (e : A →+* k)
    (M : Ideal A) [M.IsPrime] (ker : M = RingHom.ker e)
    (B : Type) [CommRing B] [Algebra A B] [IsLocalization.AtPrime B M] [IsLocalRing B] :
    ∃ (j : A →+* B) (i₁ : B →+* K) (i₂ : B →+* k),
      Function.Injective i₁ ∧ i₁.comp j = φ ∧ i₂.comp j = e ∧
      ∀ x : sp B, spMap j x ⤳ spMap e (⊥ : PrimeSpectrum k) := by
  let j := algebraMap A B
  have units (x : M.primeCompl) : IsUnit (φ x.val) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ inj).mpr (fun z =>
      x.property (by rw [z]; exact M.zero_mem)))
  have units' (x : M.primeCompl) : IsUnit (e x.val) :=
    isUnit_iff_ne_zero.mpr (fun h => x.property
      ((congrArg (fun J : Ideal A => x.val ∈ J) ker).mpr (RingHom.mem_ker.mpr h)))
  let i₁ : B →+* K := IsLocalization.lift units
  let i₂ : B →+* k := IsLocalization.lift units'
  have j₁ : i₁.comp j = φ := RingHom.ext (fun x => IsLocalization.lift_eq units x)
  have j₂ : i₂.comp j = e := RingHom.ext (fun x => IsLocalization.lift_eq units' x)
  refine ⟨j,i₁,i₂,?_,j₁,j₂,?_⟩
  · apply IsLocalization.injective_of_map_algebraMap_zero (M := M.primeCompl) B i₁
    intro x h
    have z : x = 0 := inj (((DFunLike.congr_fun j₁ x).symm.trans h).trans (map_zero φ).symm)
    rw [z,map_zero]
  intro x
  have pt : spMap j (IsLocalRing.closedPoint B) = spMap e (⊥ : PrimeSpectrum k) := by
    apply PrimeSpectrum.ext
    change Ideal.comap j (IsLocalRing.maximalIdeal B) = Ideal.comap e (⊥ : PrimeSpectrum k).asIdeal
    rw [PrimeSpectrum.asIdeal_bot]
    exact (IsLocalization.AtPrime.under_maximalIdeal B M).trans ker
  rw [← pt]
  exact (IsLocalRing.specializes_closedPoint x).map (spMap j).continuous

/-- Specialize the actual local reading before taking its coordinate. -/
theorem evalAt (u : sp R ⟶ target.T) (e : R →+* T)
    (he : spMap e ≫ u = spMap rationalInc ≫ target.chart false)
    (t : F) (ht : spMap inc ≫ u = reading target t)
    (a b : R) (eq : inc a = t * inc b) : e a = Z * e b :=
  by
    have := RingHom.ker_isPrime e
    obtain ⟨j,i₁,i₂,inj,j₁,j₂,pt⟩ :=
      localPair inc inc_injective e (RingHom.ker e) rfl (Localization.AtPrime (RingHom.ker e))
    refine evalLocal j i₁ i₂ inj e j₁ j₂ u t ht ?_ ?_ a b eq
    · rw [← Category.assoc,Chart.specComp,j₂,he]
    rintro _ ⟨x,rfl⟩
    apply ((pt x).map u.continuous).mem_open (target.chart false).isOpenEmbedding.isOpen_range
    exact ⟨spMap rationalInc (⊥ : PrimeSpectrum T),
      congrArg (fun g : sp T ⟶ target.T => g (⊥ : PrimeSpectrum T)) he.symm⟩
end Evaluation

section OnLeaf
open EndCharts64 (atField planeU atRead planeRead alignment)
open R27Terminal63 (Trace infinitySet branchCover branchGeneric)
attribute [local instance high] ValuationRing.isLocalRing
variable {U : Blowup60.Tower f} (z : Reached U) {p : R27Transverse67.Pair z.fixed}
    (d : Connected.Data p (pencil target z))
local notation "P" => pencil target z
local notation "L" => genericLeaf (P) d.map
local notation "l" => pullback.fst d.map (eta (P))
local notation "r" => pullback.snd d.map (eta (P))
local notation "i₀" => Connected.embed d.t d.tr

theorem centred (V : ValuationSubring F) (base : ∀ c, i₀ c ∈ V) :
    ∃ x : L, ∀ a : O (l x), atField z.y (l x) a ∈ V := by
  obtain ⟨w,left,right,_⟩ := atGeneric (P) d.map d.tr d.generic
  let u := (i₀).codRestrict V.toSubring base
  have eq : w ≫ r = spMap V.subtype ≫ spMap u := by rw [right,Chart.specComp]; rfl
  let sq : ValuativeCommSq r := ⟨V,F,w,spMap u,⟨eq⟩⟩
  have := R27Connected71.proper (P) d.map
  have hc := (show IsProper r from inferInstance).toUniversallyClosed
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  let _ := hc.1 sq
  let y : sp V ⟶ L := sq.commSq.lift
  let h := y ≫ l
  have he : spMap V.subtype ≫ h = spMap inc ≫ z.y.G.base.ι := by
    rw [← Category.assoc,show spMap V.subtype ≫ y = w from sq.commSq.fac_left,left]
    rfl
  let x := y (IsLocalRing.closedPoint V)
  let a := (Scheme.stalkClosedPointTo h).hom
  have comp : spMap (V.subtype.comp a) = spMap (atField z.y (l x)) := by
    apply (cancel_mono (z.fixed.G.X.fromSpecStalk (l x))).mp
    erw [R27Marks69.genericMap,← Chart.specComp,Category.assoc]
    exact (congrArg (spMap V.subtype ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk h)).trans he
  have e : V.subtype.comp a = atField z.y (l x) :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective comp)
  exact ⟨x,fun b => e ▸ (a b).property⟩

/-- Every affine function without a pole at the one boundary point is
constant over the base. The only order used is the actual boundary order. -/
theorem uniquePole (τ : Trace z.y)
    (full : ∀ w : F, IsAlgebraic ℚ⟮p.q⟯ w ↔ w ∈ ℚ⟮d.t⟯)
    (sole : ∃! x, x ∈ boundary d) :
    ∃ v : Seat59.Place, ∀ w ∈ plane (i₀), w ∈ v.R → ∃ c, i₀ c = w := by
  obtain ⟨x,hx,un⟩ := sole
  obtain ⟨j,hj⟩ := (branchCover z.y _).mp (show l x ∈ infinitySet z.y from hx.2)
  have g : IsGenericPoint (l x) (R27Terminal63.locus z.y j) :=
    branchGeneric z.y j _ hj (aboveGeneric (P) d.map x)
  have eq := g.eq (R27Terminal63.Components.generic z.y j)
  let v := (R27Terminal63.Components.boundary z.y τ).v j
  have ve : v.R = (atField z.y (l x)).range := by
    rw [eq]
    exact (alignment z.y τ j).1
  refine ⟨v,fun w hw reg => ?_⟩
  let _ := (i₀).toAlgebra
  apply fieldClosed p d.t d.tr full w
  apply _root_.IsIntegral.isAlgebraic
  apply (R27Trace70.valuativeIntegral w).mpr
  intro V b
  obtain ⟨y,hy⟩ := centred z d V b
  by_cases out : outside d y
  · obtain rfl := un y ⟨outsideCut d out,out⟩
    rw [ve] at reg
    obtain ⟨a,rfl⟩ := reg
    exact hy a
  have inside : l y ∈ planeU z.y := by
    obtain ⟨q,hq⟩ := not_not.mp out
    exact ⟨q,trivial,hq⟩
  have all : plane (i₀) ≤ V.toSubring := by
    apply Subring.closure_le.mpr
    rintro _ (⟨u,rfl⟩|⟨c,rfl⟩)
    · erw [← planeRead z.y,← atRead z.y (l y) _ inside]
      exact hy _
    exact b c
  exact all hw

/-- The sole rational hit produces a principal ideal from the original
plane. Its generator is a polynomial coordinate on the generic affine part. -/
theorem fromPoints (τ : Trace z.y)
    (full : ∀ w : F, IsAlgebraic ℚ⟮p.q⟯ w ↔ w ∈ ℚ⟮d.t⟯)
    (hit : ∃ x ∈ level d, closedDegree d x = 1)
    (sole : ∃! x, x ∈ boundary d) : Parametrized d := by
  obtain ⟨x,hx,one⟩ := hit
  obtain ⟨e,gen,pt⟩ := sectionPoint d x hx one
  obtain ⟨h,nh,zero,dv⟩ := principal d x hx e pt
  let a := numerator d.t
  let b := denominator d.t
  have den : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den R d.t).property
  have eq : inc a = d.t * inc b :=
    (div_eq_iff (Seat59.inc_ne den)).mp (IsFractionRing.mk'_num_den' R d.t)
  let u := z.fixed.G.base.ι ≫ d.map
  have co := bezout d.t d.tr u d.generic a b (IsFractionRing.num_den_reduced R d.t) eq
  have sp := evalAt u e gen d.t d.generic a b eq
  have read : i₀ Z = d.t := (Connected.embedEq d.t d.tr X).trans (aeval_X _)
  let s : SectionAt (i₀) := ⟨e,a,b,co,by rw [read,eq],sp,h,nh,zero,dv⟩
  obtain ⟨v,cv⟩ := uniquePole z d τ full sole
  exact param s v cv (fieldClosed p d.t d.tr full)
end OnLeaf
end Division


section Horizontal
open R27Terminal63 (target)
attribute [local instance] R27Smooth62.Line.op R27Smooth62.Line.sep

/-- Neither standard open covers the line. A covering would extend
the inverse coordinate over zero as a polynomial. -/
theorem misses (k : Bool) : ∃ y : target.T, y ∉ Set.range (target.chart k) := by
  by_contra! all
  let u := target.chart (!k)
  obtain ⟨a,ha⟩ := Spec.map_surjective (IsOpenImmersion.lift (target.chart k) u
    (fun y _ => all y))
  have eq : spMap a.hom ≫ target.chart k = u :=
    (congrArg (· ≫ target.chart k) ha).trans (IsOpenImmersion.lift_fac _ _ _)
  let c := rationalInc X
  have nz : c ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  let j := (aeval (R := ℚ) c⁻¹).toRingHom
  have inv : j X = c⁻¹ := aeval_X _
  have both : spMap j ≫ target.chart k = spMap rationalInc ≫ u := by
    unfold u
    cases k
    · exact target.overlap _ j rationalInc (by rw [inv]; exact inv_mul_cancel₀ nz)
    exact (target.overlap _ rationalInc j (by rw [inv]; exact mul_inv_cancel₀ nz)).symm
  have h : rationalInc.comp a.hom = j := by
    have z : spMap (rationalInc.comp a.hom) ≫ target.chart k = spMap j ≫ target.chart k := by
      rw [← Chart.specComp,Category.assoc,eq,both]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).mp z))
  have rel : X * a.hom X = 1 := by
    apply RatFunc.algebraMap_injective ℚ
    change rationalInc _ = rationalInc _
    rw [map_mul,map_one,show rationalInc (a.hom X) = c⁻¹ from (DFunLike.congr_fun h X).trans inv]
    exact mul_inv_cancel₀ nz
  have e := congrArg (Polynomial.eval 0) rel
  simp at e

variable {U : Blowup60.Tower f} (z : Reached U) (p : R27Transverse67.Pair z.fixed)
  (h : Numerical p) (d : Connected.Data p (pencil target z))
local notation "P" => pencil target z
local notation "I" => realized p h
local notation "l" => pullback.fst d.map (eta (P))
local notation "L" => genericLeaf (P) d.map

/-- A horizontal prime meets each of the two stripped members. -/
theorem meets (free : ∀ x, PrincipalPair p (I).frame x)
    (C : Divisor z.fixed) (x : L) (eq : l x = C.val) (k : Bool) :
    ∃ a : z.fixed.G.X, a < C.val ∧ ringKrullDim (O a) = 2 ∧
      ¬localRead p (I).frame (Ratio.side p (!k)) a ∣ localRead p (I).frame (Ratio.side p k) a := by
  let E := (I).frame
  obtain ⟨g,gl⟩ := Ratio.glue p E target free
  have hg : Ratio.Presents p (P) g := ⟨R27Smooth62.ratUnique _ _,
    fun _ _ b nz => Ratio.onPlane p E target free gl b nz⟩
  have irr : IrreducibleSpace (P).T := Base.irreducible
  have gen : g C.val = eta (P) (⊥ : PrimeSpectrum T) := by
    have e : l ≫ g = pullback.snd d.map (eta (P)) ≫ spMap d.σ ≫ eta (P) := by
      erw [← Connected.every d g hg,← Category.assoc,pullback.condition,Category.assoc,d.comm]
      rfl
    rw [← eq]
    exact (congrArg (fun v : L ⟶ (P).T => v x) e).trans (congrArg (eta (P)) (Subsingleton.elim _ _))
  have dense : IsGenericPoint (g C.val) Set.univ := by
    rw [gen]
    apply isGenericPoint_def.mpr
    apply Set.eq_univ_of_forall
    intro y
    refine closure_mono ?_ ((Base.etaDominant (P)).denseRange y)
    rintro _ ⟨a,rfl⟩
    rw [Subsingleton.elim a (⊥ : PrimeSpectrum T)]
    exact Set.mem_singleton _
  obtain ⟨y,miss⟩ := misses k
  have gc : UniversallyClosed g := (R27Connected71.proper (P) g).toUniversallyClosed
  obtain ⟨a,ha,he⟩ := (dense.specializes (Set.mem_univ y)).mem_closed
    (g.isClosedMap _ (isClosed_closure (s := {C.val}))) ⟨C.val,subset_closure (Set.mem_singleton _),rfl⟩
  have lt : a < C.val := by
    have sp := specializes_iff_mem_closure.mpr ha
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp) fun rev => miss ?_
    have same := (sp.antisymm (Scheme.le_iff_specializes.mp rev)).eq
    rw [← he,← same]
    exact (dense.specializes (Set.mem_univ (target.chart k (⊥ : PrimeSpectrum ℚ[X])))).mem_open
      (target.chart k).isOpenEmbedding.isOpen_range ⟨_,rfl⟩
  have two := Order.coheight_add_one_le lt
  rw [R27Intersection68.height] at two
  refine ⟨a,lt,(ringKrullDim_stalk_eq_coheight a).trans
    (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) ((upper (Y := z.fixed) a).antisymm two)),?_⟩
  rintro ⟨c,hc⟩
  let j := eval₂RingHom (ratAt z.fixed a) c
  have rel : Ratio.Rel p a k (j X) := by
    rw [show j X = c from eval₂_X _ _]
    apply (E.β a).injective
    rw [map_smul,smul_eq_mul,mul_comm]
    exact hc
  obtain ⟨b,hb⟩ := (Ratio.cover p E free).exists_mem a
  have fact : z.fixed.G.X.fromSpecStalk a ≫ g = spMap j ≫ target.chart k :=
    (congrArg (· ≫ g) (b.U.fromSpecStalkOfMem_ι a hb)).symm.trans (by
      erw [Category.assoc,gl,Ratio.localEq]
      exact Ratio.compat p a target _ j (Ratio.readX p b a hb) rel)
  apply miss
  refine ⟨spMap j (IsLocalRing.closedPoint (O a)),?_⟩
  exact (congrArg (fun m : sp (O a) ⟶ target.T => m (IsLocalRing.closedPoint (O a))) fact.symm).trans
    ((congrArg g Scheme.fromSpecStalk_closedPoint).trans he)

def UnitsOnLeaf {f₀ : R} {Y₀ : Seat59.Fixed f₀} {P₀ : Extension Y₀}
    (a : R27Transverse67.Pair Y₀) (m : Numerical a) (b : Connected.Data a P₀) : Prop :=
  ∀ C : Divisor Y₀, ∀ x : genericLeaf P₀ b.map, pullback.fst b.map (eta P₀) x = C.val →
    IsUnit (localRead a (realized a m).frame a.u C.val) ∧
    IsUnit (localRead a (realized a m).frame a.v C.val)

/-- The moving row detects all horizontal zeros, even of the common
part. Check both members to avoid a diagonal contribution. -/
theorem noHorizontal (free : ∀ x, PrincipalPair p (I).frame x) (low : Small z.fixed) :
    UnitsOnLeaf p h d := by
  intro C x eq
  have pos : 0 < (I).dot (I).M (unitCurve C) := by
    have apart (A : Effective z.fixed) (zero : A C = 0) : Apart A (unitCurve C) := by
      intro D
      by_cases ne : C = D
      · exact .inl (ne ▸ zero)
      exact .inr (by simp [unitCurve,ne])
    let e := diagonal (I).a (I).b h.2.choose
    rcases (I).strip.2.2 C with a|b
    · obtain ⟨y,lt,dim,nd⟩ := meets z p h d free C x eq true
      obtain ⟨D,ld,le⟩ := obstruction p (I).frame p.u p.v y p.un dim nd (I).first (I).second
      rw [(I).strip.1,(I).strip.2.1,Finsupp.add_apply,Finsupp.add_apply] at le
      exact atMeeting D C y e (I).M (unitCurve C) (apart _ a) (by omega)
        (by simp [unitCurve]) ld.le lt.le
    rw [(I).sameClass]
    obtain ⟨y,lt,dim,nd⟩ := meets z p h d free C x eq false
    obtain ⟨D,ld,le⟩ := obstruction p (I).frame p.v p.u y p.vn dim nd (I).second (I).first
    rw [(I).strip.1,(I).strip.2.1,Finsupp.add_apply,Finsupp.add_apply] at le
    exact atMeeting D C y e (I).N (unitCurve C) (apart _ b) (by omega)
      (by simp [unitCurve]) ld.le lt.le
  have van (A : Effective z.fixed) (zero : (I).dot (I).M A = 0) : A C = 0 := by
    by_contra nz
    have le : unitCurve C ≤ A := by
      intro D
      by_cases ne : C = D
      · subst D
        simpa [unitCurve] using Nat.one_le_iff_ne_zero.mpr nz
      simp [unitCurve,ne]
    have v := (I).nef (A - unitCurve C)
    have t := congrArg ((I).dot (I).M) (tsub_add_cancel_of_le le)
    rw [map_add,zero] at t
    omega
  obtain ⟨mm,mz⟩ := (I).isotropic low
  have ma : (I).dot (I).M (I).a = 0 := by rw [(I).strip.1,map_add,mm,mz,zero_add]
  have mb : (I).dot (I).M (I).b = 0 := by rw [(I).symm,← (I).linear,(I).symm,ma]
  exact ⟨Ideal.span_singleton_eq_top.mp (by rw [(I).first C,van _ ma,pow_zero,Ideal.one_eq_top]),
    Ideal.span_singleton_eq_top.mp (by rw [(I).second C,van _ mb,pow_zero,Ideal.one_eq_top])⟩
end Horizontal


section Tangent
local notation "Ω" => AlgebraicClosure T

/-- Linear data on an open set of geometric points. Functions have
to separate all points of the open, independently of the marked set. -/
structure Action (J : Type) where
  V : Submodule Ω (J → Ω)
  finite : FiniteDimensional Ω V
  separates : ∀ x y : J, (∀ w : V, w.val x = w.val y) → x = y
  D : Module.End Ω V
  constants : ∀ w : V, D w = 0 → ∀ x y, w.val x = w.val y

theorem onRange {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] (D : E →ₗ[k] E)
    (triv : ∀ w : E, D (D w) = 0 → D w = 0) (w : E) : ∃ q, D (D q) = D w := by
  let B : (LinearMap.range D) →ₗ[k] (LinearMap.range D) := D.rangeRestrict.comp (LinearMap.range D).subtype
  have inj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    have e : D v.val = 0 := congrArg Subtype.val hv
    obtain ⟨q,hq⟩ := v.property
    apply Subtype.ext
    rw [← hq] at e ⊢
    exact triv q e
  have sur : Function.Surjective B := LinearMap.injective_iff_surjective.mp inj
  obtain ⟨q,hq⟩ := sur (D.rangeRestrict w)
  have eq : D q.val = D w := congrArg Subtype.val hq
  obtain ⟨u,hu⟩ := q.property
  exact ⟨u,by rw [hu,eq]⟩

/-- Evaluation kills the image. Therefore the restriction to the
image is injective, hence bijective. Subtract a derivative and compare. -/
theorem actionUnique {J : Type} (A : Action J) (x y : J)
    (hx : ∀ w, (A.D w).val x = 0) (hy : ∀ w, (A.D w).val y = 0) : x = y := by
  have := A.finite
  have triv (w : A.V) (e : A.D (A.D w) = 0) : A.D w = 0 := by
    apply Subtype.ext
    funext j
    exact (A.constants _ e j x).trans (hx w)
  apply A.separates
  intro w
  obtain ⟨u,eq⟩ := onRange (k := Ω) (E := A.V) A.D triv w
  have k := A.constants (w-A.D u) (by rw [map_sub,eq,sub_self]) x y
  change w.val x - (A.D u).val x = w.val y - (A.D u).val y at k
  rwa [hx,hy,sub_zero,sub_zero] at k

variable {p : R27Transverse67.Pair Y} {P : Extension Y} (d : Connected.Data p P)
local notation "L" => genericLeaf P d.map
local notation "J" => LeafPoint P d.map

/-- A local alternative to a global genus calculation. The operators
need only act on finite separating systems on two opens of the same leaf. -/
def Tangent : Prop :=
  ∃ U : Bool → (L).Opens, (∀ x : L, ∃ k, x ∈ U k) ∧
    ∀ k, ∃ A : Action {v : J // supp d v ∈ U k},
      ∀ x, supp d x.val ∈ cut d → ∀ w, (A.D w).val x = 0

theorem atMostTwo (h : Tangent d) : Connected.hits d + Connected.infinity d ≤ 2 := by
  obtain ⟨U,cover,act⟩ := h
  choose b hb using cover
  have same (x y : J) (hx : supp d x ∈ cut d) (hy : supp d y ∈ cut d)
      (eq : b (supp d x) = b (supp d y)) : x = y := by
    let k := b (supp d x)
    obtain ⟨A,hA⟩ := act k
    have mem : supp d y ∈ U k := by unfold k; rw [eq]; exact hb _
    exact congrArg Subtype.val
      (actionUnique A ⟨x,hb _⟩ ⟨y,mem⟩ (hA _ hx) (hA _ hy))
  let H := {x : J // LevelPoint P d.map x}
  let B := {x : J // BoundaryPoint P d.map x}
  let point : H ⊕ B → J := Sum.elim Subtype.val Subtype.val
  have ok (x : H ⊕ B) : supp d (point x) ∈ cut d := by
    cases x with
    | inl v => exact ((levelIff d v.val).mp v.property).1
    | inr v => exact ((boundaryIff d v.val).mp v.property).1
  have inj : Function.Injective (fun x : H ⊕ B => b (supp d (point x))) := by
    intro x y e
    have eq := same _ _ (ok x) (ok y) e
    cases x <;> cases y
    · exact congrArg Sum.inl (Subtype.ext eq)
    · rename_i u v
      change u.val = v.val at eq
      exact (separateMarks P d.map v.val v.property (eq ▸ u.property)).elim
    · rename_i u v
      change u.val = v.val at eq
      exact (separateMarks P d.map u.val u.property (eq.symm ▸ v.property)).elim
    exact congrArg Sum.inr (Subtype.ext eq)
  have : Finite H := (weighted d).1.1
  have : Finite B := (weighted d).2.1
  have bnd := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_sum] at bnd
  exact bnd.trans (by simp)

theorem lowerOfAction (h : Numerical p) (low : Small Y) (e : Divisor Y → ℤ)
    (bal : R27Trace70.Balanced e) (a : Tangent d) : Lower d h e := by
  have b := atMostTwo d a
  unfold Lower
  rw [(movingTotal p h low e bal).2,← (weighted d).1.2,← (weighted d).2.2]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
end Tangent

section Final
variable {U : Blowup60.Tower f} (z : Reached U) (τ : R27Terminal63.Trace z.y)
    {p : R27Transverse67.Pair z.fixed} {h : Numerical p} (W : Stage p (pencil target z) h)

include τ in
theorem descendAt (low : Small z.fixed) (reg : R27Classification58.Regular f) :
    Connected.Descent W.d := by
  intro one last
  have a := rationalMark W.d (level W.d) (fun _ h => h.1) _ (levelIff W.d) one
  have b := rationalMark W.d (boundary W.d) (fun _ h => h.1) _ (boundaryIff W.d) last
  obtain ⟨x,hx,_⟩ := a.1
  have par := Division.fromPoints z W.d τ W.full ⟨x,hx,a.2 x hx⟩ b.1
  let mk : Connected.MarksData W.d := ⟨0,W.puncture,by rw [one,last]⟩
  exact descent z W.d h low reg W.full mk (fun _ _ => par) one last

def BuiltWithDescent : Prop :=
  R27Transverse67.Work R27Transverse67.tails67 fun _ _ _ Y P =>
    ¬Composed Y → RigidPole Y → ¬Y.big →
      ∀ (p : R27Transverse67.Pair Y) (h : Numerical p),
        (∀ x, PrincipalPair p (realized p h).frame x) →
          ∃ W : Stage p P h, UnitsOnLeaf p h W.d ∧ Connected.Descent W.d

theorem selectedDescent : BuiltWithDescent := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb p h free
  obtain ⟨W⟩ := selected s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb p h free
  obtain ⟨τ⟩ := R27Terminal63.Trace.history (lt_trans (by decide : 0 < 2) hd) z.valid
  exact ⟨W,noHorizontal z p h W.d free low,descendAt z τ W low (domainRegular f _ ns)⟩

/-- Only the lower bound remains on the single selected witness. -/
def LogBound : Prop :=
  R27Transverse67.Work R27Transverse67.tails67 fun _ _ _ Y P =>
    ¬Composed Y → RigidPole Y → ¬Y.big →
      ∀ (p : R27Transverse67.Pair Y) (h : Numerical p),
        (∀ x, PrincipalPair p (realized p h).frame x) →
          ∀ stage : Nonempty (Stage p P h),
            UnitsOnLeaf p h (Classical.choice stage).d →
            Lower (Classical.choice stage).d h (Classical.choice stage).ep

theorem geometry (work : LogBound) : R27Balance69.Geometry R27Transverse67.tails67 := by
  intro s t f hs hd hi hu ns arc z P cl ge cmp sm miss low res obs neg nc rigid nb p h free
  have ne := selected s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb p h free
  let W := Classical.choice ne
  have bound : Lower W.d h W.ep :=
    work s t f hs hd hi hu ns arc cl ge cmp sm miss low res obs neg nc rigid nb p h free ne
      (noHorizontal z p h W.d free low)
  obtain ⟨τ⟩ := R27Terminal63.Trace.history (lt_trans (by decide : 0 < 2) hd) z.valid
  have reg := domainRegular f _ ns
  have fm := (fromLower W.d h low reg W.hits W.ep W.balanced bound).1
  obtain ⟨a,_⟩ := marks h W.d low reg 0 W.ep W.balanced fm
  exact ⟨W.d,⟨a⟩,descendAt z τ W low reg⟩

theorem application (work : LogBound) (ranks : R27Trace70.RankWork R27Transverse67.tails67)
    (payment : R27Composed67.GeometricInput R27Composed67.tails67)
    (tv : Row27.TVSpec) (planes : R27Real66.Residual R27Composed67.tails67) :
    PolynomialValues.Statement :=
  Lock.consume (geometry work) ranks payment tv planes

end Final
end R27Connected71
end
