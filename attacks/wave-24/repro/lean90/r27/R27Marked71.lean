import R27Marked71Freeze

noncomputable section
namespace R27Marked71
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67 R27Log68 R27Marks69
open R27Degree70 Polynomial IsLocalRing
open R27Step66 (Symbol Lattice Detect unitJac tangent)
open Module (finrank)
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper Seat58.Base.openPlane
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 9500

section Local
variable {A : Type} [CommRing A] [IsLocalRing A]

/-- Equality on the parameter propagates to the full base field,
even for infinitesimal targets. -/
theorem levelExt {f : R} (tr : Transcendental ℚ f) {D : Type} [CommRing D]
    (a b : E f →+* D) (h : a (param f X) = b (param f X)) : a = b := by
  have := parameterFraction tr
  apply IsLocalization.ringHom_ext ℚ[X]⁰
  apply Polynomial.ringHom_ext
  · exact DFunLike.congr_fun (RingHom.ext_rat ((a.comp (param f)).comp C) ((b.comp (param f)).comp C))
  exact h

/-- A derivation zero on the two parameters modulo the maximal ideal
induces a derivation of the residue extension over the parameter field.
Separability kills it without a rationality assumption. -/
theorem detect {f : R} (tr : Transcendental ℚ f) (i : E f →+* A)
    (finite : letI := i.toAlgebra; Module.Finite (E f) (ResidueField A))
    {u : A} (gen : maximalIdeal A = Ideal.span {u}) :
    Detect u (i (param f X)) := by
  let _ := i.toAlgebra
  let _ : Module.Finite (E f) (ResidueField A) := finite
  intro D ad mu du dt a
  let k := ResidueField A
  let ρ := residue A
  let S := R27Step66.tangent ρ (fun b => ρ (D b))
    (fun x y => by rw [ad,map_add]) (fun x y => by rw [mu,map_add,map_mul,map_mul])
  let j := TrivSqZeroExt.inlHom k k
  have base : S.comp i = (j.comp ρ).comp i :=
    levelExt tr _ _ (TrivSqZeroExt.ext rfl ((residue_eq_zero_iff _).mpr dt))
  have ker (x : A) (hx : x ∈ maximalIdeal A) : S x = 0 := by
    refine TrivSqZeroExt.ext ((residue_eq_zero_iff _).mpr hx) ?_
    change ρ (D x) = 0
    have hum : u ∈ maximalIdeal A := by rw [gen]; exact Ideal.subset_span rfl
    rw [gen,Ideal.mem_span_singleton] at hx
    obtain ⟨b,rfl⟩ := hx
    rw [mu]
    exact (residue_eq_zero_iff _).mpr (add_mem (Ideal.mul_mem_right _ _ hum)
      (Ideal.mul_mem_left _ _ du))
  let g : k →ₐ[E f] DualNumber k :=
    { Ideal.Quotient.lift (maximalIdeal A) S ker with
      commutes' := fun c => DFunLike.congr_fun base c }
  let l : k →ₐ[E f] DualNumber k := { j with commutes' := fun _ => rfl }
  let π := (TrivSqZeroExt.fstHom k k k).toRingHom
  have nil : IsNilpotent (RingHom.ker π) := ⟨2,TrivSqZeroExt.kerIdeal_sq k k⟩
  have := Algebra.FormallyEtale.of_isSeparable (E f) k
  have same : g = l := by
    apply Algebra.FormallyUnramified.ext _ nil
    intro c
    obtain ⟨v,rfl⟩ := residue_surjective c
    apply Ideal.Quotient.eq.mpr
    change π (g (ρ v) - l (ρ v)) = 0
    rw [map_sub,sub_eq_zero]
    rfl
  exact (residue_eq_zero_iff _).mp (congrArg TrivSqZeroExt.snd
    (DFunLike.congr_fun (congrArg AlgHom.toRingHom same) (ρ a)))

omit [IsLocalRing A] in
theorem normalDeriv {f : R} (tr : Transcendental ℚ f) (i : E f →+* A)
    (S : Symbol A) {u : A} (h : IsUnit (S.j u (i (param f X)))) :
    let b := S.j u (i (param f X))
    ∃ δ : A → A, δ u = 1 ∧ (∀ c : E f, δ (i c) = 0) ∧
      (∀ a c, δ (a+c) = δ a + δ c) ∧ (∀ a c, δ (a*c) = a * δ c + δ a * c) ∧
      ∀ w, S.j w (i (param f X)) = b * δ w := by
  intro b
  obtain ⟨r,hr⟩ := h.exists_right_inv
  let t := i (param f X)
  let δ := fun w => S.j w t * r
  have ad (x y) : δ (x+y) = δ x + δ y := by unfold δ; rw [S.add,add_mul]
  have mu (x y) : δ (x*y) = x * δ y + y * δ x := by unfold δ; rw [S.mul]; ring
  let s := R27Step66.tangent (RingHom.id A) δ ad mu
  have eq : s.comp i = (TrivSqZeroExt.inlHom A A).comp i := by
    apply levelExt tr
    refine TrivSqZeroExt.ext rfl ?_
    change S.j t t * r = 0
    rw [S.alt,zero_mul]
  refine ⟨δ,hr,fun c => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun eq c),ad,?_,?_⟩
  · intro a c; rw [mu,mul_comm c]
  intro w
  change b*r = 1 at hr
  unfold δ
  rw [mul_left_comm,hr,mul_one]

end Local

local notation "K₀" => R27Pencil59.K
section Bracket

theorem planeJac (J : Symbol K₀) (a b : R) :
    J.j (inc a) (inc b) = inc (R27Composed67.jac a b) * J.j (Poles.axis 0) (Poles.axis 1) := by
  let xy := J.j (Poles.axis 0) (Poles.axis 1)
  have go (y : R) (h : ∀ i, J.j (Poles.axis i) (inc y) =
      inc (R27Composed67.jac (MvPolynomial.X i) y) * xy) (q : R) :
      J.j (inc q) (inc y) = inc (R27Composed67.jac q y) * xy := by
    let p := R27Step66.tangent inc (fun x => J.j (inc x) (inc y))
      (fun x z => by rw [map_add,J.add]) (fun x z => by rw [map_mul,J.mul])
    let r := R27Step66.tangent inc (fun x => inc (R27Composed67.jac x y) * xy)
      (fun x z => by rw [jacAdd,map_add,add_mul])
      (fun x z => by rw [jacMul,map_add,map_mul,map_mul]; ring)
    have e : p = r := MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _)
      (fun j => TrivSqZeroExt.ext rfl (h j))
    exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e q)
  have swap (x y : R) : R27Composed67.jac x y = -R27Composed67.jac y x := by
    unfold R27Composed67.jac
    ring
  have ax (i j : Fin 2) : J.j (Poles.axis i) (Poles.axis j) =
      inc (R27Composed67.jac (MvPolynomial.X i) (MvPolynomial.X j)) * xy := by
    fin_cases i <;> fin_cases j
    · rw [J.alt]; simp [R27Composed67.jac]
    · simp [R27Composed67.jac,MvPolynomial.pderiv_X,xy]
    · rw [J.skew]; simp [R27Composed67.jac,MvPolynomial.pderiv_X,xy]
    rw [J.alt]; simp [R27Composed67.jac]
  apply go b _ a
  intro i
  rw [J.skew,go _ (fun j => ax j i),swap,map_neg,neg_mul,neg_neg]

theorem bracketPower (J : Symbol K₀) (u t : K₀) (n : ℕ) :
    u * J.j (u^n) t = n * u^n * J.j u t := by
  induction n with
  | zero =>
    have e := J.mul 1 1 t
    rw [one_mul,one_mul] at e
    rw [pow_zero,Nat.cast_zero,zero_mul,zero_mul,show J.j 1 t = 0 by
      exact (add_left_cancel ((add_zero _).trans e)).symm,mul_zero]
  | succ n ih =>
    rw [pow_succ,J.mul,Nat.cast_succ]
    linear_combination u * ih

end Bracket

section Surface
open R27Refine69 R27Germs70.Normalize EndCharts64
open R27Refine69.Differential (before)
variable {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (B : R27Marks69.Atlas z) (P : Extension z.fixed) (tr : Transcendental ℚ f)
local notation "D" => marks z τ B P tr
local notation "Z" => initial z.fixed
local notation "X₀" => before Z


theorem simpleCut {A : Type} [CommRing A] [IsLocalRing A]
    (v : Seat59.Place) (i : A →+* K₀) (inj : Function.Injective i) (ran : v.R = i.range)
    (norm : ∃ w : K₀, w ≠ 0 ∧ v.v w = 1) (a : A) (reg : a ∈ A⁰)
    (rad : (Ideal.span {a}).radical = Ideal.span {a})
    (le : Ideal.span {a} ≤ maximalIdeal A) : i a ≠ 0 ∧ v.v (i a) = 1 := by
  have : Nontrivial A := ⟨⟨0,1,fun eq => zero_ne_one (show (0:K₀) = 1 by rw [← map_zero i,eq,map_one])⟩⟩
  have na := (map_ne_zero_iff i inj).mpr (nonZeroDivisors.ne_zero reg)
  have pos := (posIff v i inj ran a na).mpr (le (Ideal.subset_span rfl))
  obtain ⟨w,nw,ow⟩ := norm
  obtain ⟨b,hb⟩ := ran.le ((v.regular w).mpr (.inr (by omega)))
  have nb : i b ≠ 0 := hb.symm ▸ nw
  have memB : b ∈ Ideal.span {a} := by
    rw [← rad]
    refine ⟨(v.v (i a)).toNat,Ideal.mem_span_singleton.mpr ?_⟩
    obtain ⟨c,hc⟩ := ran.le ((v.quotient (pow_ne_zero (v.v (i a)).toNat nb) na).mpr
      (by rw [v.power nb,hb,ow,mul_one,Int.toNat_of_nonneg pos.le]))
    exact ⟨c,inj (by rw [map_pow,map_mul,hc,mul_div_cancel₀ _ na])⟩
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp memB
  have div : i b / i a = i c := by rw [hc,map_mul,mul_div_cancel_left₀ _ na]
  have h := (v.quotient nb na).mp (ran.ge ⟨c,div.symm⟩)
  rw [hb,ow] at h
  exact ⟨na,le_antisymm h (by omega)⟩

theorem cutOrder (A : Differential.Data X₀ (Closed.levelD Z)) (x : Mark P) :
    let y := P.q x.val
    let i := atField z.y y
    let v := (D).v x
    i (A.cut y) ≠ 0 ∧ v.v (i (A.cut y)) = 1 := by
  intro y i v
  let I := Closed.levelD Z
  have inf : y ∈ infinitySet z.y := by
    have h : x.val ∈ (P.marks.support : Set P.curve) := x.property
    rw [P.support tr,P.image] at h
    exact h
  have supp : y ∈ I.support := by
    change y ∈ ((Closed.levelD Z).support : Set z.fixed.G.X)
    erw [Closed.levelD,Seat59.support]
    exact fun ⟨q,_,h⟩ => inf ⟨q,h⟩
  have le : idealAt I y ≤ maximalIdeal (O y) := by
    refine iSup_le fun U => iSup_le fun hU => Ideal.map_le_iff_le_comap.mpr ?_
    intro r hr
    have q := (Scheme.IdealSheafData.mem_support_iff.mp supp) U
    have u := (z.fixed.G.X.mem_zeroLocus_iff _ _).mp q r hr
    exact fun hu => u ((z.fixed.G.X.mem_basicOpen r _ hU).mpr hu)
  have rad : (idealAt I y).radical = idealAt I y := by
    rw [← Successor63.radical_stalk]
    exact congrArg (fun H : z.fixed.G.X.IdealSheafData => idealAt H y) (Seat59.reduced _ _ _)
  rw [(A.spec y).1] at rad le
  exact simpleCut (A := O y) v i (atField_inj z.y y) (markedFrame z τ B P tr x).1
    ((D).norm x) (A.cut y) (A.spec y).2 rad le

theorem scaleMass {X : Scheme.{0}} {M : X.Modules} (C : Net X) (h : M ≅ C.L)
    (c : StalkCoordinates M) (y : X) :
    ∃ u : O y, ∀ j hy, c y (germ M (h.inv.app _ (C.base j)) y hy) = u * C.f j y := by
  obtain ⟨b,hb⟩ := matching C h c y
  obtain ⟨u,_,hu⟩ := Origin62.Division.frames b (c y)
  exact ⟨u,fun j hj => (hu _).trans (congrArg (u * ·) (hb j hj))⟩

/-- Compute the anchor and the marked local generator in one generic
trivialization. The ratio cancels the common scale of the net. -/
theorem anchoredMass (sf : Squarefree (f-(z.fixed.r:R)))
    (A : Differential.Data X₀ (Closed.levelD Z)) (x : Mark P) :
    let y := P.q x.val
    ∃ (q : R) (w : O y), IsUnit q ∧ IsUnit w ∧
      inc (f-(z.fixed.r:R)) * (D).a x * atField z.y y w * Differential.vol X₀ A.c y =
        inc q * xy X₀ A.c * atField z.y y (A.cut y) := by
  intro y
  obtain ⟨e⟩ := Differential.chosen X₀ (Closed.levelD Z) z.fixed.C.crossing
  let n := pointIso z.fixed.bundle B.C z.fixed.C.frames.basis B.s B.coords
  let h := e.symm ≪≫ n
  let s := fun j => n.inv.app _ (B.C.base j)
  obtain ⟨u,hu⟩ := scaleMass B.C h A.total (ξ z.y)
  have value (j : B.C.I) (ne : Nonempty (B.C.U j)) :
      mass Z A e (s j) ne = rho z.y u * wt z.y B.C j := by
    exact (congrArg (rho z.y) (hu j (inside z.y ne))).trans (map_mul _ _ _)
  obtain ⟨q,uq,H⟩ := normalize Z A e sf (s B.C.o) B.plane (splitGen B.C n B.C.o)
  let j := indexAt z.y B.C y
  have hj : y ∈ B.C.U j := index_mem z.y B.C y
  obtain ⟨w,uw,L⟩ := localMass Z A e (s j) y hj (splitGen B.C n j y hj)
  rw [value _ ⟨⟨_,B.plane (inside z.y (plane_ne z.y))⟩⟩] at H
  rw [value j ⟨⟨_,hj⟩⟩] at L
  have link : (D).a x * (rho z.y u * wt z.y B.C j) = rho z.y u * wt z.y B.C B.C.o := by
    rw [(markedFrame z τ B P tr x).2]
    change wt z.y B.C B.C.o / wt z.y B.C j * _ = _
    rw [mul_left_comm,div_mul_cancel₀ _ (weight_ne z.y B.C j (inside z.y ⟨⟨_,hj⟩⟩))]
  rw [L] at link
  rw [← link,← A.sectionAt y] at H
  have nz : Differential.vol X₀ A.d y ≠ 0 := by
    intro zero
    apply A.base_ne
    rw [← A.sectionAt y,zero,mul_zero]
  refine ⟨q,w,uq,uw,mul_right_cancel₀ nz ?_⟩
  change Seat58.inc (f-(z.fixed.r:R)) * (D).a x * Differential.atField X₀ y w *
    Differential.vol X₀ A.c y * _ = Seat58.inc q * xy X₀ A.c *
    Differential.atField X₀ y (A.cut y) * _
  simp only [mul_assoc] at H ⊢
  exact H


theorem carry {A C : Type} [CommRing A] [CommRing C] (e : A ≃+* C)
    {i : A →+* K₀} {j : C →+* K₀} (comp : ∀ a, j (e a) = i a)
    {J : Symbol K₀} {v : K₀} (h : Lattice i J v) : Nonempty (Lattice j J v) := by
  let S := h.symb
  let U : Symbol C := {
    j := fun x y => e (S.j (e.symm x) (e.symm y))
    add := by intros; rw [map_add,S.add,map_add]
    mul := by intros; rw [map_mul,S.mul,map_add,map_mul,map_mul,
      RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
    alt := by intros; rw [S.alt,map_zero]
    skew := by intros; rw [S.skew,map_neg] }
  refine ⟨h.nz,U,?_,?_⟩
  · intro x y
    change J.j (j x) (j y) = j (e _) * v
    rw [comp,← h.eq,← comp,← comp,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
  obtain ⟨a,b,k⟩ := h.prim
  exact ⟨e a,e b,by change IsUnit (e (S.j _ _)); rw [RingEquiv.symm_apply_apply,
    RingEquiv.symm_apply_apply]; exact k.map e⟩

theorem pulled (A : Differential.Data X₀ (Closed.levelD Z)) (x : Mark P) :
    Nonempty (Lattice (embedAt D x) (Differential.bracket X₀ A.c)
      (Differential.vol X₀ A.c (P.q x.val))) := by
  obtain ⟨h⟩ := Differential.lattice X₀ A.c (P.q x.val)
  apply carry (P.localIso tr x.val) _ h
  intro a
  change atField z.y _ ((P.localIso tr x.val).symm (P.localIso tr x.val a)) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem generator (x : Mark P) (u : O x.val) (nu : embedAt D x u ≠ 0)
    (ord : ((D).v x).v (embedAt D x u) = 1) :
    maximalIdeal (O x.val) = Ideal.span {u} := by
  let i := embedAt D x
  let v := (D).v x
  have test := posIff v i (embedAtInj D x) (embedAtRange D x)
  have ou : v.v (i u) = 1 := ord
  have nu₀ : i u ≠ 0 := nu
  refine le_antisymm ?_ ?_
  swap
  · rw [Ideal.span_singleton_le_iff_mem]
    exact (test u nu).mp (by omega)
  intro a ha
  rw [Ideal.mem_span_singleton]
  by_cases h : i a = 0
  · rw [show a = 0 from embedAtInj D x (h.trans (map_zero i).symm)]; exact dvd_zero _
  have pos := (test a h).mpr ha
  obtain ⟨w,hw⟩ := (embedAtRange D x).le ((v.quotient h nu₀).mpr (by omega))
  refine ⟨w,embedAtInj D x ?_⟩
  rw [map_mul,hw,mul_div_cancel₀ _ nu]

theorem adapted (x : Mark P) {J : Symbol K₀} {v : K₀}
    (L : Lattice (embedAt D x) J v) (u : O x.val)
    (nu : embedAt D x u ≠ 0) (ord : ((D).v x).v (embedAt D x u) = 1) :
    ∃ (p : Parameter D x) (b : O x.val), p.u = u ∧ IsUnit b ∧
      ∀ a, J.j (embedAt D x a) (inc f) = embedAt D x b * embedAt D x (p.deriv a) * v := by
  let k := action P x.val
  have finite : letI := k.toAlgebra; Module.Finite (E f) (ResidueField (O x.val)) := by
    have h := finiteAt P x.val (P.closed tr _ x.property)
    rw [← induced P x.val] at h
    exact h
  have test := detect tr k finite (generator z τ B P tr x u nu ord)
  have unit := unitJac test L.symb L.prim
  obtain ⟨δ,dt,base,add,mul,eq⟩ := normalDeriv tr k L.symb unit
  refine ⟨⟨u,nu,ord,δ,dt,base,add,mul⟩,_,rfl,unit,?_⟩
  intro a
  have et : embedAt D x (k (param f X)) = inc f :=
    ((Poles.St D x).base _).trans (congrArg inc (baseX f))
  refine (congrArg (J.j (embedAt D x a)) et.symm).trans ?_
  rw [L.eq,eq,map_mul]

theorem removePole {J : Symbol K₀} {v : K₀}
    (x : Mark P) (p : Parameter D x) (b : O x.val)
    (eq : ∀ a, J.j (embedAt D x a) (inc f) = embedAt D x b * embedAt D x (p.deriv a) * v)
    (a : O x.val) (w : K₀) (n : ℕ) (h : embedAt D x a = w * embedAt D x p.u ^ n) :
    J.j w (inc f) = embedAt D x b * v * differential D x p a n := by
  let i := embedAt D x
  let u := i p.u
  have nu : u ≠ 0 := p.nz
  have du : J.j u (inc f) = i b * v := by
    change J.j (i p.u) _ = _
    rw [eq,p.dt,map_one,mul_one]
  have de := eq a
  rw [h,J.mul] at de
  have pw := bracketPower J u (inc f) n
  rw [du] at pw
  change J.j w _ = i b * v * (i (p.u * p.deriv a - n*a) / u^(n+1))
  rw [← mul_div_assoc,eq_div_iff (pow_ne_zero _ nu),map_sub,map_mul,map_mul,map_natCast,h,pow_succ]
  unfold u i at *
  linear_combination (embedAt D x p.u) * de - w * pw

theorem unitRatio {A : Type} [CommRing A] (i : A →+* K₀)
    (r w q b : A) (hr : IsUnit r) (hw : IsUnit w) (hq : IsUnit q) (hb : IsUnit b)
    (a v vol u J d : K₀) (nv : v ≠ 0)
    (mass : i r * a * i w * v = i q * vol * u)
    (diff : J * vol = i b * v * d) :
    ∃ c : A, IsUnit c ∧ a * J = i c * u * d := by
  obtain ⟨c,hc⟩ := (hr.mul hw).exists_right_inv
  have unit : IsUnit c := isUnit_of_dvd_one ⟨r*w,by rw [mul_comm,hc]⟩
  refine ⟨q*b*c,(hq.mul hb).mul unit,mul_right_cancel₀ nv ?_⟩
  have inv := congrArg i hc
  rw [map_mul,map_mul,map_one] at inv
  rw [map_mul,map_mul]
  linear_combination i c * J * mass + i c * i q * u * diff - a * J * v * inv

/-- Local comparison for the original level. The parameter is the image
of the reduced boundary equation. No subsequent level is substituted. -/
theorem frame (sf : Squarefree (f-(z.fixed.r:R))) : R27Degree70.Frame z τ B P tr := by
  intro x
  obtain ⟨A⟩ := Differential.data X₀ (Closed.levelD Z) z.fixed.C.crossing
  let y := P.q x.val
  let e := P.localIso tr x.val
  let i := embedAt D x
  let u := e (A.cut y)
  have ei (b : O y) : i (e b) = atField z.y y b := by
    change atField z.y y (e.symm (e b)) = _
    rw [RingEquiv.symm_apply_apply]
  have ne : i u ≠ 0 := (ei _).symm ▸ (cutOrder z τ B P tr A x).1
  have ord : ((D).v x).v (i u) = 1 := (congrArg ((D).v x).v (ei _)).trans
    (cutOrder z τ B P tr A x).2
  obtain ⟨L⟩ := pulled z τ B P tr A x
  obtain ⟨p,b,hp,ub,eq⟩ := adapted z τ B P tr x L u ne ord
  obtain ⟨a,ha,_,_,_⟩ := actualDerivative z τ B P tr x p
  let j := maxAxis z τ B P tr x
  let n := poleSize ((D).v x)
  have diff := removePole z τ B P tr x p b eq a (Poles.axis j) n ha
  have pj := planeJac (Differential.bracket X₀ A.c) (MvPolynomial.X j) f
  obtain ⟨q,w,uq,uw,mass⟩ := anchoredMass z τ B P tr sf A x
  obtain ⟨c,nc,hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp uq
  let r := param f X - (z.fixed.r : E f)
  have ir : i (action P x.val r) = inc (f-(z.fixed.r:R)) := by
    rw [show i (action P x.val r) = r.val from (Poles.St D x).base _]
    change inc (atBase f X) - (z.fixed.r : K₀) = _
    rw [baseX,map_sub,map_natCast]
  have ur : IsUnit (action P x.val r) := by
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    intro zero
    rw [zero,map_zero,map_zero] at ir
    exact Seat59.inc_ne z.fixed.genuine ir.symm
  let k := param f (C c)
  have ik : i (action P x.val k) = inc q := by
    rw [show i (action P x.val k) = k.val from (Poles.St D x).base _]
    change inc (atBase f (C c)) = _
    rw [baseC,hc]
  have uk : IsUnit (action P x.val k) := by
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    intro zero
    rw [zero,map_zero,map_zero] at ik
    exact (uq.map inc).ne_zero ik.symm
  obtain ⟨t,ut,et⟩ := unitRatio i (action P x.val r) (e w) (action P x.val k) b
    ur (uw.map e) uk ub ((D).a x) _ (xy X₀ A.c) (i p.u) (partialAt z τ B P tr x)
    (differential D x p a n) L.nz (by rw [ir,ik,ei,hp]; unfold u; rw [ei]; exact mass) (pj.symm.trans diff)
  exact ⟨p,a,t,ha,ut,et⟩

end Surface

theorem localFrame : R27Marked71Freeze.Local := @frame

set_option maxHeartbeats 350000
set_option maxRecDepth 1200
section Selected
variable {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (B : R27Marks69.Atlas z) (P : Extension z.fixed) (tr : Transcendental ℚ f)
local notation "D" => marks z τ B P tr

theorem sectorFrame {s t : ℝ} (hs : s < t) (arc : ArcPair s t (liftRat f)) :
    R27Degree70.Frame z τ B P tr := by
  have prime : Prime (f - (z.fixed.r:R)) := by simpa using primeLevel hs arc z.fixed.r
  exact frame z τ B P tr prime.squarefree

include tr in
theorem sameSupport (m : R27Real66.Meeting z τ) :
    (P.marks.support : Set P.curve) =
      ((R27Growth68.onMeeting z τ m P).marks.support : Set (R27Growth68.onMeeting z τ m P).curve) := by
  let Q := R27Growth68.onMeeting z τ m P
  exact (P.support tr).trans (Q.support tr).symm

def retype {X : Type} {s t : Set X} (h : s = t) : s ≃ t :=
  ⟨fun a => ⟨a.val,h.le a.property⟩,fun a => ⟨a.val,h.ge a.property⟩,fun _ => rfl,fun _ => rfl⟩

theorem projEq {X : Type} {s t : Set X} (h : s = t) (x : s) :
    (retype h x).val = x.val := rfl

def markEquiv (tr : Transcendental ℚ f) (m : R27Real66.Meeting z τ) :
    Mark P ≃ Mark (R27Growth68.onMeeting z τ m P) :=
  retype (sameSupport z τ P tr m)

theorem markVal (m : R27Real66.Meeting z τ) (x : Mark P) :
    (markEquiv z τ P tr m x).val = x.val :=
  projEq (sameSupport z τ P tr m) x

def weightAt {Y : Seat59.Fixed f} (Q : Extension Y) (a : Q.curve) : ℕ :=
  letI := (Q.residueMap a).toAlgebra
  finrank (E f) (Q.curve.residueField a : Type)

theorem sameWeight (m : R27Real66.Meeting z τ) (x : Mark P) :
    weight P x = weight (R27Growth68.onMeeting z τ m P) (markEquiv z τ P tr m x) := by
  let Q := R27Growth68.onMeeting z τ m P
  have e : weightAt P x.val = weightAt Q x.val := rfl
  exact e.trans (congrArg (weightAt Q) (markVal z τ P tr m x).symm)

theorem sameSingle (m : R27Real66.Meeting z τ) :
    R27Maps70.Single (R27Growth68.onMeeting z τ m P) tr ↔ R27Maps70.Single P tr := by
  let Q := R27Growth68.onMeeting z τ m P
  let _ := (P.finite tr).fintype
  let _ := (Q.finite tr).fintype
  have eq : (∑ x, weight P x) = ∑ y, weight Q y :=
    Fintype.sum_equiv (markEquiv z τ P tr m) (weight P) (weight Q) (sameWeight z τ P tr m)
  exact and_congr (iff_of_eq (congrArg (· = 1) eq.symm)) Iff.rfl

/-- The extension changes its ambient index. Its marked supports coincide
by the common affine complement, even though the divisors use different levels. -/
theorem matchingMaps (m : R27Real66.Meeting z τ) (x : Mark P) :
    let Q := R27Growth68.onMeeting z τ m P
    let y := markEquiv z τ P tr m x
    z.fixed.r < (R27Real66.Meeting.A z τ m).r ∧
    Q.g = P.g ∧ Q.chart = P.chart ∧ Q.η = P.η ∧ Q.q = P.q ∧ Q.p = P.p ∧
    Q.affine tr = P.affine tr ∧ y.val = x.val ∧ weight Q y = weight P x ∧
    Q.localIso tr x.val = P.localIso tr x.val ∧
    Q.residueMap x.val = P.residueMap x.val ∧ action Q x.val = action P x.val ∧
    (R27Maps70.Single Q tr ↔ R27Maps70.Single P tr) ∧
    (∀ c : E f, embedAt D x (action Q x.val c) = c.val) ∧
    ∀ p : ℚ[X], embedAt D x (action Q x.val (param f p)) = inc (atBase f p) := by
  intro Q y
  refine ⟨m.later,rfl,rfl,rfl,rfl,rfl,rfl,?_,(sameWeight z τ P tr m x).symm,
    ?_,?_,?_,sameSingle z τ P tr m,?_,?_⟩
  · exact markVal z τ P tr m x
  · unfold Extension.localIso
    rfl
  · unfold Extension.residueMap
    rfl
  · unfold action
    rfl
  · exact (Poles.St D x).base
  exact fun p => (Poles.St D x).base _

end Selected

section Pair
/-- Pair the image of the first basis with coordinates in a basis of
the cokernel. Extension along a retraction defines the entire bilinear map. -/
theorem pairStrip {F W U : Type} [Field F] [AddCommGroup W] [AddCommGroup U]
    [Module F W] [Module F U] [Module.Finite F W] [Module.Finite F U]
    (φ : W →ₗ[F] U) (ker : LinearMap.ker φ = ⊥)
    (eq : finrank F (U ⧸ LinearMap.range φ) = finrank F W) :
    ∃ res : U →ₗ[F] (U →ₗ[F] F),
      let ψ : U →ₗ[F] (Fin (finrank F W) → F) :=
        LinearMap.pi fun j => res (φ (Module.finBasis F W j))
      LinearMap.ker ψ = LinearMap.range φ ∧ Function.Surjective ψ := by
  let b := Module.finBasis F W
  let c := Module.finBasis F (U ⧸ LinearMap.range φ)
  let e := (c.reindex (finCongr eq)).equivFun
  let ψ := e.toLinearMap.comp (LinearMap.range φ).mkQ
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective φ ker
  let test : Fin (finrank F W) → U →ₗ[F] F := fun j => (LinearMap.proj j).comp ψ
  let res := (b.constr F test).comp r
  refine ⟨res,?_⟩
  have same : (LinearMap.pi fun j => res (φ (b j))) = ψ := by
    ext u j
    have hj : r (φ (b j)) = b j := LinearMap.congr_fun hr (b j)
    rw [LinearMap.pi_apply,show res (φ (b j)) = test j by
      unfold res; rw [LinearMap.comp_apply,hj,Module.Basis.constr_basis]]
    rfl
  change LinearMap.ker (LinearMap.pi fun j => res (φ (b j))) = _ ∧ Function.Surjective (LinearMap.pi fun j => res (φ (b j)))
  rw [same]
  refine ⟨?_,e.surjective.comp (LinearMap.range φ).mkQ_surjective⟩
  ext u
  rw [LinearMap.mem_ker]
  change e ((LinearMap.range φ).mkQ u) = 0 ↔ _
  rw [map_eq_zero_iff _ e.injective,← LinearMap.mem_ker,Submodule.ker_mkQ]
end Pair

section Global
variable {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (B : R27Marks69.Atlas z) (P : Extension z.fixed) (tr : Transcendental ℚ f)
    [Fintype (Mark P)]
local notation "D" => marks z τ B P tr

/-- For the stated bilinear test, the numerical identity suffices.
No canonical trace formula for residues is assumed. -/
theorem dualityIff (reg : Regular f) {γ : ℕ} (h : R27Degree70.Stable z τ B P tr γ)
    (κ : Mark P → ℤ) :
    Duality z τ B P tr κ ↔ deg κ = 2*(γ:ℤ)-2 := by
  refine ⟨ordinaryDegree z τ B P tr reg h κ,?_⟩
  intro degree bound
  obtain ⟨b,hb⟩ := h.2
  let l := fun x => max (bound x) (max (b x) (max 0 (κ x + 1)))
  have ge (x) : b x ≤ l x ∧ 0 ≤ l x ∧ κ x < l x := by unfold l; omega
  have le : κ-l ≤ l := fun x => (sub_neg.mpr (ge x).2.2).le.trans (ge x).2.1
  obtain ⟨φ,cut⟩ := strips z τ B P tr (κ-l) l
  have zero := negativeCut z τ B P tr reg (κ-l) (fun x => sub_neg.mpr (ge x).2.2)
  have ker : LinearMap.ker φ = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    have eq := (cut u).mp (LinearMap.mem_ker.mp hu)
    rw [zero] at eq
    exact Subtype.ext eq
  have fin := finiteSpace z τ B P tr reg l
  have n := φ.finrank_range_add_finrank_ker
  rw [ker,finrank_bot] at n
  have q := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  have diff : deg (κ-l) = deg κ - deg l := by
    simp only [deg,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have sz := partsSize _ _ le
  rw [diff] at sz
  have ss := hb l (fun x => (ge x).1)
  unfold defect at ss
  obtain ⟨pair,ex⟩ := pairStrip φ ker (by omega)
  refine ⟨l,fun _ => le_max_left _ _,φ,pair,cut,?_⟩
  intro _
  exact ex

end Global
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

section Closed
open R27Marked71Freeze.Conic

theorem jacCircle (j : Fin 2) :
    R27Composed67.jac (MvPolynomial.X j) circle =
      if j = 0 then 2*V else (-2)*U := by
  fin_cases j <;> simp [circle,U,V,R27Composed67.jac,MvPolynomial.pderiv_X]

theorem conicOrder (x : Mark P) : (d.v x).v (partialAt z τ B P tr x) = -1 ∧
    ordinary z τ B P tr x = -1 ∧ (d.v x).v (d.a x) = 0 := by
  obtain ⟨y,only,_,_,size,_⟩ := boundary.2.2.2.2
  rw [← only x] at size
  have u : inc U ≠ 0 := Seat59.inc_ne (MvPolynomial.X_ne_zero _)
  have v : inc V ≠ 0 := Seat59.inc_ne (MvPolynomial.X_ne_zero _)
  have c (a : E circle) (na : a.val ≠ 0) (w : K₀) (nw : w ≠ 0)
      (o : (d.v x).v w = -(poleSize (d.v x):ℤ)) : (d.v x).v (a.val * w) = -1 := by
    rw [(d.v x).product na nw,(Poles.St d x).trivial a na,o,size]
    norm_num
  have j : (d.v x).v (partialAt z τ B P tr x) = -1 := by
    rw [partialAt,jacCircle]
    split
    · rw [map_mul,map_ofNat]
      exact c 2 (by change (2:K₀) ≠ 0; norm_num) _ v (axes x).2
    rw [map_mul,map_neg,map_ofNat]
    exact c (-2) (by change (-2:K₀) ≠ 0; norm_num) _ u (axes x).1
  have o : ordinary z τ B P tr x = -1 := by
    change -(poleSize (d.v x):ℤ) - 1 - (d.v x).v (partialAt z τ B P tr x) = _
    rw [j,size]
    norm_num
  refine ⟨j,o,?_⟩
  exact (compareOrder z τ B P tr (frame z τ B P tr (reduced _)) x).2.trans (by rw [o]; decide)

/-- All equalities are on the same degree-two point. -/
theorem conicComparison :
    ∃ x : Mark P, (∀ y : Mark P, y = x) ∧ weight P x = 2 ∧ ¬ RationalPoint P x ∧
    ∃ (p : Parameter d x) (a c : O x.val), IsUnit a ∧ IsUnit c ∧
      embedAt d x a = Poles.axis (maxAxis z τ B P tr x) * embedAt d x p.u ^ 1 ∧
      d.a x * partialAt z τ B P tr x =
        embedAt d x c * embedAt d x p.u * differential d x p a 1 ∧
      differential d x p a 1 ≠ 0 ∧ (d.v x).v (differential d x p a 1) = -2 ∧
      (d.v x).v (partialAt z τ B P tr x) = -1 ∧ ordinary z τ B P tr x = -1 ∧
      (d.v x).v (d.a x) = 0 := by
  obtain ⟨x,only,wx,nr,size,_⟩ := boundary.2.2.2.2
  obtain ⟨p,a,c,ha,hc,e⟩ := frame z τ B P tr (reduced _) x
  obtain ⟨a',ha',ua,nd,od⟩ := actualDerivative z τ B P tr x p
  have eq : a = a' := embedAtInj d x (ha.trans ha'.symm)
  subst a'
  change poleSize ((marks z τ B P tr).v x) = 1 at size
  rw [size] at ha e nd od
  exact ⟨x,only,wx,nr,p,a,c,ua,hc,ha,e,nd,by norm_num at od; exact od,conicOrder x⟩

theorem conicTests :
    letI := (P.finite tr).fintype
    R27Degree70.Stable z τ B P tr 0 ∧ (∑ x, weight P x) = 2 ∧
    R27Degree70.Frame z τ B P tr ∧ deg (ordinary z τ B P tr) = -2 ∧
    signed z τ B P tr = 0 ∧ Duality z τ B P tr (ordinary z τ B P tr) ∧
    ¬ R27Degree70.Budget z τ B P tr 0 := by
  let _ := (P.finite tr).fintype
  obtain ⟨h,two,_,_,x,only,wx,_⟩ := boundary
  have eq : deg (ordinary z τ B P tr) = -2 := by
    have un : (Finset.univ : Finset (Mark P)) = {x} := by ext w; simp [only w]
    rw [deg,un,Finset.sum_singleton,(conicOrder x).2.1,wx]
    norm_num
  have fr := frame z τ B P tr (reduced _)
  refine ⟨h,two,fr,eq,?_,(dualityIff z τ B P tr regular h _).mpr ?_,?_⟩
  · rw [signedDegree z τ B P tr fr,eq,two]; norm_num
  · rw [eq]; norm_num
  rintro ⟨m,V,_,_,lt⟩
  rw [two] at lt
  norm_num at lt
  exact lt.not_ge (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _)

end Closed

section Cost
variable {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (B : R27Marks69.Atlas z) (P : Extension z.fixed) (tr : Transcendental ℚ f)
local notation "D" => marks z τ B P tr
local notation "A₀" => orders z τ B

/-- The actual joint map of all vertical restrictions over the rationals. -/
def restrictAll {ι W : Type} [AddCommGroup W] [Module ℚ W] (U : ι → Submodule ℚ W) :
    W →ₗ[ℚ] (∀ i, W ⧸ U i) := LinearMap.pi fun i => (U i).mkQ

def missing {ι W : Type} [AddCommGroup W] [Module ℚ W] (U : ι → Submodule ℚ W) : ℕ :=
  finrank ℚ ((∀ i, W ⧸ U i) ⧸ LinearMap.range (restrictAll U))

theorem ranks {ι W : Type} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
    (U : ι → Submodule ℚ W) :
    finrank ℚ (LinearMap.range (restrictAll U)) + finrank ℚ (LinearMap.ker (restrictAll U)) =
      finrank ℚ W :=
  (restrictAll U).finrank_range_add_finrank_ker

theorem splitRank {ι W : Type} [Fintype ι] [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
    (U : ι → Submodule ℚ W) :
    (∑ i, finrank ℚ (W ⧸ U i)) =
      missing U + finrank ℚ (LinearMap.range (restrictAll U)) := by
  have free : ∀ i, Module.Free ℚ (W ⧸ U i) := fun _ => by infer_instance
  have finite : ∀ i, Module.Finite ℚ (W ⧸ U i) := fun _ => by infer_instance
  have e := (LinearMap.range (restrictAll U)).finrank_quotient_add_finrank
  rw [Module.finrank_pi_fintype] at e
  exact e.symm

abbrev joint (m : ℕ) (V : Submodule ℚ R) :=
  restrictAll (fun i => (cutAt z τ B m i).comap V.subtype)

theorem cutsOfGlobal (m : ℕ) {p : R} (h : p ∈ z.fixed.adj.W m)
    (i : Vert z τ B) : p ∈ cutAt z τ B m i := by
  by_cases np : p = 0
  · rw [np]; exact zero_mem _
  let v := (A₀).v i.val
  let a := (A₀).a i.val
  have na : a ≠ 0 := EndCharts64.all_ne z.y B.C B.plane τ i.val
  have pos := ((v.regular _).mp (((A₀).regular m p).mp h i.val)).resolve_left
    (mul_ne_zero (Seat59.inc_ne np) (pow_ne_zero m na))
  rw [v.product (Seat59.inc_ne np) (pow_ne_zero m na),v.power na] at pos
  change 0 ≤ v.v (inc p) + (m:ℤ) * v.v a at pos
  exact Or.inr (show -((m:ℤ)*v.v a)-1 < v.v (inc p) by omega)

theorem jointKernel (m : ℕ) (V : Submodule ℚ R)
    (h : ∀ p ∈ V, inc p ∈ space D (logOrders z τ B P tr m)) :
    (LinearMap.ker (joint z τ B m V)).map V.subtype = V ⊓ z.fixed.adj.W m := by
  ext p
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨w.property,globalOfCuts z τ B P tr m (h w.val w.property) ?_⟩
    intro i
    have e : ((cutAt z τ B m i).comap V.subtype).mkQ w = 0 :=
      congrFun (LinearMap.mem_ker.mp hw) i
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at e
    exact e
  rintro ⟨hp,hg⟩
  refine ⟨⟨p,hp⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
  funext i
  change ((cutAt z τ B m i).comap V.subtype).mkQ ⟨p,hp⟩ = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact cutsOfGlobal z τ B m hg i

def overlap (m : ℕ) (V : Submodule ℚ R) : ℕ :=
  missing (fun i => (cutAt z τ B m i).comap V.subtype)

theorem jointSize (m : ℕ) (V : Submodule ℚ R) (fin : Module.Finite ℚ V)
    (h : ∀ p ∈ V, inc p ∈ space D (logOrders z τ B P tr m)) :
    finrank ℚ (LinearMap.range (joint z τ B m V)) + finrank ℚ (V ⊓ z.fixed.adj.W m : Submodule ℚ R) =
    finrank ℚ V := by
  have k := ((LinearMap.ker (joint z τ B m V)).equivMapOfInjective V.subtype
    V.subtype_injective).finrank_eq
  rw [jointKernel z τ B P tr m V h] at k
  rw [← k]
  exact ranks (fun i => (cutAt z τ B m i).comap V.subtype)

theorem lossSplit (m : ℕ) (V : Submodule ℚ R) (fin : Module.Finite ℚ V)
    [Fintype (Vert z τ B)] :
    (∑ i, loss z τ B m V i) =
    overlap z τ B m V + finrank ℚ (LinearMap.range (joint z τ B m V)) := by
  exact splitRank (fun i => (cutAt z τ B m i).comap V.subtype)

variable [Fintype (Mark P)]

/-- An exact cost formula, including failure of simultaneous interpolation
and the difference between the current and stable defects. -/
theorem costIdentity (m : ℕ) (V : Submodule ℚ R)
    (l : Lift z τ B P tr m V) [Fintype (Vert z τ B)] :
    ((∑ i, loss z τ B m V i : ℕ):ℤ) + finrank ℚ (V ⊓ z.fixed.adj.W m : Submodule ℚ R) =
      1 + (m:ℤ)*signed z τ B P tr - defect z τ B P tr (logOrders z τ B P tr m) +
        overlap z τ B m V := by
  have k := jointSize z τ B P tr m V l.1 l.2.2
  rw [lossSplit z τ B m V l.1,defect,logSum,← l.2.1]
  omega

theorem rigidJoint (hd : 0 < f.totalDegree) (reg : Regular f)
    (comp : Composed z.fixed) {γ : ℕ} (h : R27Degree70.Stable z τ B P tr γ)
    (pos : 0 < signed z τ B P tr) (m : ℕ) (hm : 0 < m) (V : Submodule ℚ R)
    (l : Lift z τ B P tr m V) :
    (m:ℤ)*signed z τ B P tr + ((γ:ℤ) - defect z τ B P tr (logOrders z τ B P tr m)) ≤
      (finrank ℚ (LinearMap.range (joint z τ B m V)) : ℤ) + γ := by
  have r := (Degree70Apply.rigidCost z τ B P tr hd reg comp h pos).1
  have fin := Submodule.finiteDimensional_of_le (R27Plane65.oldBound z.fixed m)
  have low := (Submodule.finrank_mono (inf_le_right : V ⊓ z.fixed.adj.W m ≤ z.fixed.adj.W m)).trans
    ((commonLimit z.fixed hd comp m).2 r hm)
  have k := jointSize z τ B P tr m V l.1 l.2.2
  rw [defect,logSum,← l.2.1]
  omega


theorem impossibleAt (hd : 0 < f.totalDegree) (reg : Regular f) (comp : Composed z.fixed)
    {γ : ℕ} (h : R27Degree70.Stable z τ B P tr γ)
    (big : 2 < 2*γ + ∑ x, weight P x)
    (fr : R27Degree70.Frame z τ B P tr) (du : Duality z τ B P tr (ordinary z τ B P tr)) :
    ¬ R27Degree70.Budget z τ B P tr γ := by
  have adj := adjunction z τ B P tr reg h fr du
  have pos : 0 < signed z τ B P tr := by omega
  let _ := (A₀).fin
  let _ := Fintype.ofFinite (Vert z τ B)
  rintro ⟨m,V,hm,l,lt⟩
  have eq := costIdentity z τ B P tr m V l
  have r := (Degree70Apply.rigidCost z τ B P tr hd reg comp h pos).1
  have fin := Submodule.finiteDimensional_of_le (R27Plane65.oldBound z.fixed m)
  have low := (Submodule.finrank_mono (inf_le_right : V ⊓ z.fixed.adj.W m ≤ z.fixed.adj.W m)).trans
    ((commonLimit z.fixed hd comp m).2 r hm)
  have ub := h.1 (logOrders z τ B P tr m)
  rw [adj] at eq
  omega

theorem budgetIff {γ : ℕ}
    (adj : signed z τ B P tr = 2*(γ:ℤ)-2+((∑ x, weight P x : ℕ):ℤ)) :
    R27Degree70.Budget z τ B P tr γ ↔
      ∃ (m : ℕ) (V : Submodule ℚ R), 0 < m ∧ Lift z τ B P tr m V ∧
        1 + ((γ:ℤ) - defect z τ B P tr (logOrders z τ B P tr m)) + overlap z τ B m V <
          (finrank ℚ (V ⊓ z.fixed.adj.W m : Submodule ℚ R) : ℤ) := by
  let _ := (A₀).fin
  let _ := Fintype.ofFinite (Vert z τ B)
  constructor <;> rintro ⟨m,V,hm,l,lt⟩ <;> refine ⟨m,V,hm,l,?_⟩ <;>
    have eq := costIdentity z τ B P tr m V l <;> rw [adj] at eq <;> omega


theorem emptyBelow (hd : 0 < f.totalDegree) (reg : Regular f) (k : Mark P → ℤ)
    (lt : deg k < 0) : space D k = ⊥ := by
  apply eq_bot_iff.mpr
  intro w hw
  change w = 0
  by_contra nw
  obtain ⟨aff,b⟩ := (R27Degree70.mem D k w).mp hw
  have le := (balance z τ B P tr hd reg w aff nw).2
  have nonneg : -deg k ≤ 0 := by
    refine le_trans ?_ le
    rw [deg,← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right ((b x).resolve_left nw) (Int.natCast_nonneg _)
  omega

theorem thin (hd : 0 < f.totalDegree) (reg : Regular f) (k : Mark P → ℤ)
    (le : deg k ≤ 0) : finrank (E f) (space D k) ≤ ∑ x, weight P x := by
  let a := fun x => k x - 1
  have diff : deg a = deg k - ((∑ x, weight P x : ℕ) : ℤ) := by
    simp only [deg,a,sub_mul,one_mul,Finset.sum_sub_distrib,Nat.cast_sum]
  obtain ⟨w,hw⟩ := P.punctured tr
  let x : Mark P := ⟨w,hw⟩
  have pos := ((counted P tr x).2.1).trans_le (Finset.single_le_sum
    (f := weight P) (fun i _ => Nat.zero_le _) (Finset.mem_univ x))
  have zero := emptyBelow z τ B P tr hd reg a (by omega)
  have lower : a ≤ k := fun i => sub_le_self (k i) (by decide : (0:ℤ) ≤ 1)
  obtain ⟨φ,cut⟩ := strips z τ B P tr a k
  have ker := kernelSize D a k lower φ cut
  rw [zero,finrank_bot] at ker
  have fin := finiteSpace z τ B P tr reg k
  have n := φ.finrank_range_add_finrank_ker
  have u := (LinearMap.range φ).finrank_le
  have e := partsSize a k lower
  omega

/-- Strict excess with nonpositive signed degree admits an explicit common
power for all vertical restrictions. No uniform choice of a lift is needed. -/
theorem cheap (hd : 0 < f.totalDegree) (reg : Regular f) {γ : ℕ}
    (big : 2 < 2*γ + ∑ x, weight P x) (nonpos : signed z τ B P tr ≤ 0) :
    R27Degree70.Budget z τ B P tr γ := by
  let _ := (A₀).fin
  let _ := Fintype.ofFinite (Vert z τ B)
  let c := (∑ _i : Vert z τ B, (∑ x, weight P x))
  let m := c + γ + 1
  obtain ⟨V,l⟩ := liftFamily z τ B P tr reg m
  have lift : Lift z τ B P tr m V := l
  have fin := lift.1
  have low : finrank ℚ V ≤ ∑ x, weight P x := by
    rw [lift.2.1]
    apply thin z τ B P tr hd reg
    rw [logSum]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) nonpos
  have lossBound : (∑ i, loss z τ B m V i) ≤ c := by
    apply Finset.sum_le_sum
    intro i _
    have e := ((cutAt z τ B m i).comap V.subtype).finrank_quotient_add_finrank
    unfold loss
    omega
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨m,V,hm,lift,?_⟩
  have u : 1 ≤ 2*(γ:ℤ)-2+((∑ x, weight P x : ℕ):ℤ) := by omega
  have v := mul_le_mul_of_nonneg_left u (Int.natCast_nonneg m)
  rw [mul_one] at v
  unfold m at *
  omega

theorem horizontal (hd : 0 < f.totalDegree) (reg : Regular f) (comp : Composed z.fixed)
    (nr : ¬ RigidPole z.fixed) {γ : ℕ} (h : R27Degree70.Stable z τ B P tr γ)
    (big : 2 < 2*γ + ∑ x, weight P x) (fr : R27Degree70.Frame z τ B P tr) :
    R27Degree70.Budget z τ B P tr γ ∧ ¬ Duality z τ B P tr (ordinary z τ B P tr) := by
  have e := frameZero z τ B P tr hd reg comp nr
  refine ⟨cheap z τ B P tr hd reg big e.le,fun du => ?_⟩
  have eq := adjunction z τ B P tr reg h fr du
  omega
end Cost

/-- The two dispatches agree on their tower and on the actual pencil
whenever the polynomial is shared. This does not assert that either
dispatch supplies the other's arithmetic hypotheses. -/
theorem sameSelection :
    ∀ s t f hs hd hi hu ns arc cap hf ns' ng np nb nm,
    let Y := select (sectorT further (endGoal R27Composed67.tails67) s t f hs hd hi hu ns arc)
    let Z := select (planeT further (endGoal R27Composed67.tails67) cap f hf ns' ng np nb nm)
    Y = Z ∧ pencil target Y = pencil target Z ∧
      (Classical.choice (Trace.history (lt_trans (by decide : 0 < 2) hd) Y.valid)) =
        Classical.choice (Trace.history (Origin62.positive f ns') Z.valid) ∧
      (Classical.choice (R27Marks69.anchored Y)) =
        Classical.choice (R27Marks69.anchored Z) := by
  intros
  exact ⟨rfl,rfl,rfl,rfl⟩

section Residual
variable {f : R} {T : Blowup60.Tower f} (z : Reached T) (τ : Trace z.y)
    (B : R27Marks69.Atlas z) (P : Extension z.fixed) (tr : Transcendental ℚ f)
    [Fintype (Mark P)]

/-- Exact remaining equations after removing the two linear algebra
constructions. The same power and rational subspace occur throughout. -/
def NumbersAt (γ : ℕ) : Prop :=
  deg (ordinary z τ B P tr) = 2*(γ:ℤ)-2 ∧
    ∃ (m : ℕ) (V : Submodule ℚ R), 0 < m ∧ Lift z τ B P tr m V ∧
      1 + ((γ:ℤ) - defect z τ B P tr (logOrders z τ B P tr m)) + overlap z τ B m V <
        (finrank ℚ (V ⊓ z.fixed.adj.W m : Submodule ℚ R) : ℤ)

theorem numericIff (reg : Regular f) {γ : ℕ} (h : R27Degree70.Stable z τ B P tr γ)
    (fr : R27Degree70.Frame z τ B P tr) :
    NumbersAt z τ B P tr γ ↔
      R27Degree70.Frame z τ B P tr ∧ Duality z τ B P tr (ordinary z τ B P tr) ∧
        R27Degree70.Budget z τ B P tr γ := by
  constructor
  · rintro ⟨degEq,cost⟩
    have du := (dualityIff z τ B P tr reg h _).mpr degEq
    exact ⟨fr,du,(budgetIff z τ B P tr (adjunction z τ B P tr reg h fr du)).mpr cost⟩
  rintro ⟨_,du,cost⟩
  exact ⟨(dualityIff z τ B P tr reg h _).mp du,
    (budgetIff z τ B P tr (adjunction z τ B P tr reg h fr du)).mp cost⟩

theorem selectedSplit {s t : ℝ} (hs : s < t) (hd : 2 < f.totalDegree) (reg : Regular f)
    (arc : ArcPair s t (liftRat f)) (neg : ¬ Multiplicative f) (comp : Composed z.fixed)
    {γ : ℕ} (h : R27Degree70.Stable z τ B P tr γ) :
    R27Degree70.Frame z τ B P tr ∧ 2 < 2*γ + ∑ x, weight P x ∧
    (signed z τ B P tr ≤ 0 → R27Degree70.Budget z τ B P tr γ ∧
      ¬ Duality z τ B P tr (ordinary z τ B P tr)) ∧
    (Duality z τ B P tr (ordinary z τ B P tr) →
      RigidPole z.fixed ∧ ¬ R27Degree70.Budget z τ B P tr γ) ∧
    ¬ NumbersAt z τ B P tr γ := by
  have fr := sectorFrame z τ B P tr hs arc
  have big := Degree70Apply.forcedPositive z τ B P tr hs hd reg arc neg h
  have pos : 0 < f.totalDegree := by omega
  have no := impossibleAt z τ B P tr pos reg comp h big fr
  refine ⟨fr,big,fun le => ⟨cheap z τ B P tr pos reg big le,fun du =>
    no du (cheap z τ B P tr pos reg big le)⟩,fun du => ⟨?_,no du⟩,?_⟩
  · have eq := adjunction z τ B P tr reg h fr du
    exact (Degree70Apply.rigidCost z τ B P tr pos reg comp h (by omega)).1
  intro nums
  obtain ⟨_,du,cost⟩ := (numericIff z τ B P tr reg h fr).mp nums
  exact no du cost

end Residual

def Numbers : Prop :=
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
    let tr := nonconstant (domainRegular f _ ns).1
    letI := (P.finite tr).fintype
    ∀ γ : ℕ, R27Degree70.Stable z τ B P tr γ →
      2 < 2*γ + ∑ x, weight P x → NumbersAt z τ B P tr γ

theorem characterize : Numbers ↔ Degree70Apply.Tests := by
  constructor
  · intro g s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res cases neg comp τ B
    let tr := nonconstant (domainRegular f _ ns).1
    let _ := (P.finite tr).fintype
    intro γ h big
    exact (numericIff z τ B P tr (domainRegular f _ ns) h (sectorFrame z τ B P tr hs arc)).mp
      (g s t f hs hd hi hu ns arc cl gi cmp sm miss small res cases neg comp γ h big)
  intro tests s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res cases neg comp τ B tr
  let _ := (P.finite tr).fintype
  intro γ h big
  exact (numericIff z τ B P tr (domainRegular f _ ns) h (sectorFrame z τ B P tr hs arc)).mpr
    (tests s t f hs hd hi hu ns arc cl gi cmp sm miss small res cases neg comp γ h big)

end R27Marked71
end
