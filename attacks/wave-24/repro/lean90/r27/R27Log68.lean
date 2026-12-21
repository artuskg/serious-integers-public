import R27Composed67

/-! Logarithmic sections and closed punctures on the original selected pencil. -/
noncomputable section
namespace R27Log68
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Row27 R27Classification58 R27Pencil59 R27Fibre60 R27Marked61 R27Sector65 R27Sector66
open R27Smooth62 R27Terminal63 R27Canonical64 R27Composed67
open Polynomial
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct nonZeroDivisors
attribute [local instance] Seat59.IntegralPlane.integral
set_option maxRecDepth 8500

variable {f : R} {Y : Seat59.Fixed f}

section Descent
variable {S : Scheme.{0}} (π : S ⟶ sp ℚ) (M : S.Modules)
  {I : Type} (U : I → S.Opens)

abbrev localsAt (V : S.Opens) : Module ℚ Γ(M,V) :=
  Module.compHom _ ((S.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp
    (π.appTop.hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom))

abbrev Blocks := ∀ i, Γ(M,U i)
abbrev Double := ∀ i j, Γ(M,U i ⊓ U j)

abbrev blocksQ : Module ℚ (Blocks M U) :=
  letI (i : I) := localsAt π M (U i)
  inferInstance

abbrev doubleQ : Module ℚ (Double M U) :=
  letI (i j : I) := localsAt π M (U i ⊓ U j)
  inferInstance

def restrictAll :
    letI := globals π M
    letI := blocksQ π M U
    Γ(M,⊤) →ₗ[ℚ] Blocks M U :=
  letI := globals π M
  letI := blocksQ π M U
  AddMonoidHom.toRatLinearMap {
    toFun := fun s i => Seat59.cut M (U i) s
    map_zero' := by funext i; exact map_zero _
    map_add' := by intro s t; funext i; exact map_add _ _ _ }

def difference :
    letI := blocksQ π M U
    letI := doubleQ π M U
    Blocks M U →ₗ[ℚ] Double M U :=
  letI := blocksQ π M U
  letI := doubleQ π M U
  AddMonoidHom.toRatLinearMap {
    toFun := fun a i j =>
      M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (a i) -
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (a j)
    map_zero' := by funext i j; simp
    map_add' := by intro s t; funext i j; simp [add_sub_add_comm] }

theorem patchExact (cover : iSup U = ⊤) :
    letI := globals π M
    letI := blocksQ π M U
    letI := doubleQ π M U
    Function.Exact (restrictAll π M U) (difference π M U) := by
  let _ := globals π M
  let _ := blocksQ π M U
  let _ := doubleQ π M U
  intro a
  constructor
  · intro hz
    have ok : M.presheaf.IsCompatible U a := by
      intro i j
      exact sub_eq_zero.mp (congrFun (congrFun hz i) j)
    obtain ⟨s,hs,_⟩ := Seat59.glueTop M U cover a ok
    exact ⟨s,funext hs⟩
  rintro ⟨s,rfl⟩
  funext i j
  apply sub_eq_zero.mpr
  change M.presheaf.map _ (M.presheaf.map _ s) = M.presheaf.map _ (M.presheaf.map _ s)
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp,
    ← Functor.map_comp]
  congr 2

/-- The kernel comparison is made before taking dimensions. -/
theorem complexExact (cover : iSup U = ⊤) :
    letI := globals π M
    letI := blocksQ π M U
    letI := doubleQ π M U
    Function.Exact ((restrictAll π M U).baseChange ℂ) ((difference π M U).baseChange ℂ) := by
  let _ := globals π M
  let _ := blocksQ π M U
  let _ := doubleQ π M U
  exact Module.Flat.lTensor_exact ℂ (patchExact π M U cover)

theorem faithful (cover : iSup U = ⊤) :
    letI := globals π M
    letI := blocksQ π M U
    Function.Injective ((restrictAll π M U).baseChange ℂ) := by
  let _ := globals π M
  let _ := blocksQ π M U
  let _ := doubleQ π M U
  have inj : Function.Injective (restrictAll π M U) := by
    intro s t eq
    have hz := (patchExact π M U cover _).mpr ⟨s,rfl⟩
    have ok : M.presheaf.IsCompatible U (restrictAll π M U s) := by
      intro i j
      exact sub_eq_zero.mp (congrFun (congrFun hz i) j)
    exact (Seat59.glueTop M U cover _ ok).unique (fun _ => rfl) (fun i => congrFun eq.symm i)
  exact Module.Flat.lTensor_preserves_injective_linearMap _ inj

end Descent

abbrev logPower (Y : Seat59.Fixed f) (m : ℕ) := tensorPow (tensor Y.C.K Y.C.F) m

/-- Rational global comparison with the canonical factor and the
effective divisor carried by this chart, in the very same power. -/
def reading (Y : Seat59.Fixed f) (m : ℕ) :
    letI := globals Y.G.π (logPower Y m)
    ↥(Y.adj.W m) ≃ₗ[ℚ] Γ(logPower Y m,⊤) := by
  let _ := globals Y.G.π (logPower Y m)
  let _ := globals Y.G.π (tensorPow Y.bundle m)
  let e := (R27Line65.selectedIso (genericPoint Y.G.X) Y.chosen Y.C.canonical Y.C.lineOf).some
  let i := (R27Real66.powerIso e m).some
  let g : Sec Y m →ₗ[ℚ] Γ(logPower Y m,⊤) := (i.hom.app ⊤).hom.toRatLinearMap
  exact (Y.adj.extend m).trans (LinearEquiv.ofBijective g (EndCharts64.iso_bij i ⊤))

/-- Linear maps between the complexified actual readings and compatible
patch families. No surjectivity to arbitrary double-overlap data. -/
theorem comparePatches (Y : Seat59.Fixed f) (m : ℕ) {I : Type}
    (U : I → Y.G.X.Opens) (cover : iSup U = ⊤) :
    letI := blocksQ Y.G.π (logPower Y m) U
    letI := doubleQ Y.G.π (logPower Y m) U
    ∃ F : (ℂ ⊗[ℚ] ↥(Y.adj.W m)) →ₗ[ℂ] (ℂ ⊗[ℚ] Blocks (logPower Y m) U),
      Function.Injective F ∧ Function.Exact F ((difference Y.G.π (logPower Y m) U).baseChange ℂ) ∧
      ∀ (a : ℂ) (u : Y.adj.W m), F (a ⊗ₜ[ℚ] u) =
        a ⊗ₜ[ℚ] ((restrictAll Y.G.π (logPower Y m) U) (reading Y m u)) := by
  let _ := globals Y.G.π (logPower Y m)
  let _ := blocksQ Y.G.π (logPower Y m) U
  let _ := doubleQ Y.G.π (logPower Y m) U
  let e := LinearEquiv.baseChange ℚ ℂ _ _ (reading Y m)
  let r := (restrictAll Y.G.π (logPower Y m) U).baseChange ℂ
  refine ⟨r.comp e.toLinearMap,(faithful Y.G.π _ U cover).comp e.injective,?_,?_⟩
  · intro a
    rw [complexExact Y.G.π _ U cover a]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨e.symm w,congrArg r (e.apply_symm_apply w)⟩
    rintro ⟨w,rfl⟩
    exact ⟨e w,rfl⟩
  intro a u
  change r (e (a ⊗ₜ[ℚ] u)) = _
  rw [LinearEquiv.baseChange_tmul,LinearMap.baseChange_tmul]

/-- External output of addition in local coordinates. A pair on a
general closed fibre, or two pointwise values, cannot inhabit this type. -/
def PatchPair (Y : Seat59.Fixed f) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (I : Type) (_ : Fintype I) (U : I → Y.G.X.Opens),
    iSup U = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
    letI := blocksQ Y.G.π (logPower Y m) U
    letI := doubleQ Y.G.π (logPower Y m) U
    ∃ w : Fin 2 → ℂ ⊗[ℚ] Blocks (logPower Y m) U,
      LinearIndependent ℂ w ∧ ∀ i, (difference Y.G.π (logPower Y m) U).baseChange ℂ (w i) = 0

theorem movingOfPatches (pair : PatchPair Y) : Moving Y := by
  obtain ⟨m,hm,I,_,U,cover,_,w,indep,eq⟩ := pair
  let _ := blocksQ Y.G.π (logPower Y m) U
  let _ := doubleQ Y.G.π (logPower Y m) U
  obtain ⟨F,_,ex,_⟩ := comparePatches Y m U cover
  choose a ha using fun i => (ex (w i)).mp (eq i)
  have li : LinearIndependent ℂ a :=
    LinearIndependent.of_comp F (by rwa [show F ∘ a = w from funext ha])
  let _ := globals Y.G.π (tensorPow Y.bundle m)
  let _ := R27Real66.fixedFinite Y m
  let _ := Module.Finite.of_injective (Y.adj.extend m).toLinearMap (Y.adj.extend m).injective
  have le := li.fintype_card_le_finrank
  rw [Fintype.card_fin,Module.finrank_baseChange] at le
  exact ⟨m,hm,le⟩

section Places

theorem normalized (Y : Seat59.Fixed f) (i : (chartOrders Y).I) :
    ∃ h : K, h ≠ 0 ∧ ((chartOrders Y).v i).v h = 1 := by
  obtain ⟨c,hc⟩ := Y.C.E.all i
  exact ⟨(Y.C.E.T c).h,(Y.C.E.T c).ne,(Y.C.E.T c).order i hc⟩

theorem infinity (Y : Seat59.Fixed f) (hd : 0 < f.totalDegree) (comp : Composed Y)
    (move : Moving Y) :
    ∃ (m : ℕ) (Q : R), 0 < m ∧ Q ≠ 0 ∧ Q ∈ Y.adj.W m ∧
      g0 Y * Q ∈ Y.adj.W m ∧ ClearsAll Y m Q ∧
      inc (g0 Y * Q) / inc Q = inc (g0 Y) ∧
      ∀ (D : SectionOrders Y) (i : D.I), D.a i ≠ 0 →
        ∀ b : ℕ, (b : ℤ) * (-(D.v i).v (inc (g0 Y))) ≤
          (D.v i).v (inc (Q^b) * D.a i^(m*b)) := by
  obtain ⟨_,m,Q,hm,nq,q,g,c⟩ := movingPair Y hd comp move
  refine ⟨m,Q,hm,nq,q,g,c,(div_eq_iff (Seat59.inc_ne nq)).mpr (map_mul _ _ _),?_⟩
  intro D i na b
  rw [map_pow,pow_mul,← mul_pow,(D.v i).power
    (mul_ne_zero (Seat59.inc_ne nq) (pow_ne_zero _ na))]
  exact mul_le_mul_of_nonneg_left (allOrders D nq g i na) (Int.natCast_nonneg _)

abbrev Mark (P : Extension Y) := ↥P.marks.support

def weight (P : Extension Y) (x : Mark P) : ℕ :=
  letI := (P.residueMap x.val).toAlgebra
  Module.finrank (E f) (P.curve.residueField x.val)

theorem counted (P : Extension Y) (tr : Transcendental ℚ f) (x : Mark P) :
    P.q x.val ∈ P.horizontal ∧ 0 < weight P x ∧
    letI := (P.residueMap x.val).toAlgebra
    Nat.card ((P.curve.residueField x.val : Type) →ₐ[E f] AlgebraicClosure (E f)) = weight P x := by
  let _ := (P.residueMap x.val).toAlgebra
  obtain ⟨fin,_,card⟩ := P.residueSplits tr x.val x.property
  exact ⟨show x.val ∈ P.q ⁻¹' P.horizontal by rw [← P.horizontal_support tr]; exact x.property,
    Module.finrank_pos,card⟩

/-- The base action in the curve stalk is the actual one from the pencil. -/
structure StalkAt (P : Extension Y) (x : Mark P) (v : Seat59.Place) where
  iso : O x.val ≃+* ↥v.R
  base : ∀ c : E f, (iso (action P x.val c)).val = c.val

namespace StalkAt
variable {P : Extension Y} {x : Mark P} {v : Seat59.Place} (t : StalkAt P x v)

include t in
theorem trivial (c : E f) (hc : c.val ≠ 0) : v.v c.val = 0 := by
  have mem (a : E f) : a.val ∈ v.R := t.base a ▸ (t.iso (action P x.val a)).property
  have lo := ((v.regular _).mp (mem c)).resolve_left hc
  have inv : 1 / c.val ∈ v.R := by rw [one_div]; exact mem c⁻¹
  exact le_antisymm (((v.quotient one_ne_zero hc).mp inv).trans v.one.le) lo

theorem horizontal {D : SectionOrders Y} {i : D.I} (a : StalkAt P x (D.v i)) :
    overBase D i := fun g h ng => a.trivial ⟨inc g,memField h⟩ (Seat59.inc_ne ng)

variable (D : SectionOrders Y) (i : D.I)

def residue (a : StalkAt P x (D.v i)) :
    letI := (P.residueMap x.val).toAlgebra
    localSpace D i (horizontal a) →ₗ[E f] (P.curve.residueField x.val : Type) :=
  letI := (P.residueMap x.val).toAlgebra
  { toFun := fun z => IsLocalRing.residue _ (a.iso.symm ⟨z.val,z.property⟩)
    map_add' := by
      intro u w
      exact (congrArg (IsLocalRing.residue _) (map_add a.iso.symm
        (⟨u.val,u.property⟩ : ↥(D.v i).R) ⟨w.val,w.property⟩)).trans (map_add _ _ _)
    map_smul' := by
      intro c z
      let u : ↥(D.v i).R := ⟨z.val,z.property⟩
      have eq : (⟨c.val*z.val,mul_mem (baseRegular D i (horizontal a) c) z.property⟩ :
          ↥(D.v i).R) = a.iso (action P x.val c) * u :=
        Subtype.ext (congrArg (· * z.val) (a.base c).symm)
      let r : O x.val →+* (P.curve.residueField x.val : Type) := IsLocalRing.residue _
      have he : r (action P x.val c) = P.residueMap x.val c :=
        DFunLike.congr_fun (induced P x.val) c
      change r (a.iso.symm (⟨c.val*z.val,_⟩ : ↥(D.v i).R)) =
        P.residueMap x.val c * r (a.iso.symm u)
      rw [eq,map_mul,a.iso.symm_apply_apply,map_mul,he] }

theorem exactResidue (a : StalkAt P x (D.v i)) {h : K} (nh : h ≠ 0) (ord : (D.v i).v h = 1) :
    letI := (P.residueMap x.val).toAlgebra
    Function.Surjective (residue D i a) ∧
      LinearMap.ker (residue D i a) = divisibleSpace D i (horizontal a) h := by
  let _ := (P.residueMap x.val).toAlgebra
  constructor
  · intro w
    obtain ⟨z,rfl⟩ := IsLocalRing.residue_surjective (R := O x.val) w
    refine ⟨⟨(a.iso z).val,(a.iso z).property⟩,?_⟩
    exact congrArg (IsLocalRing.residue _) (a.iso.symm_apply_apply z)
  ext z
  rw [LinearMap.mem_ker]
  change IsLocalRing.residue _ (a.iso.symm ⟨z.val,z.property⟩) = 0 ↔ z.val / h ∈ (D.v i).R
  by_cases nz : z.val = 0
  · have eq : (⟨z.val,z.property⟩ : ↥(D.v i).R) = 0 := Subtype.ext nz
    rw [eq,map_zero,map_zero,nz,zero_div]
    simp
  let β := (D.v i).R.subtype.comp a.iso.toRingHom
  have inj : Function.Injective β := (D.v i).R.subtype_injective.comp a.iso.injective
  have ran : (D.v i).R = β.range := by
    ext u
    constructor
    · intro hu
      exact ⟨a.iso.symm ⟨u,hu⟩,congrArg Subtype.val (a.iso.apply_symm_apply ⟨u,hu⟩)⟩
    rintro ⟨r,rfl⟩
    exact (a.iso r).property
  let r := a.iso.symm (⟨z.val,z.property⟩ : ↥(D.v i).R)
  have er : β r = z.val := congrArg Subtype.val (a.iso.apply_symm_apply _)
  rw [IsLocalRing.residue_eq_zero_iff,(D.v i).quotient nz nh,ord]
  change ¬ IsUnit r ↔ _
  rw [← EndCharts64.posIff (D.v i) β inj ran r (er.symm ▸ nz),er]
  omega

theorem actualLayer (a : StalkAt P x (D.v i)) (tr : Transcendental ℚ f)
    {h : K} (nh : h ≠ 0) (ord : (D.v i).v h = 1) (ρ : ℕ)
    (pole : ∀ j, inc (MvPolynomial.X j) * h^ρ ∈ (D.v i).R) :
    ∃ l : Layer D i (weight P x), l.h = h ∧ (D.v i).v l.a = (ρ:ℤ) := by
  let _ := (P.residueMap x.val).toAlgebra
  obtain ⟨fin,_,_⟩ := P.residueSplits tr x.val x.property
  obtain ⟨sur,ker⟩ := exactResidue D i a nh ord
  let e := (Submodule.quotEquivOfEq _ _ ker.symm).trans
    ((residue D i a).quotKerEquivOfSurjective sur)
  let _ := Module.Finite.of_injective e.toLinearMap e.injective
  have eq : Module.finrank (E f) (residueSpace D i (horizontal a) h) = weight P x :=
    e.finrank_eq
  rw [← eq]
  exact layerOfQuotient D i (horizontal a) h nh ord ρ pole

end StalkAt

def poleSize (v : Seat59.Place) : ℕ :=
  max (-v.v (inc (MvPolynomial.X 0))).toNat (-v.v (inc (MvPolynomial.X 1))).toNat

theorem coordinates (v : Seat59.Place) {h : K} (hn : h ≠ 0) (ord : v.v h = 1)
    (j : Fin 2) : inc (MvPolynomial.X j) * h^poleSize v ∈ v.R := by
  apply (v.regular _).mpr
  right
  rw [v.product (Seat59.inc_ne (MvPolynomial.X_ne_zero _)) (pow_ne_zero _ hn),v.power hn,ord,mul_one]
  change 0 ≤ v.v (inc (MvPolynomial.X j)) + (poleSize v : ℤ)
  unfold poleSize
  fin_cases j <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> omega

/-- Keep every vertical chart test. Replace only the horizontal part
by tests indexed by the actual closed marks. This accommodates redundant
chart indices. Equality is needed only after imposing the vertical tests. -/
abbrev VerticalIndex (Y : Seat59.Fixed f) :=
  {i : (chartOrders Y).I // ¬overBase (chartOrders Y) i}

def Match (P : Extension Y) (v : Mark P → Seat59.Place) (a : Mark P → K) : Prop :=
  ∀ (m : ℕ) (B : R), (∀ j : VerticalIndex Y,
    inc B * Y.C.a j.val ^ m ∈ (Y.D.v j.val).R) →
    ((∀ x, inc B * a x ^ m ∈ (v x).R) ↔
      ∀ i, overBase (chartOrders Y) i → inc B * Y.C.a i ^ m ∈ (Y.D.v i).R)

structure BoundaryData (P : Extension Y) (tr : Transcendental ℚ f) where
  v : Mark P → Seat59.Place
  a : Mark P → K
  norm : ∀ x, ∃ h : K, h ≠ 0 ∧ (v x).v h = 1
  matchTests : Match P v a
  center : ∀ x, O (P.q x.val) ≃+* ↥(v x).R
  base : ∀ x (c : E f),
    (center x ((P.localIso tr x.val).symm (action P x.val c))).val = c.val
  nonzero : ∀ x, a x ≠ 0
  outside : ∀ x, ∃ j, inc (MvPolynomial.X j) ∉ (v x).R

namespace BoundaryData
variable {P : Extension Y} {tr : Transcendental ℚ f}

/-- In the direct chart case the order-one elements and the entire
section comparison come for free. -/
def ofChart (p : Mark P → (chartOrders Y).I)
    (cover : ∀ i, overBase (chartOrders Y) i ↔ ∃ x, p x = i)
    (center : ∀ x, O (P.q x.val) ≃+* ↥(Y.D.v (p x)).R)
    (base : ∀ x (c : E f),
      (center x ((P.localIso tr x.val).symm (action P x.val c))).val = c.val)
    (nz : ∀ x, Y.C.a (p x) ≠ 0)
    (out : ∀ x, ∃ j, inc (MvPolynomial.X j) ∉ (Y.D.v (p x)).R) :
    BoundaryData P tr where
  v x := Y.D.v (p x)
  a x := Y.C.a (p x)
  norm x := normalized Y (p x)
  matchTests := by
    intro m B _
    constructor
    · intro all i hi
      obtain ⟨x,rfl⟩ := (cover i).mp hi
      exact all x
    exact fun all x => all (p x) ((cover _).mpr ⟨x,rfl⟩)
  center := center
  base := base
  nonzero := nz
  outside := out

variable (b : BoundaryData P tr)

def orders : SectionOrders Y where
  I := Mark P ⊕ VerticalIndex Y
  fin := by
    let _ : Finite (Mark P) := (P.finite tr).to_subtype
    let _ : Finite (chartOrders Y).I := (chartOrders Y).fin
    infer_instance
  v := Sum.elim b.v (fun i => Y.D.v i.val)
  a := Sum.elim b.a (fun i => Y.C.a i.val)
  regular := by
    intro m B
    rw [Y.adj.regular]
    constructor
    · intro all i
      cases i with
      | inl x => exact (b.matchTests m B (fun i => all i.val)).mpr (fun i _ => all i) x
      | inr j => exact all j.val
    intro all i
    by_cases e : overBase (chartOrders Y) i
    · exact (b.matchTests m B (fun j => all (.inr j))).mp (fun x => all (.inl x)) i e
    exact all (.inr ⟨i,e⟩)

def stalk (x : Mark P) : StalkAt P x (b.orders.v (Sum.inl x)) :=
  ⟨(P.localIso tr x.val).symm.trans (b.center x),b.base x⟩

theorem horizontalIff (i : b.orders.I) :
    overBase b.orders i ↔ ∃ x : Mark P, Sum.inl x = i := by
  cases i with
  | inl x => exact iff_of_true (StalkAt.horizontal (b.stalk x)) ⟨x,rfl⟩
  | inr j => exact iff_of_false j.property (by rintro ⟨x,h⟩; cases h)

theorem polePos (x : Mark P) : 0 < poleSize (b.v x) := by
  obtain ⟨j,hj⟩ := b.outside x
  rw [(b.v x).regular] at hj
  have lt : (b.v x).v (inc (MvPolynomial.X j)) < 0 := lt_of_not_ge (fun h => hj (.inr h))
  unfold poleSize
  fin_cases j <;> simp only [Fin.zero_eta,Fin.reduceFinMk] at lt <;> omega

theorem layers (x : Mark P) :
    ∃ l : Layer b.orders (Sum.inl x) (weight P x),
      (b.v x).v l.a = (poleSize (b.v x) : ℤ) ∧ l.h ≠ 0 ∧ (b.v x).v l.h = 1 := by
  obtain ⟨h,nh,o⟩ := b.norm x
  obtain ⟨l,e,k⟩ := StalkAt.actualLayer b.orders _ (b.stalk x) tr nh o _
    (coordinates (b.v x) nh o)
  exact ⟨l,k,e.symm ▸ nh,e.symm ▸ o⟩

/-- Numerical comparison for the marked closure, not a special fibre.
The first inequality is enough. Equality is not required. -/
def Adjunction [Fintype (Mark P)] (genus : ℕ) : Prop :=
  (∑ x, poleSize (b.v x) * weight P x) ≤ f.totalDegree ∧
  (∑ x, (b.v x).v (b.a x) * (weight P x : ℤ)) =
    (2 : ℤ)*genus - 2 + ((∑ x, weight P x : ℕ) : ℤ)

theorem positive [Fintype (Mark P)] (hd : 0 < f.totalDegree) (nr : ¬RigidPole Y)
    {genus : ℕ} (adj : b.Adjunction genus) (pos : 2 < 2*genus + ∑ x, weight P x) :
    PositiveDegree b.orders := by
  choose l hl using b.layers
  refine ⟨Mark P,inferInstance,Sum.inl,weight P,fun x => poleSize (b.v x),l,?_,
    fun x => StalkAt.horizontal (b.stalk x),?_,.inr ⟨adj.1,?_⟩⟩
  · exact fun i hi => (b.horizontalIff i).mp (fixedOverBase b.orders hd nr i hi)
  · exact fun x => ⟨b.polePos x,(hl x).1,(hl x).2.1,(hl x).2.2,b.nonzero x⟩
  change 0 < ∑ x, (b.v x).v (b.a x) * (weight P x : ℤ)
  rw [adj.2]
  omega

end BoundaryData
end Places

section PolynomialClearing
variable {Q : R} {m : ℕ}

/-- A base polynomial of arbitrary degree can be homogenized using
only Q and gQ, without a separate section of any other power. -/
theorem homogenize (q : Q ∈ Y.adj.W m) (g : g0 Y * Q ∈ Y.adj.W m)
    {B : R} (hB : B ∈ Algebra.adjoin ℚ {f}) :
    ∃ n : ℕ, B * Q^n ∈ Y.adj.W (m*n) := by
  have scalarMem (a : ℚ) : MvPolynomial.C a ∈ Y.adj.W 0 := by
    apply (Y.adj.regular _ _).mpr
    intro i
    rw [pow_zero,mul_one]
    by_cases e : a = 0
    · simp [e]
    exact ((Y.D.v i).regular _).mpr (.inr ((Y.D.v i).constant a e).ge)
  have fQ : f * Q ∈ Y.adj.W m := by
    have l := Y.adj.multiply (scalarMem (Y.r:ℚ)) q
    rw [zero_add,map_natCast] at l
    convert (Y.adj.W m).add_mem g l using 1
    unfold g0
    ring
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hB
  obtain ⟨p,rfl⟩ := hB
  change ∃ n : ℕ, atBase f p * Q^n ∈ Y.adj.W (m*n)
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨n,?_⟩
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,baseC,baseX,mul_assoc,← mul_pow]
    simpa only [zero_add] using Y.adj.multiply (scalarMem a) (Y.adj.raise fQ n)
  | add p r hp hr =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨l,hl⟩ := hr
    refine ⟨n+l,?_⟩
    rw [map_add,add_mul,mul_add]
    apply Submodule.add_mem
    · rw [pow_add,← mul_assoc]
      exact Y.adj.multiply hn (Y.adj.raise q l)
    rw [add_comm n l,add_comm (m*n),pow_add,← mul_assoc]
    exact Y.adj.multiply hl (Y.adj.raise q n)

variable (D : SectionOrders Y)

def Correction (Y : Seat59.Fixed f) (m : ℕ) (Q : R) (n : ℕ) (B : R) : Prop :=
  B ∈ Algebra.adjoin ℚ {f} ∧ B ≠ 0 ∧ B * Q^n ∈ Y.adj.W (m*n)

theorem combine {n l : ℕ} {B C₀ : R}
    (a : Correction Y m Q n B) (b : Correction Y m Q l C₀) :
    Correction Y m Q (n+l) (B*C₀) := by
  refine ⟨mul_mem a.1 b.1,mul_ne_zero a.2.1 b.2.1,?_⟩
  rw [pow_add,mul_mul_mul_comm,mul_add]
  exact Y.adj.multiply a.2.2 b.2.2

theorem verticalSlack (q : Q ∈ Y.adj.W m) (g : g0 Y * Q ∈ Y.adj.W m)
    (i : D.I) (vert : ¬overBase D i) (z : K) :
    ∃ n B, Correction Y m Q n B ∧
      z * (inc (B*Q^n) * D.a i^(m*n)) ∈ (D.v i).R := by
  let v := D.v i
  by_contra! no
  have zero (n : ℕ) (B : R) (c : Correction Y m Q n B) :
      let w := inc (B*Q^n) * D.a i^(m*n)
      w ≠ 0 ∧ v.v w = 0 := by
    intro w
    have bad : z*w ∉ v.R := no n B c
    have nw : w ≠ 0 := fun e => bad (by rw [e,mul_zero]; exact zero_mem _)
    have nz : z ≠ 0 := fun e => bad (by rw [e,zero_mul]; exact zero_mem _)
    have lo := ((v.regular w).mp ((D.regular _ _).mp c.2.2 i)).resolve_left nw
    refine ⟨nw,le_antisymm (le_of_not_gt fun pos => ?_) lo⟩
    let k := (-v.v z).toNat + 1
    have ck : Correction Y m Q (n*k) (B^k) := by
      refine ⟨pow_mem c.1 k,pow_ne_zero _ c.2.1,?_⟩
      rw [pow_mul,← mul_pow,← mul_assoc]
      exact Y.adj.raise c.2.2 k
    apply no _ _ ck
    rw [pow_mul,← mul_pow,map_pow,← mul_assoc m n,pow_mul,← mul_pow]
    change z*w^k ∈ v.R
    apply (v.regular _).mpr
    right
    rw [v.product nz (pow_ne_zero _ nw),v.power nw]
    have lim := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ v.v w from pos) (Int.natCast_nonneg k)
    have cost : -v.v z < (k:ℤ) := by unfold k; omega
    omega
  apply vert
  intro B hb nb
  obtain ⟨n,hn⟩ := homogenize q g hb
  have base := zero n 1 ⟨one_mem _,one_ne_zero,by rw [one_mul]; exact Y.adj.raise q n⟩
  simp only [one_mul] at base
  have both := (zero n B ⟨hb,nb,hn⟩).2
  rw [map_mul,mul_assoc,v.product (Seat59.inc_ne nb) base.1,base.2,add_zero] at both
  exact both

/-- One polynomial on the base, with no finite poles, and the same
power of Q in both readings. Horizontal regularity is imposed at every
horizontal place, regardless of fixedness. -/
theorem clearAtInfinity (q : Q ∈ Y.adj.W m) (g : g0 Y * Q ∈ Y.adj.W m)
    {b : ℕ} {P : R} (hor : ∀ i, overBase D i → inc P * D.a i^b ∈ (D.v i).R) :
    ∃ n B, Correction Y m Q n B ∧ P * (B*Q^n) ∈ Y.adj.W (b+m*n) := by
  let z := fun i => inc P * D.a i^b
  have aux (T : Finset D.I) :
      ∃ n B, Correction Y m Q n B ∧
        ∀ i ∈ T, z i * (inc (B*Q^n) * D.a i^(m*n)) ∈ (D.v i).R := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨0,1,⟨one_mem _,one_ne_zero,?_⟩,fun i hi => (Finset.notMem_empty _ hi).elim⟩
      rw [one_mul]
      exact Y.adj.raise q 0
    | @insert i T _ ih =>
      obtain ⟨n,B,c,h⟩ := ih
      by_cases hi : overBase D i
      · refine ⟨n,B,c,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|l
        · exact mul_mem (hor _ hi) ((D.regular _ _).mp c.2.2 _)
        exact h _ l
      obtain ⟨l,C₀,e,k⟩ := verticalSlack D q g i hi (z i)
      refine ⟨n+l,B*C₀,combine c e,fun j hj => ?_⟩
      rw [pow_add,mul_mul_mul_comm B,map_mul,mul_add,pow_add,mul_mul_mul_comm (inc (B * Q^n)) (inc (C₀ * Q^l))]
      rcases Finset.mem_insert.mp hj with rfl|u
      · rw [mul_left_comm]
        exact mul_mem ((D.regular _ _).mp c.2.2 _) k
      rw [← mul_assoc]
      exact mul_mem (h _ u) ((D.regular _ _).mp e.2.2 _)
  let _ := D.fin
  let _ := Fintype.ofFinite D.I
  obtain ⟨n,B,c,h⟩ := aux Finset.univ
  refine ⟨n,B,c,(D.regular _ _).mpr fun i => ?_⟩
  rw [map_mul,pow_add,mul_mul_mul_comm]
  exact h i (Finset.mem_univ _)

/-- The polynomial correction extends to the generic localization.
The scalar multiplying x lies in the polynomial subalgebra, even when
x is only presented with a rational base denominator. -/
theorem clearLocalized (q : Q ∈ Y.adj.W m) (g : g0 Y * Q ∈ Y.adj.W m)
    (nq : Q ≠ 0) (b : ℕ) (x : K)
    (aff : x*inc Q^b ∈ Set.range (toField f))
    (hor : ∀ i, overBase D i → x*(inc Q*D.a i^m)^b ∈ (D.v i).R) :
    ∃ (N : ℕ) (B P : R), b ≤ N ∧ B ∈ Algebra.adjoin ℚ {f} ∧ B ≠ 0 ∧
      P ∈ Y.adj.W (m*N) ∧ Q^N ∈ Y.adj.W (m*N) ∧
      inc P / inc (Q^N) = inc B * x := by
  obtain ⟨y,ey⟩ := aff
  obtain ⟨⟨A₀,d⟩,eq⟩ := IsLocalization.surj (S f) y
  obtain ⟨bd,nd⟩ := memS.mp d.property
  change y*j f d.val = j f A₀ at eq
  have rep := congrArg (toField f) eq
  rw [map_mul,ey,toField_j,toField_j] at rep
  have fit (i : D.I) (hi : overBase D i) :
      inc A₀ * D.a i^(m*b) ∈ (D.v i).R := by
    have r := hor i hi
    have e := mul_mem r (show inc d.val ∈ (D.v i).R from
      ((D.v i).regular _).mpr (.inr (hi d.val bd nd).ge))
    rw [mul_pow] at e
    rw [← rep,pow_mul]
    convert e using 1
    ring
  obtain ⟨n,B,⟨h,ne,_⟩,p⟩ := clearAtInfinity D q g fit
  refine ⟨b+n,d.val*B,A₀*(B*Q^n),Nat.le_add_right _ _,mul_mem bd h,mul_ne_zero nd ne,
    by rw [mul_add]; exact p,Y.adj.raise q _,?_⟩
  have nz : inc Q ≠ 0 := Seat59.inc_ne nq
  rw [map_mul,← rep,map_mul,map_mul,map_pow,map_pow,pow_add]
  field_simp

end PolynomialClearing

section OpenLine
variable {k : Type} [Field k]

/-- At each finite prime away from q a denominator can be a unit
there. The fractions need not agree in their choice of denominator. -/
def FiniteOK (q : k[X]) (w : RatFunc k) : Prop :=
  ∀ p : k[X], Prime p → ¬p ∣ q →
    ∃ b a : k[X], ¬p ∣ b ∧ w * intoRat b = intoRat a

theorem supportedPower {b q : k[X]} (ne : b ≠ 0)
    (sup : ∀ p : k[X], Prime p → p ∣ b → p ∣ q) : ∃ n : ℕ, b ∣ q^n := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ _ u => exact ⟨0,u.dvd⟩
  | h₃ b p nb hp ih =>
    obtain ⟨n,hn⟩ := ih nb (fun r hr d => sup r hr (dvd_mul_of_dvd_right d p))
    exact ⟨n+1,by rw [pow_succ']; exact mul_dvd_mul (sup p hp (dvd_mul_right _ _)) hn⟩

theorem denominatorCriterion {q : k[X]} (nq : q ≠ 0) (w : RatFunc k) :
    FiniteOK q w ↔ ∃ (a : k[X]) (n : ℕ), w = intoRat a / intoRat (q^n) := by
  constructor
  · intro h
    have sup (p : k[X]) (hp : Prime p) (d : p ∣ w.denom) : p ∣ q := by
      by_contra miss
      obtain ⟨b,a,hb,e⟩ := h p hp miss
      have rep : intoRat w.num = w * intoRat w.denom :=
        (div_eq_iff (RatFunc.algebraMap_ne_zero w.denom_ne_zero)).mp w.num_div_denom
      have eq : w.num * b = a * w.denom := by
        apply RatFunc.algebraMap_injective k
        rw [map_mul,map_mul,rep,← e,mul_right_comm]
      have dv : p ∣ w.num := (hp.dvd_or_dvd (show p ∣ w.num*b by
        rw [eq]; exact dvd_mul_of_dvd_right d a)).resolve_right hb
      obtain ⟨u,v,id⟩ := w.isCoprime_num_denom
      exact hp.not_isUnit (isUnit_of_dvd_one (id ▸
        dvd_add (dvd_mul_of_dvd_right dv u) (dvd_mul_of_dvd_right d v)))
    obtain ⟨n,t,ht⟩ := supportedPower w.denom_ne_zero sup
    refine ⟨w.num*t,n,(eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero _ nq))).mpr ?_⟩
    rw [ht,map_mul,← mul_assoc,map_mul,
      (div_eq_iff (RatFunc.algebraMap_ne_zero w.denom_ne_zero)).mp w.num_div_denom]
  rintro ⟨a,n,rfl⟩ p hp miss
  exact ⟨q^n,a,fun d => miss (hp.dvd_of_dvd_pow d),
    div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (pow_ne_zero _ nq))⟩

/-- The finite tests alone do not enforce regularity at infinity. -/
theorem quadraticCriterion {q : k[X]} (nq : q ≠ 0) (d : q.natDegree = 2) (w : RatFunc k) :
    FiniteOK q w ∧ w.intDegree ≤ 0 ↔
      ∃ (p : k[X]) (n : ℕ), p.natDegree ≤ 2*n ∧ w = intoRat p / intoRat (q^n) := by
  rw [denominatorCriterion nq]
  have deg (p : k[X]) (n : ℕ) :
      (intoRat p / intoRat (q^n)).intDegree ≤ 0 ↔ p.natDegree ≤ 2*n := by
    by_cases z : p = 0
    · simp [z]
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero z)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero _ nq)),RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial,natDegree_pow,d]
    omega
  constructor
  · rintro ⟨⟨p,n,rfl⟩,h⟩
    exact ⟨p,n,(deg p n).mp h,rfl⟩
  rintro ⟨p,n,h,rfl⟩
  exact ⟨⟨p,n,rfl⟩,(deg p n).mpr h⟩

def RationalOpen (f : R) : Prop :=
  ∃ φ : FibreRing f →+* RatFunc (E f), Function.Injective φ ∧
    (∀ c : E f, φ (scalar f c) = intoRat (C c)) ∧
    ∀ w, w ∈ Set.range φ ↔ FiniteOK 1 w

theorem rationalMark (h : RationalOpen f) : OneMark f := by
  obtain ⟨φ,inj,base,range⟩ := h
  have test (w : RatFunc (E f)) : w ∈ Set.range φ ↔ ∃ p, w = intoRat p := by
    rw [range,denominatorCriterion one_ne_zero]
    simp
  obtain ⟨u,hu⟩ := (test (intoRat X)).mpr ⟨X,rfl⟩
  have eval (p : (E f)[X]) : φ (aeval u p) = intoRat p := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow,hu,
        map_mul,map_pow]
      exact congrArg (· * intoRat X ^ n) (base c)
  refine ⟨u,fun i => ?_⟩
  obtain ⟨p,hp⟩ := (test _).mp ⟨j f (MvPolynomial.X i),rfl⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p,inj ((eval p).trans hp.symm)⟩

/-- The constant field of this second chart is L(t). In particular
the parameter is never sent to a closed value. -/
def TwoOpen (f : R) : Prop :=
  ∃ φ : generic f →+* RatFunc Kt, Function.Injective φ ∧
    (∀ p : L[X], φ (embed f (pol f p)) = intoRat (C (algebraMap L[X] Kt p))) ∧
    ((∀ w, w ∈ Set.range φ ↔ FiniteOK X w) ∨
      ∃ q : Kt[X], Irreducible q ∧ q.natDegree = 2 ∧
        ∀ w, w ∈ Set.range φ ↔ FiniteOK q w ∧ w.intDegree ≤ 0)

theorem laurentImage :
    ∃ e : LP →+* RatFunc Kt, Function.Injective e ∧
      (∀ p, e (toLaurent p) = intoRat p) ∧ ∀ w, w ∈ Set.range e ↔ FiniteOK X w := by
  have unit : IsUnit (intoRat (X : Kt[X])) :=
    isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero X_ne_zero)
  let e : LP →+* RatFunc Kt := IsLocalization.Away.lift X unit
  have ep (p : Kt[X]) : e (toLaurent p) = intoRat p :=
    IsLocalization.Away.lift_eq X unit p
  have inj : Function.Injective e := by
    intro u v eq
    obtain ⟨n,p,h⟩ := LaurentPolynomial.exists_T_pow (u-v)
    have z : p = 0 := by
      apply RatFunc.algebraMap_injective Kt
      rw [← ep,h,map_mul,map_sub,eq,sub_self,zero_mul,map_zero]
    apply sub_eq_zero.mp
    apply (LaurentPolynomial.isUnit_T (R := Kt) (n:ℤ)).mul_right_cancel
    rw [← h,z,map_zero,zero_mul]
  refine ⟨e,inj,ep,fun w => ?_⟩
  rw [denominatorCriterion X_ne_zero]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨n,p,h⟩ := LaurentPolynomial.exists_T_pow z
    refine ⟨p,n,(eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero n (X_ne_zero : (X : Kt[X]) ≠ 0)))).mpr ?_⟩
    rw [← ep,← ep,toLaurent_X_pow,← map_mul,← h]
  rintro ⟨p,n,rfl⟩
  refine ⟨toLaurent p * LaurentPolynomial.T (-(n:ℤ)),?_⟩
  have nx : (intoRat ((X : Kt[X])^n) : RatFunc Kt) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero n X_ne_zero)
  rw [eq_div_iff nx,← ep,← ep,toLaurent_X_pow,← map_mul,mul_assoc,← LaurentPolynomial.T_add,
    neg_add_cancel,LaurentPolynomial.T_zero,mul_one]

theorem twoMarks (model : TwoOpen f) : SplitMarks f ∨ QuadraticModel Kt (generic f) := by
  obtain ⟨φ,inj,base,openSet⟩ := model
  rcases openSet with split|⟨q,irr,d,reg⟩
  · obtain ⟨e,ie,ep,range⟩ := laurentImage
    have he : Function.Bijective e.rangeRestrict :=
      ⟨fun _ _ h => ie (congrArg Subtype.val h),e.rangeRestrict_surjective⟩
    let u := RingEquiv.ofBijective e.rangeRestrict he
    let r := φ.codRestrict e.range fun z => (range _).mpr ((split _).mp ⟨z,rfl⟩)
    let g := u.symm.toRingHom.comp r
    have comm (z : generic f) : e (g z) = φ z := congrArg Subtype.val (u.apply_symm_apply (r z))
    have onto (y : LP) : y ∈ Set.range g := by
      obtain ⟨z,eq⟩ := (split _).mpr ((range _).mp ⟨y,rfl⟩)
      exact ⟨z,ie ((comm z).trans eq)⟩
    left
    refine ⟨g,fun x y eq => inj ((comm x).symm.trans ((congrArg e eq).trans (comm y))),
      fun p => ie ?_,onto _,onto _⟩
    rw [comm,base,← toLaurent_C,ep]
  exact .inr ⟨q,φ,irr,d,inj,fun w => (reg w).trans (quadraticCriterion irr.ne_zero d w)⟩

end OpenLine

section Assembly

/-- The denominator and the vertical clearing rule are chosen before
the multiplicity b or the function x. -/
def SinglePole (Y : Seat59.Fixed f) : Prop :=
  ∃ (m : ℕ) (Q : R), 0 < m ∧ Q ≠ 0 ∧ Q ∈ Y.adj.W m ∧ g0 Y * Q ∈ Y.adj.W m ∧
    ClearsAll Y m Q ∧ inc (g0 Y * Q) / inc Q = inc (g0 Y) ∧
    (Y.D.v Y.D.old).v (inc (g0 Y * Q) / inc Q) = -(f.totalDegree:ℤ) ∧
    ∀ D : SectionOrders Y,
      (∀ i, D.a i ≠ 0 → ∀ b : ℕ, (b : ℤ)*(-(D.v i).v (inc (g0 Y))) ≤
        (D.v i).v (inc (Q^b) * D.a i^(m*b))) ∧
      ∀ (b : ℕ) (x : K), x*inc Q^b ∈ Set.range (toField f) →
        (∀ i, overBase D i → x*(inc Q*D.a i^m)^b ∈ (D.v i).R) →
        ∃ (N : ℕ) (B P : R), b ≤ N ∧ B ∈ Algebra.adjoin ℚ {f} ∧ B ≠ 0 ∧
          P ∈ Y.adj.W (m*N) ∧ Q^N ∈ Y.adj.W (m*N) ∧ inc P / inc (Q^N) = inc B * x

theorem positiveBranch (P : Extension Y) (tr : Transcendental ℚ f) [Fintype (Mark P)]
    (hd : 0 < f.totalDegree) (comp : Composed Y) (pair : PatchPair Y)
    (b : BoundaryData P tr) {genus : ℕ} (adj : b.Adjunction genus)
    (pos : 2 < 2*genus + ∑ x, weight P x) :
    (Moving Y ∧ PositiveDegree b.orders) ∧ SinglePole Y := by
  have move := movingOfPatches pair
  obtain ⟨m,Q,hm,nq,q,g,c,eq,all⟩ := infinity Y hd comp move
  exact ⟨⟨move,b.positive hd (movingPair Y hd comp move).1 adj pos⟩,
    m,Q,hm,nq,q,g,c,eq,by rw [eq,Y.D.degree _ Y.genuine,R27Terminal63.degreeShift],
    fun D => ⟨all D,clearLocalized D q g nq⟩⟩

variable {P : Extension Y}

def RationalPoint (P : Extension Y) (x : Mark P) : Prop :=
  Function.Bijective (P.residueMap x.val)

theorem degreeOne (x : Mark P) (one : weight P x = 1) (tr : Transcendental ℚ f) :
    RationalPoint P x := by
  let _ := (P.residueMap x.val).toAlgebra
  obtain ⟨fin,_,_⟩ := P.residueSplits tr x.val x.property
  let A := (P.curve.residueField x.val : Type)
  let l := Algebra.linearMap (E f) A
  have inj : Function.Injective l := (P.residueMap x.val).injective
  refine ⟨inj,show Function.Surjective l from LinearMap.range_eq_top.mp ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_self]
  exact one.symm

theorem singlePoint (P : Extension Y) (tr : Transcendental ℚ f) [Fintype (Mark P)]
    (one : (∑ x, weight P x) = 1) (x : Mark P) :
    RationalPoint P x ∧ ∀ y : Mark P, y = x := by
  have pos (z : Mark P) := (counted P tr z).2.1
  have small : Fintype.card (Mark P) ≤ 1 := by
    have l := Finset.sum_le_sum (s := Finset.univ)
      (fun z _ => show 1 ≤ weight P z from pos z)
    simpa [one] using l
  have le := Finset.single_le_sum (f := weight P) (fun i _ => Nat.zero_le _) (Finset.mem_univ x)
  rw [one] at le
  exact ⟨degreeOne x (le.antisymm (pos x)) tr,fun y => (Fintype.card_le_one_iff.mp small) y x⟩

/-- Open geometry only. The genus is a numerical input for this
marked closure. Its interpretation as genus is not a formal theorem.
No rational coordinate is required until the actual mark is rational. -/
def Comparison (P : Extension Y) (tr : Transcendental ℚ f) : Prop :=
  letI := (P.finite tr).fintype
  let s := ∑ x, weight P x
  ∃ genus : ℕ,
    (2 < 2*genus+s → PatchPair Y) ∧
    (2 < 2*genus+s → ∃ b : BoundaryData P tr, b.Adjunction genus) ∧
    (genus = 0 → ∀ x : Mark P, RationalPoint P x → (∀ y : Mark P, y = x) → RationalOpen f) ∧
    (genus = 0 → s = 2 → TwoOpen f)

theorem compare (P : Extension Y) (tr : Transcendental ℚ f)
    (cmp : Compared P tr) (hd : 0 < f.totalDegree) (comp : Composed Y)
    (data : Comparison P tr) : R27Composed67.Alternatives Y := by
  let _ := (P.finite tr).fintype
  obtain ⟨genus,pair,places,line,two⟩ := data
  let s := ∑ x, weight P x
  by_cases h : 2 < 2*genus+s
  · obtain ⟨b,adj⟩ := places h
    obtain ⟨⟨move,degree⟩,_⟩ := positiveBranch P tr hd comp (pair h) b adj h
    exact .inl ⟨move,b.orders,degree⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨x,hx⟩⟩ := cmp
  let a : Mark P := ⟨x,hx⟩
  have pos : 0 < s := lt_of_lt_of_le (counted P tr a).2.1
    (Finset.single_le_sum (f := weight P) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  have zero : genus = 0 := by omega
  rcases (show s = 1 ∨ s = 2 by omega) with d|d
  · obtain ⟨r,u⟩ := singlePoint P tr d a
    exact .inr (.inl (rationalMark (line zero a r u)))
  exact .inr (.inr (twoMarks (two zero d)))

def Input (tails : Tails) : Prop :=
  ∀ s t f hst hd hi hu ns arc,
    let z := select (sectorT further (endGoal tails) s t f hst hd hi hu ns arc)
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    ¬ Margins z.fixed → Small z.fixed → ResidueCase z.fixed →
      RigidPole z.fixed ∨ HorizontalCase z.fixed → ¬ Multiplicative f →
      Composed z.fixed → Comparison P (nonconstant (domainRegular f _ ns).1)

theorem payment (tails : Tails) (data : Input tails) : R27Composed67.GeometricInput tails := by
  intro s t f hs hd hi hu ns arc z P cl gi cmp sm miss small res bad neg comp
  exact compare P (nonconstant (domainRegular f _ ns).1) cmp (by omega) comp
    (data s t f hs hd hi hu ns arc cl gi cmp sm miss small res bad neg comp)

theorem assembled (tails : Tails) (data : Input tails) (trans : TransverseInput tails) :
    Frontier tails ∧ (Row27.TVSpec → R27Real66.Residual tails → PolynomialValues.Statement) :=
  ⟨frontier tails trans (payment tails data),fun tv =>
    applyAt tv tails trans (payment tails data)⟩

theorem application (data : Input R27Composed67.tails67)
    (trans : TransverseInput R27Composed67.tails67) (tv : Row27.TVSpec)
    (planes : R27Real66.Residual R27Composed67.tails67) : PolynomialValues.Statement :=
  (assembled R27Composed67.tails67 data trans).2 tv planes

end Assembly
end R27Log68
end
