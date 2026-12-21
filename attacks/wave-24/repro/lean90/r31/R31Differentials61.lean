import R31Proj60
import R31Application60
import R31Resolve60

/-! # The ordered conormal quotient on the verified projective scheme

The ring and sheaf arguments act on the existing scheme and the chosen
representing pair. All statements involving a code retain verification.
The application leaves dimension and finite sections explicit.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Differentials61

/-! ## The universal derivation and compatible local bases -/
section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open R31Plane56.Powers (site)
open R31Plane56.Divisor (sh)
open R31Plane56.Differential (constants rel toRel toAbs field_onto)
open PresheafOfModulesOfCommRing.DifferentialsConstruction
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

variable {K : Type} [Field K] {Y : Scheme.{0}} (π : Y ⟶ Sp K)

/- Generalizing the concrete sheafification argument of R31Plane56 to the
   actual structural morphism and arbitrary finite parameter list. -/
def base : (CategoryTheory.Functor.const Y.Opensᵒᵖ).obj (.of K) ⟶ Y.presheaf where
  app V := (Scheme.ΓSpecIso (.of K)).inv ≫ (constants π).app V
  naturality U V i := by
    have h := (constants π).naturality i
    dsimp at h ⊢
    rw [Category.id_comp] at h
    rw [Category.id_comp,Category.assoc,← h]

abbrev forms := relativeDifferentials' (base π)
abbrev der := derivation' (base π)
abbrev Ω (V : Y.Opens) := ↑((forms π).obj (Opposite.op V))
abbrev δ (V : Y.Opens) : Γ(Y,V) →+ Ω π V := (der π).d (X := Opposite.op V)
abbrev ΩY : Y.Modules := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj (forms π)
abbrev eta : forms π ⟶ (ΩY π).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app (forms π)

variable {M : PresheafOfModulesOfCommRing Y.presheaf}
abbrev absolute (M : PresheafOfModulesOfCommRing Y.presheaf) :=
  PresheafOfModulesOfCommRing.Derivation (F := 𝟭 _) M (base π)

def fromBase (d : absolute π M) : rel π M := toRel _ (field_onto K)
  { d := d.d
    d_mul := d.d_mul
    d_map := d.d_map
    d_app := by
      intro V r
      obtain ⟨k,rfl⟩ := Sp.global.surjective r
      exact d.d_app (X := V) k }

def toBase (d : rel π M) : absolute π M where
  d := d.d
  d_mul := d.d_mul
  d_map := d.d_map
  d_app := by
    intro V k
    exact (toAbs _ d).d_app (X := V) (Sp.global k)

abbrev deriv : rel π (ΩY π).val := (fromBase π (der π)).postcomp (eta π)

theorem universal : ∀ N : Y.Modules, Function.Bijective
    (fun f : ΩY π ⟶ N => (deriv π).postcomp f.val) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  let u := isUniversal' (base π)
  intro N
  let e := adj.homEquiv (forms π) N
  have hh (f : ΩY π ⟶ N) : e f = eta π ≫ f.val := adj.homEquiv_unit _ _ f
  constructor
  · intro f g he
    apply e.injective
    apply u.postcomp_injective
    rw [hh,hh]
    exact congrArg (toBase π) he
  · intro d'
    obtain ⟨f,hf⟩ := e.surjective (u.desc (toBase π d'))
    refine ⟨f,?_⟩
    have h : (der π).postcomp (eta π ≫ f.val) = toBase π d' :=
      (congrArg (fun a : forms π ⟶ N.val => (der π).postcomp a)
        ((hh f).symm.trans hf)).trans (u.fac _)
    exact congrArg (fromBase π) h

abbrev OX (V : Y.Opens) := ↑Γ(Y,V)
abbrev DX (V : Y.Opens) := ↑Γ(ΩY π,V)
abbrev D (V : Y.Opens) : Γ(Y,V) →+ Γ(ΩY π,V) := (deriv π).d (X := Opposite.op V)
abbrev alg (V : Y.Opens) : Algebra K Γ(Y,V) :=
  ((base π).app (Opposite.op V)).hom.toAlgebra

open MvPolynomial
section Local
variable {ι : Type} [Fintype ι] {U V W : Y.Opens}
variable (w : ι → Γ(Y,U))

def combine {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] (t : ι → N) :
    (ι → R) →ₗ[R] N where
  toFun a := ∑ i, a i • t i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,smul_smul]

theorem combine_basis {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (b : Module.Basis ι R N) : Function.Bijective (combine (R := R) ⇑b) := by
  have he : ⇑b.equivFun.symm = ⇑(combine (R := R) ⇑b) :=
    funext fun x => b.equivFun_symm_apply x
  rw [← he]
  exact b.equivFun.symm.bijective

abbrev restrict (h : V ≤ U) (i : ι) := Y.presheaf.map (homOfLE h).op (w i)
def raw (h : V ≤ U) : (ι → OX V) →ₗ[OX V] Ω π V :=
  combine (fun i => δ π V (restrict w h i))
def expand (h : V ≤ U) : (ι → OX V) →ₗ[OX V] DX π V :=
  combine (fun i => D π V (restrict w h i))

omit [Fintype ι] in
theorem polynomial_basis {B : Type} [CommRing B] [Algebra K B]
    (f : MvPolynomial ι K →ₐ[K] B) (hf : f.toRingHom.Etale) :
    ∃ b : Module.Basis ι B (KaehlerDifferential K B), ∀ i,
      b i = KaehlerDifferential.D K B (f (X i)) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial ι K) B :=
    IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  have : Algebra.Etale (MvPolynomial ι K) B := hf.toAlgebra
  let bc := KaehlerDifferential.isBaseChange_of_formallyEtale K (MvPolynomial ι K) B
  refine ⟨IsBaseChange.basis (KaehlerDifferential.mvPolynomialBasis K ι) bc,?_⟩
  intro i
  rw [IsBaseChange.basis_apply,KaehlerDifferential.mvPolynomialBasis_apply]
  exact KaehlerDifferential.map_D K K (MvPolynomial ι K) B _

variable (ha : IsAffineOpen U)
  (hét : letI := alg π U; (aeval (R := K) w).toRingHom.Etale)
include ha hét

theorem rawfree (s : Γ(Y,U)) : Function.Bijective (raw π w (Y.basicOpen_le s)) := by
  let V := Y.basicOpen s
  let A := Γ(Y,U)
  let B := Γ(Y,V)
  let := alg π U
  let := alg π V
  let := ((Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom).toAlgebra
  have : IsLocalization.Away s B := ha.isLocalization_basicOpen s
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k =>
    ConcreteCategory.congr_hom ((base π).naturality (homOfLE (Y.basicOpen_le s)).op) k
  let F := KaehlerDifferential.map K K A B
  have : IsLocalizedModule (Submonoid.powers s) F :=
    KaehlerDifferential.isLocalizedModule_map K A B _
  obtain ⟨b,hb⟩ := polynomial_basis (aeval (R := K) w) hét
  let c := Module.Basis.ofIsLocalizedModule B (Submonoid.powers s) F b
  have he (i : ι) : c i = δ π V (restrict w (Y.basicOpen_le s) i) := by
    rw [show c = _ from rfl,Module.Basis.ofIsLocalizedModule_apply,hb,aeval_X]
    exact KaehlerDifferential.map_D K K A B _
  have eq : ⇑c = fun i => δ π V (restrict w (Y.basicOpen_le s) i) := funext he
  unfold raw
  rw [← eq]
  exact combine_basis c

omit ha hét in
omit [Fintype ι] in
theorem res_word (h : V ≤ U) (j : W ⟶ V) (i : ι) :
    Y.presheaf.map j.op (restrict w h i) = restrict w (j.le.trans h) i :=
  (ConcreteCategory.congr_hom (Y.presheaf.map_comp (homOfLE h).op j.op) (w i)).symm

def res (j : W ⟶ V) (p : ι → OX V) : ι → OX W := fun i => Y.presheaf.map j.op (p i)

omit ha hét in
theorem expand_res (h : V ≤ U) (j : W ⟶ V) (p : ι → OX V) :
    (ΩY π).presheaf.map j.op (expand π w h p) =
      expand π w (j.le.trans h) (res j p) := by
  change (ΩY π).presheaf.map j.op (∑ i, p i • D π V (restrict w h i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.Modules.map_smul]
  exact congrArg (fun z => res j p i • z)
    (((deriv π).d_map j.op (restrict w h i)).symm.trans (congrArg (D π W) (res_word w h j i)))

abbrev unitMap := (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map (eta π)
omit ha hét in
theorem factor (h : V ≤ U) (p : ι → OX V) :
    (unitMap π).app (Opposite.op V) (raw π w h p) = expand π w h p := by
  let f : Ω π V →ₗ[OX V] DX π V := ((eta π).app (Opposite.op V)).hom
  change f (∑ i, p i • δ π V (restrict w h i)) = _
  simp only [map_sum,map_smul]
  rfl

omit ha hét in
theorem raw_res (h : V ≤ U) (j : W ⟶ V) (p : ι → OX V) :
    (forms π).presheaf.map j.op (raw π w h p) =
      raw π w (j.le.trans h) (res j p) := by
  change (forms π).presheaf.map j.op (∑ i, p i • δ π V (restrict w h i)) = _
  erw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ((forms π).map_smul j.op (p i) (δ π V (restrict w h i))).trans
    (congrArg (fun z => res j p i • z)
      (((der π).d_map j.op (restrict w h i)).symm.trans (congrArg (δ π W) (res_word w h j i))))

theorem independent (h : V ≤ U) : Function.Injective (expand π w h) := by
  intro a b he
  rw [← factor,← factor π w h b] at he
  have hin : Presheaf.IsLocallyInjective (site Y) (unitMap π) :=
    ((site Y).W_toSheafify (forms π).presheaf).isLocallyInjective
  funext i
  apply TopCat.Presheaf.section_ext Y.sheaf V
  intro x hx
  obtain ⟨T,k,hk,ht⟩ := hin.equalizerSieve_mem (X := Opposite.op V) _ _ he x hx
  obtain ⟨s,hs,hx'⟩ := ha.exists_basicOpen_le (⟨x,ht⟩ : ↥T) (h hx)
  let l := homOfLE hs
  have he' : (forms π).presheaf.map (l ≫ k).op (raw π w h a) =
      (forms π).presheaf.map (l ≫ k).op (raw π w h b) := by
    exact (ConcreteCategory.congr_hom ((forms π).presheaf.map_comp k.op l.op) _).trans
      ((congrArg ((forms π).presheaf.map l.op) hk).trans
        (ConcreteCategory.congr_hom ((forms π).presheaf.map_comp k.op l.op) _).symm)
  have eq := (rawfree π w ha hét s).1
    ((raw_res π w h (l ≫ k) a).symm.trans (he'.trans (raw_res π w h _ b)))
  exact (Y.presheaf.germ_res_apply (l ≫ k) x hx' (a i)).symm.trans
    ((congrArg (Y.presheaf.germ _ x hx') (congrFun eq i)).trans
      (Y.presheaf.germ_res_apply (l ≫ k) x hx' (b i)))

theorem local_tuple (h : V ≤ U) (z : DX π V) (x : ↥V) :
    ∃ W : Y.Opens, ∃ j : W ⟶ V, x.val ∈ W ∧ ∃ c : ι → OX W,
      expand π w (j.le.trans h) c = (ΩY π).presheaf.map j.op z := by
  have hs : Presheaf.IsLocallySurjective (site Y) (unitMap π) :=
    ((site Y).W_toSheafify (forms π).presheaf).isLocallySurjective
  obtain ⟨T,k,⟨u,hu⟩,ht⟩ := hs.imageSieve_mem (U := V) z x.val x.property
  obtain ⟨s,hs',hx'⟩ := ha.exists_basicOpen_le (⟨x.val,ht⟩ : ↥T) (h x.property)
  let l := homOfLE hs'
  obtain ⟨p,hp⟩ := (rawfree π w ha hét s).2 ((forms π).presheaf.map l.op u)
  refine ⟨_,l ≫ k,hx',p,?_⟩
  rw [← factor]
  exact (congrArg ((unitMap π).app _) hp).trans
    ((ConcreteCategory.congr_hom ((unitMap π).naturality l.op) u).trans
      ((congrArg ((ΩY π).presheaf.map l.op) hu).trans
        (ConcreteCategory.congr_hom ((ΩY π).presheaf.map_comp k.op l.op) z).symm))

theorem span (h : V ≤ U) : Function.Surjective (expand π w h) := by
  intro z
  choose W j hx c hc using local_tuple π w ha hét h z
  have hl : V ≤ iSup W := fun x hv =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hv⟩,hx ⟨x,hv⟩⟩
  have he (x : ↥V) {O : Y.Opens} (k : O ⟶ W x) :
      expand π w (k.le.trans ((j x).le.trans h)) (res k (c x)) =
      (ΩY π).presheaf.map (k ≫ j x).op z := by
    rw [← expand_res π w ((j x).le.trans h) k,hc]
    exact (ConcreteCategory.congr_hom ((ΩY π).presheaf.map_comp (j x).op k.op) z).symm
  have hcomp (x y : ↥V) :
      res (homOfLE (show W x ⊓ W y ≤ W x from inf_le_left)) (c x) =
      res (homOfLE (show W x ⊓ W y ≤ W y from inf_le_right)) (c y) := by
    apply independent π w ha hét (inf_le_left.trans ((j x).le.trans h))
    exact (he x (homOfLE inf_le_left)).trans (he y (homOfLE inf_le_right)).symm
  choose a ha' using fun i : ι => (Y.sheaf.existsUnique_gluing' W V j hl (fun x => c x i)
    (fun x y => congrFun (hcomp x y) i)).exists
  refine ⟨a,?_⟩
  apply TopCat.Presheaf.section_ext (sh (ΩY π)) V
  intro x xh
  let p : ↥V := ⟨x,xh⟩
  have eq : (ΩY π).presheaf.map (j p).op (expand π w h a) =
      (ΩY π).presheaf.map (j p).op z := by
    erw [expand_res π w h (j p) a,show res (j p) a = c p from funext fun i => ha' i p,hc]
  exact ((ΩY π).presheaf.germ_res_apply (j p) x (hx p) _).symm.trans
    ((congrArg ((ΩY π).presheaf.germ (W p) x (hx p)) eq).trans
      ((ΩY π).presheaf.germ_res_apply (j p) x (hx p) _))

theorem section_basis (h : V ≤ U) :
    ∃ b : Module.Basis ι Γ(Y,V) Γ(ΩY π,V), ∀ i, b i = D π V (restrict w h i) := by
  classical
  let e := LinearEquiv.ofBijective (expand π w h)
    ⟨independent π w ha hét h,span π w ha hét h⟩
  refine ⟨(Pi.basisFun (OX V) ι).map e,?_⟩
  intro i
  rw [Module.Basis.map_apply,Pi.basisFun_apply]
  change (∑ j, ((Pi.single i 1 : ι → OX V) j) • D π V (restrict w h j)) = _
  simp [Pi.single_apply,ite_smul]

end Local
end

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open R31Expand56 R31Producer57 R31Relations57 R31Places57 R31Walk57
open R31Query57 R31Target57 R31Expand56.Ready Row31 Row31.Machine Row31.Ladder
open R31Recipes58 R31Realize58 R31Model59
open R31Graph57 (Torus)
open R31Lines60 R31Lines60.Conormal
open R31Proj60 (ordered)
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {α : K} {σ : K →+* ℂ} {q : Request} {u : Cert} {v : Pivot} {l : Site}
  {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U V W : Y.Opens} {n r : ℕ}

/-! ## Transfer to the chosen sheaf and the word chain rule -/
section
open R31Plane56.Differential (rel)
section Transfer

abbrev Q (π : Y ⟶ Sp K) := R31Lines60.differentials π
abbrev d (π : Y ⟶ Sp K) : rel π (Q π).val := (R31Lines60.universal π).choose
abbrev diff (π : Y ⟶ Sp K) (V : Y.Opens) : Γ(Y,V) →+ Γ(Q π,V) := (d π).d (X := Opposite.op V)

/-- Identify the particular representing pair, including its derivation. -/
theorem comparison (π : Y ⟶ Sp K) :
    ∃ e : ΩY π ≅ Q π, (deriv π).postcomp e.hom.val = d π := by
  have h := (R31Lines60.universal π).choose_spec
  have h' := universal π
  obtain ⟨f,hf⟩ := (h' (Q π)).2 (d π)
  obtain ⟨g,hg⟩ := (h (ΩY π)).2 (deriv π)
  change (deriv π).postcomp f.val = d π at hf
  change (d π).postcomp g.val = deriv π at hg
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · apply (h' _).1
    change ((deriv π).postcomp f.val).postcomp g.val = deriv π
    erw [hf,hg]
  · apply (h _).1
    change ((d π).postcomp g.val).postcomp f.val = d π
    erw [hg,hf]

theorem chosen_basis {ι : Type} [Fintype ι] (π : Y ⟶ Sp K) (w : ι → Γ(Y,U))
    (ha : IsAffineOpen U) (hét : letI := alg π U; (MvPolynomial.aeval (R := K) w).toRingHom.Etale)
    (h : V ≤ U) :
    ∃ b : Module.Basis ι Γ(Y,V) Γ(Q π,V), ∀ i, b i = diff π V (restrict w h i) := by
  obtain ⟨b,hb⟩ := section_basis π w ha hét h
  obtain ⟨e,he⟩ := comparison π
  let t : Γ(ΩY π,V) ≃ₗ[Γ(Y,V)] Γ(Q π,V) :=
    { toFun := e.hom.app V
      map_add' := map_add (e.hom.app V).hom
      map_smul' := map_smul (e.hom.val.app (Opposite.op V)).hom
      invFun := e.inv.app V
      left_inv := fun a => ConcreteCategory.congr_hom
        (congrArg (fun f : ΩY π ⟶ ΩY π => f.app V) e.hom_inv_id) a
      right_inv := fun a => ConcreteCategory.congr_hom
        (congrArg (fun f : Q π ⟶ Q π => f.app V) e.inv_hom_id) a }
  refine ⟨b.map t,fun i => ?_⟩
  rw [Module.Basis.map_apply,hb]
  exact congrArg (fun f : rel π (Q π).val => f.d (X := Opposite.op V) (restrict w h i)) he

theorem inv_rule (π : Y ⟶ Sp K) {a b : Γ(Y,V)} (h : a * b = 1) :
    diff π V b = -(b^2 • diff π V a) := by
  have h₁ : diff π V 1 = 0 := by
    have ht := (toBase π (d π)).d_app (X := Opposite.op V) 1
    rw [map_one] at ht
    exact ht
  have he : diff π V (a*b) = a • diff π V b + b • diff π V a := (d π).d_mul _ _
  rw [h,h₁] at he
  have hh := congrArg (fun t : Γ(Q π,V) => b • t) he.symm
  rw [smul_add,smul_smul,smul_smul,mul_comm b a,h,one_smul,smul_zero,← pow_two] at hh
  exact eq_neg_of_add_eq_zero_left hh
end Transfer

section Rows
open TrivSqZeroExt
/-- Apply the differential to each occurrence of a word, even with repetition. -/
theorem chain {M ι : Type} [AddCommGroup M] [Module R M] (b : Module.Basis ι R M)
    (D : R →+ M) (hc : ∀ k, D (algebraMap K R k) = 0)
    (hm : ∀ a c, D (a*c) = a • D c + c • D a)
    {m : ℕ} (x : ℕ → R) (p : Poly) (hp : clean m p = true) (α : K) :
    D (ev α x p) = ∑ i : Fin m, ev α x (partialP i.val p) • D (x i.val) := by
  apply b.ext_elem_iff.mpr
  intro j
  let c := b.coord j
  let F : R →ₐ[K] DualNumber R :=
    { toFun := fun a => ⟨a,c (D a)⟩
      map_zero' := by ext <;> simp
      map_one' := by
        have h : D 1 = 0 := by simpa using hc 1
        ext <;> simp [h]
      map_add' := by intros; ext <;> simp <;> rfl
      map_mul' := by
        intro a b'
        refine TrivSqZeroExt.ext rfl ?_
        change c (D (a*b')) = a * c (D b') + c (D a) * b'
        rw [hm,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm b']
      commutes' := by intro k; ext <;> simp [hc] <;> rfl }
  let y : ℕ → R := fun i => if i < m then c (D (x i)) else 0
  have he : ev α (F ∘ x) p = ev α (tangent x y) p := by
    apply ev_bound hp
    intro i hi
    exact TrivSqZeroExt.ext (tangent_fst _ _ _).symm (by rw [tangent_snd]; simp only [y,hi,↓reduceIte]; rfl)
  rw [← map_ev] at he
  have h := congrArg TrivSqZeroExt.snd he
  rw [R31Model59.differential _ _ _ (m := m) (fun i hi => by simp [y,Nat.not_lt.mpr hi])] at h
  change c (D _) = c (∑ i : Fin m, ev α x (partialP i.val p) • D (x i.val))
  rw [map_sum]
  change c (D _) = _ at h
  simpa only [y,Fin.isLt,↓reduceIte,map_smul,smul_eq_mul] using h

end Rows
end

/-! ## The literal frame and its conormal quotient -/
section
section Site
open MvPolynomial
abbrev A (α : K) (q : Request) (u : Cert) (l : Site) := (patch q u.1.1 l).RingOn α
abbrev pt (α : K) (q : Request) (u : Cert) (l : Site) := (patch q u.1.1 l).point α
abbrev Ix (q : Request) (l : Site) := Fin l.1.2.length ⊕ Fin (dimQ q)
abbrev pos (i : Ix q l) := (finSumFinEquiv i).val
abbrev par (α : K) (q : Request) (u : Cert) (l : Site) (j : Fin (dimQ q)) :=
  ev α (pt α q u l) (getP (ordered l) j.val)

def coordMap (π : Y ⟶ Sp K) (z : ℕ → Γ(Y,V)) (q : Request) (l : Site) :
    (Ix q l → Γ(Y,V)) →ₗ[Γ(Y,V)] Γ(Q π,V) :=
  combine fun i : Ix q l => diff π V (z (pos i))

def overK (π : Y ⟶ Sp K) {B : Type} [CommRing B] [Algebra K B] (e : B ≃+* Γ(Y,U)) :=
  ∀ k, e (algebraMap K B k) = (base π).app (Opposite.op U) k

def onOpen (π : Y ⟶ Sp K) {B : Type} [CommRing B] [Algebra K B]
    (e : B ≃+* Γ(Y,U)) (he : overK π e) (h : V ≤ U) :
    letI := alg π V; B →ₐ[K] Γ(Y,V) :=
  letI := alg π V
  { ((Y.presheaf.map (homOfLE h).op).hom.comp e.toRingHom) with
    commutes' := by
      intro k
      change Y.presheaf.map (homOfLE h).op (e (algebraMap K B k)) = _
      rw [he]
      exact (ConcreteCategory.congr_hom ((base π).naturality (homOfLE h).op) k).symm }

variable (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)
    (e : A α q u l ≃+* Γ(Y,U)) (ha : IsAffineOpen U) (he : overK π e)
include hc hu hl hg hn ha he in
theorem parameters_basis (h : V ≤ U) :
    ∃ b : Module.Basis (Fin (dimQ q)) Γ(Y,V) Γ(Q π,V), ∀ j,
      b j = diff π V (onOpen π e he h (par α q u l j)) := by
  let P := patch q u.1.1 l
  let := alg π U
  let a : P.RingOn α →ₐ[K] Γ(Y,U) := { e.toRingHom with commutes' := he }
  let f := R31Proj60.parameters P (ordered l) α
  let w := fun i : Fin (ordered l).length => a (f (X i))
  have hF : (aeval (R := K) w).toRingHom.Etale := by
    have hf : f.toRingHom.Etale :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mp (R31Proj60.site_etale hc hu hl hg hn)
    have hw : aeval (R := K) w = a.comp f := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]; rfl
    rw [hw]
    exact RingHom.Etale.stableUnderComposition _ _ hf
      (RingHom.Etale.of_bijective (f := a.toRingHom) e.bijective)
  obtain ⟨b,hb⟩ := chosen_basis π w ha hF h
  refine ⟨b.reindex (finCongr (R31Proj60.ordered_length hl)),fun j => ?_⟩
  rw [Module.Basis.reindex_apply,hb]
  unfold restrict w f R31Proj60.parameters
  rw [aeval_X]
  rfl

include hl in
theorem frame_image (π : Y ⟶ Sp K) (V : Y.Opens)
    (b : Module.Basis (Fin (dimQ q)) Γ(Y,V) Γ(Q π,V)) (z : ℕ → Γ(Y,V))
    (i : Ix q l) :
    letI := alg π V
    coordMap π z q l (array α z q l (frameRows q u.1.1 l) i) =
      diff π V (ev α z (getP (equations l) (pos i))) := by
  let := alg π V
  let m := widthQ q u.1.1
  let f := both (LocalCalculation.lengths hl).1
  have hi : pos i < (equations l).length := by rw [(site_shape hl).1]; exact (f i).isLt
  have hp : getP (equations l) (pos i) ∈ equations l := by
    simp [getP,hi]
  rw [chain (K := K) b (diff π V) (fun k => (toBase π (d π)).d_app (X := Opposite.op V) k)
    (fun _ _ => (d π).d_mul _ _) z _ ((site_shape hl).2 _ (List.mem_cons_of_mem _ hp))]
  rw [← Equiv.sum_comp f]
  change (∑ j, array α z q l (frameRows q u.1.1 l) i j • diff π V (z (pos j))) = _
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : pos j < m := (f j).isLt
  change R31Model59.row α z (((equations l).map (jac m))[pos i]?.getD []) (pos j) • _ =
    ev α z (partialP (pos j) (getP (equations l) (pos i))) • diff π V (z (pos j))
  simp [R31Model59.row,getP,jac,hi,hj]

include hl hc hu in
theorem frame_exact (π : Y ⟶ Sp K) (V : Y.Opens)
    (b : Module.Basis (Fin (dimQ q)) Γ(Y,V) Γ(Q π,V)) (z : ℕ → Γ(Y,V))
    (hz : letI := alg π V; ∀ p ∈ siteI q u.1.1 v l, ev α z p = 0)
    (hb : letI := alg π V; ∀ j, b j = diff π V (ev α z (getP (ordered l) j.val))) :
    letI := alg π V
    let B := array α z q l (frameRows q u.1.1 l)
    let p := coordMap π z q l
    (∀ i, p (B (.inl i)) = 0) ∧ (∀ j, p (B (.inr j)) = b j) := by
  let := alg π V
  have hi := hz _ List.mem_cons_self
  rw [inverseEq,ev_sub,ev_mul hc,ev_atom,ev_unit,sub_eq_zero] at hi
  have ht : spanAt α z (baseI q u.1.1 v) = ⊥ := by
    apply Ideal.span_eq_bot.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact hz a (List.mem_cons_of_mem _ ha)
  rw [site_equal hc hu hl _ hi] at ht
  constructor
  · intro i
    rw [frame_image hl π V b]
    have h₁ : getP (equations l) (pos (Sum.inl i : Ix q l)) = l.1.2.get i := by
      simp [pos,equations,List.append_assoc,getP,List.getElem?_append_left i.isLt]
    have h₂ : ev α z (l.1.2.get i) = 0 :=
      Ideal.span_eq_bot.mp ht _ ⟨_,List.get_mem _ _,rfl⟩
    rw [h₁,h₂,map_zero]
  · intro j
    rw [frame_image hl π V b,hb]
    simp [pos,equations,List.append_assoc,getP,List.getElem?_append_right,R31Proj60.ordered]

/-- The cokernel is literally the quotient by the range of the ordered df inclusion. -/
theorem quotient_map {I J M : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup M] [Module R M] (B : Matrix (I ⊕ J) (I ⊕ J) R) (hB : IsUnit B.det)
    (p : ((I ⊕ J) → R) →ₗ[R] M) (b : Module.Basis J R M)
    (hf : ∀ i, p (B (.inl i)) = 0) (hw : ∀ j, p (B (.inr j)) = b j) :
    ∃ E : (((I ⊕ J) → R) ⧸ (inc B hB).range) ≃ₗ[R] M,
      (∀ a, E (Submodule.Quotient.mk a) = p a) ∧
      ∀ j, E.symm (b j) = Submodule.Quotient.mk (B (.inr j)) := by
  obtain ⟨_,_,hk,_,hs⟩ := Conormal.split B hB p b hf hw
  let E := (Submodule.quotEquivOfEq _ _ hk).trans
    (p.quotKerEquivOfSurjective (LinearMap.range_eq_top.mp hs))
  have he (a) : E (Submodule.Quotient.mk a) = p a := by
    rw [show E = _ from rfl,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact ⟨E,he,fun j => E.symm_apply_eq.mpr ((hw j).symm.trans (he _).symm)⟩
end Site
end

/-! ## Pullback of coefficients and the boundary ideal -/
section
open R31Proj60 HomogeneousLocalization
open R31Plane56.Divisor (around transport og)

section Readoff
variable {B : Type} [CommRing B]

theorem read_base (π : Y ⟶ Sp K) (p : Sp B ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ U) (k : K) :
    R31Model59.read p h ((base π).app (Opposite.op U) k) = (Spec.preimage (p ≫ π)).hom k := by
  have E : (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫
      Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ p.appLE U ⊤ h ≫
      (Scheme.ΓSpecIso (.of B)).hom = Spec.preimage (p ≫ π) := by
    rw [← Category.assoc (Y.presheaf.map _),Scheme.Hom.map_appLE]
    have ea : p.appLE ⊤ ⊤ le_rfl = p.appTop := p.appLE_eq_app
    rw [ea]
    have e : π.appTop ≫ p.appTop = (p ≫ π).appTop := rfl
    change _ ≫ π.appTop ≫ p.appTop ≫ _ = _
    rw [← Category.assoc π.appTop,e]
    have hh := Scheme.ΓSpecIso_naturality (Spec.preimage (p ≫ π))
    rw [Spec.map_preimage] at hh
    rw [hh,Iso.inv_hom_id_assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom E) k

theorem tor_base (T : Torus π U n) (k : K) :
    T.ρ (MvPolynomial.C k) = (base π).app (Opposite.op U) k := by
  have h : ⊤ ≤ T.aff.fromSpec ⁻¹ᵁ U := fun x _ => (T.aff.isoSpec.inv x).property
  rw [T.base,← read_affine T.aff h ((base π).app (Opposite.op U) k),read_base]
  rfl

variable (p : Sp B ⟶ Y) [IsOpenImmersion p]
def equivOpen : B ≃+* Γ(Y,p ''ᵁ ⊤) :=
  Sp.global.trans (p.appIso ⊤).symm.commRingCatIsoToRingEquiv

theorem equiv_read (h : ⊤ ≤ p ⁻¹ᵁ (p ''ᵁ ⊤)) (a : B) :
    R31Model59.read p h (equivOpen p a) = a := by
  have e : p.appLE (p ''ᵁ ⊤) ⊤ h = (p.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom,Scheme.Hom.appLE];rfl
  change Sp.global.symm (p.appLE _ ⊤ h ((p.appIso ⊤).inv (Sp.global a))) = a
  rw [e,show (p.appIso ⊤).hom ((p.appIso ⊤).inv (Sp.global a)) = Sp.global a from
    ConcreteCategory.congr_hom (p.appIso ⊤).inv_hom_id _,RingEquiv.symm_apply_apply]

theorem equiv_over [Algebra K B] (hp : p ≫ π = Sp.map (algebraMap K B)) :
    overK π (equivOpen p) := by
  have ht : ⊤ ≤ p ⁻¹ᵁ (p ''ᵁ ⊤) := (p.preimage_image_eq _).ge
  intro k
  apply read_inj p (by change _ = p '' Set.univ;rw [Set.image_univ]) ht
  rw [equiv_read,read_base,hp,Sp.map,Spec.preimage_map];rfl

theorem reduced_at (U : Y.Opens) (b E : B)
    (hr : (Ideal.span {b}).radical = Ideal.span {E})
    (h : p ⁻¹ᵁ U = PrimeSpectrum.basicOpen b) (x : Y) (hx : x ∈ p ''ᵁ ⊤) :
    idealAt (R31Realize58.boundary U) x = Ideal.span {og _ x hx (equivOpen p E)} := by
  let Z : TopologicalSpace.Closeds Y := ⟨(U : Set Y)ᶜ,U.isOpen.isClosed_compl⟩
  have he : (Ideal.span {E}).IsRadical := by
    rw [← hr]; exact (Ideal.radical_idem _).le
  have hz : p ⁻¹' (Z : Set Y) = PrimeSpectrum.zeroLocus {E} := by
    have hb : p ⁻¹' (Z : Set Y) = PrimeSpectrum.zeroLocus {b} := by
      change ((p ⁻¹ᵁ U : Set (Sp B)))ᶜ = _
      rw [h]
      ext z
      change ¬ b ∉ z.asIdeal ↔ ({b} : Set B) ⊆ z.asIdeal
      simp
    rw [hb,← PrimeSpectrum.zeroLocus_span,← PrimeSpectrum.zeroLocus_radical,hr,
      PrimeSpectrum.zeroLocus_span]
  have ha := (isAffineOpen_top _).image_of_isOpenImmersion p
  have ht := transport (R31Realize58.boundary U) p _ ha
    (by change _ = p '' Set.univ; rw [Set.image_univ]) (p.preimage_image_eq _).ge
    (equivOpen p E) E (equiv_read p _ E) (R31Plane56.affine_pull Z p E he hz)
  rw [around _ x ⟨_,ha⟩ hx,ht,Ideal.map_span,Set.image_singleton]
end Readoff

variable (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
section Cover
include hc hu in
theorem site_map (hv : v ∈ pivots q u.1.1) (x : Sp ((chart q u.1.1 v).Base α)) :
    let C := chart q u.1.1 v
    ∃ l : Site, validSite q u v l ∧
      let D := patch q u.1.1 l
      ∃ k : Sp (D.RingOn α) ⟶ Sp (C.Base α), IsOpenImmersion k ∧ x ∈ Set.range ⇑k ∧
        ∃ φ : C.Base α →ₐ[K] D.RingOn α, k = Sp.map φ.toRingHom ∧
          φ ∘ C.coord α = D.point α := by
  intro C
  let s : PrimeSpectrum (C.Base α) := x
  obtain ⟨ls,hs,hcov⟩ := full_cover hc hu hv
  have ht : ∃ l ∈ ls, ev α (C.coord α) l.1.1 ∉ s.asIdeal := by
    by_contra! he
    have h' : spanAt α (C.coord α) (ls.map (fun l => l.1.1)) ≤ s.asIdeal := by
      apply Ideal.span_le.mpr
      rintro _ ⟨_,hp,rfl⟩
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
      exact he l hl
    rw [hcov _ _ (C.base_zero α)] at h'
    exact s.isPrime.ne_top (top_unique h')
  obtain ⟨l,hl,hx⟩ := ht
  have h := hs l hl
  let P := localSite q u v l
  let D := patch q u.1.1 l
  obtain ⟨e,_,he⟩ := site_iso hc hu h
  let f := algebraMap (P.Base α) (P.RingOn α)
  let g := e.symm.toAlgHom.toRingHom
  let k := Sp.map g ≫ Sp.map f
  have hg : IsIso (Sp.map g) := (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).isIso_inv
  have hf : IsOpenImmersion (Sp.map f) := IsOpenImmersion.of_isLocalization (P.baseDen α)
  refine ⟨l,h,k,@IsOpenImmersion.comp _ _ _ (Sp.map g) (Sp.map f) (IsOpenImmersion.of_isIso _) hf,?_,?_⟩
  · have hy : s ∈ PrimeSpectrum.basicOpen (P.baseDen α) := by
      have e' : ev α (C.coord α) l.1.1 = P.baseDen α := C.base_eval α _
      rw [e'] at hx
      exact hx
    have hr : Set.range ⇑k = (PrimeSpectrum.basicOpen (P.baseDen α) : Set (PrimeSpectrum (P.Base α))) := by
      unfold k
      rw [← Scheme.Hom.coe_opensRange,Scheme.Hom.opensRange_comp_of_isIso,Scheme.Hom.coe_opensRange]
      exact PrimeSpectrum.localization_away_comap_range _ _
    erw [hr]
    exact hy
  · let φ := e.symm.toAlgHom.comp (Algebra.algHom K (P.Base α) (P.RingOn α))
    refine ⟨φ,?_,?_⟩
    · unfold k Sp.map
      rw [← Spec.map_comp]
      rfl
    · exact (congrArg (fun t => e.symm ∘ t)
        (show f ∘ C.coord α = P.point α from by
          funext i
          change f (P.coord α i) = P.point α i
          by_cases h : i < P.n
          · simp only [PatchData.coord,PatchData.point,h,↓reduceDIte]; rfl
          · simp [PatchData.coord,PatchData.point,h])).trans he
end Cover
end

/-! ## Actual affine opens through each point -/
section
open R31Proj60 HomogeneousLocalization
open R31Plane56.Divisor (og)
open Frames LocalCalculation
attribute [local instance] R31Proj60.scalar
variable (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
  (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)

include hc hu hg hn in
theorem affine_site (ρ : space hu α ⟶ PSpace (Fin (r+3)))
    (hρ : ∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i)
    (T : Torus (baseMap hu α) (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))) (r+2))
    (ht : R31Realize58.Chart T α q.2.2.2.1.1
      (project u.1.1 (embedding hu α) ρ hn (width hu α))) (x : space hu α) :
    let Y := space hu α
    let D := R31Realize58.boundary (T.patch.outside α (graphWord r q.2.2.2.1.1))
    ∃ (v : Pivot) (l : Site), validSite q u v l ∧
      ∃ (V : Y.Opens) (_hx : x ∈ V) (e : A α q u l ≃+* Γ(Y,V)) (h : V ≤ standard hu α v),
        IsAffineOpen V ∧ overK (baseMap hu α) e ∧
        (∀ j, e (pt α q u l j) = Y.presheaf.map (homOfLE h).op (sectionRatio hu α v j)) ∧
        ∀ (y : Y) (hy : y ∈ V), idealAt D y =
          Ideal.span {og V y hy (e (ev α (pt α q u l) (reducedP q l)))} := by
  intro Y D
  obtain ⟨v,hv,hx⟩ := R31Proj60.covers hu α x
  let i : Index q u := ⟨v,hv⟩
  let C := R31Model59.chart q u.1.1 v
  obtain ⟨a,t,ha,ht',_,_⟩ := refinement hc hu hg hn ρ hρ i
  let m := t.hom ≫ (standard hu α i.val).ι
  let s := t.inv ⟨x,hx⟩
  have hmx : m s = x := by
    change (t.inv ≫ t.hom ≫ (standard hu α i.val).ι) ⟨x,hx⟩ = x
    rw [Iso.inv_hom_id_assoc]
    rfl
  obtain ⟨l,hl,k,hi,⟨y,hy⟩,φ,hk,hφ⟩ := site_map hc hu hv s
  let P := patch q u.1.1 l
  let p := k ≫ m
  have hio : IsOpenImmersion p := by unfold p m; infer_instance
  let V := p ''ᵁ ⊤
  have hs : V ≤ standard hu α v := by
    rintro _ ⟨z,_,rfl⟩
    exact (t.hom (k z)).property
  have hp : p y = x := (congrArg m hy).trans hmx
  let g := φ.comp a.symm.toAlgHom
  have he : p = Sp.map g.toRingHom ≫ inclusion hu α i := by
    unfold p m
    rw [ht',hk,← Category.assoc,Sp.map,Sp.map,← Spec.map_comp]
    rfl
  refine ⟨v,l,hl,V,⟨y,trivial,hp⟩,equivOpen p,hs,
    (isAffineOpen_top _).image_of_isOpenImmersion p,equiv_over p ?_,?_,?_⟩
  · rw [he,Category.assoc,baseMap,R31Proj60.inclusion,Proj.awayι_toSpecZero_assoc]
    unfold Sp.map
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext g.commutes))
  · intro j
    have h := (p.preimage_image_eq ⊤).ge
    apply read_inj p (by change _ = p '' Set.univ;rw [Set.image_univ]) h
    rw [equiv_read,read_res]
    suffices hh : ∀ h : ⊤ ≤ p ⁻¹ᵁ standard hu α v,
        R31Model59.read p h (sectionRatio hu α v j) = pt α q u l j from (hh _).symm
    rw [he]
    intro h
    refine (chart_read (grading α hu) (pivotX α q u i) (linear_coord hu α _)
      g.toRingHom h (ratios hu α v j)).trans ?_
    change φ (a.symm (ratios hu α i.val j)) = _
    rw [← ha,Function.comp_apply,AlgEquiv.symm_apply_apply]
    exact congrFun hφ j
  · let W := T.patch.outside α (graphWord r q.2.2.2.1.1)
    let b := R31Recipes58.boundary q v
    have hm : m ⁻¹ᵁ W = PrimeSpectrum.basicOpen (ev α (C.coord α) b) := by
      unfold m
      rw [ht']
      exact pivot_graph hc hu hg hn ρ hρ T ht i a ha
    have hcut : p ⁻¹ᵁ W = PrimeSpectrum.basicOpen (ev α (P.point α) b) := by
      change k ⁻¹ᵁ (m ⁻¹ᵁ W) = _
      have hval : φ (ev α (C.coord α) b) = ev α (P.point α) b :=
        (map_ev _ _ _).trans (congrArg (fun z => ev α z b) hφ)
      rw [hm,hk,← hval]
      rfl
    have hred : (Ideal.span {ev α (P.point α) b}).radical =
        Ideal.span {ev α (P.point α) (reducedP q l)} := by
      rw [reducedP,ev_prod hc]
      exact site_reduced hc hu hl hg hn
    exact reduced_at p W _ _ hred hcut
end

/-! ## Recovery of the normalized column -/
section
open Frames LocalCalculation Ordered R31Proj60
variable (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)

include hc in
theorem back_column {s : R31Recipes58.Spec} (z : ℕ → R)
    (hd : ev α z (divisorP q v) * z (widthQ q s + 1) = 1) :
    let y := R31Model59.row α z (back q s v)
    IsUnit (z (slot q (v.1,0))) ∧
      ∀ j < dimQ q, z (slot q (v.1,j+1)) = z (slot q (v.1,0)) * y j := by
  intro y
  let t := tailY q v
  let a := mulP (fieldQ q) (prodP (fieldQ q) t) (atom (widthQ q s+1))
  have ha : z (slot q (v.1,0)) * ev α z a = 1 := by
    rw [show a = _ from rfl,ev_mul hc,ev_atom,← mul_assoc]
    simpa only [divisorP,ev_prod hc,List.map_cons,List.prod_cons,y0,ev_atom,t] using hd
  refine ⟨IsUnit.of_mul_eq_one _ ha,fun j hj => ?_⟩
  have hj' : j < t.length := by simpa [t,tailY] using hj
  have hy : y j = ev α z a * z (slot q (v.1,j+1)) := by
    change ev α z (getP (t.map (mulP (fieldQ q) a) ++ [_]) j) = _
    rw [getP,List.getElem?_append_left (by simpa using hj'),List.getElem?_map,
      List.getElem?_eq_getElem hj',Option.map_some,Option.getD_some,ev_mul hc]
    simp [t,tailY]
  rw [hy,← mul_assoc,ha,one_mul]

include hc hu in
theorem back_unique {x y w : ℕ → R} (hv : v ∈ pivots q u.1.1)
    (h0 : ∀ i, widthQ q u.1.1 ≤ i → x i = 0)
    (hy : ∀ i, dimQ q + 1 ≤ i → y i = 0) (ht : ev α y (torusEq q) = 0)
    (hm : ∀ j < widthQ q u.1.1, R31Model59.row α y (embedP q u.1.1) j =
      x j * R31Model59.row α y (embedP q u.1.1) (slot q v))
    (hw : ∀ j < widthQ q u.1.1, w j = x j)
    (hd : ev α w (divisorP q v) * w (widthQ q u.1.1 + 1) = 1) :
    y = R31Model59.row α w (back q u.1.1 v) := by
  let s := u.1.1
  let a := R31Model59.row α y (embedP q s)
  have hmatch : Matched α q s v x y := by
    intro j
    by_cases h : j < widthQ q s
    · exact hm j h
    rw [h0 _ (not_lt.mp h),zero_mul,row_over _ _ (by rw [embed_len]; exact not_lt.mp h)]
  have hp : IsUnit (a (slot q v)) := by
    rw [← Ideal.span_singleton_eq_top,Ideal.eq_top_iff_one,← ev_unit α y]
    have hunit : (torusEq q :: embedP q s,unitP) ∈ goalsFor q u := List.mem_append_left _ List.mem_cons_self
    apply task_mem hc hu hunit
    intro p h
    rcases List.mem_cons.mp h with rfl|h
    · rw [ht];exact Ideal.zero_mem _
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem h
    have h' := hmatch j
    rw [show R31Model59.row α y (embedP q s) j = ev α y p by
      simp [R31Model59.row,getP,List.getElem?_eq_getElem hj,he]] at h'
    exact Ideal.mem_span_singleton'.mpr ⟨_,h'.symm⟩
  have hy' : (tor q s v).Holds α y :=
    ⟨hy,fun p h => (List.mem_singleton.mp h).symm ▸ ht,hp⟩
  obtain ⟨_,hu₀,he⟩ := recover_column hc hv hy' hmatch
  let z := R31Model59.row α w (back q s v)
  have hz := back_torus hc s v w hd
  have hsmall (j : ℕ) (hj : j < dimQ q) : y j = z j := by
    have h := (back_column hc w hd).2 j hj
    have hb := (pivot_bounds hv).1
    rw [hw _ (slot_lt (v := (v.1,j+1)) hb (Nat.succ_lt_succ hj)),
      hw _ (slot_lt (v := (v.1,0)) hb (Nat.succ_pos _))] at h
    exact hu₀.mul_left_cancel ((he j hj).symm.trans h)
  change y = z
  funext j
  rcases lt_trichotomy j (dimQ q) with hj | hj | hj
  · exact hsmall _ hj
  · rw [hj]
    have h₁ := (tor_eq hc y).mp ht
    have h₂ := (tor_eq hc z).mp hz.2
    rw [List.map_congr_left (f := z) (g := y) (fun i hi =>
      (hsmall i (List.mem_range.mp hi)).symm)] at h₂
    exact (IsUnit.of_mul_eq_one _ h₁).mul_left_cancel (h₁.trans h₂.symm)
  · exact (hy j hj).trans (hz.1 j hj).symm

section Generic
variable [AlgebraicGeometry.IsIntegral Y] (T : Torus π U n)
open MvPolynomial
theorem read_words [Algebra K (Y.Os (η Y))]
    (H : ∀ k, algebraMap K (Y.Os (η Y)) k =
      gr (generic_torus T) ((base π).app (Opposite.op U) k)) (α : K) :
    ∃ y : ℕ → Y.Os (η Y), (∀ i, n+1 ≤ i → y i = 0) ∧
      ((List.range n).map y).prod * y n = 1 ∧
      ∀ p : Poly, gr (generic_torus T) (T.ρ (p.val α (n+1))) = ev α y p := by
  let f := (gr (generic_torus T)).comp T.ρ
  let y := fun i : ℕ => if h : i < n+1 then f (X ⟨i,h⟩) else 0
  have hy (i : ℕ) (hi : n+1 ≤ i) : y i = 0 := by simp only [y,not_lt.mpr hi,↓reduceDIte]
  refine ⟨y,hy,?_,?_⟩
  · have hh : T.ρ (R31Graph57.rel K n) = 0 := by
      rw [← RingHom.mem_ker,T.kernel]; exact Ideal.subset_span (Set.mem_singleton _)
    have h0 : f (R31Graph57.rel K n) = 0 := by rw [RingHom.comp_apply,hh,map_zero]
    rw [R31Graph57.rel,map_sub,map_prod,map_one,sub_eq_zero] at h0
    have h1 : ((List.range (n+1)).map y).prod = 1 := by
      rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range,
        ← Fin.prod_univ_eq_prod_range]
      simpa only [y,Fin.isLt,↓reduceDIte] using h0
    simpa [List.range_succ] using h1
  · intro p
    have h : f = eval₂Hom (algebraMap K (Y.Os (η Y))) (fun i : Fin (n+1) => y i) := by
      apply ringHom_ext
      · intro k
        rw [eval₂Hom_C,RingHom.comp_apply,tor_base,H]
      · intro i
        rw [eval₂Hom_X']
        simp only [y,Fin.isLt,↓reduceDIte]
    rw [← ev_val y p hy,aeval_def]
    exact DFunLike.congr_fun h _
end Generic
end

/-! ## The Standard witness on the very same scheme -/
section
open Frames LocalCalculation Ordered R31Proj60
variable (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
  (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)

theorem base_germ [AlgebraicGeometry.IsIntegral Y] (π : Y ⟶ Sp K)
    (h : η Y ∈ U) (h' : η Y ∈ V) (k : K) :
    gr h ((base π).app (Opposite.op U) k) = gr h' ((base π).app (Opposite.op V) k) :=
  (Y.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) _ h
    (π.appTop (Sp.global k))).trans
    (Y.presheaf.germ_res_apply (homOfLE (show V ≤ ⊤ from le_top)) _ h'
      (π.appTop (Sp.global k))).symm

section Standard
variable [AlgebraicGeometry.IsIntegral (space hu α)]
  {W Z : (space hu α).Opens} (T : Torus (baseMap hu α) W n)

include hc hu in
theorem normalized_site (hn' : dimQ q = n)
    (hr : RatioData T α (embedding hu α) (embedP q u.1.1))
    (hl : validSite q u v l) {x : space hu α} (hx : x ∈ Z)
    (e : A α q u l ≃+* Γ(space hu α,Z)) (he : overK (baseMap hu α) e)
    (h : Z ≤ standard hu α v) (hz : ∀ j, e (pt α q u l j) =
      (space hu α).presheaf.map (homOfLE h).op (sectionRatio hu α v j)) :
    PullsBack T α q u.1.1 v hx e (pt α q u l) := by
  unfold PullsBack
  intro f algK w hw hd
  let Y := space hu α
  let a := f ∘ pt α q u l
  have hK (k : K) : algebraMap K (Y.Os (η Y)) k =
      gr (generic_torus T) ((base (baseMap hu α)).app (Opposite.op W) k) := by
    change gr (genMem hx) (e (algebraMap K (A α q u l) k)) = _
    rw [he]
    exact base_germ _ _ _ _
  obtain ⟨y,hy,ht,hy'⟩ := read_words T hK α
  have ht' : ev α y (torusEq q) = 0 := (tor_eq hc _).mpr (by rwa [hn'])
  have hy0 (i : ℕ) (hi : dimQ q + 1 ≤ i) : y i = 0 := hy i (by rwa [← hn'])
  have ha0 (i : ℕ) (hi : widthQ q u.1.1 ≤ i) : a i = 0 := by
    exact (congrArg f (((patch q u.1.1 l).generic α).1 i hi)).trans (map_zero f)
  obtain ⟨b,hb,hb'⟩ := hr
  let N := widthQ q u.1.1
  let i : Fin N := ⟨slot q v,slot_lt (pivot_bounds hl.1).1 (pivot_bounds hl.1).2⟩
  have hb₀ (k : Fin N) : b k = getP (embedP q u.1.1) k.val := by
    rw [← hb]
    simp [getP,show k.val < (embedding hu α).n from k.isLt]
    rfl
  have hm (j : ℕ) (hj : j < N) : R31Model59.row α y (embedP q u.1.1) j =
      a j * R31Model59.row α y (embedP q u.1.1) (slot q v) := by
    let k : Fin N := ⟨j,hj⟩
    let r := PSpace.coordinateRatio i k
    let L := W ⊓ (ambient hu) ⁻¹ᵁ r.1
    let c := fun t : Fin N => Y.presheaf.map (homOfLE (show L ≤ W from inf_le_left)).op
      (T.ρ ((b t).val α (n+1)))
    have eq : c i * (ambient hu).appLE r.1 L inf_le_right r.2 = c k := hb' i k
    have h₀ : (ambient (α := α) hu) ⁻¹ᵁ r.1 = standard hu α v := ambient_open hu i
    have hL : η Y ∈ L := ⟨generic_torus T,h₀.ge (h (genMem hx))⟩
    have hs : L ≤ standard hu α v := inf_le_right.trans h₀.le
    have hg : (ambient hu).appLE r.1 L inf_le_right r.2 =
        Y.presheaf.map (homOfLE hs).op (sectionRatio hu α v j) := by
      have eq' : (ambient hu).appLE r.1 (standard hu α v) h₀.ge r.2 =
          sectionRatio hu α v j := ambient_ratio hu i k h₀.ge
      rw [← eq']
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        ((ambient hu).appLE_map h₀.ge (homOfLE hs).op).symm) _
    have hc' (t : Fin N) : gr hL (c t) = R31Model59.row α y (embedP q u.1.1) t.val := by
      rw [R31Model59.row,← hb₀,← hy']
      exact Y.presheaf.germ_res_apply _ _ hL _
    have hr' : gr hL ((ambient hu).appLE r.1 L inf_le_right r.2) = a j := by
      rw [hg]
      change _ = gr (genMem hx) (e (pt α q u l j))
      rw [hz]
      exact (Y.presheaf.germ_res_apply _ _ hL _).trans
        (Y.presheaf.germ_res_apply _ _ (genMem hx) _).symm
    have heq := congrArg (gr hL) eq
    rw [map_mul,hc',hr',hc',mul_comm] at heq
    exact heq.symm
  have eq := back_unique hc hu hl.1 ha0 hy0 ht' hm hw hd
  exact fun p => (hy' p).trans (congrArg (fun z => ev α z p) eq)

include hc hu hg hn in
theorem standard_on (ρ : space hu α ⟶ PSpace (Fin (r+3)))
    (hρ : ∀ i : Index q u, inclusion hu α i ≫ ρ = onColumn hu hn α i)
    (T : Torus (baseMap hu α) (ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))) (r+2))
    (hr : RatioData T α (embedding hu α) (embedP q u.1.1))
    (ht : R31Realize58.Chart T α q.2.2.2.1.1
      (project u.1.1 (embedding hu α) ρ hn (width hu α))) :
    let D := R31Realize58.boundary (T.patch.outside α (graphWord r q.2.2.2.1.1))
    ∃ S : Standard T α q u D, ∀ x,
      IsAffineOpen (S.V x) ∧ overK (baseMap hu α) (S.chart x) := by
  intro D
  choose v l hv V hx e h ha he hz hd using affine_site hc hu hg hn ρ hρ T ht
  exact ⟨⟨v,l,hv,V,hx,e,fun x =>
    normalized_site hc hu T hn hr (hv x) (hx x) (e x) (he x) (h x) (hz x),hd⟩,
    fun x => ⟨ha x,he x⟩⟩
end Standard
end

/-! ## Sectionwise comparison and restriction -/
section
open Frames LocalCalculation
section Sections
variable (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)
    (e : A α q u l ≃+* Γ(Y,U)) (ha : IsAffineOpen U) (he : overK π e)

include hc hu hl in
theorem lift_site :
    ∃ z : ℕ → A α q u l, (∀ j < widthQ q u.1.1, z j = pt α q u l j) ∧
      (∀ p ∈ siteI q u.1.1 v l, ev α z p = 0) := by
  have h := (patch q u.1.1 l).generic α
  obtain ⟨z,hz,_,_,hi⟩ := site_coords hc hu hl h.2.2
  exact ⟨z,hz,hi h.2.1⟩

include hc hu hl hg hn ha he in
theorem verified_sections {z : ℕ → A α q u l}
    (hz : ∀ j < widthQ q u.1.1, z j = pt α q u l j)
    (hi : ∀ p ∈ siteI q u.1.1 v l, ev α z p = 0) (h : V ≤ U) :
    letI := alg π V
    let x := onOpen π e he h ∘ z
    let p := coordMap π x q l
    let B := array α x q l (frameRows q u.1.1 l)
    ∃ b : Module.Basis (Fin (dimQ q)) Γ(Y,V) Γ(Q π,V),
      (∀ j, b j = diff π V (onOpen π e he h (par α q u l j))) ∧
      (∀ i, p (B (.inl i)) = 0) ∧ (∀ j, p (B (.inr j)) = b j) ∧
      ∃ hB : IsUnit B.det,
      (inc B hB).ker = ⊥ ∧ (inc B hB).range = p.ker ∧ p.range = ⊤ ∧
      ∃ E : ((Ix q l → Γ(Y,V)) ⧸ (inc B hB).range) ≃ₗ[Γ(Y,V)] Γ(Q π,V),
        (∀ a, E (Submodule.Quotient.mk a) = p a) ∧
        ∀ j, E.symm (b j) = Submodule.Quotient.mk (B (.inr j)) := by
  let := alg π V
  let f := onOpen π e he h
  let x := f ∘ z
  obtain ⟨b,hb⟩ := parameters_basis hc hu hl hg hn e ha he h
  have hs : ∀ p ∈ siteI q u.1.1 v l, ev α x p = 0 := by
    intro p hp
    rw [show x = _ from rfl,← map_ev,hi _ hp,map_zero]
  have hw (j : Fin (dimQ q)) : b j = diff π V (ev α x (getP (ordered l) j.val)) := by
    have hj : j.val < (ordered l).length := by rw [R31Proj60.ordered_length hl];exact j.isLt
    have hj' : getP (ordered l) j.val ∈ ordered l := by
      rw [getP,List.getElem?_eq_getElem hj,Option.getD_some]; exact List.getElem_mem _
    have hp : getP (ordered l) j.val ∈ l.1.1 :: equations l := by
      rw [equations,List.append_assoc]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ hj')
    rw [hb,par,show x = _ from rfl,← map_ev,ev_bound ((site_shape hl).2 _ hp) hz]
  obtain ⟨h₁,h₂⟩ := frame_exact hc hu hl π V b x hs hw
  have hd := (Conormal.encoded hc hu hl x hs).2.2.1
  obtain ⟨_,hk,hr,_,hs'⟩ := Conormal.split _ hd _ b h₁ h₂
  exact ⟨b,hb,h₁,h₂,hd,hk,hr,hs',quotient_map _ hd _ b h₁ h₂⟩

theorem coord_res (π : Y ⟶ Sp K) (z : ℕ → Γ(Y,V)) (q : Request) (l : Site)
    (k : W ⟶ V) (a : Ix q l → Γ(Y,V)) :
    (Q π).presheaf.map k.op (coordMap π z q l a) =
      coordMap π (Y.presheaf.map k.op ∘ z) q l (res k a) := by
  change (Q π).presheaf.map k.op (∑ i, a i • diff π V (z (pos i))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.Modules.map_smul]
  exact congrArg (fun t => res k a i • t) ((d π).d_map k.op (z (pos i))).symm

/-- Naturality in both directions on quotient representatives. In particular
    the right side depends only on the class of a. -/
theorem quotient_res (π : Y ⟶ Sp K) (z : ℕ → Γ(Y,V)) (q : Request) (l : Site)
    (k : W ⟶ V) (L : Submodule Γ(Y,V) (Ix q l → Γ(Y,V)))
    (L' : Submodule Γ(Y,W) (Ix q l → Γ(Y,W)))
    (E : ((Ix q l → Γ(Y,V)) ⧸ L) ≃ₗ[Γ(Y,V)] Γ(Q π,V))
    (E' : ((Ix q l → Γ(Y,W)) ⧸ L') ≃ₗ[Γ(Y,W)] Γ(Q π,W))
    (he : ∀ a, E (Submodule.Quotient.mk a) = coordMap π z q l a)
    (he' : ∀ a, E' (Submodule.Quotient.mk a) =
      coordMap π (Y.presheaf.map k.op ∘ z) q l a)
    (a : Ix q l → Γ(Y,V)) :
    E'.symm ((Q π).presheaf.map k.op (E (Submodule.Quotient.mk a))) =
      Submodule.Quotient.mk (res k a) := by
  rw [LinearEquiv.symm_apply_eq,he,he',coord_res]

theorem basis_res {B : Type} [CommRing B] [Algebra K B] (e' : B ≃+* Γ(Y,U))
    (h' : overK π e') (h : V ≤ U) (k : W ⟶ V) (a : B) :
    (Q π).presheaf.map k.op (diff π V (onOpen π e' h' h a)) =
      diff π W (onOpen π e' h' (k.le.trans h) a) :=
  ((d π).d_map k.op _).symm.trans (congrArg (diff π W)
    (ConcreteCategory.congr_hom (Y.presheaf.map_comp (homOfLE h).op k.op) (e' a)).symm)
end Sections
end

/-! ## Transport of the differential rows to the generic point -/
section
open Frames LocalCalculation
section Germ
variable {B M ι : Type} [CommRing B] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (f : R →+* B)

def push (m : M) : ι → B := fun i => f (b.equivFun m i)

theorem det_push (x : ι → M) :
    f (b.det x) = (Pi.basisFun B ι).det (fun i => push b f (x i)) := by
  rw [Module.Basis.det_apply,Module.Basis.det_apply,f.map_det]
  apply congrArg Matrix.det
  ext i j
  rw [Module.Basis.toMatrix_apply,Pi.basisFun_repr]
  rfl

omit [DecidableEq ι] in
theorem push_smul (c : R) (x : M) :
    push b f (c • x) = f c • push b f x := by
  funext i
  simp [push]

omit [DecidableEq ι] in
theorem push_sub (x y : M) :
    push b f (x-y) = push b f x - push b f y := by
  funext i
  simp [push]

theorem push_basis (i : ι) : push b f (b i) = Pi.basisFun B ι i := by
  funext j
  simp [push,Pi.basisFun_apply,Pi.single_apply,apply_ite f,eq_comm]

omit [DecidableEq ι] in
theorem push_zero : push b f 0 = 0 := by ext; simp [push]

theorem clean_deriv {p : Poly} {m : ℕ} (hp : clean m p = true) (i : ℕ) :
    clean m (partialP i p) = true := by
  simp [clean,below] at hp
  simp [clean,below]
  intro a c h
  obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp h
  obtain ⟨k,hk,he⟩ := List.mem_map.mp hh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have h' := hp t.1 t.2 ht
  rw [cut_eq (List.mem_range.mp (List.mem_filter.mp hk).1)]
  exact ⟨fun j hj => h'.1 _ (List.mem_of_mem_eraseIdx hj),h'.2⟩

variable [Algebra K B] (g : R →ₐ[K] B)
    (D : R →+ M) (hc' : ∀ k, D (algebraMap K R k) = 0)
    (hm : ∀ a c, D (a*c) = a • D c + c • D a)
    {x : ℕ → R} {w : ℕ → B}
    (hl : validSite q u v l) (hw : ∀ j < widthQ q u.1.1, w j = g (x j))

def ambientMap (q : Request) (l : Site) (x : ℕ → R) :
    (Ix q l → B) →ₗ[B] (ι → B) :=
  combine fun i : Ix q l => push b g.toRingHom (D (x (pos i)))

abbrev grad (α : K) (w : ℕ → B) (q : Request) (l : Site) (p : Poly) (i : Ix q l) :=
  ev α w (partialP (pos i) p)

include hc' hm hl hw in
omit [DecidableEq ι] in
theorem push_grad (p : Poly) (hp : clean (widthQ q u.1.1) p = true) :
    ambientMap b g D q l x (grad α w q l p) = push b g.toRingHom (D (ev α x p)) := by
  rw [chain b D hc' hm x p hp,← Equiv.sum_comp (both (LocalCalculation.lengths hl).1)]
  change (∑ i : Ix q l, grad α w q l p i • push b g.toRingHom (D (x (pos i)))) =
    push b g.toRingHom (∑ i : Ix q l, ev α x (partialP (pos i) p) • D (x (pos i)))
  funext j
  simp only [push,Pi.smul_apply,smul_eq_mul,map_sum,Finset.sum_apply,map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [grad,ev_bound (clean_deriv hp _) (y := g ∘ x) hw,← map_ev,map_mul]
  rfl

include hl in
theorem frame_entry (w : ℕ → B) (i : Ix q l) :
    array α w q l (frameRows q u.1.1 l) i =
      grad α w q l (getP (equations l) (pos i)) := by
  have hi : pos i < (equations l).length := by
    rw [(site_shape hl).1]; exact (both (LocalCalculation.lengths hl).1 i).isLt
  funext j
  have hj : pos j < widthQ q u.1.1 := (both (LocalCalculation.lengths hl).1 j).isLt
  change R31Model59.row α w (((equations l).map (jac (widthQ q u.1.1)))[pos i]?.getD [])
    (pos j) = ev α w (partialP (pos j) (getP (equations l) (pos i)))
  simp [R31Model59.row,getP,jac,hi,hj]

include hc' hm hl hw in
omit [DecidableEq ι] in
theorem push_frame (i : Ix q l) :
    ambientMap b g D q l x (array α w q l (frameRows q u.1.1 l) i) =
      push b g.toRingHom (D (ev α x (getP (equations l) (pos i)))) := by
  have hi : pos i < (equations l).length := by
    rw [(site_shape hl).1];exact (both (LocalCalculation.lengths hl).1 i).isLt
  rw [frame_entry hl]
  apply push_grad b g D hc' hm hl hw
  apply (site_shape hl).2
  exact List.mem_cons_of_mem _ (by simp [getP,hi])

abbrev Y₀ (q : Request) (v : Pivot) := slot q (v.1,0)
abbrev Yj (q : Request) (v : Pivot) (j : Fin (dimQ q)) := slot q (v.1,j.val+1)

variable (hc : Isolates (fieldQ q) (σ α))

include hc hl in
theorem pull_entry (w : ℕ → B) (j : Fin (dimQ q)) :
    array α w q l (pullRows q u.1.1 v l) (.inr j) =
      w (Y₀ q v) • grad α w q l (atom (Yj q v j)) -
        w (Yj q v j) • grad α w q l (atom (Y₀ q v)) := by
  funext k
  have hk : pos k < widthQ q u.1.1 := (both (LocalCalculation.lengths hl).1 k).isLt
  have h₁ : (finSumFinEquiv k).val < widthQ q u.1.1 := hk
  simp [array,pullRows,R31Model59.row,getP,
    tailY,logRow,grad,pos,h₁,y0,ev_sub,ev_mul hc,Y₀,Yj]

include hc hc' hm hl hw in
omit [DecidableEq ι] in
theorem push_pull (j : Fin (dimQ q)) :
    ambientMap b g D q l x (array α w q l (pullRows q u.1.1 v l) (.inr j)) =
      push b g.toRingHom (x (Y₀ q v) • D (x (Yj q v j)) -
        x (Yj q v j) • D (x (Y₀ q v))) := by
  have hb := (pivot_bounds hl.1).1
  have h₀ : Y₀ q v < widthQ q u.1.1 := slot_lt (v := (v.1,0)) hb (Nat.succ_pos _)
  have hj : Yj q v j < widthQ q u.1.1 :=
    slot_lt (v := (v.1,j.val+1)) hb (Nat.succ_lt_succ j.isLt)
  have cleanA (k : ℕ) (hk : k < widthQ q u.1.1) :
      clean (widthQ q u.1.1) (atom k) = true := by simp [clean,atom,below,cleanC,same,hk]
  rw [pull_entry hl hc,map_sub,map_smul,map_smul,push_grad b g D hc' hm hl hw _ (cleanA _ hj),
    push_grad b g D hc' hm hl hw _ (cleanA _ h₀),ev_atom,ev_atom,push_sub,push_smul,
    push_smul,hw _ h₀,hw _ hj]
  rfl
end Germ
end

/-! ## Selected generating entries and common multipliers -/
section
open Frames Ordered LocalCalculation
variable [AlgebraicGeometry.IsIntegral Y] {T : Torus π U n}
  {m : ℕ} {F : Fin m → Y.Os (η Y)} {x : Y}

/-- Move a generating entry to the position actually chosen by the consumer. -/
theorem select_chart (H : Covered F) (hx : x ∈ V) (a : Fin m → Γ(Y,V))
    (c : Y.Os (η Y)) (hc : IsUnit c)
    (he : ∀ j, gr (genMem hx) (a j) = c * F j)
    (hi : ∃ i, IsUnit (Y.germOs V x hx (a i))) :
    ∃ B : Frames.Chart F (index H x), x ∈ B.U ∧ B.c.val = c := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨W,hw,hs,hu⟩ := shrink _ x hx hi
  let B : Frames.Chart F i :=
    ⟨W,genMem hw,fun j => Y.presheaf.map (homOfLE hs).op (a j),hu,hc.unit,by
      intro j
      exact (Y.presheaf.germ_res_apply (homOfLE hs) (η Y) (genMem hw) (a j)).trans (he j)⟩
  let C := atPoint H x
  let j := index H x
  have hunit : IsUnit (Y.germOs W x hw (B.a j)) := by
    have h₁ := B.unit.map (Y.germOs W x hw)
    have h₂ := C.unit.map (Y.germOs C.U x (at_mem H x))
    have h₃ := h₁.mul h₂
    rw [Frames.compare B C x hw (at_mem H x) i (index H x)] at h₃
    exact (IsUnit.mul_iff.mp h₃).1
  obtain ⟨L,hL,k,hk⟩ := shrink _ x hw hunit
  exact ⟨⟨L,genMem hL,fun t => Y.presheaf.map (homOfLE k).op (B.a t),hk,B.c,
    fun t => (Y.presheaf.germ_res_apply (homOfLE k) (η Y) (genMem hL) (B.a t)).trans
      (B.eqn t)⟩,hL,rfl⟩

variable {B : Type} [CommRing B] [Algebra K B]
theorem positive_choice [Algebra K (Y.Os (η Y))] [IsLocalRing (Y.Os (η Y))]
    (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) (hx : x ∈ V) (e : B ≃+* Γ(Y,V))
    (f : B →ₐ[K] Y.Os (η Y)) (hf : ∀ a, f a = fieldMap hx e a)
    {z : ℕ → B} {w : ℕ → Y.Os (η Y)}
    (hz : ∀ p ∈ siteI q u.1.1 v l, ev α z p = 0)
    (hw : ∀ i < widthQ q u.1.1 + 1, w i = f (z i))
    (hd : ev α w (divisorP q v) * w (widthQ q u.1.1 + 1) = 1)
    (he : IsUnit (ev α w (reducedP q l)))
    (ht : ∀ p : Poly, gr (generic_torus T) (T.ρ (p.val α (n+1))) =
      ev α (R31Model59.row α w (back q u.1.1 v)) p) :
    ∀ H : Covered (generic T α (positives q u.1.1)),
      ∃ P : Frames.Chart (generic T α (positives q u.1.1)) (index H x), x ∈ P.U ∧
        ∀ i < (positives q u.1.1).length, R31Model59.row α w l.2.2 i =
          P.c.val * R31Model59.row α (R31Model59.row α w (back q u.1.1 v)) (positives q u.1.1) i := by
  intro H
  let ps := positives q u.1.1
  obtain ⟨c,hu',hs⟩ := positive_scale hc hu hl (mapped_site hc hu hl f hz hw) hd he
  suffices h : ∃ P : Frames.Chart (generic T α ps) (index H x), x ∈ P.U ∧ P.c.val = c by
    obtain ⟨P,hP,hc'⟩ := h
    exact ⟨P,hP,by rw [hc'];exact hs⟩
  apply select_chart H hx (fun i : Fin ps.length => e (R31Model59.row α z l.2.2 i)) c hu'
  · intro j
    have hj : j.val < l.2.2.length := by rw [(lengths hl).2.2.1];exact j.isLt
    have hp : getP l.2.2 j ∈ l.2.2 := by simp [getP,hj]
    change fieldMap hx e _ = c * gr _ (T.ρ ((ps.get j).val α (n+1)))
    rw [← hf,R31Model59.row,map_ev,Function.comp_def,← ev_bound ((lengths hl).2.2.2 _ hp) hw,ht]
    have hh := hs j j.isLt
    simpa only [ps,R31Model59.row,getP,List.get_eq_getElem,List.getElem?_eq_getElem j.isLt,
      Option.getD_some] using hh
  · let loc : IsLocalRing (Y.Os x) := inferInstanceAs (IsLocalRing (Y.presheaf.stalk x))
    obtain ⟨p,hp,he'⟩ := unit_of_span ((Y.germOs V x hx).comp e.toRingHom)
      (site_tests hc hu hl z hz).2.1
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
    have hi' : i < ps.length := by rwa [← show l.2.2.length = ps.length from (lengths hl).2.2.1]
    refine ⟨⟨i,hi'⟩,?_⟩
    dsimp only [R31Model59.row,getP]
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact he'

omit [Algebra K B] in
theorem negative_choice [Algebra K (Y.Os (η Y))] (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) (hl : validSite q u v l)
    (hx : x ∈ V) (e : B ≃+* Γ(Y,V)) {z : ℕ → B} {w : ℕ → Y.Os (η Y)}
    (hw : ∀ i < widthQ q u.1.1 + 1, w i = fieldMap hx e (z i))
    (hw' : ∀ p ∈ siteI q u.1.1 v l, ev α w p = 0)
    (hd : ev α w (divisorP q v) * w (widthQ q u.1.1 + 1) = 1)
    (ht : ∀ p : Poly, gr (generic_torus T) (T.ρ (p.val α (n+1))) =
      ev α (R31Model59.row α w (back q u.1.1 v)) p) :
    ∀ H : Covered (generic T α (negatives q u.1.1)),
      ∃ N : Frames.Chart (generic T α (negatives q u.1.1)) (index H x), x ∈ N.U ∧
        N.c.val * R31Model59.row α (R31Model59.row α w (back q u.1.1 v)) (embedP q u.1.1)
          (slot q v) ^ u.1.1.2.2 = 1 := by
  intro H
  let s := u.1.1
  let y := R31Model59.row α w (back q s v)
  let pv := R31Model59.row α y (embedP q s) (slot q v)
  obtain ⟨hb,hi⟩ := pivot_bounds hl.1
  have hk := slot_lt hb hi
  obtain ⟨hp,_,hm⟩ := generic_pivot hc hu hl hw' hd
  change IsUnit pv at hp
  let a := fun j => e (z j)
  have ha (j : ℕ) (hj : j < widthQ q s) :
      ev α y (getP (embedP q s) j) = gr (genMem hx) (a j) * pv := by
    exact (hm j hj).trans (congrArg (· * pv) (hw j (Nat.lt_succ_of_lt hj)))
  let ps := negatives q s
  let words := Nat.repeat (nextWords (widthQ q s)) s.2.2 [[]]
  let term := fun b : Words => prodP (fieldQ q) (b.map (getP (embedP q s)))
  have ex (j : Fin ps.length) : ∃ b ∈ words, term b = ps.get j :=
    List.mem_map.mp (ps.get_mem j)
  choose b hb' he using ex
  let loc := fun j => ((b j).map a).prod
  have formula (j : Fin ps.length) :
      generic T α ps j = gr (genMem hx) (loc j) * pv ^ s.2.2 := by
    change gr _ (T.ρ ((ps.get j).val α (n+1))) = _
    rw [ht,← he j]
    change ev α y (term (b j)) = _
    obtain ⟨hl',hi'⟩ := word (hb' j)
    rw [show term (b j) = _ from rfl,ev_prod hc,List.map_map]
    have hh : (b j).map (ev α y ∘ getP (embedP q s)) =
        (b j).map (fun i => gr (genMem hx) (a i) * pv) :=
      List.map_congr_left fun i h => ha i (hi' i h)
    rw [hh,List.prod_map_mul,List.map_const',List.prod_replicate,hl']
    simp only [loc,map_list_prod,List.map_map,Function.comp_def]
  have hpow := hp.pow s.2.2
  suffices h : ∃ N : Frames.Chart (generic T α ps) (index H x), x ∈ N.U ∧
      N.c.val = ↑hpow.unit⁻¹ by
    obtain ⟨N,hN,hc'⟩ := h
    exact ⟨N,hN,by rw [hc'];exact hpow.val_inv_mul⟩
  apply select_chart H hx loc (↑hpow.unit⁻¹) (Units.isUnit _)
  · intro j
    rw [formula j,mul_left_comm,hpow.val_inv_mul,mul_one]
  · have hm' : term (List.replicate s.2.2 (slot q v)) ∈ ps :=
      List.mem_map.mpr ⟨_,R31Packet59.repeated hk _,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm'
    have heq : loc j = 1 := by
      apply germ_injective_of_isIntegral Y (η Y) (genMem hx)
      apply hpow.mul_right_cancel
      change gr _ (loc j) * pv ^ s.2.2 = gr _ 1 * pv ^ s.2.2
      rw [← formula,map_one,one_mul]
      change gr _ (T.ρ ((ps.get j).val α (n+1))) = _
      rw [hj,ht]
      change ev α y (prodP _ _) = _
      rw [ev_prod hc,List.map_replicate,List.map_replicate,List.prod_replicate]
      rfl
    exact ⟨j,by rw [heq,map_one];exact isUnit_one⟩
end

/-! ## Homogenization and logarithmic forms -/
section
open Frames Ordered LocalCalculation
variable (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)

include hc in
theorem tail_product (w : ℕ → R) :
    (∏ j : Fin (dimQ q), w (Yj q v j)) = ev α w (prodP (fieldQ q) (tailY q v)) := by
  rw [ev_prod hc,tailY,List.map_map]
  simp only [Function.comp_def,ev_atom,Yj]
  rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range,
    ← Fin.prod_univ_eq_prod_range]

include hc hg hn in
theorem graph_eval (s : R31Recipes58.Spec) (w : ℕ → R)
    (hd : ev α w (divisorP q v) * w (widthQ q s+1) = 1) :
    ev α w (graphHom q v) = ev α w (y0 q v) ^ degreeP (graphP q) *
      ev α (R31Model59.row α w (back q s v)) (graphP q) := by
  let y := R31Model59.row α w (back q s v)
  let a := w (Y₀ q v)
  have hm (c : R) (t : List R) : c*t.sum = (t.map (c * ·)).sum := by
    induction t with
    | nil => simp
    | cons _ _ ih => simp [mul_add,ih]
  rw [y0,ev_atom,graphHom,ev,ev,hm,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hprod : t.1.map (fun j => w (slot q (v.1,j+1))) = t.1.map (fun j => a * y j) := by
    apply List.map_congr_left
    intro i hi
    have hh : i+1 ∈ colWord q t.1 :=
      List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have h := col_bound hn hg t ht _ hh
    exact (back_column hc w hd).2 i (by omega)
  simp only [Function.comp_apply,List.map_append,List.map_replicate,List.map_map,
    List.prod_append,List.prod_replicate,Function.comp_def]
  rw [hprod,List.prod_map_mul,List.map_const',List.prod_replicate]
  change _ * (a ^ (degreeP (graphP q)-t.1.length) * (a^t.1.length * _)) = a ^ _ * _
  rw [← mul_assoc (a ^ _),← pow_add,Nat.sub_add_cancel (degree_ge _ _ ht)]
  ring

section Log
open MvPolynomial
variable (T : Torus π U n)
def Xtor (T : Torus π U n) (j : Fin n) := T.ρ (X j.castSucc)
theorem Xunit (j : Fin n) : IsUnit (Xtor T j) := by
  have hh : T.ρ (R31Graph57.rel K n) = 0 := by
    rw [← RingHom.mem_ker,T.kernel]; exact Ideal.subset_span (Set.mem_singleton _)
  rw [R31Graph57.rel,map_sub,map_prod,map_one,sub_eq_zero] at hh
  apply isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun i => T.ρ (X i))
    (Finset.mem_univ j.castSucc))
  rw [hh]; exact isUnit_one

theorem Xatom (α : K) (j : Fin n) : T.ρ ((atom j.val).val α (n+1)) = Xtor T j := by
  have he : (atom j.val).val α (n+1) = X j.castSucc := by
    simp [Poly.val,OAI.NumberTheory.Transcendence.Effective.decodePoly,atom,Coeff.eval]
    rfl
  exact congrArg T.ρ he

def omega (j : Fin n) : Γ(Q π,U) := (↑(Xunit T j).unit⁻¹ : Γ(Y,U)) • diff π U (Xtor T j)

theorem dlog (h : V ≤ U) (j : Fin n) :
    diff π V (Y.presheaf.map (homOfLE h).op (Xtor T j)) =
      Y.presheaf.map (homOfLE h).op (Xtor T j) •
        (Q π).presheaf.map (homOfLE h).op (omega T j) := by
  have h₀ : Xtor T j • omega T j = diff π U (Xtor T j) := by
    rw [omega,smul_smul,(Xunit T j).mul_val_inv,one_smul]
  exact ((d π).d_map (homOfLE h).op (Xtor T j)).trans
    ((congrArg ((Q π).presheaf.map (homOfLE h).op) h₀.symm).trans
      (Scheme.Modules.map_smul _ _ _ _))
end Log
end

/-! ## The determinant comparison at the generic point -/
section
open Frames Ordered LocalCalculation
variable [AlgebraicGeometry.IsIntegral Y] {T : Torus π U (dimQ q)}
  (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
  (hl : validSite q u v l) (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)

abbrev graph (T : Torus π U (dimQ q)) (α : K) :=
  gr (generic_torus T) (T.ρ ((graphP q).val α (dimQ q+1)))

include hc hu hl hg hn in
theorem at_generic [Algebra K (Y.Os (η Y))]
    (T : Torus π U (dimQ q)) (hv : η Y ∈ V) (h : V ≤ U)
    (g : letI := alg π V; Γ(Y,V) →ₐ[K] Y.Os (η Y))
    (hgr : ∀ a, g a = gr hv a)
    (b : Module.Basis (Fin (dimQ q)) Γ(Y,V) Γ(Q π,V))
    (x : ℕ → Γ(Y,V)) (w : ℕ → Y.Os (η Y))
    (hw : ∀ j < widthQ q u.1.1, w j = g (x j))
    (hf : letI := alg π V; ∀ i, coordMap π x q l
      (array α x q l (frameRows q u.1.1 l) (.inl i)) = 0)
    (hb : letI := alg π V; ∀ j, coordMap π x q l
      (array α x q l (frameRows q u.1.1 l) (.inr j)) = b j)
    (hz : ∀ p ∈ siteI q u.1.1 v l, ev α w p = 0)
    (hd : ev α w (divisorP q v) * w (widthQ q u.1.1+1) = 1)
    (he : IsUnit (ev α w (reducedP q l)))
    (ht : ∀ p : Poly, gr (generic_torus T) (T.ρ (p.val α (dimQ q+1))) =
      ev α (R31Model59.row α w (back q u.1.1 v)) p)
    (i : Fin (positives q u.1.1).length) (c t : Y.Os (η Y))
    (ha : IsUnit (R31Model59.row α w l.2.2 i))
    (hp : R31Model59.row α w l.2.2 i = c * R31Model59.row α
      (R31Model59.row α w (back q u.1.1 v)) (positives q u.1.1) i)
    (hneg : t * R31Model59.row α (R31Model59.row α w (back q u.1.1 v))
      (embedP q u.1.1) (slot q v) ^ u.1.1.2.2 = 1) :
    ev α w (reducedP q l) *
      gr hv (b.det (fun j => (Q π).presheaf.map (homOfLE h).op (omega T j))) *
      t = graph T α * c := by
  let := alg π V
  let D := diff π V
  have hc' (k : K) : D (algebraMap K Γ(Y,V) k) = 0 :=
    (toBase π (d π)).d_app (X := Opposite.op V) k
  have hm (a c : Γ(Y,V)) : D (a*c) = a • D c + c • D a := (d π).d_mul _ _
  have hG : ev α w (graphHom q v) =
      ev α w (y0 q v) ^ degreeP (graphP q) * graph T α := by
    rw [graph,ht,graph_eval hc hg hn u.1.1 w hd]
  let ω := fun j => (Q π).presheaf.map (homOfLE h).op (omega T j)
  let p := ambientMap b g D q l x
  have hD : gr hv (b.det ω) = (Pi.basisFun (Y.Os (η Y)) (Fin (dimQ q))).det
      (fun j => push b g.toRingHom (ω j)) :=
    (hgr _).symm.trans (det_push b g.toRingHom ω)
  rw [hD]
  refine LocalLog.from_rows hc hu hl w hz hd he _ _ p (fun j => w (Yj q v j)) (graph T α) c t
    (tail_product hc w) hG i.isLt ?_ ?_ ?_ ha hp hneg
  · intro i
    have h₁ := hf i
    rw [frame_image hl π V b] at h₁
    rw [show p = _ from rfl,push_frame b g D hc' hm hl hw]
    unfold D
    rw [h₁,push_zero]
  · intro j
    have h₁ := hb j
    rw [frame_image hl π V b] at h₁
    rw [show p = _ from rfl,push_frame b g D hc' hm hl hw]
    unfold D
    rw [h₁,push_basis]
  · intro j
    have h₀ : Y₀ q v < widthQ q u.1.1 :=
      slot_lt (v := (v.1,0)) (pivot_bounds hl.1).1 (Nat.succ_pos _)
    have hj : Yj q v j < widthQ q u.1.1 :=
      slot_lt (v := (v.1,j.val+1)) (pivot_bounds hl.1).1 (Nat.succ_lt_succ j.isLt)
    let a := Y.presheaf.map (homOfLE h).op (Xtor T j)
    have hy : x (Yj q v j) = x (Y₀ q v) * a := by
      apply germ_injective_of_isIntegral Y (η Y) hv
      change gr hv (x (Yj q v j)) = gr hv (x (Y₀ q v) * a)
      have heq : gr hv a = R31Model59.row α w (back q u.1.1 v) j := by
        unfold a
        rw [← Xatom T α j]
        exact (Y.presheaf.germ_res_apply _ _ hv _).trans
          ((ht (atom j.val)).trans (ev_atom _ _ _))
      rw [map_mul,heq,← hgr,← hgr,← hw _ hj,← hw _ h₀]
      exact (back_column hc w hd).2 j j.isLt
    have hr := Conormal.log_row D hm _ _ _ (ω j) hy (dlog T h j)
    rw [show p = _ from rfl,push_pull b g D hc' hm hl hw hc,hr,push_smul,map_mul,
      y0,ev_atom]
    change (g (x (Y₀ q v)) * g (x (Yj q v j))) • _ =
      (w (Y₀ q v) * w (Yj q v j)) • _
    rw [hw _ h₀,hw _ hj]
end

/-! ## One choice for both tuples and all restrictions -/
section
open Frames Ordered LocalCalculation
variable [AlgebraicGeometry.IsIntegral Y] [CharZero K] {T : Torus π U (dimQ q)}
  (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
  (hl : validSite q u v l) (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)

include hc hu hl hg hn in
theorem simultaneous {x : Y} (hx : x ∈ V)
    (e : A α q u l ≃+* Γ(Y,V)) (haff : IsAffineOpen V) (hK : overK π e)
    (ht : PullsBack T α q u.1.1 v hx e (pt α q u l))
    (P : Covered (generic T α (positives q u.1.1)))
    (N : Covered (generic T α (negatives q u.1.1))) :
    IsUnit (graph T α) ∧
    ∃ (p : Frames.Chart (generic T α (positives q u.1.1)) (index P x))
      (t : Frames.Chart (generic T α (negatives q u.1.1)) (index N x)),
    x ∈ p.U ∧ x ∈ t.U ∧
    ∀ (W : Y.Opens) (h : W ≤ V) (hU : W ≤ U) (hv : η Y ∈ W)
      (b : Module.Basis (Fin (dimQ q)) Γ(Y,W) Γ(Q π,W)),
      (∀ j, b j = diff π W (onOpen π e hK h (par α q u l j))) →
      gr (h hv) (e (ev α (pt α q u l) (reducedP q l))) *
        gr hv (b.det (fun j => (Q π).presheaf.map (homOfLE hU).op (omega T j))) *
        t.c.val = (graph T α) * p.c.val := by
  let s := u.1.1
  let D := patch q s l
  let a := D.point α
  let m := widthQ q s
  let _alg : Algebra K (Y.Os (η Y)) := ((fieldMap hx e).comp (algebraMap K (D.RingOn α))).toAlgebra
  let loc : IsLocalRing (Y.Os (η Y)) := inferInstanceAs (IsLocalRing (Y.presheaf.stalk (η Y)))
  let f : D.RingOn α →ₐ[K] Y.Os (η Y) := ⟨fieldMap hx e,fun _ => rfl⟩
  have ha := D.generic α
  obtain ⟨z,hz,_,_,hz'⟩ := site_coords hc hu hl ha.2.2
  have hi := hz' ha.2.1
  obtain ⟨hE,hD⟩ := site_regular hc hu hl
  have hD' : IsUnit (f (ev α a (divisorP q v))) := fieldUnit hx e hD
  obtain ⟨b,hb⟩ := hD'.exists_right_inv
  let w := Function.update (f ∘ z) (m+1) b
  have hw (i : ℕ) (h : i < m+1) : w i = f (z i) := Function.update_of_ne h.ne _ _
  have hw' (i : ℕ) (h : i < m) : w i = f (a i) :=
    (hw _ (Nat.lt_succ_of_lt h)).trans (congrArg f (hz _ h))
  have hd : ev α w (divisorP q v) * w (m+1) = 1 := by
    obtain ⟨h,_⟩ := pivot_bounds hl.1
    have he : ev α w (divisorP q v) = f (ev α a (divisorP q v)) := by
      rw [map_ev,divisor_eq hc,divisor_eq hc,hw' _ (slot_lt (v := (v.1,0)) h (Nat.succ_pos _))]
      congr 2
      apply List.map_congr_left
      intro j hj
      exact hw' _ (slot_lt (v := (v.1,j+1)) h (Nat.succ_lt_succ (List.mem_range.mp hj)))
    rw [he,show w (m+1) = b from Function.update_self ..,hb]
  have heq : ev α w (reducedP q l) = f (ev α a (reducedP q l)) := by
      rw [map_ev,reducedP,ev_prod hc,ev_prod hc]
      apply congrArg List.prod
      apply List.map_congr_left
      intro p hp
      exact ev_bound ((site_shape hl).2 p (by simp [equations,hp])) hw'
  have he : IsUnit (ev α w (reducedP q l)) := by
    rw [heq]
    exact fieldUnit hx e hE
  have ht' := ht w hw' hd
  have hs := mapped_site hc hu hl f hi hw
  obtain ⟨p,hp,hp'⟩ := positive_choice hc hu hl hx e f (fun _ => rfl) hi hw hd he ht' P
  obtain ⟨t,htm,htn⟩ := negative_choice hc hu hl hx e (z := z) hw hs hd ht' N
  have hG : IsUnit (graph T α) := by
    have hg' := isUnit_of_dvd_unit (site_tests hc hu hl w hs).2.2.2 (he.pow (u.2.2+1))
    rw [R31Recipes58.boundary,ev_mul hc,graph_eval hc hg hn s w hd] at hg'
    rw [graph,ht']
    exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hg').2).2
  refine ⟨hG,p,t,hp,htm,?_⟩
  intro W h hU hv b' hb'
  let := alg π W
  let g : Γ(Y,W) →ₐ[K] Y.Os (η Y) := { gr hv with
    commutes' := by
      intro k
      change gr hv ((base π).app (Opposite.op W) k) =
        gr (genMem hx) (e (algebraMap K (D.RingOn α) k))
      rw [hK]
      exact base_germ π _ _ _ }
  let z' := onOpen π e hK h ∘ z
  have hw₁ (j : ℕ) (hj : j < m) : w j = g (z' j) :=
    (hw _ (Nat.lt_succ_of_lt hj)).trans
      (Y.presheaf.germ_res_apply (homOfLE h) (η Y) hv (e (z j))).symm
  obtain ⟨b₀,hb₀,h₁,h₂,_⟩ := verified_sections hc hu hl hg hn e haff hK hz hi h
  have hbb : b₀ = b' := by
    ext j
    exact (hb₀ j).trans (hb' j).symm
  subst b₀
  let i := index P x
  have hpos : IsUnit (R31Model59.row α w l.2.2 i) := by
    rw [hp' _ i.isLt]
    have hh := p.unit.map (gr p.ne)
    rw [p.eqn] at hh
    have hget : getP (positives q u.1.1) i.val = (positives q u.1.1).get i := by
      rw [getP,List.getElem?_eq_getElem i.isLt,Option.getD_some];rfl
    rw [R31Model59.row,hget,← ht']
    exact hh
  have hE' : gr (h hv) (e (ev α (pt α q u l) (reducedP q l))) =
      ev α w (reducedP q l) := heq.symm
  rw [hE']
  exact at_generic hc hu hl hg hn T hv hU g (fun _ => rfl) b' z' w hw₁ h₁ h₂ hs hd he ht'
    i p.c.val t.c.val hpos (hp' _ i.isLt) htn
end

/-! ## The site comparison and the remaining fields -/
section
open Frames Ordered LocalCalculation
variable [AlgebraicGeometry.IsIntegral Y] [CharZero K] {T : Torus π U n}
  {D : Y.IdealSheafData} (hc : Isolates (fieldQ q) (σ α))
  (hu : R31Recipes58.verify q u = true) (hg : Good r q.2.2.2.1.1) (hn : dimQ q = r+2)

include hc hu hg hn in
theorem sites (hdim : dimQ q = n) (S : Standard T α q u D)
    (ha : ∀ x, IsAffineOpen (S.V x) ∧ overK π (S.chart x)) :
    let H := LocalCalculation.covers hc hu S.sites
    Nonempty (LocalLog.Sites (Q π) H.1 H.2.1 (S.equations hc hu) n) := by
  subst n
  intro H
  have localData (i : Y) := simultaneous hc hu (S.valid i) hg hn (S.mem i)
    (S.chart i) (ha i).1 (ha i).2 (S.normalized i) H.1 H.2.1
  have hG := (localData (η Y)).1
  choose p t hp ht he using fun i => (localData i).2
  let L := fun i => S.V i ⊓ (p i).U ⊓ (t i).U
  have sub (i : Y) : L i ≤ S.V i := inf_le_left.trans inf_le_left
  have hb (i : Y) (V : Y.Opens) (h : V ≤ L i) :=
    parameters_basis hc hu (S.valid i) hg hn (S.chart i) (ha i).1 (ha i).2 (h.trans (sub i))
  choose b hβ using hb
  refine ⟨⟨L,fun i => ⟨⟨S.mem i,hp i⟩,ht i⟩,p,t,fun _ => inf_le_left.trans inf_le_right,
    fun _ => inf_le_right,sub,fun {V i} h => b i V h,?_,U,generic_torus T,
    omega T,hG.unit,?_⟩⟩
  · intro V W i h k j
    rw [hβ,hβ]
    exact basis_res _ _ _ _ _
  · intro V i h w hv
    exact he i V (h.trans (sub i)) w hv (b i V h) (hβ i V h)

include hc hu hg hn in
theorem remaining (hdim : dimQ q = n) (S : Standard T α q u D)
    (ha : ∀ x, IsAffineOpen (S.V x) ∧ overK π (S.chart x))
    (hd : topologicalKrullDim Y = n)
    (hf : Growth.FiniteSections π (Ordered.line (LocalCalculation.covers hc hu S.sites).2.2).L) :
    Remaining T hc hu D := by
  obtain ⟨s⟩ := sites hc hu hg hn hdim S ha
  exact LocalLog.sufficient hc hu S hd s hf
end

/-! ## The inherited quantifiers and endpoint -/
section
section Controls
open MvPolynomial

/-- A legal nonempty affine example with its structural map, on every subopen. -/
theorem plane_control (k : Type) [Field k] :
    let B := MvPolynomial (Fin 2) k
    let p := 𝟙 (Sp B)
    let π := Sp.map (algebraMap k B)
    let V := p ''ᵁ ⊤
    let a := fun i : Fin 2 => equivOpen p (X i)
    Nonempty (Sp B) ∧ ∀ W : (Sp B).Opens, ∀ h : W ≤ V,
      ∃ b : Module.Basis (Fin 2) Γ(Sp B,W) Γ(Q π,W),
        ∀ i, b i = diff π W (restrict a h i) := by
  intro B p π V a
  let := alg π V
  have hK : overK π (equivOpen p) := equiv_over p (Category.id_comp _)
  let f : B →ₐ[k] Γ(Sp B,V) := { (equivOpen p).toRingHom with commutes' := hK }
  have he : (aeval (R := k) a).toRingHom.Etale := by
    have eq : aeval (R := k) a = f := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
      rfl
    rw [eq]
    exact RingHom.Etale.of_bijective (equivOpen p).bijective
  exact ⟨⟨(⟨⊥,by infer_instance⟩ : PrimeSpectrum B)⟩, fun _ h =>
    chosen_basis π a ((isAffineOpen_top _).image_of_isOpenImmersion p) he h⟩

/-- Swap two leading df rows in a four-row frame. Either single change fails. -/
theorem orientation_control :
    let B : Matrix (Fin 4) (Fin 4) ℚ := 1
    let A := Matrix.diagonal (![1,1,2,3] : Fin 4 → ℚ)
    let s := Equiv.swap (0 : Fin 4) 1
    B.det = 1 ∧ A.det = 6 ∧
    6 * (B.submatrix s id).det = (A.submatrix s id).det ∧
    6 * (B.submatrix s id).det ≠ A.det ∧ 6 * B.det ≠ (A.submatrix s id).det := by
  intro B A s
  have h : A.det = 6 := by
    rw [show A = _ from rfl,Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ]
  rw [Matrix.det_permute,Matrix.det_permute,h,show B.det = 1 from Matrix.det_one,
    show Equiv.Perm.sign s = -1 from Equiv.Perm.sign_swap (by decide)]
  norm_num

theorem singular_control :
    ¬ IsUnit (Matrix.diagonal (![1,1,2*(0:ℚ),1] : Fin 4 → ℚ)).det := by
  rw [Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

theorem duplicate_control :
    let w := ![atom 0,atom 0]
    (0 : Fin 2).val ≠ (1 : Fin 2).val ∧
      (List.ofFn w)[(0 : Fin 2).val]? = (List.ofFn w)[(1 : Fin 2).val]? :=
  R31Lines60.duplicated 0 1 (by decide) _ rfl
end Controls

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open R31Expand56 R31Producer57 R31Relations57 R31Places57 R31Walk57
open R31Query57 R31Target57 R31Expand56.Ready Row31 Row31.Machine Row31.Ladder
open R31Recipes58 R31Realize58 R31Model59
open R31Graph57 (Torus)
open R31Lines60 R31Lines60.Conormal
open R31Proj60 (ordered)
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {α : K} {σ : K →+* ℂ} {q : Request} {u : Cert} {v : Pivot} {l : Site}
  {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U V W : Y.Opens} {n r : ℕ}
open Frames Ordered LocalCalculation R31Proj60 R31Roots57 R31Disc57
open OAI.NumberTheory.EffectiveVojta.Solvers

/-- The witness L is the error line of this very verified quotient. Only the
    two displayed numerical/finiteness fields are deferred to the continuation. -/
theorem application :
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve R31Recipes58.service) R31Disc57.discriminant t →
  ∀ a ∈ openState (install (payload t)), alone a.1.2.1 = false →
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → Polynomial K) (b : ℕ → K) (G' : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Fixed σ α z c o ambient V v → Local σ z c o ambient V v a.1 a.2 p b G' g →
    ∀ (u : Cert) (hu : R31Recipes58.verify (ask a) u = true),
      let q := ask a
      let Y := space hu α
      let π := baseMap hu α
      let e := embedding hu α
      ∃ L : Y.Modules,
        (∃ (hn : dimQ q = r+2) (he : e.n = widthQ q u.1.1) (ρ : Y ⟶ PSpace (Fin (r+3))),
          let U := ρ ⁻¹ᵁ coordinateTorus (Fin (r+3))
          ∃ (T : Torus π U (r+2)) (_hi : AlgebraicGeometry.IsIntegral Y),
          let D := R31Realize58.boundary (T.patch.outside α (graphWord r q.2.2.2.1.1))
          ∃ (hc : Isolates (fieldQ q) (σ α)) (S : Standard T α q u D),
          let H := LocalCalculation.covers hc hu S.sites
          let E := S.equations hc hu
          let B := Cartier.bundle (Cartier.atlas E)
          let C := Cartier.bundle (LocalLog.target H.1 H.2.1 E)
          L = (Ordered.line H.2.2).L ∧
          Incidence q u.1.1 α U (project u.1.1 e ρ hn he) ∧ RatioData T α e (embedP q u.1.1) ∧
          (∀ x, IsAffineOpen (S.V x) ∧ overK π (S.chart x)) ∧
          Nonempty (LocalLog.Sites (Q π) H.1 H.2.1 E (r+2)) ∧
          IsLocallyFreeOfRank (Q π) (r+2) ∧ IsExteriorPower (Q π) C (r+2) ∧
          LineOf D B ∧ Nonempty (tensor (tensor C B) (Ordered.line H.2.1).L ≅
            (Ordered.line H.1).L) ∧
          (topologicalKrullDim Y = ↑(r+2 : ℕ) → FixedRank.Canonical π C)) ∧
        (topologicalKrullDim Y = ↑(r+2 : ℕ) → Growth.FiniteSections π L →
          ∀ hc : Isolates (fieldQ q) (σ α), Geometry r hc hu) := by
  intro f hrec hpos t ht a ha hne K hK hN σ α z c o n ambient V v p b G' r g hf hx u hu
  have hc : Isolates (fieldQ (ask a)) (σ α) := by
    change Isolates a.2.1 (σ α)
    rw [hx.1,hf.1.2.1]
    exact hf.1.1
  have hg := (ask_spec hf.1 hx hne).2.2.1
  obtain ⟨_,hn,he,ρ,T,hp,hs,hi,hnc,hρ,hinc,hr,ht',_⟩ :=
    R31Proj60.application f hrec hpos t ht a ha hne K hK hN σ α z c o n ambient V v p b G'
      r g hf hx u hu
  obtain ⟨S,hS⟩ := standard_on hc hu hg hn ρ hρ T hr ht'
  obtain ⟨s⟩ := sites hc hu hg hn hn S hS
  let H := LocalCalculation.covers hc hu S.sites
  let E := S.equations hc hu
  let C := LocalLog.charts s
  refine ⟨(Ordered.line H.2.2).L,⟨hn,he,ρ,T,hi,hc,S,rfl,hinc,hr,hS,⟨s⟩,
    Exterior.rank C,Exterior.exterior C,Cartier.boundary_line E,
    Cartier.twist (Cartier.atlas E) _ _,fun hd => Exterior.canonical C hd (R31Lines60.universal _)⟩,?_⟩
  intro hd hfin _
  exact ⟨space hu α,baseMap hu α,_,T,embedding hu α,ρ,hn,he,hp,hs,hi,hnc,hinc,hr,
    LocalLog.sufficient hc hu S hd s hfin⟩

variable (fields :
  ∀ f : Solver, ∀ (hrec : Partrec f) (hp : Positive f),
  ∀ t, ∀ (ht : R31Roots57.Path f (serve R31Recipes58.service) R31Disc57.discriminant t),
  ∀ a, ∀ (ha : a ∈ openState (install (payload t))) (hne : alone a.1.2.1 = false),
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → Polynomial K) (b : ℕ → K) (G' : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    ∀ (hf : Fixed σ α z c o ambient V v) (hx : Local σ z c o ambient V v a.1 a.2 p b G' g),
    ∀ (u : Cert) (hu : R31Recipes58.verify (ask a) u = true),
      let Y := space hu α
      let π := baseMap hu α
      topologicalKrullDim Y = ↑(r+2 : ℕ) ∧ Growth.FiniteSections π
        (application f hrec hp t ht a ha hne K _ _ σ α z c o n ambient V v p b G' r g hf hx u hu).choose)
include fields

theorem producers : Producers := by
  intro f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G r g hf hx u hu _ hc
  obtain ⟨hd,hfin⟩ := fields f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G r g
    hf hx u hu
  exact (application f hrec hp t ht a ha hne K hK hN σ α z c o n ambient V v p b G r g hf hx
    u hu).choose_spec.2 hd hfin hc

theorem builders : R31Packet59.Builders := R31Lines60.builders (producers fields)

theorem strict (construct : R31Resolve60.Construct) (hs : solveSpec) : Frozen.Statement :=
  R31Lines60.strict (R31Resolve60.resolve construct) (producers fields) hs

theorem endpoint (construct : R31Resolve60.Construct) : solveSpec → SkolemPositivity.Statement :=
  R31Application60.endpoint (R31Resolve60.resolve construct) (producers fields)
end

end R31Differentials61
end
