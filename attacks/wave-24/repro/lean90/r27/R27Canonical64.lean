import R27Canonical64Assembly

/-! Differential and determinant construction for the surface of the original state. -/
noncomputable section
namespace R27Canonical64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000

namespace Forms
variable {S : Scheme.{0}}
abbrev Pre (S : Scheme.{0}) := PresheafOfModules.{0} (S.presheaf ⋙ forget₂ _ RingCat)
abbrev sheaf (P : Pre S) : S.Modules :=
  (PresheafOfModules.sheafification (𝟙 S.ringCatSheaf.obj)).obj P
abbrev unitMap (P : Pre S) : P ⟶ (sheaf P).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj)).unit.app P

variable (M : S.Modules)
abbrev W (U : S.Opens) := ↥(⋀[Γ(S,U)]^2 Γ(M,U))
abbrev wedge (U : S.Opens) := exteriorPower.ιMulti Γ(S,U) 2 (M := Γ(M,U))

def scalars (π : S ⟶ sp ℚ) : (Functor.const S.Opensᵒᵖ).obj (CommRingCat.of ℚ) ⟶ S.presheaf where
  app U := (Scheme.ΓSpecIso (.of ℚ)).inv ≫ π.appLE ⊤ U.unop (by simp)
  naturality := by
    intro U V i
    change 𝟙 _ ≫ _ = (_ ≫ π.appLE _ _ _) ≫ _
    rw [Category.id_comp,Category.assoc]
    exact congrArg ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ ·) (π.appLE_map (U := ⊤) (V := U.unop) (V' := V.unop) (by simp) i).symm

open PresheafOfModulesOfCommRing
open PresheafOfModulesOfCommRing.DifferentialsConstruction

abbrev P (π : S ⟶ sp ℚ) : Pre S := relativeDifferentials' (scalars π)
abbrev Ω (π : S ⟶ sp ℚ) : S.Modules := sheaf (P π)
abbrev Rel (π : S ⟶ sp ℚ) (N : Pre S) :=
  PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base) N π.c

def forgetBase (π : S ⟶ sp ℚ) {N : Pre S} (e : Rel π N) :
    PresheafOfModulesOfCommRing.Derivation' N (scalars π) where
  d := e.d
  d_mul := e.d_mul
  d_map := e.d_map
  d_app := by
    intro U q
    let a := (Scheme.ΓSpecIso (.of ℚ)).inv.hom q
    let i := (homOfLE (show U.unop ≤ π ⁻¹ᵁ ⊤ by simp)).op
    change e.d ((S.presheaf.map i).hom ((π.app ⊤).hom a)) = 0
    rw [e.d_map,e.d_app (X := Opposite.op ⊤),map_zero]
    rfl

def dP (π : S ⟶ sp ℚ) : Rel π (P π) where
  d := (derivation' (scalars π)).d
  d_mul := (derivation' (scalars π)).d_mul
  d_map := (derivation' (scalars π)).d_map
  d_app := by
    rintro ⟨U⟩ a
    rcases TopologicalSpace.Opens.eq_bot_or_top U with rfl|rfl
    · rw [show a = 0 from Subsingleton.elim _ _,map_zero,map_zero]
    let q := (Scheme.ΓSpecIso (.of ℚ)).hom.hom a
    have eq : (Scheme.ΓSpecIso (.of ℚ)).inv.hom q = a :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℚ)).hom_inv_id a
    have h := (derivation' (scalars π)).d_app (X := Opposite.op (π ⁻¹ᵁ ⊤)) q
    change (derivation' (scalars π)).d ((π.appLE ⊤ (π ⁻¹ᵁ ⊤) le_rfl).hom
      ((Scheme.ΓSpecIso (.of ℚ)).inv.hom q)) = 0 at h
    rw [eq,Scheme.Hom.appLE_eq_app] at h
    exact h

abbrev liftEquiv (Q : Pre S) (N : S.Modules) : (sheaf Q ⟶ N) ≃ (Q ⟶ N.val) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj)).homEquiv Q N

theorem liftEq (Q : Pre S) (N : S.Modules) (g : sheaf Q ⟶ N) :
    liftEquiv Q N g = unitMap Q ≫ g.val := by
  rfl

theorem differential (π : S ⟶ sp ℚ) : IsKaehlerDifferentialSheaf π (Ω π) := by
  refine ⟨(dP π).postcomp (unitMap (P π)),fun N => ?_⟩
  let univ := isUniversal' (scalars π)
  constructor
  · intro g h he
    apply (liftEquiv (P π) N).injective
    apply univ.postcomp_injective
    exact congrArg (forgetBase π) he
  intro e
  let q := univ.desc (forgetBase π e)
  let g := (liftEquiv (P π) N).symm q
  refine ⟨g,?_⟩
  have hg : liftEquiv (P π) N g = q := Equiv.apply_symm_apply _ _
  have eq : (derivation' (scalars π)).postcomp (liftEquiv (P π) N g) = forgetBase π e := by
    rw [hg]
    exact univ.fac _
  apply PresheafOfModulesOfCommRing.Derivation.ext
  funext U
  exact congrArg (fun z : PresheafOfModulesOfCommRing.Derivation' N.val (scalars π) =>
    z.d (X := U)) eq

/-- Restrict an alternating map using the ring homomorphism on coefficients. -/
def along {U V : S.Opens} (i : V ⟶ U) :
    letI := Module.compHom (W M V) (S.presheaf.map i.op).hom
    Γ(M,U) [⋀^Fin 2]→ₗ[Γ(S,U)] W M V := by
  letI := Module.compHom (W M V) (S.presheaf.map i.op).hom
  let f : Γ(M,U) → Γ(M,V) := fun m => M.presheaf.map i.op m
  refine ⟨MultilinearMap.mk' (fun v => wedge M V (f ∘ v)) ?_ ?_,?_⟩
  · intro v j a b
    have h : f (a+b) = f a + f b := map_add (M.presheaf.map i.op).hom a b
    rw [Function.comp_update,Function.comp_update,Function.comp_update,h,
      AlternatingMap.map_update_add]
  · intro v j a b
    have h : f (a • b) = (S.presheaf.map i.op).hom a • f b := M.val.map_smul i.op a b
    rw [Function.comp_update,Function.comp_update,h,AlternatingMap.map_update_smul]
    rfl
  · intro v j k eq ne
    exact (wedge M V).map_eq_zero_of_eq (f ∘ v) (congrArg f eq) ne

def restrictW {U V : S.Opens} (i : V ⟶ U) :
    ModuleCat.of Γ(S,U) (W M U) ⟶
    (ModuleCat.restrictScalars (S.presheaf.map i.op).hom).obj (ModuleCat.of Γ(S,V) (W M V)) := by
  letI := Module.compHom (W M V) (S.presheaf.map i.op).hom
  exact ModuleCat.ofHom (X := W M U) (Y := W M V)
    (exteriorPower.alternatingMapLinearEquiv (along M i))

theorem onWedge {U V : S.Opens} (i : V ⟶ U) (v : Fin 2 → Γ(M,U)) :
    (restrictW M i).hom (wedge M U v) =
      wedge M V (fun j => M.presheaf.map i.op (v j)) := by
  let _ := Module.compHom (W M V) (S.presheaf.map i.op).hom
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (along M i) v

def wedgePre : Pre S where
  obj U := ModuleCat.of Γ(S,U.unop) (W M U.unop)
  map i := restrictW M i.unop
  map_id U := by
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change (restrictW M (𝟙 U.unop)).hom (wedge M U.unop v) = wedge M U.unop v
    rw [onWedge,op_id,M.presheaf.map_id]
    rfl
  map_comp {U V Z} i j := by
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change (restrictW M (i ≫ j).unop).hom (wedge M U.unop v) =
      (restrictW M j.unop).hom ((restrictW M i.unop).hom (wedge M U.unop v))
    rw [onWedge,onWedge,onWedge]
    exact congrArg (wedge M Z.unop) (funext fun k => M.val.map_comp_apply i j (v k))

abbrev det : S.Modules := sheaf (wedgePre M)

abbrev includeW (U : S.Opens) : W M U →ₗ[Γ(S,U)] Γ(det M,U) :=
  ((unitMap (wedgePre M)).app (Opposite.op U)).hom

theorem extW {U : S.Opens} {Z : ModuleCat Γ(S,U)}
    {g h : ModuleCat.of Γ(S,U) (W M U) ⟶ Z}
    (e : ∀ v : Fin 2 → Γ(M,U), g.hom (wedge M U v) = h.hom (wedge M U v)) : g = h := by
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  exact AlternatingMap.ext e

def elementary : Alt M (det M) 2 where
  app U := (includeW M U).compAlternatingMap (wedge M U)
  natural {U V} i v := by
    have h := ConcreteCategory.congr_hom ((unitMap (wedgePre M)).naturality i.op) (wedge M U v)
    change _ = ((unitMap (wedgePre M)).app (Opposite.op V)).hom
      (wedge M V (fun j => M.presheaf.map i.op (v j)))
    rw [← onWedge]
    exact h.symm

def evaluate (N : S.Modules) (b : Alt M N 2) : wedgePre M ⟶ N.val where
  app U := ModuleCat.ofHom (X := W M U.unop) (Y := Γ(N,U.unop))
    (exteriorPower.alternatingMapLinearEquiv (b.app U.unop))
  naturality {U V} i := by
    apply extW M (U := U.unop)
    intro v
    change exteriorPower.alternatingMapLinearEquiv (b.app V.unop)
      ((restrictW M i.unop).hom (wedge M U.unop v)) =
      N.presheaf.map i (exteriorPower.alternatingMapLinearEquiv (b.app U.unop) (wedge M U.unop v))
    rw [onWedge]
    unfold wedge
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact (b.natural i.unop v).symm

theorem exterior : IsExteriorPower M (det M) 2 := by
  refine ⟨elementary M,fun N b => ?_⟩
  let E := liftEquiv (wedgePre M) N
  let g := E.symm (evaluate M N b)
  have eq : E g = evaluate M N b := E.apply_symm_apply _
  have fac (U : S.Opens) (v : Fin 2 → Γ(M,U)) :
      g.app U ((elementary M).app U v) = b.app U v := by
    change ((E g).app (Opposite.op U)).hom (wedge M U v) = _
    rw [eq]
    exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (b.app U) v
  refine ⟨g,fac,?_⟩
  intro h hh
  apply E.injective
  apply PresheafOfModules.hom_ext
  intro U
  apply extW M (U := U.unop)
  intro v
  exact (hh U.unop v).trans (fac U.unop v).symm

/-! Descent on an actual basis of neighbourhoods. The source Q of the unit
need not itself be a sheaf. -/
open Opposite
abbrev Sec (Q : Pre S) (U : S.Opens) : ModuleCat Γ(S,U) := Q.obj (op U)
abbrev rho {U V : S.Opens} (h : V ≤ U) := (S.presheaf.map (homOfLE h).op).hom
abbrev res (Q : Pre S) {U V : S.Opens} (h : V ≤ U) (a : Sec Q U) : Sec Q V :=
  Q.presheaf.map (homOfLE h).op a
abbrev embed (Q : Pre S) (U : S.Opens) : Sec Q U →ₗ[Γ(S,U)] Γ(sheaf Q,U) :=
  ((unitMap Q).app (op U)).hom

variable (Q : Pre S) {U V Z : S.Opens}
theorem resRes (e : Z ≤ V) (h : V ≤ U) (a : Sec Q U) :
    res Q e (res Q h a) = res Q (e.trans h) a :=
  (Q.map_comp_apply (homOfLE h).op (homOfLE e).op a).symm

theorem embedRes (h : V ≤ U) (a : Sec Q U) :
    res (sheaf Q).val h (embed Q U a) = embed Q V (res Q h a) :=
  (ConcreteCategory.congr_hom ((unitMap Q).naturality (homOfLE h).op) a).symm

abbrev underlying : TopCat.Presheaf AddCommGrpCat S.toTopCat := Q.presheaf
abbrev etaQ : underlying Q ⟶ (sheaf Q).presheaf := (PresheafOfModules.toPresheaf _).map (unitMap Q)
theorem stalkIso (x : S) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (etaQ Q)) := by
  unfold etaQ unitMap
  erw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app (𝟙 S.ringCatSheaf.obj) Q]
  exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ Q.presheaf

theorem locallyEqual (s t : Sec Q U) (eq : embed Q U s = embed Q U t)
    (x : S) (hx : x ∈ U) : ∃ V : S.Opens, ∃ h : V ≤ U, x ∈ V ∧ res Q h s = res Q h t := by
  have := stalkIso Q x
  have g : (underlying Q).germ U x hx s = (underlying Q).germ U x hx t := by
    apply (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (etaQ Q))).injective
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply,TopCat.Presheaf.stalkFunctor_map_germ_apply]
    exact congrArg (fun z => germ (sheaf Q) z x hx) eq
  obtain ⟨V,hv,i,j,H⟩ := (underlying Q).germ_eq x hx hx s t g
  exact ⟨V,i.le,hv,by rw [Subsingleton.elim j i] at H; exact H⟩

theorem locallyLift (s : Γ(sheaf Q,U)) (x : S) (hx : x ∈ U) :
    ∃ V : S.Opens, ∃ h : V ≤ U, x ∈ V ∧ ∃ a : Sec Q V, embed Q V a = res (sheaf Q).val h s := by
  have := stalkIso Q x
  obtain ⟨z,hz⟩ := (ConcreteCategory.bijective_of_isIso
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (etaQ Q))).surjective
      (germ (sheaf Q) s x hx)
  obtain ⟨V,hv,a,rfl⟩ := (underlying Q).exists_germ_eq (x := x) z
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hz
  obtain ⟨W,hw,i,j,h⟩ := (sheaf Q).presheaf.germ_eq x hv hx (embed Q V a) s hz
  exact ⟨W,j.le,hw,res Q i.le a,(embedRes Q i.le a).symm.trans h⟩

section Coordinates
variable {ι : Type} [Fintype ι]
def Good (e : ι → Sec Q U) : Prop :=
  ∀ (V : S.Opens) (h : V ≤ U) (x : S) (_ : x ∈ V), ∃ W : S.Opens, ∃ i : W ≤ V,
    x ∈ W ∧ Function.Bijective
      (Fintype.linearCombination Γ(S,W) (fun j => res Q (i.trans h) (e j)))

abbrev comb (e : ι → Sec Q U) (h : V ≤ U) :=
  Fintype.linearCombination Γ(S,V) (fun j => res Q h (e j))

theorem restrictComb (e : ι → Sec Q U) (h : V ≤ U) (i : Z ≤ V) (c : ι → Γ(S,V)) :
    res Q i (comb Q e h c) = comb Q e (i.trans h) (fun j => rho i (c j)) := by
  unfold comb
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply]
  change (Q.presheaf.map (homOfLE i).op).hom _ = _
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (Q.map_smul (homOfLE i).op (c j) (res Q h (e j))).trans
    (congrArg (rho i (c j) • ·) (resRes Q i h (e j)))

theorem injective (e : ι → Sec Q U) (good : Good Q e) (h : V ≤ U) :
    Function.Injective (fun c => embed Q V (comb Q e h c)) := by
  intro a b eq
  funext j
  apply TopCat.Presheaf.IsSheaf.section_ext (F := S.presheaf) S.sheaf.property (U := op V)
  intro x hx
  obtain ⟨W,i,hw,he⟩ := locallyEqual Q _ _ eq x hx
  obtain ⟨T,k,ht,bj⟩ := good W (i.trans h) x hw
  have E := congrArg (res Q k) he
  rw [resRes,resRes,restrictComb,restrictComb] at E
  exact ⟨T,k.trans i,ht,congrFun (bj.injective E) j⟩

theorem localCoordinates (e : ι → Sec Q U) (good : Good Q e) (h : V ≤ U)
    (s : Γ(sheaf Q,V)) (x : S) (hx : x ∈ V) :
    ∃ W : S.Opens, ∃ i : W ≤ V, x ∈ W ∧ ∃ a : ι → Γ(S,W),
      embed Q W (comb Q e (i.trans h) a) = res (sheaf Q).val i s := by
  obtain ⟨Z,k,hz,t,ht⟩ := locallyLift Q s x hx
  obtain ⟨W,i,hw,bj⟩ := good Z (k.trans h) x hz
  obtain ⟨a,ha⟩ := bj.surjective (res Q i t)
  refine ⟨W,i.trans k,hw,a,?_⟩
  exact (congrArg (embed Q W) ha).trans ((embedRes Q i t).symm.trans
    ((congrArg (res (sheaf Q).val i) ht).trans (resRes (sheaf Q).val i k s)))

theorem chartsBij (e : ι → Sec Q U) (good : Good Q e) (h : V ≤ U) :
    Function.Bijective (fun c => embed Q V (comb Q e h c)) := by
  refine ⟨injective Q e good h,?_⟩
  intro s
  choose W i hw a ha using fun x : ↥V => localCoordinates Q e good h s x.val x.property
  have cover : iSup W = V := le_antisymm (iSup_le i)
    (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩)
  have readAt (x : ↥V) (Z : S.Opens) (j : Z ≤ W x) :
      embed Q Z (comb Q e (j.trans ((i x).trans h)) (fun l => rho j (a x l))) =
        res (sheaf Q).val (j.trans (i x)) s := by
    rw [← restrictComb Q e ((i x).trans h) j (a x),← embedRes,ha]
    exact resRes (sheaf Q).val j (i x) s
  have glue (l : ι) : ∃ b : Γ(S,V), ∀ x, rho (i x) b = a x l := by
    have compat : S.presheaf.IsCompatible W (fun x => a x l) := by
      intro x y
      let j : W x ⊓ W y ≤ W x := inf_le_left
      let k : W x ⊓ W y ≤ W y := inf_le_right
      have eq := (readAt x _ j).trans (readAt y _ k).symm
      exact congrFun (injective Q e good (j.trans ((i x).trans h)) eq) l
    have aux (T : S.Opens) (p : ∀ x, W x ≤ T) (c : iSup W = T) :
        ∃ b : Γ(S,T), ∀ x, rho (p x) b = a x l := by
      subst T
      exact (S.sheaf.existsUnique_gluing W (fun x => a x l) compat).exists
    exact aux V i cover
  choose b hb using glue
  refine ⟨b,?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext (F := (sheaf Q).presheaf)
    (sheaf Q).isSheaf (U := op V)
  intro z hz
  let x : ↥V := ⟨z,hz⟩
  refine ⟨W x,i x,hw x,?_⟩
  change res (sheaf Q).val (i x) (embed Q V (comb Q e h b)) = res (sheaf Q).val (i x) s
  rw [embedRes,restrictComb,show (fun l => rho (i x) (b l)) = a x from funext fun l => hb l x,ha]

theorem basisIff {A D : Type} [CommRing A] [AddCommGroup D] [Module A D] (d : ι → D) :
    Function.Bijective (Fintype.linearCombination A d) ↔
      ∃ b : Module.Basis ι A D, ∀ j, b j = d j := by
  classical
  constructor
  · intro h
    let l := LinearEquiv.ofBijective (Fintype.linearCombination A d) h
    refine ⟨(Pi.basisFun A ι).map l,fun j => ?_⟩
    rw [Module.Basis.map_apply,Pi.basisFun_apply]
    change Fintype.linearCombination A d (Pi.single j 1) = d j
    simp [Fintype.linearCombination_apply,Pi.single_apply]
  rintro ⟨b,h⟩
  have eq : ⇑(Fintype.linearCombination A d) = ⇑b.equivFun.symm := by
    funext a
    simp only [Fintype.linearCombination_apply,Module.Basis.equivFun_symm_apply,h]
  rw [eq]
  exact b.equivFun.symm.bijective

theorem coordinates (e : ι → Sec Q U) (good : Good Q e) (h : V ≤ U) :
    ∃ b : Module.Basis ι Γ(S,V) Γ(sheaf Q,V), ∀ j,
      b j = res (sheaf Q).val h (embed Q U (e j)) := by
  apply (basisIff (A := Γ(S,V)) (D := Γ(sheaf Q,V)) _).mp
  have eq : ⇑(Fintype.linearCombination (M := Γ(sheaf Q,V)) Γ(S,V)
      (fun j => res (sheaf Q).val h (embed Q U (e j)))) =
      fun c => embed Q V (comb Q e h c) := by
    funext c
    unfold comb
    erw [Fintype.linearCombination_apply,Fintype.linearCombination_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [embedRes,map_smul]
  erw [eq]
  exact chartsBij Q e good h

end Coordinates

def Strong (M : S.Modules) (U : S.Opens) (e : Fin 2 → Γ(M,U)) : Prop :=
  ∀ (V : S.Opens) (h : V ≤ U), ∃ b : Module.Basis (Fin 2) Γ(S,V) Γ(M,V),
    ∀ i, b i = res M.val h (e i)

def Covered (M : S.Modules) : Prop :=
  ∀ x : S, ∃ U : S.Opens, x ∈ U ∧ ∃ e : Fin 2 → Γ(M,U), Strong M U e

theorem oneColumn {A D : Type} [CommRing A] [AddCommGroup D] [Module A D] (d : D) :
    Function.Bijective (Fintype.linearCombination A (fun _ : Unit => d)) ↔
      Function.Bijective (fun a : A => a • d) := by
  have eq : ⇑(Fintype.linearCombination A (fun _ : Unit => d)) =
      ((fun a : A => a • d) ∘ (Equiv.funUnique Unit A)) := by
    funext c
    simp [Fintype.linearCombination_apply]
  rw [eq]
  exact Function.Bijective.of_comp_iff _ (Equiv.funUnique Unit A).bijective

theorem lineAt (w : Sec Q U) (hw : ∀ V : S.Opens, ∀ h : V ≤ U,
    Function.Bijective (fun a : Γ(S,V) => a • res Q h w)) :
    Nonempty (SheafOfModules.over (sheaf Q) U ≅ SheafOfModules.unit _) := by
  have good : Good Q (fun _ : Unit => w) := by
    intro V h x hx
    exact ⟨V,le_rfl,hx,(oneColumn (A := Γ(S,V)) _).mpr (hw V h)⟩
  let m (V : S.Opens) (h : V ≤ U) : Γ(S,V) →ₗ[Γ(S,V)] Γ(sheaf Q,V) :=
    LinearMap.toSpanSingleton _ _ (res (sheaf Q).val h (embed Q U w))
  have bij (V : S.Opens) (h : V ≤ U) : Function.Bijective (m V h) := by
    apply (oneColumn (A := Γ(S,V)) (D := Γ(sheaf Q,V)) _).mp
    exact (basisIff _).mpr (coordinates Q _ good h)
  suffices H : Nonempty (SheafOfModules.unit _ ≅ SheafOfModules.over (sheaf Q) U) from
    H.map Iso.symm
  constructor
  apply (SheafOfModules.forget _).preimageIso
  refine PresheafOfModules.isoMk (fun V =>
    (LinearEquiv.ofBijective _ (bij _ V.unop.hom.le)).toModuleIso) ?_
  intro V Z i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let k := i.unop.left.le
  let h := V.unop.hom.le
  exact ((congrArg (rho k a • ·) (resRes (sheaf Q).val k h (embed Q U w)).symm).trans
    ((sheaf Q).val.map_smul (homOfLE k).op a (res (sheaf Q).val h (embed Q U w))).symm)

theorem topWedge {A D : Type} [CommRing A] [AddCommGroup D] [Module A D]
    (b : Module.Basis (Fin 2) A D) :
    Function.Bijective (fun c : A => c • exteriorPower.ιMulti A 2 b) := by
  let w := exteriorPower.ιMulti A 2 (M := D)
  let f := LinearMap.toSpanSingleton A _ (w b)
  let g := exteriorPower.alternatingMapLinearEquiv b.det
  have one : g (w b) = 1 :=
    (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det b).trans b.det_self
  have back : Function.LeftInverse g f := by
    intro a
    change g (a • w b) = a
    rw [map_smul,one,smul_eq_mul,mul_one]
  have forth : f.comp g = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply b.ext_alternating
    intro v hv
    let p := Equiv.ofBijective v (show Function.Bijective v from ⟨hv,Finite.surjective_of_injective hv⟩)
    change f (g (w (b ∘ p))) = w (b ∘ p)
    rw [AlternatingMap.map_perm]
    change f (g (_ • w b)) = _
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;>
      simp [h,one,show f 1 = w b from one_smul A (w b)]
  exact ⟨back.injective,fun a => ⟨g a,DFunLike.congr_fun forth a⟩⟩

theorem determinant (cover : Covered M) : IsLine (det M) := by
  intro x
  obtain ⟨U,hx,e,he⟩ := cover x
  refine ⟨U,hx,lineAt (wedgePre M) (U := U) (wedge M U e) ?_⟩
  intro V h
  obtain ⟨b,hb⟩ := he V h
  have eq : res (wedgePre M) h (wedge M U e) = wedge M V b :=
    (onWedge M (homOfLE h) e).trans (congrArg (wedge M V) (funext hb).symm)
  rw [eq]
  exact topWedge b

theorem pairReps (x : S) (hx : x ∈ U) (c : Fin 2 → O x) :
    ∃ V : S.Opens, V ≤ U ∧ ∃ hv : x ∈ V, ∃ a : Fin 2 → Γ(S,V),
      ∀ i, (S.presheaf.germ V x hv).hom (a i) = c i := by
  obtain ⟨V,hv,v,hv'⟩ := S.presheaf.exists_germ_eq (x := x) (c 0)
  obtain ⟨Z,hz,z,hz'⟩ := S.presheaf.exists_germ_eq (x := x) (c 1)
  let T := U ⊓ V ⊓ Z
  have ht : x ∈ T := ⟨⟨hx,hv⟩,hz⟩
  have i : T ≤ V := inf_le_left.trans inf_le_right
  have j : T ≤ Z := inf_le_right
  refine ⟨T,inf_le_left.trans inf_le_left,ht,![rho i v,rho j z],?_⟩
  intro l
  fin_cases l
  · exact (S.presheaf.germ_res_apply (homOfLE i) x ht v).trans hv'
  exact (S.presheaf.germ_res_apply (homOfLE j) x ht z).trans hz'

theorem germComb (e : Fin 2 → Γ(M,U)) (h : V ≤ U) (x : S) (hx : x ∈ V)
    (a : Fin 2 → Γ(S,V)) :
    germ M (comb M.val e h a) x hx =
      Fintype.linearCombination (O x) (fun i => germ M (e i) x (h hx))
        (fun i => (S.presheaf.germ V x hx).hom (a i)) := by
  unfold comb germ
  erw [Fintype.linearCombination_apply,Fintype.linearCombination_apply]
  change (M.presheaf.germ V x hx).hom _ = _
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (M.val.germ_smul (R := S.presheaf) x V hx (a j) (res M.val h (e j))).trans
    (congrArg (fun z : stalk M x => ((S.presheaf.germ V x hx).hom (a j) : O x) • z)
      (M.presheaf.germ_res_apply (homOfLE h) x hx (e j)))

theorem rank (cover : Covered M) : IsLocallyFreeOfRank M 2 := by
  intro y
  obtain ⟨U,hy,e,he⟩ := cover y
  refine ⟨U,hy,e,?_⟩
  intro x hx
  have bj (V : S.Opens) (h : V ≤ U) : Function.Bijective (comb M.val e h) :=
    (basisIff (A := Γ(S,V)) (D := Γ(M,V)) _).mpr (he V h)
  apply (basisIff (A := O x) (D := stalk M x) _).mp
  constructor
  · intro c d eq
    let b := fun i => germ M (e i) x hx
    let l := Fintype.linearCombination (O x) b
    have z : l (c-d) = 0 := (map_sub l c d).trans (sub_eq_zero.mpr eq)
    obtain ⟨V,h,hv,a,ha⟩ := pairReps x hx (c-d)
    have hg : germ M (comb M.val e h a) x hv = germ M (0 : Γ(M,V)) x hv := by
      rw [germComb,show (fun i => (S.presheaf.germ V x hv).hom (a i)) = c-d from funext ha]
      exact z.trans (map_zero (M.presheaf.germ V x hv).hom).symm
    obtain ⟨Z,hz,i,j,H⟩ := M.presheaf.germ_eq x hv hv (comb M.val e h a) 0 hg
    have H' : res M.val i.le (comb M.val e h a) = 0 :=
      H.trans (map_zero (M.presheaf.map j.op).hom)
    erw [restrictComb M.val e h i.le a] at H'
    have van := (bj Z (i.le.trans h)).injective (H'.trans
      (map_zero (comb M.val e (i.le.trans h))).symm)
    apply sub_eq_zero.mp
    funext k
    have h0 : rho i.le (a k) = 0 := congrFun van k
    have rg : (S.presheaf.germ Z x hz).hom (rho i.le (a k)) = (c-d) k :=
      (S.presheaf.germ_res_apply i x hz (a k)).trans (ha k)
    rw [h0,map_zero] at rg
    exact rg.symm
  intro w
  obtain ⟨V,hv,v,rfl⟩ := M.presheaf.exists_germ_eq (x := x) w
  have hw : x ∈ V ⊓ U := ⟨hv,hx⟩
  let i : V ⊓ U ≤ V := inf_le_left
  let j : V ⊓ U ≤ U := inf_le_right
  obtain ⟨a,ha⟩ := (bj _ j).surjective (res M.val i v)
  exact ⟨_,(germComb M e j x hw a).symm.trans ((congrArg
    (fun t => germ M t x hw) ha).trans (M.presheaf.germ_res_apply (homOfLE i) x hw v))⟩

section Affine
open scoped nonZeroDivisors
abbrev D (A : Type) [CommRing A] [Algebra ℚ A] := KaehlerDifferential ℚ A
theorem rationalTower (A B : Type) [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    [Algebra A B] : IsScalarTower ℚ A B :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

def viaIso {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    {n : ℕ} (e : A ≃+* B) (b : Module.Basis (Fin n) A (D A)) :
    Module.Basis (Fin n) B (D B) := by
  letI : Algebra A B := e.toRingHom.toAlgebra
  have := rationalTower A B
  have et : Algebra.Etale A B := RingHom.etale_algebraMap.mp
    (RingHom.Etale.of_bijective e.bijective)
  exact IsBaseChange.basis b (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ A B)

theorem genericRank (F : Type) [Field F] [Algebra ℚ F] (e : Kxy ≃+* F) :
    Module.finrank F (D F) = 2 := by
  have := rationalTower BinaryPolynomial Kxy
  have et := Algebra.FormallyEtale.of_isLocalization (Rₘ := Kxy) (nonZeroDivisors BinaryPolynomial)
  let b := IsBaseChange.basis (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2))
    (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ BinaryPolynomial Kxy)
  simpa using Module.finrank_eq_card_basis (viaIso e b)

theorem freeNear (A : Type) [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (q : Ideal A) [q.IsPrime] :
    ∃ r ∈ q.primeCompl, ∃ n : ℕ, ∀ (B : Type) [CommRing B] [Algebra ℚ B]
      [Algebra A B] [IsLocalization.Away r B], Nonempty (Module.Basis (Fin n) B (D B)) := by
  let T := Localization.AtPrime q
  have := rationalTower A T
  have sm := Algebra.FormallySmooth.of_isLocalization (Rₘ := T) q.primeCompl
  have st := Algebra.FormallySmooth.comp ℚ A T
  have et := Algebra.EssFiniteType.of_isLocalization T q.primeCompl
  have ft := Algebra.EssFiniteType.comp ℚ A T
  have fr : Module.Free T (D T) := Module.free_of_flat_of_isLocalRing
  let k := KaehlerDifferential.map ℚ ℚ A T
  have lk : IsLocalizedModule q.primeCompl k :=
    KaehlerDifferential.isLocalizedModule_map ℚ A T q.primeCompl
  obtain ⟨r,hr,br,_⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    q.primeCompl k T (Module.finBasis T (D T))
  refine ⟨r,hr,Module.finrank T (D T),?_⟩
  intro B _ _ _ _
  let L := Localization.Away r
  have tw := rationalTower A L
  have fe := Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (Submonoid.powers r)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers r) (D A)
  let i := (IsLocalizedModule.isBaseChange (Submonoid.powers r) L f).equiv
  let j := (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ A L).equiv
  exact ⟨viaIso (IsLocalization.algEquiv (Submonoid.powers r) L B).toRingEquiv
    (br.map (i.symm.trans j))⟩

abbrev alg (π : S ⟶ sp ℚ) (U : S.Opens) : Algebra ℚ Γ(S,U) :=
  ((scalars π).app (op U)).hom.toAlgebra

theorem onBasic (π : S ⟶ sp ℚ) (hU : IsAffineOpen U)
    (b : Module.Basis (Fin 2) Γ(S,U) (Sec (P π) U)) :
    Good (P π) (U := U) (fun j => b j) := by
  intro V h x hx
  obtain ⟨r,le,hx'⟩ := hU.exists_basicOpen_le (⟨x,hx⟩ : ↥V) (h hx)
  let W := S.basicOpen r
  have k : W ≤ U := le.trans h
  let _ := alg π U
  let _ := alg π W
  let _ : Algebra Γ(S,U) Γ(S,W) := (rho k).toAlgebra
  have l : IsLocalization.Away r Γ(S,W) := hU.isLocalization_basicOpen r
  have t := rationalTower Γ(S,U) Γ(S,W)
  have fe := Algebra.FormallyEtale.of_isLocalization (Rₘ := Γ(S,W)) (Submonoid.powers r)
  let bb : Module.Basis (Fin 2) Γ(S,U) (D Γ(S,U)) := b
  let bc := KaehlerDifferential.isBaseChange_of_formallyEtale ℚ Γ(S,U) Γ(S,W)
  let bW := IsBaseChange.basis bb bc
  have readW := IsBaseChange.basis_apply bb bc
  refine ⟨W,le,hx',(basisIff (A := Γ(S,W)) (D := Sec (P π) W) _).mpr
    ⟨bW,fun j => ?_⟩⟩
  exact readW j

theorem freeAffine (π : S ⟶ sp ℚ) [Smooth π] (x : S) :
    ∃ U : S.Opens, x ∈ U ∧ IsAffineOpen U ∧
    ∃ n : ℕ, Nonempty (Module.Basis (Fin n) Γ(S,U) (Sec (P π) U)) := by
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : S.Opens) from trivial)
  let _ := alg π V
  have sm : Algebra.Smooth ℚ Γ(S,V) := by
    have a : (Scheme.ΓSpecIso (.of ℚ)).inv.hom.Smooth :=
      RingHom.Smooth.of_bijective (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.bijective
    exact RingHom.smooth_algebraMap.mp
      (a.comp (Smooth.smooth_appLE π (isAffineOpen_top _) hV (by simp)))
  let v : ↥V := ⟨x,hx⟩
  let q := (hV.primeIdealOf v).asIdeal
  obtain ⟨r,hr,n,b⟩ := freeNear Γ(S,V) q
  let _ := (S.presheaf.germ V x hx).hom.toAlgebra
  have loc : IsLocalization.AtPrime (O x) q := hV.isLocalization_stalk v
  have mem : x ∈ S.basicOpen r :=
    (S.mem_basicOpen r x hx).mpr (IsLocalization.map_units (O x) (⟨r,hr⟩ : q.primeCompl))
  let W := S.basicOpen r
  let _ := alg π W
  let _ := (rho (S.basicOpen_le r)).toAlgebra
  have l : IsLocalization.Away r Γ(S,W) := hV.isLocalization_basicOpen r
  exact ⟨W,mem,hV.basicOpen r,n,b Γ(S,W)⟩

theorem forceTwo (π : S ⟶ sp ℚ) [AlgebraicGeometry.IsIntegral S]
    (e : Kxy ≃+* S.functionField) (hU : IsAffineOpen U) [Nonempty U] {n : ℕ}
    (b : Module.Basis (Fin n) Γ(S,U) (Sec (P π) U)) : n = 2 := by
  let _ := alg π U
  let _ := ((algebraMap Γ(S,U) S.functionField).comp (algebraMap ℚ Γ(S,U))).toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen S U hU
  have t := rationalTower Γ(S,U) S.functionField
  have f := Algebra.FormallyEtale.of_isLocalization (Rₘ := S.functionField)
    (nonZeroDivisors Γ(S,U))
  let bb : Module.Basis (Fin n) Γ(S,U) (D Γ(S,U)) := b
  let c := IsBaseChange.basis bb
    (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ Γ(S,U) S.functionField)
  have eq := Module.finrank_eq_card_basis c
  rw [Fintype.card_fin] at eq
  exact eq.symm.trans (genericRank S.functionField e)

theorem covered (π : S ⟶ sp ℚ) [Smooth π] [AlgebraicGeometry.IsIntegral S]
    (e : Kxy ≃+* S.functionField) : Covered (Ω π) := by
  intro x
  obtain ⟨U,hx,hU,n,⟨b⟩⟩ := freeAffine π x
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  have eq := forceTwo π e hU b
  subst n
  refine ⟨U,hx,fun i => embed (P π) U (b i),?_⟩
  intro V h
  exact coordinates (P π) _ (onBasic π hU b) h

end Affine
end Forms

open Forms
variable {f : BinaryPolynomial} (y : State f)

abbrev differentials := Forms.Ω y.G.π
abbrev K := Forms.det (differentials y)

theorem basis : Forms.Covered (differentials y) := by
  have := y.G.smooth
  have := y.G.integral
  exact Forms.covered y.G.π (fieldMap y)

theorem rankTwo : IsLocallyFreeOfRank (differentials y) 2 :=
  Forms.rank _ (basis y)

theorem canonical : Canonical y.G.π (K y) :=
  ⟨Forms.determinant _ (basis y),2,differentials y,Forms.differential y.G.π,
    rankTwo y,Forms.exterior _⟩

theorem reached (g : BinaryPolynomial) (hn : 0 < g.totalDegree) (z : State g) (_hz : free z)
    (_path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 g hn).1 z) :
    ∃ L M : z.G.X.Modules, Canonical z.G.π L ∧
      IsKaehlerDifferentialSheaf z.G.π M ∧ IsLocallyFreeOfRank M 2 ∧ IsExteriorPower M L 2 :=
  ⟨K z,differentials z,canonical z,Forms.differential z.G.π,rankTwo z,Forms.exterior _⟩

theorem lines : Lines := fun _ _ z _ _ => ⟨K z,canonical z⟩
theorem exactWork : ChartWork ↔ Tails :=
  splitWork.trans ⟨fun h => h.2,fun h => ⟨lines,h⟩⟩
theorem remaining (t : Trace y) (hy : free y) (r : ℕ) (hr : ∀ i, r ∉ exceptions y hy t i) :
    Nonempty (Tail y (boundary y t) r) ↔ Nonempty (Charts y.G (boundary y t) f r) :=
  sameCharts y hy t r hr (K y) (canonical y)

theorem endGoal (tails : Tails) : EndGoal := endFromData (exactWork.mpr tails)
theorem application (tv : Row27.TVSpec) (tails : Tails)
    (sectors : R27Smooth62.SectorWork target (sectorT further (endGoal tails)))
    (planes : R27Smooth62.PlaneWork target (planeT further (endGoal tails))) :
    PolynomialValues.Statement :=
  applicationAtLine tv further (exactWork.mpr tails) sectors planes

section Tensor
open scoped TensorProduct
open PresheafOfModulesOfCommRing
theorem tensorColumn {A D E : Type} [CommRing A] [AddCommGroup D] [AddCommGroup E]
    [Module A D] [Module A E] (f : A ≃ₗ[A] D) (g : A ≃ₗ[A] E) :
    Function.Bijective (fun c : A => c • (f 1 ⊗ₜ[A] g 1)) := by
  let l := (TensorProduct.lid A A).symm.trans (TensorProduct.congr f g)
  have one : l 1 = f 1 ⊗ₜ[A] g 1 := by
    rw [show l = _ from rfl,LinearEquiv.trans_apply,TensorProduct.lid_symm_apply,
      TensorProduct.congr_tmul]
  have eq : (fun c : A => c • (f 1 ⊗ₜ[A] g 1)) = ⇑l := by
    funext c
    rw [← one,← map_smul,smul_eq_mul,mul_one]
  rw [eq]
  exact l.bijective

theorem tensorLine {S : Scheme.{0}} {L B : S.Modules} (hL : IsLine L) (hB : IsLine B) :
    IsLine (tensor L B) := by
  intro x
  obtain ⟨U,hu,⟨e⟩⟩ := hL x
  obtain ⟨V,hv,⟨d⟩⟩ := hB x
  let W := U ⊓ V
  let Q := PresheafOfModulesOfCommRing.Monoidal.tensorObj
    (R := S.presheaf) (presheaf L) (presheaf B)
  let w : Sec Q W := Frames.times L U e.symm (show W ≤ U from inf_le_left) 1 ⊗ₜ[Γ(S,W)]
    Frames.times B V d.symm (show W ≤ V from inf_le_right) 1
  refine ⟨W,⟨hu,hv⟩,Forms.lineAt Q (U := W) w ?_⟩
  intro Z i
  let j : Z ≤ U := i.trans inf_le_left
  let k : Z ≤ V := i.trans inf_le_right
  let p := LinearEquiv.ofBijective _ (Frames.bij L U e.symm j)
  let q := LinearEquiv.ofBijective _ (Frames.bij B V d.symm k)
  have he : Forms.res Q i w = p 1 ⊗ₜ[Γ(S,Z)] q 1 := by
    have f := Frames.res L U e.symm i inf_le_left 1
    have g := Frames.res B V d.symm i inf_le_right 1
    rw [map_one] at f g
    exact (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (R := S.presheaf)
      (M₁ := presheaf L) (M₂ := presheaf B) (homOfLE i).op _ _).trans
        (congrArg₂ (fun a b => a ⊗ₜ[Γ(S,Z)] b) f.symm g.symm)
  rw [he]
  exact tensorColumn p q

theorem logIsLine {S : Scheme.{0}} {π : S ⟶ sp ℚ} {J : S.IdealSheafData}
    {L : S.Modules} (hl : IsLogCanonicalBundle π J L) : IsLine L := by
  obtain ⟨A,B,ka,lb,⟨e⟩⟩ := hl
  intro x
  obtain ⟨U,hx,⟨t⟩⟩ := tensorLine ka.1 lb.1 x
  exact ⟨U,hx,⟨(SheafOfModules.overFunctor _ U).mapIso e ≪≫ t⟩⟩
end Tensor

theorem allLevels (g : BinaryPolynomial) (hn : 0 < g.totalDegree) (z : State g) (hz : free z)
    (path : Relation.ReflTransGen (fun v w => ∃ d k, step v w d k) (projective61 g hn).1 z) :
    let t := Classical.choice (Trace.history hn path)
    ∃ L : z.G.X.Modules, Canonical z.G.π L ∧ t.pt = eta z (oldIndex z t) ∧
      (∀ i, (exceptions z hz t i).Finite) ∧
      ∀ r : ℕ, (∀ i, r ∉ exceptions z hz t i) → g-r ≠ 0 →
        IsLogCanonicalBundle z.G.π (Seat59.divisor z.G.base g r) (logLine z.G g r) ∧
        ∃ F : LocalFrames (logLine z.G g r), ∀ x, Nonempty
          (SheafOfModules.over (logLine z.G g r) (F.U x) ≅ SheafOfModules.unit _) := by
  intro t
  obtain ⟨old,fin,h⟩ := levels z hz t (K z) (canonical z)
  refine ⟨K z,canonical z,old,fin,?_⟩
  intro r hr _
  have log := (h r hr).1
  exact ⟨log,Frames.localFrames _ (logIsLine log)⟩

end R27Canonical64
