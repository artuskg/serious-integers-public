import R27Line65

noncomputable section
namespace R27Step66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64 R27Line65
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] State.total IntegralPlane.integral IntegralPlane.proper IntegralPlane.op Seat58.Base.openPlane
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000

open TopologicalSpace
variable {f : BinaryPolynomial} {x y : State f} {a : Centre x} (m : Modification a y)

section FunctionField

theorem pointOver (p : sp BinaryPolynomial) : m.g (y.G.base.ι p) = x.G.base.ι p :=
  congrArg (fun j : sp BinaryPolynomial ⟶ x.G.X => j p) m.plane

theorem genericOver : m.g (ξ y) = ξ x := by
  obtain ⟨q,_,e⟩ := inside x (plane_ne x)
  have sp : m.g (ξ y) ⤳ m.g (y.G.base.ι q) := (genericPoint_specializes (show y.G.X from y.G.base.ι q)).map m.g.continuous
  change x.G.base.ι q = ξ x at e
  rw [pointOver m,e] at sp
  exact (sp.antisymm (genericPoint_specializes _)).eq

theorem readGeneric (w : x.G.X) (hw : w = ξ x) (r : O w →+* Kxy)
    (base : ∀ (h : w ∈ planeU x) (P : BinaryPolynomial),
      r (atO _ w h (onPatch x.G.base.ι P)) = inc P) :
    ∀ t : O w, r t = atField x w t := by
  subst w
  have eq : r.comp (fieldMap x).toRingHom = (RingHom.id Kxy) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors BinaryPolynomial)
    apply RingHom.ext
    intro P
    have h : fieldMap x (inc P) = atO _ _ (inside x (plane_ne x)) (onPatch x.G.base.ι P) :=
      (RingEquiv.eq_symm_apply (fieldMap x)).mp (planeRead x P).symm
    change r (fieldMap x (inc P)) = inc P
    rw [h,base]
  intro t
  obtain ⟨U,h,s,rfl⟩ := x.G.X.presheaf.exists_germ_eq (x := ξ x) t
  have l := DFunLike.congr_fun eq (readRing x U ⟨⟨ξ x,h⟩⟩ s)
  change r (fieldMap x ((fieldMap x).symm (atO _ _ h s))) = _ at l
  erw [RingEquiv.apply_symm_apply] at l
  exact l.trans (atRead x _ U h s).symm

theorem readPull (z : y.G.X) (u : O (m.g z)) :
    atField y z ((m.g.stalkMap z).hom u) = atField x (m.g z) u := by
  have h (t : y.G.X) (ht : t ∈ planeU y) (hg : m.g t = ξ x) :
      ∀ v, atField y t ((m.g.stalkMap t).hom v) = atField x (m.g t) v := by
    apply readGeneric _ hg ((atField y t).comp (m.g.stalkMap t).hom)
    intro k P
    obtain ⟨q,_,rfl⟩ := ht
    have l : y.G.base.ι q ∈ planeU y := ⟨q,trivial,rfl⟩
    have : IsOpenImmersion (show sp BinaryPolynomial ⟶ y.G.X from y.G.base.ι) := y.G.base.openPlane
    have : IsOpenImmersion (show sp BinaryPolynomial ⟶ x.G.X from x.G.base.ι) := x.G.base.openPlane
    exact (congrArg (atField y _) (underPlane (X := y.G.X) (Y := x.G.X) y.G.base.ι x.G.base.ι m.g m.plane q l k P)).trans
      ((atRead y _ _ _ _).trans (planeRead y P))
  obtain ⟨U,p,s,rfl⟩ := x.G.X.presheaf.exists_germ_eq (x := m.g z) u
  have q : ξ y ∈ m.g ⁻¹ᵁ U := inside y ⟨⟨z,p⟩⟩
  have r := h _ (inside y (plane_ne y)) (genericOver m) (atO U _ q s)
  exact (congrArg (atField y z) (m.g.germ_stalkMap_apply U z p s)).trans
    ((atRead y z _ p _).trans ((atRead y (ξ y) _ q _).symm.trans
    ((congrArg (atField y _) (m.g.germ_stalkMap_apply U (ξ y) q s).symm).trans
    (r.trans ((atRead x _ U q s).trans (atRead x _ U p s).symm)))))

theorem atGeneric (x : State f) (t : O (ξ x)) : atField x (ξ x) t = rho x t := by
  obtain ⟨U,h,s,rfl⟩ := x.G.X.presheaf.exists_germ_eq (x := ξ x) t
  exact atRead x _ U h s

theorem weightBack (D : Net x.G.Y) (p : D.I) :
    wt y ((D.back m.p).back y.G.j) p = wt x (D.back x.G.j) p := by
  have cmp {A B C : Scheme.{0}} (l : A ⟶ B) (r : B ⟶ C) (T : Net C) (i : T.I) (z : A) :
      ((T.back r).back l).f i z = (T.back (l ≫ r)).f i z := by
    change _ = ((l ≫ r).stalkMap z).hom _
    rw [Scheme.Hom.stalkMap_comp]; rfl
  unfold wt
  rw [cmp,m.fibre.w,← cmp,← atGeneric]
  change atField y (ξ y) ((m.g.stalkMap _).hom ((D.back x.G.j).f p (m.g (ξ y)))) = _
  rw [readPull,genericOver,atGeneric]

abbrev eqn (i : DivLine.Frame (exceptional m)) (z : y.G.X) (h : y.G.j z ∈ i.U) :=
  (y.G.j.stalkMap z).hom (atO i.U (y.G.j z) h i.r)

theorem equation (i : DivLine.Frame (exceptional m)) (z : y.G.X) (h : y.G.j z ∈ i.U) :
    idealAt ((exceptional m).comap y.G.j) z = Ideal.span {eqn m i z h} ∧
      eqn m i z h ∈ (O z)⁰ := by
  have g : idealAt ((exceptional m).comap y.G.j) z = Ideal.span {eqn m i z h} := by
    rw [Successor63.pull_eq,idealAt_affine _ _ i.V h,i.eqn,Ideal.map_span,Set.image_singleton,
      Ideal.map_span,Set.image_singleton]
  obtain ⟨e,re,he⟩ := Division.generator _ m.generic.cartier z
  rw [← sameExceptional m] at he
  obtain ⟨v,hv,ev⟩ := Division.generators re (he.symm.trans g)
  exact ⟨g,ev.symm ▸ mul_mem re hv.mem_nonZeroDivisors⟩

theorem commonRatio (E : Net y.G.Y) (he : Represents m E) :
    ∃ (ι : DivLine.Frame (exceptional m) ≃ E.I) (r : Kxy), r ≠ 0 ∧
      (∀ i, E.U (ι i) = i.U) ∧
      ∀ i (z : y.G.X) (h : y.G.j z ∈ i.U),
        atField y z (eqn m i z h) = wt y (E.dual.back y.G.j) (ι i) * r := by
  obtain ⟨ι,hu,ht⟩ := he
  let q := y.G.j (ξ y)
  obtain ⟨j,hj⟩ := covered _ m.blow.cartier q
  have hj' : q ∈ E.U (ι j) := by rw [hu]; exact hj
  let c := fun i => wt y (E.dual.back y.G.j) (ι i)
  have nc : c j ≠ 0 := weight_ne y _ _ hj'
  let v := atField y (ξ y) (eqn m j (ξ y) hj)
  have nv : v ≠ 0 := (map_ne_zero_iff _ (atField_inj y _)).mpr
    (nonZeroDivisors.ne_zero (equation m j _ hj).2)
  refine ⟨ι,v / c j,div_ne_zero nv nc,hu,?_⟩
  intro i z h
  have hi : q ∈ i.U := inside y (U := y.G.j ⁻¹ᵁ i.U) ⟨⟨z,h⟩⟩
  have hi' : q ∈ E.U (ι i) := by rw [hu]; exact hi
  have shift : atField y z (eqn m i z h) = atField y (ξ y) (eqn m i (ξ y) hi) := by
    unfold eqn
    exact (congrArg (atField y _) (y.G.j.germ_stalkMap_apply i.U z h i.r)).trans
      ((atRead y z _ h _).trans ((atRead y (ξ y) _ hi _).symm.trans
        (congrArg (atField y _) (y.G.j.germ_stalkMap_apply i.U (ξ y) hi i.r).symm)))
  let g := (rho y).toRingHom.comp (y.G.j.stalkMap (ξ y)).hom
  let t := atO _ q (show q ∈ E.U (ι j) ⊓ E.U (ι i) from ⟨hj',hi'⟩) (E.tr (ι j) (ι i))
  have ec : c i = g t * c j :=
    (congrArg g (Signs.dual E (ι i) (ι j) q ⟨hi',hj'⟩)).trans (map_mul g _ _)
  have ev : atField y (ξ y) (eqn m i (ξ y) hi) = g t * v := by
    unfold v
    rw [atGeneric,atGeneric]
    exact (congrArg g (ht j i q hj hi ⟨hj',hi'⟩).symm).trans (map_mul g _ _)
  rw [shift,ev]
  change _ = c i * _
  rw [ec,mul_assoc,mul_div_cancel₀ _ nc]

end FunctionField


section Coordinates
variable (x : State f) {M N : x.G.X.Modules} (c : StalkCoordinates M)

abbrev readG (s : stalk M (ξ x)) := rho x (c (ξ x) s)

def image (z : x.G.X) (v : stalk M z) : Kxy :=
  readG x c (M.presheaf.stalkSpecializes (genericPoint_specializes z) v)

def vol (z : x.G.X) := image x c z ((c z).symm 1)

theorem onGerm (z : x.G.X) {U : x.G.X.Opens} (h : z ∈ U) (s : Γ(M,U)) :
    image x c z (germ M s z h) = readG x c (germ M s (ξ x) (inside x ⟨⟨z,h⟩⟩)) :=
  congrArg (readG x c) (M.presheaf.germ_stalkSpecializes_apply h (genericPoint_specializes z) s)

theorem imageMul (z : x.G.X) (u : O z) (v : stalk M z) :
    image x c z (u • v) = atField x z u * image x c z v := by
  obtain ⟨U,h,r,rfl⟩ := x.G.X.presheaf.exists_germ_eq (x := z) u
  obtain ⟨V,i,p,s,rfl⟩ := near M z h v
  change image x c z (atO U z h r • _) = atField x z (atO U z h r) * _
  rw [← at_res i z p,← gsmul,onGerm,onGerm,atRead,gsmul]
  unfold readG readRing
  rw [map_smul,smul_eq_mul,map_mul]
  rfl

theorem price (z : x.G.X) (v : stalk M z) :
    image x c z v = atField x z (c z v) * vol x c z := by
  unfold vol
  rw [← imageMul,← map_smul,smul_eq_mul,mul_one,LinearEquiv.symm_apply_apply]

theorem value (z : x.G.X) {U : x.G.X.Opens} (h : z ∈ U) (s : Γ(M,U)) :
    readG x c (germ M s (ξ x) (inside x ⟨⟨z,h⟩⟩)) =
      atField x z (c z (germ M s z h)) * vol x c z :=
  (onGerm x c z h s).symm.trans (price x c z _)

theorem vol_ne (line : IsLine M) (z : x.G.X) : vol x c z ≠ 0 := by
  obtain ⟨U,h,s,e⟩ := M.presheaf.exists_germ_eq (x := z) ((c z).symm 1)
  change germ M s z h = _ at e
  have one : c z (germ M s z h) = 1 := by rw [e,LinearEquiv.apply_symm_apply]
  have k := value x c z h s
  intro zero
  rw [zero,mul_zero] at k
  let p := inside x (show Nonempty U from ⟨⟨z,h⟩⟩)
  have van : germ M s (ξ x) p = germ M (0 : Γ(M,U)) (ξ x) p := by
    apply (c (ξ x)).injective
    apply (rho x).injective
    exact k.trans (by rw [show germ M (0 : Γ(M,U)) (ξ x) p = 0 from
      map_zero (M.presheaf.germ U (ξ x) p).hom,map_zero,map_zero])
  rw [denseLine x M line p van,show germ M (0 : Γ(M,U)) z h = 0 from
    map_zero (M.presheaf.germ U z h).hom,map_zero] at one
  exact zero_ne_one one

theorem volPair (d : StalkCoordinates N) (l : TensorLaws N) (z : x.G.X) :
    vol x (l.step c d) z = vol x c z * vol x d z := by
  obtain ⟨U,h,s,e⟩ := M.presheaf.exists_germ_eq (x := z) ((c z).symm 1)
  obtain ⟨V,i,p,t,k⟩ := near N z h ((d z).symm 1)
  change germ M s z h = _ at e
  let u := cutM M i s
  have one : c z (germ M u z p) = 1 := by unfold u; rw [gcut,e,LinearEquiv.apply_symm_apply]
  have two : d z (germ N t z p) = 1 := by rw [k,LinearEquiv.apply_symm_apply]
  have eq := value x (l.step c d) z p (pairSec M N u t)
  rw [l.pairFormula,one,two,mul_one,map_one,one_mul] at eq
  have b := value x c z p u
  have a := value x d z p t
  rw [one,map_one,one_mul] at b
  rw [two,map_one,one_mul] at a
  rw [← eq,← b,← a]
  unfold readG
  rw [l.pairFormula,map_mul]

theorem test (D : Net x.G.X) :
    LocalTest x M D ↔ ∃ A : Kxy, ∀ z : x.G.X, ∃ i : D.I, z ∈ D.U i ∧
      ∃ u : O z, IsUnit u ∧ atField x z u * vol x c z = wt x D i * A := by
  constructor
  · rintro ⟨v,h⟩
    refine ⟨readG x c v,fun z => ?_⟩
    obtain ⟨i,hi,V,p,s,g,e⟩ := h z
    refine ⟨i,hi,_,(coordUnit c s z p).mp g,?_⟩
    rw [← value x c z p s,e]
    unfold readG wt
    rw [map_smul,smul_eq_mul,map_mul]
  rintro ⟨A,h⟩
  obtain ⟨v,hv⟩ := ((rho x).surjective.comp (c (ξ x)).surjective) A
  refine ⟨v,fun z => ?_⟩
  obtain ⟨i,hi,u,hu,e⟩ := h z
  obtain ⟨V,p,s,hs⟩ := M.presheaf.exists_germ_eq (x := z) ((c z).symm u)
  change germ M s z p = _ at hs
  have eq : c z (germ M s z p) = u := by rw [hs,LinearEquiv.apply_symm_apply]
  refine ⟨i,hi,V,p,s,(coordUnit c s z p).mpr (eq.symm ▸ hu),fun q => ?_⟩
  apply (c (ξ x)).injective
  apply (rho x).injective
  refine (value x c z p s).trans ?_
  rw [eq,e,map_smul,smul_eq_mul,map_mul]
  exact congrArg (wt x D i * ·) hv.symm

end Coordinates

section Walls
open Successor63 IsLocalRing
abbrev wall (x : State f) := vanishing (infinitySet x)

theorem reduced (z : y.G.X) :
    idealAt (wall y) z = (Ideal.map (m.g.stalkMap z).hom (idealAt (wall x) (m.g z))).radical := by
  rw [← pull_eq,← radical_stalk,← Scheme.IdealSheafData.vanishingIdeal_support]
  apply congrArg (fun W : TopologicalSpace.Closeds y.G.X => idealAt (Scheme.IdealSheafData.vanishingIdeal W) z)
  rw [Scheme.IdealSheafData.support_comap]
  apply SetLike.coe_injective
  change closure (infinitySet y) = m.g ⁻¹' ((vanishing (Set.range (entry x.G))ᶜ).support : Set x.G.X)
  rw [boundary_support,(closedInfinity y).closure_eq,Set.preimage_compl]
  apply congrArg (fun s : Set y.G.X => sᶜ)
  ext t
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,(pointOver m w).symm⟩
  rintro ⟨w,h⟩
  have n : x.G.base.ι w ≠ a.pt := fun e => x.infinity _ a.mem ⟨w,e⟩
  exact ⟨w,(Successor.offPoint a m _ n).unique (pointOver m w) h.symm⟩

def Inc {A : Type} [CommRing A] (D : Ideal A) (u v : A) (b : ℕ) : Prop :=
  (b = 1 ∧ (D = Ideal.span {u} ∨ D = Ideal.span {v})) ∨
  (b = 2 ∧ D = Ideal.span {u*v})

theorem patchWall {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [IsNoetherianRing A] [IsDomain A] [IsNoetherianRing B] [IsDomain B]
    (r : A →+* B) [IsLocalHom r] (dim : ringKrullDim A = 2)
    (lift : ∀ {D : Type} [CommRing D] [IsLocalRing D] (i : A →+* D) (s : D →+* B)
      [IsLocalHom s], s.comp i = r → (∃ d ∈ D⁰, (maximalIdeal A).map i = Ideal.span {d}) →
      ∃ j : B →+* D, s.comp j = RingHom.id _ ∧ j.comp r = i)
    {e : B} (reg : e ∈ B⁰) (he : Ideal.map r (maximalIdeal A) = Ideal.span {e})
    {u v : A} (gen : maximalIdeal A = Ideal.span {u,v}) {D : Ideal A} {b : ℕ}
    (bd : Inc D u v b) (div : r u ∣ r v) :
    D.map r = Ideal.span {e^(b-1)} * (D.map r).radical := by
  rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    Ideal.span_pair_eq_span_left_iff_dvd.mpr div] at he
  have ne : r u ≠ 0 := by
    intro h
    rw [h,Ideal.span_singleton_eq_bot.mpr rfl] at he
    exact nonZeroDivisors.ne_zero reg (Ideal.span_singleton_eq_bot.mp he.symm)
  obtain ⟨t,ht⟩ := div
  obtain ⟨_,pr,two⟩ := local_branches gen r t ht.symm ne (chart_at r lift dim gen t ht.symm)
  have c : (Ideal.span {r v}).radical = Ideal.span {r v} := by
    rw [ht]
    by_cases h : IsUnit t
    · rw [← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr h,
        Ideal.mul_top,pr.radical]
    exact (two h).2
  rcases bd with ⟨rfl,h|h⟩|⟨rfl,h⟩
  · rw [h,Ideal.map_span,Set.image_singleton,pr.radical,Nat.sub_self,pow_zero,
      Ideal.span_singleton_one,Ideal.top_mul]
  · rw [h,Ideal.map_span,Set.image_singleton,c,Nat.sub_self,pow_zero,
      Ideal.span_singleton_one,Ideal.top_mul]
  have l : Ideal.span {r v} ≤ Ideal.span {r u} := (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton.mpr ⟨t,ht⟩)
  rw [h,Ideal.map_span,Set.image_singleton,map_mul,show 2-1 = (1:ℕ) from rfl,pow_one,
    ← he,← Ideal.span_singleton_mul_span_singleton,Ideal.radical_mul,pr.radical,c,inf_eq_right.mpr l]

theorem wallTransform {b : ℕ} (hb : Incident a b) (z : y.G.X) (e : O z) (re : e ∈ (O z)⁰)
    (he : idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e}) :
    Ideal.map (m.g.stalkMap z).hom (idealAt (wall x) (m.g z)) =
      Ideal.span {e^(b-1)} * idealAt (wall y) z := by
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  have := LocallyOfFiniteType.isLocallyNoetherian y.G.π
  let r := (m.g.stalkMap z).hom
  let I := vanishing ({a.pt} : Set x.G.X)
  rw [sameExceptional,pull_eq] at he
  rw [reduced m]
  by_cases hz : m.g z = a.pt
  swap
  · have top : idealAt I (m.g z) = ⊤ := by
      apply offSupport
      change m.g z ∉ ((vanishing {a.pt}).support : Set x.G.X)
      rw [Successor.centreSupport a]
      exact hz
    rw [top,Ideal.map_top] at he
    let l := Successor.same a m z hz
    have ker : RingHom.ker r = ⊥ := (RingHom.injective_iff_ker_eq_bot r).mp l.injective
    rw [Ideal.span_singleton_eq_top.mpr ((Ideal.span_singleton_eq_top.mp he.symm).pow _),
      Ideal.top_mul,← Ideal.map_radical_of_surjective (show Function.Surjective r from l.surjective) (by rw [ker]; exact bot_le),
      show (idealAt (wall x) (m.g z)).radical = idealAt (wall x) (m.g z) from boundary_rad _ _]
  have cen : idealAt I (m.g z) = maximalIdeal (O (m.g z)) := by
    rw [hz]; exact Division.atClosed _ (x.closed _ a.mem)
  have dim : ringKrullDim (O (m.g z)) = 2 := by rw [hz]; exact Point.dimension a
  have ad : ∃ u v : O (m.g z), maximalIdeal (O (m.g z)) = Ideal.span {u,v} ∧
      Inc (idealAt (wall x) (m.g z)) u v b := by rw [hz]; exact hb
  obtain ⟨u,v,gen,bd⟩ := ad
  have lift : ∀ {D : Type} [CommRing D] [IsLocalRing D] (i : O (m.g z) →+* D) (s : D →+* O z)
      [IsLocalHom s], s.comp i = r → (∃ d ∈ D⁰, (maximalIdeal (O (m.g z))).map i = Ideal.span {d}) →
      ∃ j : O z →+* D, s.comp j = RingHom.id _ ∧ j.comp r = i := by
    intro D _ _ i s _ h h'
    exact retract m.generic z i s h (by rw [cen]; exact h')
  rw [cen] at he
  have g := he
  rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at g
  rcases choose_chart u v r re g with div|div
  · exact patchWall r dim lift re he gen bd div
  apply patchWall r dim lift re he (gen.trans Ideal.span_pair_comm) _ div
  unfold Inc at bd ⊢
  rw [mul_comm v u]
  tauto

end Walls

section Wedges
open R27Canonical64
def bil {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (b : M [⋀^Fin 2]→ₗ[R] N) : M →ₗ[R] M →ₗ[R] N := by
  have h (a t u : M) : Function.update ![a,t] (0 : Fin 2) u = ![u,t] := by
    funext i; fin_cases i <;> simp
  have k (a t u : M) : Function.update ![a,t] (1 : Fin 2) u = ![a,u] := by
    funext i; fin_cases i <;> simp
  refine LinearMap.mk₂ R (fun a t => b ![a,t]) ?_ ?_ ?_ ?_
  · intro a c t
    simpa only [h] using b.map_update_add ![a,t] 0 a c
  · intro r a t
    simpa only [h] using b.map_update_smul ![a,t] 0 r a
  · intro a t s
    simpa only [k] using b.map_update_add ![a,t] 1 t s
  · intro r a t
    simpa only [k] using b.map_update_smul ![a,t] 1 r t

variable (x : State f) {U V : x.G.X.Opens}
abbrev W (U : x.G.X.Opens) := bil ((Forms.elementary (differentials x)).app U)
abbrev derivX := (Forms.dP x.G.π).postcomp (Forms.unitMap (Forms.P x.G.π))
abbrev dx (U : x.G.X.Opens) : Γ(x.G.X,U) →+ Γ(differentials x,U) :=
  (derivX x).d (X := Opposite.op U)
abbrev form {U : x.G.X.Opens} (a b : Γ(x.G.X,U)) :=
  W x U (dx x U a) (dx x U b)

theorem alternating (s : Γ(differentials x,U)) : W x U s s = 0 :=
  ((Forms.elementary (differentials x)).app U).map_eq_zero_of_eq ![s,s] (i := 0) (j := 1) rfl
    (by decide)

theorem product (a b : Γ(x.G.X,U)) :
    dx x U (a*b) = a • dx x U b + b • dx x U a :=
  (derivX x).d_mul (X := Opposite.op U) a b

theorem formRes (i : V ≤ U) (a b : Γ(x.G.X,U)) :
    cutM (K x) i (form x a b) = form x (res i a) (res i b) := by
  refine ((Forms.elementary (differentials x)).natural (homOfLE i) ![dx x U a,dx x U b]).trans ?_
  apply congrArg ((Forms.elementary (differentials x)).app V)
  funext j
  have eq (t : Γ(x.G.X,U)) : cutM (differentials x) i (dx x U t) = dx x V (res i t) :=
    ((derivX x).d_map (homOfLE i).op t).symm
  fin_cases j
  · exact eq a
  exact eq b

variable (c : StalkCoordinates (K x))

theorem simultaneous (z : x.G.X) (a b d : O z) :
    ∃ (U : x.G.X.Opens) (h : z ∈ U) (r s t : Γ(x.G.X,U)),
      atO U z h r = a ∧ atO U z h s = b ∧ atO U z h t = d := by
  obtain ⟨U,p,r,rfl⟩ := x.G.X.presheaf.exists_germ_eq (x := z) a
  obtain ⟨V,q,s,rfl⟩ := x.G.X.presheaf.exists_germ_eq (x := z) b
  obtain ⟨T,k,t,rfl⟩ := x.G.X.presheaf.exists_germ_eq (x := z) d
  exact ⟨U ⊓ V ⊓ T,⟨⟨p,q⟩,k⟩,res (inf_le_left.trans inf_le_left) r,
    res (inf_le_left.trans inf_le_right) s,res inf_le_right t,at_res _ _ _ _,at_res _ _ _ _,at_res _ _ _ _⟩

abbrev rf (U : x.G.X.Opens) (h : ξ x ∈ U) := readRing x U ⟨⟨_,h⟩⟩

theorem triple (a b d : Kxy) :
    ∃ (U : x.G.X.Opens) (h : ξ x ∈ U) (r s t : Γ(x.G.X,U)),
      rf x U h r = a ∧ rf x U h s = b ∧ rf x U h t = d := by
  obtain ⟨U,p,r,s,t,hr,hs,ht⟩ := simultaneous x (ξ x) (fieldMap x a) (fieldMap x b) (fieldMap x d)
  exact ⟨U,p,r,s,t,(congrArg (rho x) hr).trans ((fieldMap x).symm_apply_apply _),
    (congrArg (rho x) hs).trans ((fieldMap x).symm_apply_apply _),
    (congrArg (rho x) ht).trans ((fieldMap x).symm_apply_apply _)⟩

theorem pairing (a b : Kxy) :
    ∃ j : Kxy, ∀ (U : x.G.X.Opens) (h : ξ x ∈ U) (r s : Γ(x.G.X,U)),
      rf x U h r = a → rf x U h s = b → j = readG x c (germ (K x) (form x r s) (ξ x) h) := by
  obtain ⟨V,k,t,u,_,rfl,rfl,_⟩ := triple x a b 0
  refine ⟨readG x c (germ (K x) (form x t u) (ξ x) k),fun U h r s hr hs => ?_⟩
  let i : U ⊓ V ≤ U := inf_le_left
  let l : U ⊓ V ≤ V := inf_le_right
  have w : ξ x ∈ U ⊓ V := ⟨h,k⟩
  have same (d : Γ(x.G.X,U)) (e : Γ(x.G.X,V)) (eq : rf x U h d = rf x V k e) :
      res i d = res l e := by
    apply readRing_inj x _ ⟨⟨_,w⟩⟩
    change rho x (atO _ _ w _) = rho x (atO _ _ w _)
    rw [at_res,at_res]; exact eq
  rw [← gcut (K x) l (ξ x) w,← gcut (K x) i (ξ x) w (form x r s),formRes,formRes,
    same r t hr,same s u hs]

def jac (a b : Kxy) := (pairing x c a b).choose

theorem jacSec (h : ξ x ∈ U) (r s : Γ(x.G.X,U)) :
    jac x c (rf x U h r) (rf x U h s) = readG x c (germ (K x) (form x r s) (ξ x) h) :=
  (pairing x c _ _).choose_spec U h r s rfl rfl

theorem jacVal (z : x.G.X) (h : z ∈ U) (r s : Γ(x.G.X,U)) :
    jac x c (atField x z (atO U z h r)) (atField x z (atO U z h s)) =
      atField x z (c z (germ (K x) (form x r s) z h)) * vol x c z := by
  rw [atRead,atRead]
  exact (jacSec x c (inside x ⟨⟨z,h⟩⟩) r s).trans (value x c z h _)

theorem jacAdd (a b d : Kxy) : jac x c (a+b) d = jac x c a d + jac x c b d := by
  obtain ⟨U,h,r,s,t,rfl,rfl,rfl⟩ := triple x a b d
  rw [← map_add,jacSec,jacSec,jacSec]
  have eq : form x (r+s) t = form x r t + form x s t := by
    unfold form; rw [map_add,map_add,LinearMap.add_apply]
  rw [eq,show germ (K x) (form x r t + form x s t) (ξ x) h = _ from
    map_add ((K x).presheaf.germ U (ξ x) h).hom _ _]
  unfold readG
  rw [map_add,map_add]

theorem jacMul (a b d : Kxy) : jac x c (a*b) d = a * jac x c b d + b * jac x c a d := by
  obtain ⟨U,h,r,s,t,rfl,rfl,rfl⟩ := triple x a b d
  rw [← map_mul,jacSec,jacSec,jacSec]
  have eq : form x (r*s) t = r • form x s t + s • form x r t := by
    unfold form; rw [product,map_add,LinearMap.add_apply,map_smul,map_smul,
      LinearMap.smul_apply,LinearMap.smul_apply]
  rw [eq,show germ (K x) (r • form x s t + s • form x r t) (ξ x) h =
      germ (K x) (r • form x s t) (ξ x) h + germ (K x) (s • form x r t) (ξ x) h from
    map_add ((K x).presheaf.germ U (ξ x) h).hom _ _,gsmul,gsmul]
  unfold readG
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
  rfl

theorem jacAlt (a : Kxy) : jac x c a a = 0 := by
  obtain ⟨U,h,r,_,_,rfl,_⟩ := triple x a 0 0
  rw [jacSec,form,alternating,show germ (K x) (0 : Γ(K x,U)) (ξ x) h = 0 from
    map_zero ((K x).presheaf.germ U (ξ x) h).hom]
  unfold readG
  rw [map_zero,map_zero]

end Wedges

section Generation
open R27Canonical64 IsLocalRing

theorem lowPair {R A M N P : Type} [CommRing R] [CommRing A] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [IsLocalRing A]
    (i : R →+* A) (d : R → M) (span : Submodule.span R (Set.range d) = ⊤)
    (f : M →ₗ[R] N) (w : N →ₗ[R] N →ₗ[R] P) (l : P → A)
    (add : ∀ p q, l (p+q) = l p + l q) (mul : ∀ r p, l (r • p) = i r * l p)
    (small : ∀ p q, l (w (f (d p)) (f (d q))) ∈ maximalIdeal A) (a b : M) :
    l (w (f a) (f b)) ∈ maximalIdeal A := by
  have zero : l 0 = 0 := by simpa using mul 0 0
  have go (g : M →ₗ[R] P) (h : ∀ p, l (g (d p)) ∈ maximalIdeal A) (x : M) :
      l (g x) ∈ maximalIdeal A := by
    have hx : x ∈ Submodule.span R (Set.range d) := by rw [span]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨p,rfl⟩ := hy; exact h p
    | zero => rw [map_zero,zero]; exact Ideal.zero_mem _
    | add x y _ _ hx hy => rw [map_add,add]; exact Ideal.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul,mul]; exact Ideal.mul_mem_left _ _ hx
  exact go ((w.flip (f b)).comp f) (fun p => go ((w (f (d p))).comp f) (small p) b) a

variable (x : State f) (c : StalkCoordinates (K x)) (z : x.G.X)

theorem wedgeUnit :
    ∃ (U : x.G.X.Opens) (h : z ∈ U) (r s : Γ(differentials x,U)),
      IsUnit (c z (germ (K x) (W x U r s) z h)) := by
  obtain ⟨U,h,a,ha⟩ := R27Canonical64.basis x z
  obtain ⟨V,i,p,s,hs⟩ := near (K x) z h ((c z).symm 1)
  obtain ⟨T,j,k,w,hw⟩ := Forms.locallyLift (Forms.wedgePre (differentials x)) s z p
  obtain ⟨b,_⟩ := ha T (j.trans i)
  obtain ⟨u,hu⟩ := (Forms.topWedge b).surjective w
  have eq : u • W x T (b 0) (b 1) = cutM (K x) j s := by
    have hb : ![b 0,b 1] = ⇑b := by funext l; fin_cases l <;> rfl
    change u • Forms.includeW (differentials x) T (Forms.wedge _ T ![b 0,b 1]) = _
    rw [hb,← map_smul]
    exact (congrArg (Forms.includeW (differentials x) T) hu).trans hw
  have h1 : c z (germ (K x) (u • W x T (b 0) (b 1)) z k) = 1 := by
    rw [eq,gcut,hs,LinearEquiv.apply_symm_apply]
  rw [gsmul,map_smul,smul_eq_mul] at h1
  exact ⟨T,k,b 0,b 1,isUnit_of_mul_isUnit_right (h1.symm ▸ isUnit_one)⟩

theorem diffUnit :
    ∃ (U : x.G.X.Opens) (h : z ∈ U) (r s : Γ(x.G.X,U)),
      IsUnit (c z (germ (K x) (form x r s) z h)) := by
  obtain ⟨U,h,r,s,hg⟩ := wedgeUnit x c z
  let P := Forms.P x.G.π
  obtain ⟨V,i,p,u,hu⟩ := Forms.locallyLift P r z h
  obtain ⟨T,j,k,v,hv⟩ := Forms.locallyLift P (cutM (differentials x) i s) z p
  let l := j.trans i
  have e : Forms.embed P T (Forms.res P j u) = cutM (differentials x) l r := by
    rw [← Forms.embedRes,hu]
    exact Forms.resRes (differentials x).val j i r
  have e' : Forms.embed P T v = cutM (differentials x) l s :=
    hv.trans (Forms.resRes (differentials x).val j i s)
  have we : cutM (K x) l (W x U r s) =
      W x T (Forms.embed P T (Forms.res P j u)) (Forms.embed P T v) := by
    rw [e,e']
    refine ((Forms.elementary (differentials x)).natural (homOfLE l) ![r,s]).trans ?_
    apply congrArg ((Forms.elementary (differentials x)).app T)
    funext n; fin_cases n <;> rfl
  rw [← gcut (K x) l z k,we] at hg
  by_contra! bad
  let _ := Forms.alg x.G.π T
  let L := fun t : Γ(K x,T) => c z (germ (K x) t z k)
  have ad (r s) : L (r+s) = L r + L s :=
    (congrArg (c z) (map_add ((K x).presheaf.germ T z k).hom r s)).trans (map_add _ _ _)
  have mu (a : Γ(x.G.X,T)) (r) : L (a • r) = atO T z k a * L r :=
    (congrArg (c z) (gsmul _ _ _ a r)).trans (map_smul _ _ _)
  exact (lowPair (atO T z k) (KaehlerDifferential.D ℚ Γ(x.G.X,T))
    (KaehlerDifferential.span_range_derivation _ _) (Forms.embed P T) (W x T) L ad mu
    (bad T k) (Forms.res P j u) v) hg

end Generation

section Symbols
open IsLocalRing R27Canonical64
structure Symbol (R : Type) [CommRing R] where
  j : R → R → R
  add : ∀ a b d, j (a+b) d = j a d + j b d
  mul : ∀ a b d, j (a*b) d = a * j b d + b * j a d
  alt : ∀ a, j a a = 0
  skew : ∀ a b, j a b = -j b a

def bracket (x : State f) (c : StalkCoordinates (K x)) : Symbol Kxy where
  j := jac x c
  add := jacAdd x c
  mul := jacMul x c
  alt := jacAlt x c
  skew a b := by
    obtain ⟨U,h,r,s,_,rfl,rfl,_⟩ := triple x a b 0
    have e := alternating x (dx x U r + dx x U s)
    rw [map_add (W x U),LinearMap.add_apply,map_add,map_add,alternating,alternating,zero_add,add_zero] at e
    have k : form x r s = -form x s r := eq_neg_of_add_eq_zero_left e
    rw [jacSec,jacSec,k,show germ (K x) (-form x s r) (ξ x) h = -germ (K x) (form x s r) (ξ x) h
      from map_neg ((K x).presheaf.germ U (ξ x) h).hom _]
    unfold readG
    rw [map_neg,map_neg]

structure Lattice {A : Type} [CommRing A] (i : A →+* Kxy) (J : Symbol Kxy) (v : Kxy) where
  nz : v ≠ 0
  symb : Symbol A
  eq : ∀ a b, J.j (i a) (i b) = i (symb.j a b) * v
  prim : ∃ a b, IsUnit (symb.j a b)

theorem lattice (x : State f) (c : StalkCoordinates (K x)) (z : x.G.X) :
    Nonempty (Lattice (atField x z) (bracket x c) (vol x c z)) := by
  let i := atField x z
  let J := bracket x c
  let v := vol x c z
  have nz := vol_ne x c (canonical x).1 z
  have calcJ (a b : O z) : ∃ t, J.j (i a) (i b) = i t * v := by
    obtain ⟨U,p,r,s,_,rfl,rfl,_⟩ := simultaneous x z a b 0
    exact ⟨_,jacVal x c z p r s⟩
  choose j hj using calcJ
  have cancel (a b : O z) (eq : i a * v = i b * v) : a = b :=
    atField_inj x z (mul_right_cancel₀ nz eq)
  refine ⟨nz,⟨j,?_,?_,?_,?_⟩,hj,?_⟩
  · intro a b d
    apply cancel
    rw [← hj,map_add,J.add,hj,hj,map_add,add_mul]
  · intro a b d
    apply cancel
    rw [← hj,map_mul,J.mul,hj,hj,map_add,map_mul,map_mul]
    ring
  · intro a
    apply cancel
    rw [← hj,J.alt,map_zero,zero_mul]
  · intro a b
    apply cancel
    rw [← hj,J.skew,hj,map_neg,neg_mul]
  obtain ⟨U,h,r,s,hu⟩ := diffUnit x c z
  let a := atO U z h r
  let b := atO U z h s
  have eq : j a b = c z (germ (K x) (form x r s) z h) :=
    cancel _ _ ((hj a b).symm.trans (jacVal x c z h r s))
  exact ⟨a,b,show IsUnit (j a b) by rw [eq]; exact hu⟩

variable {A B : Type} [CommRing A] [CommRing B]

def tangent (i : A →+* B) (D : A → B)
    (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = i x * D y + i y * D x) : A →+* DualNumber B where
  toFun a := ⟨i a,D a⟩
  map_add' a b := TrivSqZeroExt.ext (map_add i a b) (add a b)
  map_mul' a b := TrivSqZeroExt.ext (map_mul i a b)
    ((mul a b).trans (congrArg (_ + ·) (mul_comm _ _)))
  map_zero' := TrivSqZeroExt.ext (map_zero i) (by
    have h := mul 0 0
    simpa using h)
  map_one' := TrivSqZeroExt.ext (map_one i) (by
    have h := mul 1 1
    rw [one_mul,map_one,one_mul] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm)

open MvPolynomial in
theorem fieldExt (D E : Kxy → Kxy)
    (da : ∀ x y, D (x+y) = D x + D y)
    (dm : ∀ x y, D (x*y) = x * D y + y * D x)
    (ea : ∀ x y, E (x+y) = E x + E y)
    (em : ∀ x y, E (x*y) = x * E y + y * E x)
    (h : ∀ i : Fin 2, D (inc (X i)) = E (inc (X i))) : ∀ x, D x = E x := by
  let r := tangent (RingHom.id Kxy) D da dm
  let s := tangent (RingHom.id Kxy) E ea em
  have e : r = s := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors BinaryPolynomial)
    apply MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _)
    exact fun i => TrivSqZeroExt.ext rfl (h i)
  exact fun x => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e x)

open MvPolynomial in
theorem compareJac (P Q : Symbol Kxy) (t : Kxy)
    (h : P.j (inc (X 0)) (inc (X 1)) = t * Q.j (inc (X 0)) (inc (X 1))) :
    ∀ a b, P.j a b = t * Q.j a b := by
  have go (b : Kxy) (e : ∀ i : Fin 2, P.j (inc (X i)) b = t * Q.j (inc (X i)) b) :
      ∀ a, P.j a b = t * Q.j a b := by
    apply fieldExt _ _ (fun a c => P.add a c b) (fun a c => P.mul a c b) _ _ e
    · intro a c; rw [Q.add,mul_add]
    intro a c; rw [Q.mul]; ring
  have base (i k : Fin 2) : P.j (inc (X i)) (inc (X k)) = t * Q.j (inc (X i)) (inc (X k)) := by
    fin_cases i <;> fin_cases k
    · rw [P.alt,Q.alt,mul_zero]
    · exact h
    · rw [P.skew,Q.skew,mul_neg]; exact congrArg Neg.neg h
    rw [P.alt,Q.alt,mul_zero]
  intro a b
  apply go b _ a
  intro i
  rw [P.skew,Q.skew,go _ (fun k => base k i),mul_neg]

open MvPolynomial in
theorem normal_ne {i : A →+* Kxy} {J : Symbol Kxy} {v : Kxy} (H : Lattice i J v) :
    J.j (inc (X 0)) (inc (X 1)) ≠ 0 := by
  intro e
  have z := compareJac J J 0 (by rw [e,zero_mul])
  obtain ⟨a,b,u⟩ := H.prim
  exact (mul_ne_zero (u.map i).ne_zero H.nz)
    ((H.eq _ _).symm.trans ((z (i a) (i b)).trans (zero_mul _)))

end Symbols

section ActualChart
open IsLocalRing Successor63 Polynomial
variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]

/-- The closed centre may have nontrivial residue extension. The residue of
the point above it need not even be algebraic. -/
theorem centreZero {F : Type} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]
    (η : F ≃+* ResidueField A) (r : A →+* B) [IsLocalHom r]
    {u v : A} (gen : maximalIdeal A = Ideal.span {u,v})
    (D : A → B) (ad : ∀ x y, D (x+y) = D x + D y)
    (mu : ∀ x y, D (x*y) = r x * D y + r y * D x)
    (du : D u ∈ maximalIdeal B) (dv : D v ∈ maximalIdeal B) (a : A) :
    D a ∈ maximalIdeal B := by
  let k := ResidueField B
  let q := (residue B).comp r
  let S := tangent q (fun a => residue B (D a))
    (fun x y => by rw [ad,map_add]) (fun x y => by rw [mu,map_add,map_mul,map_mul]; rfl)
  have ker (x : A) (hx : x ∈ maximalIdeal A) : S x = 0 := by
    apply TrivSqZeroExt.ext
    · apply (residue_eq_zero_iff _).mpr
      change x ∈ (maximalIdeal B).comap r
      rw [maximalIdeal_comap]; exact hx
    change residue B (D x) = 0
    apply (residue_eq_zero_iff _).mpr
    rw [gen] at hx
    obtain ⟨c,d,h⟩ := Ideal.mem_span_pair.mp hx
    have left (t : A) (ht : t ∈ maximalIdeal A) : r t ∈ maximalIdeal B := by
      change t ∈ (maximalIdeal B).comap r
      rw [maximalIdeal_comap]; exact ht
    rw [← h,ad,mu,mu]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ du)
      (Ideal.mul_mem_right _ _ (left _ (by rw [gen]; exact Ideal.subset_span (by simp)))))
      (Ideal.add_mem _ (Ideal.mul_mem_left _ _ dv)
      (Ideal.mul_mem_right _ _ (left _ (by rw [gen]; exact Ideal.subset_span (by simp)))))
  let l := (Ideal.Quotient.lift (maximalIdeal A) S ker).comp η.toRingHom
  let p := (TrivSqZeroExt.fstHom k k k).toRingHom
  let kAlg : Algebra ℚ k := ((p.comp l).comp (algebraMap ℚ F)).toAlgebra
  let t := (TrivSqZeroExt.inlHom k k).comp (p.comp l)
  have nil : IsNilpotent (RingHom.ker p) := ⟨2,TrivSqZeroExt.kerIdeal_sq k k⟩
  have e : l = t := (Origin62.Residue.lift p TrivSqZeroExt.fst_surjective nil (p.comp l)).unique
    rfl (RingHom.ext fun _ => rfl)
  obtain ⟨x,hx⟩ := η.surjective (residue A a)
  have hx' : l x = S a := by
    exact congrArg (Ideal.Quotient.lift (maximalIdeal A) S ker) hx
  apply (residue_eq_zero_iff _).mp
  exact congrArg TrivSqZeroExt.snd (hx'.symm.trans (DFunLike.congr_fun e x))

def Detect (u v : A) : Prop :=
  ∀ D : A → A, (∀ x y, D (x+y) = D x + D y) →
    (∀ x y, D (x*y) = x * D y + y * D x) →
    D u ∈ maximalIdeal A → D v ∈ maximalIdeal A → ∀ a, D a ∈ maximalIdeal A

theorem chartDetect {F : Type} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]
    (η : F ≃+* ResidueField A) (r : A →+* B) [IsLocalHom r]
    {u v : A} (gen : maximalIdeal A = Ideal.span {u,v}) (t : B) (eq : r u * t = r v)
    (loc : let k := toChart r t eq
           let _ := k.toAlgebra
           IsLocalization ((maximalIdeal B).comap k).primeCompl B) :
    Detect (r u) t := by
  intro D ad mu du dt b
  have dv : D (r v) ∈ maximalIdeal B := by
    rw [← eq,mu]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ dt) (Ideal.mul_mem_left _ _ du)
  have old := centreZero η r gen (D ∘ r)
    (fun x y => by simp only [Function.comp_apply,map_add,ad])
    (fun x y => by simp only [Function.comp_apply,map_mul,mu]) du dv
  let k := toChart r t eq
  let _ := k.toAlgebra
  let M := ((maximalIdeal B).comap k).primeCompl
  have localize : IsLocalization M B := loc
  have all (z : Chart u v) : D (k z) ∈ maximalIdeal B := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    let e := eval₂RingHom r t
    change D (e p) ∈ maximalIdeal B
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,ad]; exact Ideal.add_mem _ ha hb
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,show e (C a) = r a by simp [e],
        show e X = t by simp [e],mu]
      apply Ideal.add_mem _ _ (Ideal.mul_mem_left _ _ (old a))
      apply Ideal.mul_mem_left
      induction n with
      | zero =>
        have h := mu 1 1
        rw [one_mul,one_mul] at h
        rw [pow_zero,(add_left_cancel ((add_zero _).trans h)).symm]; exact Ideal.zero_mem _
      | succ n ih =>
        rw [pow_succ,mu]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ dt) (Ideal.mul_mem_left _ _ ih)
  obtain ⟨⟨p,s⟩,h⟩ := IsLocalization.surj M b
  change b * k s.val = k p at h
  have w := all p
  rw [← h,mu] at w
  have l : k s.val * D b ∈ maximalIdeal B :=
    by simpa only [add_sub_cancel_left] using (maximalIdeal B).sub_mem w (Ideal.mul_mem_left _ b (all s.val))
  exact (maximalIdeal.isMaximal B).isPrime.mem_or_mem l |>.resolve_left s.property

theorem unitJac {u v : A} (det : Detect u v) (J : Symbol A) (prim : ∃ a b, IsUnit (J.j a b)) :
    IsUnit (J.j u v) := by
  by_contra bad
  have go (y : A) := det (fun x => J.j x y) (fun x z => J.add x z y) (fun x z => J.mul x z y)
  have rev (x y : A) (h : J.j x y ∈ maximalIdeal A) : J.j y x ∈ maximalIdeal A := by
    rw [J.skew]; exact (maximalIdeal A).neg_mem h
  have diag (x : A) : J.j x x ∈ maximalIdeal A := by rw [J.alt]; exact Ideal.zero_mem _
  obtain ⟨p,q,h⟩ := prim
  exact (go q (rev _ _ (go u (diag u) (rev _ _ bad) q)) (rev _ _ (go v bad (diag v) q)) p) h

end ActualChart

section Jacobian
open R27Canonical64 IsLocalRing Successor63
variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  {i : A →+* Kxy} {o : B →+* Kxy} {P Q : Symbol Kxy} {V W' t : Kxy}

theorem patchDet [IsDomain A] [IsNoetherianRing A]
    {F : Type} [Field F] [Algebra ℚ F] [Module.Finite ℚ F]
    (η : F ≃+* ResidueField A) (r : A →+* B) [IsLocalHom r]
    (X : Lattice i P V) (Y : Lattice o Q W') (compat : ∀ a, o (r a) = i a)
    (cmp : ∀ a b, P.j a b = t * Q.j a b)
    (dim : ringKrullDim A = 2)
    (lift : ∀ {D : Type} [CommRing D] [IsLocalRing D] (i : A →+* D) (s : D →+* B)
      [IsLocalHom s], s.comp i = r → (∃ d ∈ D⁰, (maximalIdeal A).map i = Ideal.span {d}) →
      ∃ j : B →+* D, s.comp j = RingHom.id _ ∧ j.comp r = i)
    {e : B} (reg : e ∈ B⁰) (he : Ideal.map r (maximalIdeal A) = Ideal.span {e})
    {u v : A} (gen : maximalIdeal A = Ideal.span {u,v}) (div : r u ∣ r v) :
    ∃ w : B, IsUnit w ∧ V = o (e*w) * (t*W') := by
  rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    Ideal.span_pair_eq_span_left_iff_dvd.mpr div] at he
  obtain ⟨w₀,hw₀,hru⟩ := Division.generators reg he.symm
  obtain ⟨s,hs⟩ := div
  have old : Detect u v := fun D ad mu h k => centreZero η (RingHom.id A) gen D ad mu h k
  have new := chartDetect η r gen s hs.symm (chart_at r lift dim gen s hs.symm)
  have hx := (unitJac old X.symb X.prim).map r
  have hy := unitJac new Y.symb Y.prim
  have det : Y.symb.j (r u) (r v) = r u * Y.symb.j (r u) s := by
    rw [hs,Y.symb.skew,Y.symb.mul,Y.symb.alt,mul_zero,add_zero,
      Y.symb.skew s, mul_neg,neg_neg]
  let a := r (X.symb.j u v)
  let b := Y.symb.j (r u) s
  have ha : IsUnit a := hx
  have inv : IsUnit (Ring.inverse a) := isUnit_iff_exists_inv.mpr ⟨a,Ring.inverse_mul_cancel _ ha⟩
  refine ⟨w₀*b*Ring.inverse a,(hw₀.mul hy).mul inv,?_⟩
  have eq : o a * V = t * (o (e*w₀*b) * W') := by
    unfold a b
    rw [compat,← X.eq,cmp,← compat,← compat, Y.eq,det,← hru]
  apply (ha.map o).mul_right_inj.mp
  rw [eq,← mul_assoc (o a) (o _) (t*W'),← map_mul,show a*(e*(w₀*b*Ring.inverse a)) = e*w₀*b by
    rw [show a*(e*(w₀*b*Ring.inverse a)) = (Ring.inverse a*a)*(e*w₀*b) by ring,
      Ring.inverse_mul_cancel _ ha,one_mul]]
  ring

omit [IsLocalRing A] [IsLocalRing B] in
theorem outsideDet (r : A →+* B) (onto : Function.Surjective r)
    (X : Lattice i P V) (Y : Lattice o Q W') (compat : ∀ a, o (r a) = i a)
    (inj : Function.Injective o) (cmp : ∀ a b, P.j a b = t * Q.j a b)
    {e : B} (he : IsUnit e) :
    ∃ w : B, IsUnit w ∧ V = o (e*w) * (t*W') := by
  have eq (a b : A) : o (r (X.symb.j a b)) * V = o (Y.symb.j (r a) (r b)) * (t*W') := by
    rw [compat,← X.eq,cmp,← compat,← compat,Y.eq]; ring
  obtain ⟨u,v,h⟩ := X.prim
  obtain ⟨a,b,k⟩ := Y.prim
  obtain ⟨p,rfl⟩ := onto a
  obtain ⟨q,rfl⟩ := onto b
  let l := r (X.symb.j u v)
  let d := Y.symb.j (r u) (r v)
  have hl : IsUnit l := h.map r
  have hd : IsUnit d := by
    have pair : o (l * Y.symb.j (r p) (r q)) * V = o (d * r (X.symb.j p q)) * V := by
      unfold l d
      rw [map_mul,map_mul,mul_comm (o (r (X.symb.j u v))),mul_assoc,eq u v, mul_assoc,eq p q]; ring
    have b' := inj (mul_right_cancel₀ X.nz pair)
    exact isUnit_of_mul_isUnit_left (b' ▸ hl.mul k : IsUnit (d * r (X.symb.j p q)))
  obtain ⟨w,hw⟩ := (show l*e ∣ d from (hl.mul he).dvd)
  have hw' : IsUnit w := isUnit_of_mul_isUnit_right (hw ▸ hd : IsUnit (l*e*w))
  refine ⟨w,hw',?_⟩
  apply (hl.map o).mul_right_inj.mp
  rw [← mul_assoc (o l) (o (e*w)),← map_mul,← mul_assoc l e w,← hw]
  exact eq u v

attribute [local instance] Centre.field Centre.alg Centre.fin

theorem determinantStep {b : ℕ} (hb : Incident a b) (c : StalkCoordinates (K x))
    (d : StalkCoordinates (K y)) :
    ∃ t : Kxy, t ≠ 0 ∧ (∀ u v, jac x c u v = t * jac y d u v) ∧
    ∀ (z : y.G.X) (e : O z), e ∈ (O z)⁰ →
      idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e} →
      ∃ w : O z, IsUnit w ∧ vol x c (m.g z) = atField y z (e*w) * (t * vol y d z) := by
  have := LocallyOfFiniteType.isLocallyNoetherian x.G.π
  obtain ⟨L⟩ := lattice x c (ξ x)
  obtain ⟨R⟩ := lattice y d (ξ y)
  let X := bracket x c
  let Y := bracket y d
  let t := X.j (inc (MvPolynomial.X 0)) (inc (MvPolynomial.X 1)) /
    Y.j (inc (MvPolynomial.X 0)) (inc (MvPolynomial.X 1))
  have cmp := compareJac X Y t (div_mul_cancel₀ _ (normal_ne R)).symm
  refine ⟨t,div_ne_zero (normal_ne L) (normal_ne R),cmp,?_⟩
  intro z e re he
  obtain ⟨p⟩ := lattice x c (m.g z)
  obtain ⟨q⟩ := lattice y d z
  let r := (m.g.stalkMap z).hom
  let I := vanishing ({a.pt} : Set x.G.X)
  rw [sameExceptional,pull_eq] at he
  by_cases hz : m.g z = a.pt
  swap
  · have top : idealAt I (m.g z) = ⊤ := by
      apply offSupport
      change m.g z ∉ ((vanishing {a.pt}).support : Set x.G.X)
      rw [Successor.centreSupport a]
      exact hz
    rw [top,Ideal.map_top] at he
    exact outsideDet r (Successor.same a m z hz).surjective p q (readPull m z)
      (atField_inj y z) cmp (Ideal.span_singleton_eq_top.mp he.symm)
  have cen : idealAt I (m.g z) = maximalIdeal (O (m.g z)) := by
    rw [hz]; exact Division.atClosed _ (x.closed _ a.mem)
  have dim : ringKrullDim (O (m.g z)) = 2 := by rw [hz]; exact Point.dimension a
  have ad : ∃ u v : O (m.g z), maximalIdeal (O (m.g z)) = Ideal.span {u,v} := by
    rw [hz]; obtain ⟨u,v,h,_⟩ := hb; exact ⟨u,v,h⟩
  obtain ⟨u,v,gen⟩ := ad
  have field : Nonempty (a.K ≃+* ResidueField (O (m.g z))) := by rw [hz]; exact ⟨a.residue⟩
  obtain ⟨η⟩ := field
  have lift : ∀ {D : Type} [CommRing D] [IsLocalRing D] (i : O (m.g z) →+* D) (s : D →+* O z)
      [IsLocalHom s], s.comp i = r → (∃ d ∈ D⁰, (maximalIdeal (O (m.g z))).map i = Ideal.span {d}) →
      ∃ j : O z →+* D, s.comp j = RingHom.id _ ∧ j.comp r = i := by
    intro D _ _ i s _ h h'
    exact retract m.generic z i s h (by rw [cen]; exact h')
  rw [cen] at he
  have g := he
  rw [gen,Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at g
  rcases choose_chart u v r re g with div|div
  · exact patchDet η r p q (readPull m z) cmp dim lift re he gen div
  exact patchDet η r p q (readPull m z) cmp dim lift re he (gen.trans Ideal.span_pair_comm) div

end Jacobian

section Combination
open R27Canonical64

structure Data (x : State f) where
  c : StalkCoordinates (K x)
  w : StalkCoordinates (wallLine x)
  l : StalkCoordinates x.L
  s : Γ(wallLine x,⊤)
  wallSpec : ∀ z, let b := w z (germ (wallLine x) s z trivial)
                  idealAt (wall x) z = Ideal.span {b} ∧ b ∈ (O z)⁰
  laws : TensorLaws x.L
  laws' : TensorLaws (tensor (wallLine x) x.L)

theorem dataExists (x : State f) : Nonempty (Data x) := by
  obtain ⟨A,_⟩ := Frames.localFrames _ (canonical x).1
  obtain ⟨B,_⟩ := Frames.localFrames _ x.line
  obtain ⟨l,s,h⟩ := wallIsLine x
  choose w hw using h
  exact ⟨A.basis,w,B.basis,s,hw,Classical.choice (lawsOfLine _ x.line),
    Classical.choice (lawsOfLine _ (tensorLine l x.line))⟩

namespace Data
variable (C : Data x)
abbrev δ (z : x.G.X) := C.w z (germ (wallLine x) C.s z trivial)
abbrev pen (z : x.G.X) := C.l z (germ x.L (x.s 1) z trivial)
abbrev coeff (z : x.G.X) := C.δ z * C.pen z
abbrev lower := C.laws.step C.w C.l
abbrev whole : StalkCoordinates (fixed x) := C.laws'.step C.c C.lower
abbrev anchor := readG x C.lower (germ _ (pairSec (wallLine x) x.L C.s (x.s 1)) (ξ x) trivial)

theorem anchorAt (z : x.G.X) :
    atField x z (C.coeff z) * vol x C.lower z = C.anchor := by
  have e := value x C.lower z (U := ⊤) trivial (pairSec (wallLine x) x.L C.s (x.s 1))
  unfold lower at e
  erw [C.laws.pairFormula C.w C.l C.s (x.s 1)] at e
  exact e.symm

theorem anchor_ne : C.anchor ≠ 0 := by
  have nz : C.δ (ξ x) ≠ 0 := nonZeroDivisors.ne_zero (C.wallSpec _).2
  obtain ⟨e,he⟩ := planeDen x
  obtain ⟨u,hu,eq⟩ := Division.frames e (C.l (ξ x))
  have unit : IsUnit (C.pen (ξ x)) := by unfold pen; rw [eq]; exact hu.mul he
  unfold anchor lower readG
  erw [C.laws.pairFormula C.w C.l C.s (x.s 1)]
  exact (map_ne_zero_iff _ (rho x).injective).mpr (mul_ne_zero nz unit.ne_zero)
end Data

theorem pairChange (C : Data x) (D : Data y) {b : ℕ} (hb : Incident a b)
    (z : y.G.X) (e : O z) (re : e ∈ (O z)⁰)
    (he : idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e}) :
    ∃ u : O z, IsUnit u ∧
      (m.g.stalkMap z).hom (C.coeff (m.g z)) = e^(b+a.k-2+1) * (u * D.coeff z) ∧
      ∃ w₀ : O z, IsUnit w₀ ∧ ∀ i, Division.values m.g z (C.l (m.g z)) i =
        e^a.k * (w₀ * D.l z (germ y.L (y.s i) z trivial)) := by
  obtain ⟨v,hv,eq⟩ := orderedUnit m z e re he (C.l (m.g z)) (D.l z)
  have old : idealAt (wall x) (m.g z) = Ideal.span {C.δ (m.g z)} := (C.wallSpec _).1
  have new : idealAt (wall y) z = Ideal.span {D.δ z} := (D.wallSpec _).1
  have hw := wallTransform m hb z e re he
  rw [old,new,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_mul_span_singleton] at hw
  obtain ⟨w,uw,ew⟩ := Division.generators (mul_mem (pow_mem re (b-1)) (D.wallSpec z).2) hw.symm
  have ep : b-1+a.k = b+a.k-2+1 := by
    have hk := a.pos
    obtain ⟨_,_,_,z⟩ := hb
    rcases z with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  refine ⟨w*v,uw.mul hv,?_,v,hv,eq⟩
  have l : (m.g.stalkMap z).hom (C.pen (m.g z)) = e^a.k * (v * D.pen z) := eq 1
  unfold Data.coeff
  rw [map_mul,ew,l,← ep,pow_add]
  ring

theorem balance {A : Type} [CommRing A] (i : A →+* Kxy) (n : ℕ) (e u w : A)
    (hu : IsUnit u) (hw : IsUnit w)
    (c d t p q k l h : Kxy) (nc : c ≠ 0) (_nd : d ≠ 0) (nt : t ≠ 0)
    (old : i e ^ (n+1) * (i u * h) * p = c)
    (new : h * q = d) (det : k = i (e*w) * (t*l)) :
    ∃ v : A, IsUnit v ∧ i v * (l*q) = i e ^ n * (d / (c*t)) * (k*p) := by
  obtain ⟨v,hv⟩ := (show u ∣ w from hu.dvd)
  have unit := isUnit_of_mul_isUnit_right (hv ▸ hw : IsUnit (u*v))
  refine ⟨v,unit,?_⟩
  have nz := mul_ne_zero nc nt
  rw [det,hv,map_mul,map_mul,← mul_div_assoc,mul_comm (_ / _),← mul_div_assoc]
  apply (eq_div_iff nz).mpr
  rw [← old,← new,pow_succ]
  ring

theorem fixedStep (C : Data x) (D : Data y) {b : ℕ} (hb : Incident a b) :
    ∃ t : Kxy, t ≠ 0 ∧ ∀ (z : y.G.X) (e : O z), e ∈ (O z)⁰ →
    idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e} →
    ∃ v : O z, IsUnit v ∧ atField y z v * vol y D.whole z =
      atField y z e ^ (b+a.k-2) * t * vol x C.whole (m.g z) := by
  obtain ⟨t,nt,_,det⟩ := determinantStep m hb C.c D.c
  refine ⟨D.anchor / (C.anchor*t),div_ne_zero D.anchor_ne (mul_ne_zero C.anchor_ne nt),?_⟩
  intro z e re he
  obtain ⟨w,hw,hk⟩ := det z e re he
  obtain ⟨u,hu,ep,_⟩ := pairChange m C D hb z e re he
  have eq := C.anchorAt (m.g z)
  rw [← readPull m,ep,map_mul,map_pow,map_mul] at eq
  unfold Data.whole
  rw [volPair y D.c D.lower D.laws',volPair x C.c C.lower C.laws']
  exact balance (atField y z) _ e u w hu hw _ _ _ _ _ _ _ _ C.anchor_ne D.anchor_ne nt
    eq (D.anchorAt z) hk

end Combination

section Move

theorem backOpen (D : Net x.G.Y) (p : D.I) (z : y.G.X) :
    z ∈ ((D.back m.p).back y.G.j).U p ↔ m.g z ∈ (D.back x.G.j).U p := by
  change (y.G.j ≫ m.p) z ∈ D.U p ↔ (m.g ≫ x.G.j) z ∈ D.U p
  rw [m.fibre.w]

theorem productWeight (D : Net x.G.Y) (E : Net y.G.Y) (b : ℕ) (p : D.I) (i : E.I) :
    wt y ((advance m D E b).back y.G.j) (p,i) =
      wt x (D.back x.G.j) p * wt y (E.dual.back y.G.j) i ^ (b+a.k-2) := by
  rw [← weightBack m]
  change rho y ((y.G.j.stalkMap (ξ y)).hom
    ((D.back m.p).f p _ * E.dual.f i _ ^ (b+a.k-2))) = _
  rw [map_mul,map_pow,map_mul,map_pow]
  rfl

/-- A single scalar at the generic point. The implication preserves every
chosen old frame and every exceptional chart through the test point. -/
theorem transport (D : Net x.G.Y) (E : Net y.G.Y) {b : ℕ} (hb : Incident a b)
    (he : Represents m E) (C : Data x) (F : Data y) :
    ∃ (ι : DivLine.Frame (exceptional m) ≃ E.I) (r t : Kxy),
      r ≠ 0 ∧ t ≠ 0 ∧ (∀ i, E.U (ι i) = i.U) ∧
      ∀ (A : Kxy) (z : y.G.X) (p : D.I) (i : DivLine.Frame (exceptional m)),
      m.g z ∈ (D.back x.G.j).U p → y.G.j z ∈ i.U →
      ∀ u : O (m.g z), IsUnit u →
      atField x (m.g z) u * vol x C.whole (m.g z) = wt x (D.back x.G.j) p * A →
      z ∈ ((advance m D E b).back y.G.j).U (p,ι i) ∧
      ∃ v : O z, IsUnit v ∧ atField y z v * vol y F.whole z =
        wt y ((advance m D E b).back y.G.j) (p,ι i) * (t * (A * r^(b+a.k-2))) := by
  obtain ⟨ι,r,nr,hu,eq⟩ := commonRatio m E he
  obtain ⟨t,nt,h⟩ := fixedStep m C F hb
  refine ⟨ι,r,t,nr,nt,hu,?_⟩
  intro A z p i hp hi u un old
  have l : y.G.j z ∈ E.U (ι i) := by rw [hu]; exact hi
  obtain ⟨heq,reg⟩ := equation m i z hi
  obtain ⟨w,hw,new⟩ := h z _ reg heq
  refine ⟨⟨(backOpen m D p z).mpr hp,l⟩,(m.g.stalkMap z).hom u * w,
    (un.map _).mul hw,?_⟩
  rw [map_mul,readPull,mul_assoc,new,eq i z hi,mul_pow,productWeight]
  rw [← mul_assoc, mul_right_comm (atField x _ u),old]
  ring

theorem move (D : Net x.G.Y) (E : Net y.G.Y) {b : ℕ} (hb : Incident a b)
    (he : Represents m E) (ih : LocalTest x (fixed x) (D.back x.G.j)) :
    LocalTest y (fixed y) ((advance m D E b).back y.G.j) := by
  obtain ⟨C⟩ := dataExists x
  obtain ⟨F⟩ := dataExists y
  obtain ⟨ι,r,t,_,_,_,act⟩ := transport m D E hb he C F
  obtain ⟨A,old⟩ := (test x C.whole _).mp ih
  apply (test y F.whole _).mpr
  refine ⟨t*(A*r^(b+a.k-2)),fun z => ?_⟩
  obtain ⟨p,hp,u,un,e⟩ := old (m.g z)
  obtain ⟨i,hi⟩ := covered _ m.blow.cartier (y.G.j z)
  exact ⟨(p,ι i),act A z p i hp hi u un e⟩

end Move


section Power
abbrev power (y : State f) (E : Net y.G.Y) (n : ℕ) := (E.dual.pow n).back y.G.j
abbrev oneSheaf (y : State f) : y.G.X.Modules := SheafOfModules.unit y.G.X.ringCatSheaf

/-- A genuine map to the structure sheaf. Its stalk image is the ordinary
power of the ideal, including where the exceptional equation is a nonunit. -/
def Cuts (y : State f) (H : y.G.X.Modules) (I : y.G.X.IdealSheafData) (n : ℕ) : Prop :=
  ∃ j : H ⟶ oneSheaf y, ∀ z : y.G.X, ∃ l : stalk H z →ₗ[O z] O z,
    (∀ (U : y.G.X.Opens) (h : z ∈ U) (s : Γ(H,U)), l (germ H s z h) = atO U z h (j.app U s)) ∧
    Function.Injective l ∧ Set.range l = (↑(idealAt I z ^ n) : Set (O z))

def CutsAt (y : State f) (H : y.G.X.Modules) (I : y.G.X.IdealSheafData) (n : ℕ)
    (d : StalkCoordinates H) (r : Kxy) : Prop :=
  ∃ j : H ⟶ oneSheaf y, ∀ z : y.G.X, ∃ l : stalk H z →ₗ[O z] O z,
    (∀ (U : y.G.X.Opens) (h : z ∈ U) (s : Γ(H,U)), l (germ H s z h) = atO U z h (j.app U s)) ∧
    Function.Injective l ∧ (∀ v, atField y z (l v) = image y d z v * r^n) ∧
    Set.range l = (↑(idealAt I z ^ n) : Set (O z))

theorem idealPowerAt (E : Net y.G.Y) (n : ℕ)
    (ι : DivLine.Frame (exceptional m) ≃ E.I) (r : Kxy)
    (opn : ∀ i, E.U (ι i) = i.U)
    (eq : ∀ i z (h : y.G.j z ∈ i.U), atField y z (eqn m i z h) =
      wt y (E.dual.back y.G.j) (ι i) * r) :
    let Q := power y E n
    ∀ d : StalkCoordinates Q.L, (∀ i z h, d z (germ Q.L (Q.base i) z h) = Q.f i z) →
      CutsAt y Q.L ((exceptional m).comap y.G.j) n d r := by
  intro Q d hd
  have loc (k : Q.I) : ∃ s : Γ(y.G.X,Q.U k), ∀ z (h : z ∈ Q.U k),
      atField y z (atO _ z h s) = wt y Q k * r^n ∧ atO _ z h s ∈ (O z)⁰ ∧
      idealAt ((exceptional m).comap y.G.j) z ^ n = Ideal.span {atO _ z h s} := by
    change E.I at k
    obtain ⟨i,rfl⟩ := ι.surjective k
    have l : Q.U (ι i) ≤ y.G.j ⁻¹ᵁ i.U := by
      change y.G.j ⁻¹ᵁ E.U (ι i) ≤ _
      rw [opn]
    refine ⟨res l ((y.G.j.app i.U).hom i.r ^ n),fun z h => ?_⟩
    have hi : y.G.j z ∈ i.U := l h
    obtain ⟨g,reg⟩ := equation m i z hi
    have atEq : atO (y.G.j ⁻¹ᵁ i.U) z (l h) ((y.G.j.app i.U).hom i.r) = eqn m i z hi :=
      (y.G.j.germ_stalkMap_apply i.U z hi i.r).symm
    rw [at_res,map_pow,atEq]
    change atField y z (eqn m i z hi ^ n) = _ ∧ _ ∧ _
    have q : wt y Q (ι i) = wt y (E.dual.back y.G.j) (ι i)^n := by
      change rho y ((y.G.j.stalkMap (ξ y)).hom (E.dual.f (ι i) _ ^ n)) = _
      rw [map_pow,map_pow]; rfl
    exact ⟨by rw [map_pow,eq i z hi,mul_pow,q],pow_mem reg n,by rw [g,Ideal.span_singleton_pow]⟩
  choose s hs using loc
  have cmp : Q.Compatible (oneSheaf y) s := by
    intro i j
    change res (inf_le_left : Q.U i ⊓ Q.U j ≤ Q.U i) (s i) = Q.tr i j * res inf_le_right (s j)
    apply sections_ext
    intro z h
    apply atField_inj y z
    erw [map_mul (atO _ z h),at_res,at_res,map_mul,(hs i z h.1).1,(hs j z h.2).1,atRead]
    have p := inside y (show Nonempty ↥(Q.U i ⊓ Q.U j) from ⟨⟨z,h⟩⟩)
    have go : wt y Q i = readRing y _ ⟨⟨z,h⟩⟩ (Q.tr i j) * wt y Q j :=
      (congrArg (rho y) (Q.tr_spec i j _ p)).trans (map_mul _ _ _)
    rw [go,mul_assoc]
  let J := Q.sendHom (M := oneSheaf y) s cmp
  refine ⟨J,fun z => ?_⟩
  obtain ⟨l,hl⟩ := liftMap J z
  obtain ⟨c,hc⟩ := atUnit z
  let c' : stalk (oneSheaf y) z ≃ₗ[O z] O z := c
  let g := c'.toLinearMap.comp l
  have ev (U : y.G.X.Opens) (h : z ∈ U) (t : Γ(Q.L,U)) :
      g (germ Q.L t z h) = atO U z h (J.app U t) := by
    change c' (l (germ Q.L t z h)) = _
    rw [hl]
    let a : Γ(y.G.X,U) := J.app U t
    let one : Γ(oneSheaf y,U) := (1 : Γ(y.G.X,U))
    have id : J.app U t = a • one := (mul_one a).symm
    have ec : c' (germ (oneSheaf y) one z h) = 1 := hc U h
    rw [id,gsmul,map_smul,ec,smul_eq_mul,mul_one]
    exact congrArg (atO U z h) id
  obtain ⟨i,h⟩ := Q.cover z
  have gen : ∀ w : stalk Q.L z, ∃ u : O z, u • germ Q.L (Q.base i) z h = w :=
    fun w => Submodule.mem_span_singleton.mp (by rw [show Submodule.span (O z)
      {germ Q.L (Q.base i) z h} = ⊤ from Q.generates i le_rfl z h]; trivial)
  have val : g (germ Q.L (Q.base i) z h) = atO _ z h (s i) :=
    (ev _ h _).trans (congrArg (atO _ z h) (Q.sends (M := oneSheaf y) s cmp i))
  obtain ⟨hw,reg,span⟩ := hs i z h
  refine ⟨g,ev,?_,?_,?_⟩
  · intro v w e
    obtain ⟨a,rfl⟩ := gen v
    obtain ⟨b,rfl⟩ := gen w
    rw [map_smul,map_smul,val,smul_eq_mul,smul_eq_mul] at e
    rw [mul_right_cancel₀ (nonZeroDivisors.ne_zero reg) e]
  · intro v
    obtain ⟨a,rfl⟩ := gen v
    rw [map_smul,smul_eq_mul,val,map_mul,hw,imageMul,onGerm]
    unfold readG
    rw [hd,mul_assoc]
  rw [span]
  ext u
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨a,rfl⟩ := gen w
    rw [map_smul,val]
    exact Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_singleton _))
  intro h'
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp h'
  exact ⟨a • germ Q.L (Q.base i) z h,by rw [map_smul,val,smul_eq_mul,mul_comm]⟩
end Power

section Products
variable {S : Scheme.{0}} (D : Net S)

theorem netCoordinates : ∃ c : StalkCoordinates D.L, ∀ i z h, c z (germ D.L (D.base i) z h) = D.f i z := by
  obtain ⟨F,_⟩ := Frames.localFrames _ D.line
  choose c hc using matching D (Iso.refl D.L) F.basis
  exact ⟨c,fun i z h => hc z i h⟩

theorem idealPower (E : Net y.G.Y) (he : Represents m E) (n : ℕ) :
    Cuts y (power y E n).L ((exceptional m).comap y.G.j) n := by
  obtain ⟨ι,r,_,opn,eq⟩ := commonRatio m E he
  obtain ⟨d,hd⟩ := netCoordinates (power y E n)
  obtain ⟨j,hj⟩ := idealPowerAt m E n ι r opn eq d hd
  refine ⟨j,fun z => ?_⟩
  obtain ⟨l,h,u,_,im⟩ := hj z
  exact ⟨l,h,u,im⟩

theorem productIso (E : Net S) : Nonempty (tensor D.L E.L ≅ (D.prod E).L) := by
  obtain ⟨c,hc⟩ := netCoordinates D
  obtain ⟨d,hd⟩ := netCoordinates E
  obtain ⟨laws⟩ := lawsOfLine _ E.line
  let s := fun i : (D.prod E).I => pairSec D.L E.L
    (D.basis i.1 (inf_le_left : (D.prod E).U i ≤ D.U i.1)) (E.basis i.2 inf_le_right)
  refine ⟨pointIso _ _ (laws.step c d) s ?_⟩
  rintro ⟨i,j⟩ z h
  unfold s
  erw [laws.pairFormula c d,← D.baseRes,← E.baseRes]
  exact congrArg₂ (· * ·)
    ((congrArg (c z) (gcut D.L inf_le_left z h (D.base i))).trans (hc _ _ _))
    ((congrArg (d z) (gcut E.L inf_le_right z h (E.base j))).trans (hd _ _ _))

end Products


section Extension
variable (y : State f) {M N : y.G.X.Modules}
  (c : StalkCoordinates M) (d : StalkCoordinates N)

theorem imageInj (h : IsLine M) (z : y.G.X) : Function.Injective (image y c z) := by
  intro v w eq
  rw [price,price] at eq
  exact (c z).injective (atField_inj y z (mul_right_cancel₀ (vol_ne y c h z) eq))

/-- A single generic scalar and integral maps of stalks give regular
sections, by comparison on every specialization, including all base points. -/
theorem extendScale (h : IsLine N) (b : Kxy) (g : ∀ z, stalk M z ≃ₗ[O z] stalk N z)
    (eq : ∀ z v, image y d z (g z v) = b * image y c z v)
    (U : y.G.X.Opens) (s : Γ(M,U)) : ∃ t : Γ(N,U), ∀ z (p : z ∈ U),
      germ N t z p = g z (germ M s z p) := by
  apply realizeByGerms N (fun z : ↥U => g z.val (germ M s z.val z.property))
  rintro ⟨z,hz⟩
  obtain ⟨V,i,k,t,e⟩ := near N z hz (g z (germ M s z hz))
  have q := eq z (germ M s z hz)
  rw [← e,onGerm,onGerm] at q
  refine ⟨V,i,k,t,fun w p => imageInj y d h w ?_⟩
  rw [eq,onGerm,onGerm]
  exact q

theorem scaleIso (hm : IsLine M) (hn : IsLine N) (b : Kxy) (nb : b ≠ 0)
    (eq : ∀ z, ∃ u : O z, IsUnit u ∧ atField y z u * vol y d z = b * vol y c z) :
    ∃ Θ : N ≅ M, ∀ U (p : ξ y ∈ U) (s : Γ(M,U)),
      readG y d (germ N (Θ.inv.app U s) (ξ y) p) = b * readG y c (germ M s (ξ y) p) := by
  choose u hu he using eq
  let g := fun z => ((c z).trans (LinearEquiv.smulOfUnit (M := O z) (hu z).unit)).trans (d z).symm
  have rule (z) (v) : image y d z (g z v) = b * image y c z v := by
    have l : d z (g z v) = u z * c z v := (d z).apply_symm_apply _
    rw [price,price,l,map_mul,mul_right_comm,he,mul_right_comm,mul_assoc]
  have back (z) (v) : image y c z ((g z).symm v) = b⁻¹ * image y d z v := by
    rw [← (g z).apply_symm_apply v,LinearEquiv.symm_apply_apply,rule,inv_mul_cancel_left₀ nb]
  choose F H using extendScale y c d hn b g rule
  choose G J using extendScale y d c hm b⁻¹ (fun z => (g z).symm) back
  let A (U : y.G.X.Opens) : Γ(M,U) ≃ₗ[Γ(y.G.X,U)] Γ(N,U) :=
    { toFun := F U, invFun := G U
      left_inv := by
        intro s; apply germ_ext M; intro x h
        rw [J,H,LinearEquiv.symm_apply_apply]
      right_inv := by
        intro t; apply germ_ext N; intro x h
        rw [H,J,LinearEquiv.apply_symm_apply]
      map_add' := by
        intro s t; apply germ_ext N; intro x h
        rw [H]
        exact (congrArg (g x) (map_add (M.presheaf.germ U x h).hom s t)).trans
          ((map_add (g x) _ _).trans ((congrArg₂ (· + ·) (H U s x h).symm (H U t x h).symm).trans
            (map_add (N.presheaf.germ U x h).hom _ _).symm))
      map_smul' := by
        intro a t; apply germ_ext N; intro x h
        change germ N (F U (a • t)) x h = germ N (a • F U t) x h
        rw [H,gsmul,gsmul,map_smul,H] }
  refine ⟨(liftSheafIso M (PresheafOfModules.isoMk (fun U => (A U.unop).toModuleIso) ?_)).symm,?_⟩
  · intro U V i
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
    apply germ_ext N; intro x h
    change germ N (F V.unop (cutM M i.unop.le t)) x h =
      germ N (cutM N i.unop.le (F U.unop t)) x h
    erw [H,gcut M i.unop.le x h t,gcut N i.unop.le x h,H]
  intro U p s
  have h := rule (ξ y) (germ M s (ξ y) p)
  rw [← H,onGerm,onGerm] at h
  exact h
end Extension

section Chosen
theorem coordinateNet (C : Data x) :
    ∃ P : Net x.G.X, ∃ s : ∀ i, Γ(fixed x,P.U i),
      ∀ i z h, C.whole z (germ (fixed x) (s i) z h) = P.f i z := by
  classical
  let M := fixed x
  choose U mem he using fixedLine x
  let F := fun z => (Classical.choice (he z)).symm
  let s := fun z => Frames.frame M (U z) (F z)
  let w := fun i (z : x.G.X) => if h : z ∈ U i then C.whole z (germ M (s i) z h) else 1
  have hw (i z : x.G.X) (h : z ∈ U i) : C.whole z (germ M (s i) z h) = w i z := by
    simp only [w,dite_eq_left h]
  have un (i z : x.G.X) (h : z ∈ U i) : IsUnit (w i z) := by
    rw [← hw i z h]
    exact (coordUnit C.whole _ _ _).mp (Frames.generator M _ (F i) z h)
  have tr (i j : x.G.X) : ∃ a : Γ(x.G.X,U i ⊓ U j), ∀ z (h : z ∈ U i ⊓ U j),
      w i z = atO _ z h a * w j z := by
    let k : U i ⊓ U j ≤ U i := inf_le_left
    let l : U i ⊓ U j ≤ U j := inf_le_right
    obtain ⟨a,ha⟩ := (Frames.bij M _ (F j) l).surjective (cutM M k (s i))
    refine ⟨a,fun z h => ?_⟩
    have eq := Frames.at_times M _ (F j) l z h a
    rw [ha] at eq
    have g : germ M (s i) z h.1 = atO _ z h a • germ M (s j) z h.2 :=
      (gcut M k z h _).symm.trans eq
    rw [← hw i z h.1,← hw j z h.2,g,map_smul,smul_eq_mul]
  exact ⟨⟨x.G.X,U,ξ x,fun z => ⟨z,mem z⟩,w,un,tr⟩,s,hw⟩

theorem weightPull (P : Net x.G.X) (i : P.I) : wt y (P.back m.g) i = wt x P i := by
  unfold wt
  rw [← atGeneric]
  change atField y (ξ y) ((m.g.stalkMap _).hom (P.f i (m.g (ξ y)))) = _
  rw [readPull,genericOver,atGeneric]


abbrev unitMapX := (Net.adj m.g).unit.app (fixed x)
abbrev upSec {U : x.G.X.Opens} (s : Γ(fixed x,U)) :
    Γ(pb m.g (fixed x),m.g ⁻¹ᵁ U) := (unitMapX m).app U s

theorem pullLe {U V : x.G.X.Opens} (k : V ≤ U) : m.g ⁻¹ᵁ V ≤ m.g ⁻¹ᵁ U := fun _ h => k h

theorem upCut {U V : x.G.X.Opens} (k : V ≤ U) (s : Γ(fixed x,U)) :
    upSec m (cutM (fixed x) k s) =
      cutM (pb m.g (fixed x)) (pullLe m k) (upSec m s) :=
  Net.comm (unitMapX m) k s

theorem upMul {U : x.G.X.Opens} (a : Γ(x.G.X,U)) (s : Γ(fixed x,U)) :
    upSec m (a • s) = (m.g.app U).hom a • upSec m s :=
  Scheme.Modules.Hom.app_smul (unitMapX m) a s

def Pulls (C : Data x) (c : StalkCoordinates (pb m.g (fixed x))) : Prop :=
  ∀ U (p : ξ x ∈ U) (h : ξ y ∈ m.g ⁻¹ᵁ U) (s : Γ(fixed x,U)),
    readG y c (germ _ (upSec m s) (ξ y) h) = readG x C.whole (germ (fixed x) s (ξ x) p)

theorem upWeight (U : x.G.X.Opens) (p : ξ x ∈ U) (h : ξ y ∈ m.g ⁻¹ᵁ U) (r : Γ(x.G.X,U)) :
    rho y (atO _ (ξ y) h ((m.g.app U).hom r)) = rho x (atO U _ p r) := by
  exact (atGeneric y _).symm.trans
    ((congrArg (atField y _) (m.g.germ_stalkMap_apply U (ξ y) h r).symm).trans
    ((readPull m _ _).trans (atRead x (m.g (ξ y)) U h r)))

theorem pullCoordinates (C : Data x) :
    IsLine (pb m.g (fixed x)) ∧ ∃ c : StalkCoordinates (pb m.g (fixed x)), Pulls m C c ∧
      ∀ z, vol y c z = vol x C.whole (m.g z) := by
  obtain ⟨P,s,hs⟩ := coordinateNet C
  let H := pointIso (fixed x) P C.whole s hs
  let A : pb m.g (fixed x) ≅ (P.back m.g).L :=
    (Scheme.Modules.pullback m.g).mapIso H ≪≫ P.pullIso m.g
  have line := isoLine _ A
  obtain ⟨F,_⟩ := Frames.localFrames _ line
  choose c hc using matching (P.back m.g) A F.basis
  have send (i : P.I) : H.hom.app _ (s i) = P.base i := by
    apply Subtype.ext
    funext z
    change C.whole z.val (germ (fixed x) (s i) z.val z.property) = atO _ _ z.property 1 * P.f i z.val
    rw [hs,map_one,one_mul]
  have frame (i : P.I) : upSec m (s i) = A.inv.app _ ((P.back m.g).base i) := by
    have n := (Net.adj m.g).unit.naturality H.hom
    have e : A.hom.app _ (upSec m (s i)) = (P.back m.g).base i := by
      have g : ((Scheme.Modules.pullback m.g).map H.hom).app _ (upSec m (s i)) =
          (P.origin m.g).app _ (P.base i) := by
        refine (congrArg (fun b : fixed x ⟶ Net.push m.g (pb m.g P.L) =>
          b.app (P.U i) (s i)) n.symm).trans ?_
        exact congrArg ((P.origin m.g).app _) (send i)
      change (P.targetMap m.g).app _ (((Scheme.Modules.pullback m.g).map H.hom).app _ _) = _
      rw [g]
      exact (congrArg ((P.targetMap m.g).app _) (P.source_app m.g i).symm).trans
        (ConcreteCategory.congr_hom
          (((SheafOfModules.evaluation _ (Opposite.op _)).mapIso (P.pullIso m.g)).inv_hom_id) _)
    apply (iso_bij A _).injective
    exact e.trans (ConcreteCategory.congr_hom
      (((SheafOfModules.evaluation _ (Opposite.op _)).mapIso A).inv_hom_id) _).symm
  have pull : Pulls m C c := by
    intro U p h t
    obtain ⟨i,hi⟩ := P.cover (ξ x)
    let V := U ⊓ P.U i
    let j : V ≤ U := inf_le_left
    let k : V ≤ P.U i := inf_le_right
    have pv : ξ x ∈ V := ⟨p,hi⟩
    have hv : ξ y ∈ m.g ⁻¹ᵁ V := by change m.g (ξ y) ∈ V; rw [genericOver]; exact pv
    obtain ⟨r,hr⟩ := (P.bij i k).surjective (H.hom.app V (cutM (fixed x) j t))
    have decomp : cutM (fixed x) j t = r • cutM (fixed x) k (s i) := by
      apply (iso_bij H V).injective
      have loc : H.hom.app V (cutM (fixed x) k (s i)) = P.basis i k :=
        (Net.comm H.hom k (s i)).trans
          ((congrArg (Net.cutTo P.L k) (send i)).trans (P.baseRes i k))
      refine hr.symm.trans ((P.baseTimes i k r).symm.trans ?_)
      rw [Scheme.Modules.Hom.app_smul,loc]
    have val : readG y c (germ _ (upSec m (cutM (fixed x) j t)) (ξ y) hv) =
        readG x C.whole (germ (fixed x) (cutM (fixed x) j t) (ξ x) pv) := by
      rw [decomp,upMul,upCut,gsmul,gcut,frame,gsmul,gcut]
      unfold readG
      rw [map_smul (c (ξ y)),map_smul (C.whole (ξ x)),smul_eq_mul,smul_eq_mul,map_mul,map_mul,upWeight m V pv hv]
      erw [hc,hs]
      exact congrArg (rho x (atO V _ pv r) * ·) (weightPull m P i)
    rw [upCut,gcut,gcut] at val
    exact val
  refine ⟨line,c,pull,fun z => ?_⟩
  obtain ⟨i,h⟩ := P.cover (m.g z)
  have p : z ∈ (P.back m.g).U i := h
  have g := value y c z p (A.inv.app _ ((P.back m.g).base i))
  have f := value x C.whole (m.g z) h (s i)
  unfold readG at g f
  erw [hc,hc] at g
  rw [hs,hs] at f
  have q : wt y (P.back m.g) i = atField y z ((m.g.stalkMap z).hom (P.f i (m.g z))) * vol y c z := g
  rw [readPull,weightPull] at q
  exact ((P.unit i _ h).map (atField x _)).mul_right_inj.mp (q.symm.trans f)

end Chosen

section Comparison
theorem theta (C : Data x) (F : Data y) (E : Net y.G.Y) {b : ℕ}
    (hb : Incident a b) (he : Represents m E) :
    let n := b + a.k - 2
    let Q := power y E n
    let M := pb m.g (fixed x)
    ∃ (c : StalkCoordinates M) (d : StalkCoordinates Q.L) (r t : Kxy)
      (ι : DivLine.Frame (exceptional m) ≃ E.I) (Θ : fixed y ≅ tensor M Q.L),
      r ≠ 0 ∧ t ≠ 0 ∧ CutsAt y Q.L ((exceptional m).comap y.G.j) n d r ∧
      Pulls m C c ∧ (∀ z, vol y c z = vol x C.whole (m.g z)) ∧
      (∀ i z h, d z (germ Q.L (Q.base i) z h) = Q.f i z) ∧
      (∀ i, E.U (ι i) = i.U) ∧
      (∀ i z (h : y.G.j z ∈ i.U),
        atField y z (eqn m i z h) = wt y (E.dual.back y.G.j) (ι i) * r) ∧
      (∀ (U : y.G.X.Opens) (p : ξ y ∈ U) (s : Γ(M,U)) (q : Γ(Q.L,U)),
        readG y F.whole (germ (fixed y) (Θ.inv.app U (pairSec M Q.L s q)) (ξ y) p) =
          t * (readG y c (germ M s (ξ y) p) * (readG y d (germ Q.L q (ξ y) p) * r^n))) := by
  intro n Q M
  obtain ⟨ι,r,nr,hu,hq⟩ := commonRatio m E he
  obtain ⟨t,nt,scale⟩ := fixedStep m C F hb
  obtain ⟨line,c,pull,hc⟩ := pullCoordinates m C
  obtain ⟨d,hd⟩ := netCoordinates Q
  obtain ⟨l⟩ := lawsOfLine _ Q.line
  have eq (z : y.G.X) : ∃ u : O z, IsUnit u ∧
      atField y z u * vol y F.whole z = t*r^n * vol y (l.step c d) z := by
    obtain ⟨i,hi⟩ := covered _ m.blow.cartier (y.G.j z)
    have h : z ∈ Q.U (ι i) := by change y.G.j z ∈ E.U (ι i); rw [hu]; exact hi
    obtain ⟨heq,reg⟩ := equation m i z hi
    obtain ⟨v,hv,sv⟩ := scale z _ reg heq
    obtain ⟨u,eu⟩ := (show Q.f (ι i) z ∣ v from (Q.unit _ _ h).dvd)
    have un : IsUnit u := isUnit_of_mul_isUnit_right (eu ▸ hv : IsUnit (Q.f (ι i) z * u))
    have q := value y d z h (Q.base (ι i))
    unfold readG at q
    erw [hd,hd] at q
    have qw : wt y (E.dual.back y.G.j) (ι i)^n = atField y z (Q.f (ι i) z) * vol y d z := by
      refine Eq.trans ?_ q
      change _ = rho y ((y.G.j.stalkMap (ξ y)).hom (E.dual.f (ι i) _ ^ n))
      rw [map_pow,map_pow]; rfl
    refine ⟨u,un,?_⟩
    rw [volPair y c d l,hc]
    change atField y z v * _ = atField y z (eqn m i z hi) ^ n * _ * _ at sv
    rw [eu,map_mul,mul_assoc,hq i z hi,mul_pow,qw] at sv
    apply ((Q.unit _ _ h).map (atField y z)).mul_right_inj.mp
    rw [sv]
    ring
  obtain ⟨Θ,hΘ⟩ := scaleIso y (l.step c d) F.whole (R27Canonical64.tensorLine line Q.line)
    (fixedLine y) (t*r^n) (mul_ne_zero nt (pow_ne_zero n nr)) eq
  refine ⟨c,d,r,t,ι,Θ,nr,nt,idealPowerAt m E n ι r hu hq d hd,pull,hc,hd,hu,hq,?_⟩
  intro U p s q
  rw [hΘ]
  unfold readG
  erw [l.pairFormula c d s q,map_mul]
  ring

/-- The actual inverse comparison takes one tensor at the generic point,
with the coordinate of the ideal vector equal to one in the dual net. -/
theorem genericTensor (C : Data x) (F : Data y) (E : Net y.G.Y) {b : ℕ}
    (hb : Incident a b) (he : Represents m E) :
    let n := b + a.k - 2
    let Q := power y E n
    let M := pb m.g (fixed x)
    ∃ (c : StalkCoordinates M) (d : StalkCoordinates Q.L) (r t : Kxy)
      (Θ : fixed y ≅ tensor M Q.L),
      r ≠ 0 ∧ t ≠ 0 ∧ CutsAt y Q.L ((exceptional m).comap y.G.j) n d r ∧
      Pulls m C c ∧ (∀ z, vol y c z = vol x C.whole (m.g z)) ∧
      (∀ i z h, d z (germ Q.L (Q.base i) z h) = Q.f i z) ∧
      (∀ (U : y.G.X.Opens) (p : ξ y ∈ U) (s : Γ(M,U)) (q : Γ(Q.L,U)),
        readG y F.whole (germ (fixed y) (Θ.inv.app U (pairSec M Q.L s q)) (ξ y) p) =
          t * (readG y c (germ M s (ξ y) p) * (readG y d (germ Q.L q (ξ y) p) * r^n))) ∧
      ∀ A : stalk (fixed x) (ξ x),
        ∃ (U : y.G.X.Opens) (p : ξ y ∈ U) (s : Γ(M,U)) (q : Γ(Q.L,U)),
        readG y c (germ M s (ξ y) p) = readG x C.whole A ∧
        readG y d (germ Q.L q (ξ y) p) = 1 ∧
        readG y F.whole (germ (fixed y) (Θ.inv.app U (pairSec M Q.L s q)) (ξ y) p) =
          t * (readG x C.whole A * r^n) := by
  intro n Q M
  obtain ⟨c,d,r,t,_,Θ,nr,nt,cut,pull,hc,hd,_,_,act⟩ := theta m C F E hb he
  refine ⟨c,d,r,t,Θ,nr,nt,cut,pull,hc,hd,act,fun A => ?_⟩
  obtain ⟨V,h,s,hs⟩ := (fixed x).presheaf.exists_germ_eq (x := ξ x) A
  have o : ξ y ∈ m.g ⁻¹ᵁ V := by change m.g (ξ y) ∈ V; rw [genericOver]; exact h
  obtain ⟨U,k,p,q,hq⟩ := near Q.L (ξ y) o ((d (ξ y)).symm 1)
  let s' := cutM M k (upSec m s)
  have pv : readG y c (germ M s' (ξ y) p) = readG x C.whole A := by
    unfold s'
    rw [gcut]
    exact (pull V h o s).trans (congrArg (readG x C.whole) hs)
  have ev : readG y d (germ Q.L q (ξ y) p) = 1 := by
    rw [hq]; unfold readG; rw [LinearEquiv.apply_symm_apply,map_one]
  exact ⟨U,p,s',q,pv,ev,by rw [act,pv,ev,one_mul]⟩
end Comparison


section Differentials
open R27Canonical64 PresheafOfModulesOfCommRing
open PresheafOfModulesOfCommRing.DifferentialsConstruction

/-- The derivation on the old space with values in the actual direct image. -/
def onBase : Derivation' (Net.push m.g (differentials y)).val (Forms.scalars x.G.π) where
  d {X} := (dx y (m.g ⁻¹ᵁ X.unop)).comp (m.g.app X.unop).hom.toAddMonoidHom
  d_mul := by
    intro U a b
    change dx y _ ((m.g.app U.unop).hom (a*b)) = _
    exact (congrArg (dx y _) (map_mul (m.g.app U.unop).hom a b)).trans (product y _ _)
  d_map := by
    intro U V i a
    have h : (m.g.app V.unop).hom ((x.G.X.presheaf.map i).hom a) =
        (y.G.X.presheaf.map ((Opens.map m.g.base).map i.unop).op).hom
          ((m.g.app U.unop).hom a) := ConcreteCategory.congr_hom (m.g.c.naturality i) a
    change dx y _ ((m.g.app V.unop).hom ((x.G.X.presheaf.map i).hom a)) = _
    rw [h]
    exact (derivX y).d_map _ _
  d_app := by
    intro U a
    let f : ℚ →+* Γ(y.G.X,m.g ⁻¹ᵁ U.unop) :=
      (m.g.app U.unop).hom.comp ((Forms.scalars x.G.π).app U).hom
    let g : ℚ →+* Γ(y.G.X,m.g ⁻¹ᵁ U.unop) :=
      ((Forms.scalars y.G.π).app (Opposite.op (m.g ⁻¹ᵁ U.unop))).hom
    change dx y _ (f a) = 0
    rw [Subsingleton.elim f g]
    exact (Forms.forgetBase y.G.π (derivX y)).d_app (X := Opposite.op (m.g ⁻¹ᵁ U.unop)) a

theorem differentialMap :
    ∃ G : differentials x ⟶ Net.push m.g (differentials y), ∀ U (a : Γ(x.G.X,U)),
      G.app U (dx x U a) = dx y (m.g ⁻¹ᵁ U) ((m.g.app U).hom a) := by
  let univ := isUniversal' (Forms.scalars x.G.π)
  let N := Net.push m.g (differentials y)
  let e := Forms.liftEquiv (Forms.P x.G.π) N
  let G := e.symm (univ.desc (onBase m))
  have h : (derivation' (Forms.scalars x.G.π)).postcomp (e G) = onBase m := by
    rw [show e G = _ from e.apply_symm_apply (univ.desc (onBase m))]
    exact univ.fac _
  exact ⟨G,fun U a => congrArg
    (fun d : Derivation' N.val (Forms.scalars x.G.π) => d.d (X := Opposite.op U) a) h⟩

def pairOver (G : differentials x ⟶ Net.push m.g (differentials y)) :
    Alt (differentials x) (Net.push m.g (K y)) 2 where
  app U := by
    let f : Γ(differentials x,U) → Γ(differentials y,m.g ⁻¹ᵁ U) := G.app U
    let w := (Forms.elementary (differentials y)).app (m.g ⁻¹ᵁ U)
    refine ⟨MultilinearMap.mk' (fun v => w (f ∘ v)) ?_ ?_,?_⟩
    · intro v i a b
      have h : f (a+b) = f a + f b := map_add (G.app U).hom a b
      rw [Function.comp_update,Function.comp_update,Function.comp_update,h,AlternatingMap.map_update_add]
      rfl
    · intro v i a b
      have h : f (a • b) = (m.g.app U).hom a • f b := Scheme.Modules.Hom.app_smul G a b
      rw [Function.comp_update,Function.comp_update,h,AlternatingMap.map_update_smul]
      rfl
    · intro v i j e ne
      exact w.map_eq_zero_of_eq (f ∘ v) (congrArg f e) ne
  natural {U V} i v := by
    refine ((Forms.elementary (differentials y)).natural ((Opens.map m.g.base).map i)
      ((G.app U) ∘ v)).trans ?_
    apply congrArg ((Forms.elementary (differentials y)).app (m.g ⁻¹ᵁ V))
    funext j
    exact (Net.comm G i.le (v j)).symm

theorem determinantMap :
    ∃ (G : differentials x ⟶ Net.push m.g (differentials y)) (H : K x ⟶ Net.push m.g (K y)),
      (∀ U (a : Γ(x.G.X,U)), G.app U (dx x U a) = dx y (m.g ⁻¹ᵁ U) ((m.g.app U).hom a)) ∧
      (∀ U (v : Fin 2 → Γ(differentials x,U)),
        H.app U ((Forms.elementary (differentials x)).app U v) =
          (Forms.elementary (differentials y)).app (m.g ⁻¹ᵁ U) ((G.app U) ∘ v)) ∧
      ∀ U (a b : Γ(x.G.X,U)),
        H.app U (form x a b) = form y ((m.g.app U).hom a) ((m.g.app U).hom b) := by
  obtain ⟨G,h⟩ := differentialMap m
  let E := Forms.liftEquiv (Forms.wedgePre (differentials x)) (Net.push m.g (K y))
  let H := E.symm (Forms.evaluate _ _ (pairOver m G))
  have fac (U : x.G.X.Opens) (v : Fin 2 → Γ(differentials x,U)) :
      H.app U ((Forms.elementary (differentials x)).app U v) = (pairOver m G).app U v := by
    change ((E H).app (Opposite.op U)).hom (Forms.wedge _ U v) = _
    rw [show E H = _ from E.apply_symm_apply (Forms.evaluate _ _ (pairOver m G))]
    exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti ((pairOver m G).app U) v
  refine ⟨G,H,h,fac,fun U a b => ?_⟩
  refine (fac U ![dx x U a,dx x U b]).trans ?_
  apply congrArg ((Forms.elementary (differentials y)).app (m.g ⁻¹ᵁ U))
  funext i
  fin_cases i
  · exact h U a
  · exact h U b

/-- In the two given stalk coordinates the induced map on actual old
wedge sections has multiplier e times a unit. A local old wedge is a
basis, so the extended image is precisely the exceptional ideal. -/
theorem ramification {b : ℕ} (hb : Incident a b)
    (c : StalkCoordinates (K x)) (d : StalkCoordinates (K y)) :
    ∃ (G : differentials x ⟶ Net.push m.g (differentials y)) (H : K x ⟶ Net.push m.g (K y)),
      (∀ U (a : Γ(x.G.X,U)), G.app U (dx x U a) = dx y (m.g ⁻¹ᵁ U) ((m.g.app U).hom a)) ∧
      (∀ U (v : Fin 2 → Γ(differentials x,U)),
        H.app U ((Forms.elementary (differentials x)).app U v) =
          (Forms.elementary (differentials y)).app (m.g ⁻¹ᵁ U) ((G.app U) ∘ v)) ∧
      ∀ (z : y.G.X) (e : O z), e ∈ (O z)⁰ →
        idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e} →
        ∃ w : O z, IsUnit w ∧
          (∀ U (h : m.g z ∈ U) (u v : Γ(x.G.X,U)),
            d z (germ (K y) (H.app U (form x u v)) z h) =
              (m.g.stalkMap z).hom (c (m.g z) (germ (K x) (form x u v) (m.g z) h)) * (e*w)) ∧
          ∃ (U : x.G.X.Opens) (h : m.g z ∈ U) (u v : Γ(x.G.X,U)),
            Generates (K x) (form x u v) (m.g z) h ∧
            Ideal.span {d z (germ (K y) (H.app U (form x u v)) z h)} = Ideal.span {e} := by
  obtain ⟨G,H,hg,hw,hf⟩ := determinantMap m
  obtain ⟨t,nt,cmp,det⟩ := determinantStep m hb c d
  refine ⟨G,H,hg,hw,fun z e r he => ?_⟩
  obtain ⟨w,un,volEq⟩ := det z e r he
  have action (U : x.G.X.Opens) (h : m.g z ∈ U) (u v : Γ(x.G.X,U)) :
      d z (germ (K y) (H.app U (form x u v)) z h) =
        (m.g.stalkMap z).hom (c (m.g z) (germ (K x) (form x u v) (m.g z) h)) * (e*w) := by
    have same (u : Γ(x.G.X,U)) :
        atField y z (atO (m.g ⁻¹ᵁ U) z h ((m.g.app U).hom u)) = atField x (m.g z) (atO U _ h u) :=
      (congrArg (atField y z) (m.g.germ_stalkMap_apply U z h u).symm).trans (readPull m z _)
    have j := jacVal y d z (U := m.g ⁻¹ᵁ U) h ((m.g.app U).hom u) ((m.g.app U).hom v)
    rw [same,same] at j
    have eq := cmp (atField x (m.g z) (atO U _ h u)) (atField x (m.g z) (atO U _ h v))
    rw [jacVal,volEq,j] at eq
    rw [hf]
    apply atField_inj y z
    apply mul_right_cancel₀ (mul_ne_zero nt (vol_ne y d (canonical y).1 z))
    rw [map_mul,readPull,mul_assoc _ (atField y z (e*w)),eq]
    ring
  refine ⟨w,un,action,?_⟩
  obtain ⟨U,h,u,v,hu⟩ := diffUnit x c (m.g z)
  refine ⟨U,h,u,v,(coordUnit c _ _ _).mpr hu,?_⟩
  rw [action,mul_left_comm]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (associated_mul_unit_right e _ ((hu.map (m.g.stalkMap z).hom).mul un)).symm

end Differentials

section Controls
open IsLocalRing

theorem above :
    ∃ (z : y.G.X) (e : O z), m.g z = a.pt ∧ e ∈ (O z)⁰ ∧ ¬ IsUnit e ∧
      idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e} := by
  have : IsProper (m.g ≫ x.G.π) := m.ground.symm ▸ y.G.proper
  have := IsProper.of_comp m.g x.G.π
  have h : ξ x ∈ m.g '' Set.univ := ⟨ξ y,trivial,genericOver m⟩
  obtain ⟨z,_,hz⟩ := (genericPoint_specializes a.pt).mem_closed
    (m.g.isClosedMap _ isClosed_univ) h
  obtain ⟨i,hi⟩ := covered _ m.blow.cartier (y.G.j z)
  obtain ⟨eq,reg⟩ := equation m i z hi
  refine ⟨z,_,hz,reg,?_,eq⟩
  have cen : idealAt (vanishing {a.pt}) (m.g z) = maximalIdeal (O (m.g z)) := by
    rw [hz]; exact Division.atClosed _ (x.closed _ a.mem)
  have le : Ideal.span {eqn m i z hi} ≤ maximalIdeal (O z) := by
    rw [← eq,sameExceptional,Successor63.pull_eq,cen,Ideal.map_le_iff_le_comap,maximalIdeal_comap]
  exact le (Ideal.subset_span (Set.mem_singleton _))

theorem chartLaws {A : Subring Kxy} (I : Ideal A) (u v : A)
    (hu : u ∈ I) (hv : v ∈ I) (nu : u.val ≠ 0) (nv : v.val ≠ 0)
    (y : State f) (U : y.G.X.Opens) (φ : A →+* Γ(y.G.X,U)) (reg : φ u ∈ Γ(y.G.X,U)⁰)
    (g : Rees.C I u →+* Γ(y.G.X,U)) (l : Rees.C I v →+* Γ(y.G.X,U))
    (eg : g.comp (Rees.base I u) = φ) (el : l.comp (Rees.base I v) = φ)
    (b k : ℕ) (hb : b = 1 ∨ b = 2) (hk : 0 < k) :
    let t := g (Rees.coeff I u v hv)
    let s := l (Rees.coeff I v u hu)
    let n := b+k-2
    t*s = 1 ∧ form y (φ u) (φ v) = φ u • form y (φ u) t ∧
    form y (φ u) (φ v) = (-φ v) • form y (φ v) s ∧
    form y (φ v) s = (-s) • form y (φ u) t ∧
    s^n * φ v^n = φ u^n ∧ s^n * t^n = 1 ∧
    form y (φ u) t = (-t) • form y (φ v) s ∧
    (-t) * (-1) * s^(b-1) * s^k = s^n :=
  Signs.saturated I u v hu hv nu nv φ reg g l eg el (dx y U)
    (product y) (W y U) (alternating y) b k hb hk

theorem nearMiss :
  (∀ {f : BinaryPolynomial} {x : State f} (a : Centre x), ¬ Incident a 0) ∧
  (∀ {f : BinaryPolynomial} {x : State f}, free x → ¬ Nonempty (Centre x)) ∧
  (∀ (R : Type) [CommRing R] (e : R), ¬ IsUnit e → ¬ ∃ t : R, t * e = 1) := by
  refine ⟨?_,?_,?_⟩
  · rintro f x a ⟨u,v,h,t⟩
    rcases t with ⟨e,_⟩|⟨e,_⟩ <;> contradiction
  · rintro f x h ⟨a⟩
    exact (Set.nonempty_iff_ne_empty.mp ⟨a.pt,a.mem⟩) h
  rintro R _ e hn ⟨t,ht⟩
  exact hn (isUnit_of_mul_isUnit_right (ht.symm ▸ isUnit_one : IsUnit (t*e)))

theorem powerChecks (E : Net y.G.Y) (he : Represents m E) :
    Cuts y (power y E (1+1-2)).L ((exceptional m).comap y.G.j) 0 ∧
    Cuts y (power y E (2+1-2)).L ((exceptional m).comap y.G.j) 1 ∧
    ∃ (z : y.G.X) (e : O z), m.g z = a.pt ∧ e ∈ (O z)⁰ ∧ ¬ IsUnit e ∧
      e^(1+1-2 : ℕ) = 1 ∧ idealAt ((exceptional m).comap y.G.j) z =
        Ideal.span {e^(2+1-2 : ℕ)} := by
  obtain ⟨z,e,h,r,u,i⟩ := above m
  exact ⟨idealPower m E he 0,idealPower m E he 1,z,e,h,r,u,pow_zero e,
    by rw [show 2+1-2 = (1 : ℕ) by decide,pow_one,i]⟩

section OriginCheck
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra Centre.field Centre.alg Centre.fin

/-- The line at infinity is outside the square of the maximal ideal,
by the same affine calculation as Origin62.lineCross. -/
theorem linearParameter (F : Origin62.Frame ℚ) (y : PrimeSpectrum (Bi ℚ))
    (hz : F.d (X 2) = 1 ∨ ∃ i, F.d (X 2) = X i) :
    ¬ idealAt (vanishing (X := plane ℚ) (Zchart : Set (plane ℚ))ᶜ) (F.embed y) ≤ maximalIdeal (O (F.embed y)) ^ 2 := by
  let j := F.embed
  have : IsOpenImmersion j := by unfold j; infer_instance
  let a := onPatch j (F.d (X 2))
  have ha : (Ideal.span {a}).IsRadical := by
    rcases hz with h|⟨i,h⟩
    · have eq : a = 1 := by unfold a; rw [h,map_one]
      rw [eq,Ideal.span_singleton_one]
      exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)
    · have hp : Prime a := by
        unfold a
        rw [h,MulEquiv.prime_iff]
        exact MvPolynomial.X_prime
      exact ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isRadical
  have hmem : j y ∈ (patch j).val := by
    change j y ∈ j ''ᵁ ⊤
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact Scheme.Hom.mem_opensRange.mpr ⟨y,rfl⟩
  have e := principalBoundary (patch j) Zchart a ha (zOpen F) (j y) hmem
  rw [e]
  let b := ((plane ℚ).presheaf.germ (patch j).val (j y) hmem).hom a
  have he : localEquiv j y b =
      algebraMap (Bi ℚ) (Localization.AtPrime y.asIdeal) (F.d (X 2)) := compat j y hmem _
  intro leq
  have h : b ∈ maximalIdeal (O (j y)) ^ 2 := leq (Ideal.subset_span (Set.mem_singleton _))
  have hb : ¬ IsUnit b := (Ideal.pow_le_self (by decide : 2 ≠ 0)) h
  have hm := Ideal.mem_map_of_mem (localEquiv j y).toRingHom h
  rw [Ideal.map_pow] at hm
  have le : Ideal.map (localEquiv j y).toRingHom (maximalIdeal (O (j y))) ≤
      maximalIdeal (Localization.AtPrime y.asIdeal) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    exact fun h => hb ((MulEquiv.isUnit_map (localEquiv j y)).mp h)
  have he' : algebraMap (Bi ℚ) (Localization.AtPrime y.asIdeal) (F.d (X 2)) ∈
      maximalIdeal (Localization.AtPrime y.asIdeal)^2 := by
    rw [← he]
    exact Ideal.pow_right_mono le 2 hm
  rcases hz with h|⟨i,h⟩
  · rw [h,map_one] at he
    exact hb ((MulEquiv.isUnit_map _).mp (he.symm ▸ isUnit_one))
  · rw [h] at he'
    exact parameter y i he'

theorem simple (x : model.X) : ¬ idealAt (vanishing (X := model.X) (Set.range model.base.ι)ᶜ) x ≤ maximalIdeal (O x)^2 := by
  have ez : Set.range model.base.ι = (Zchart : Set (plane ℚ)) := by
    rw [actualOpen]
    exact congrArg (fun U : (plane ℚ).Opens => (U : Set (plane ℚ))) (Origin62.Frame.range (std 2))
  change plane ℚ at x
  change ¬ idealAt (vanishing (X := plane ℚ) (Set.range model.base.ι)ᶜ) x ≤ maximalIdeal (O x)^2
  erw [ez]
  obtain ⟨i,y,rfl⟩ := (coordCover ℚ).exists_eq x
  change Fin 3 at i
  change PrimeSpectrum (Bi ℚ) at y
  apply linearParameter (std i) y
  fin_cases i
  · exact .inr ⟨1,(std (R := ℚ) 0).var 1⟩
  · exact .inr ⟨1,(std (R := ℚ) 1).var 1⟩
  · exact .inl (std (R := ℚ) 2).unit


theorem oneBranch (f : BinaryPolynomial) (hn : 0 < f.totalDegree)
    (a : Centre (projective61 f hn).1) {b : ℕ} (h : Incident a b) : b = 1 := by
  obtain ⟨u,v,hg,t⟩ := h
  rcases t with ⟨e,_⟩|⟨_,j⟩
  · exact e
  exfalso
  apply simple a.pt
  change idealAt (vanishing (infinitySet (projective61 f hn).1)) a.pt ≤ maximalIdeal (O a.pt)^2
  erw [j,Ideal.span_singleton_le_iff_mem,pow_two]
  apply Ideal.mul_mem_mul <;> erw [hg] <;> exact Ideal.subset_span (by simp)

theorem linearCase :
  let f : BinaryPolynomial := MvPolynomial.X 0
  let x := (projective61 f Origin62.legal).1
  let D := IntegerPlane.twist f.totalDegree
  ¬ free x ∧ Built Origin62.legal x D ∧
    ∃ (a : Centre x) (y : State f) (m : Modification a y) (E : Net y.G.Y) (b : ℕ),
      Nonempty (Presentation a m) ∧ b = 1 ∧ a.k = 1 ∧ b + a.k - 2 = 0 ∧ Incident a b ∧ Represents m E ∧
      y.G.u.opensRange ≤ E.U E.o ∧ Built Origin62.legal y (advance m D E b) ∧
      ∃ (z : y.G.X) (e : O z), m.g z = a.pt ∧ e ∈ (O z)⁰ ∧ ¬ IsUnit e ∧
        idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e} := by
  intro f x D
  have ne : ¬ free x := origin_obstruction f Origin62.legal
  obtain ⟨y,a,m,p⟩ := R27Canonical64.further f Origin62.legal x .refl
    (Set.nonempty_iff_ne_empty.mpr ne)
  obtain ⟨b,hb⟩ := incident a
  obtain ⟨E,he,plane⟩ := plusExists m
  have one : b = 1 := oneBranch f Origin62.legal a hb
  have mx : mass x = 1 := xMass
  have st : step x y (Module.finrank ℚ a.K) a.k := ⟨a,m,p,rfl,rfl⟩
  obtain ⟨d,k,e,_⟩ := stepLaw st
  have le := Nat.le_mul_of_pos_left (a.k^2) d
  have le' : a.k ≤ a.k^2 := by simpa [sq] using Nat.le_mul_of_pos_left a.k k
  have eq : a.k = 1 := by omega
  exact ⟨ne,.start,a,y,m,E,b,p,one,eq,by omega,hb,he,plane,
    Built.next m p .start hb he plane,above m⟩

theorem legalCase :
  let f : BinaryPolynomial := MvPolynomial.X 0
  let x := (projective61 f Origin62.legal).1
  let D := IntegerPlane.twist f.totalDegree
  ¬ free x ∧ Built Origin62.legal x D ∧
    ∃ (a : Centre x) (y : State f) (m : Modification a y) (E : Net y.G.Y) (b : ℕ),
      Nonempty (Presentation a m) ∧ Incident a b ∧ Represents m E ∧
      y.G.u.opensRange ≤ E.U E.o ∧ Built Origin62.legal y (advance m D E b) ∧
      ∃ (z : y.G.X) (e : O z), m.g z = a.pt ∧ e ∈ (O z)⁰ ∧ ¬ IsUnit e ∧
        idealAt ((exceptional m).comap y.G.j) z = Ideal.span {e} := by
  obtain ⟨h,i,a,y,m,E,b,p,_,_,_,hb,he,k,pr,e⟩ := linearCase
  exact ⟨h,i,a,y,m,E,b,p,hb,he,k,pr,e⟩
end OriginCheck
end Controls

section Application

theorem isoGen {S : Scheme.{0}} {M N : S.Modules} (e : M ≅ N) {U : S.Opens}
    (s : Γ(N,U)) (z : S) (h : z ∈ U) (g : Generates N s z h) :
    Generates M (e.inv.app U s) z h := by
  obtain ⟨l,hl⟩ := liftMap e.inv z
  apply top_unique
  intro w _
  obtain ⟨V,p,t,rfl⟩ := M.presheaf.exists_germ_eq (x := z) w
  obtain ⟨u,rfl⟩ := (iso_bij e.symm V).surjective t
  have mem : germ N u z p ∈ Submodule.span (O z) {germ N s z h} := by
    unfold Generates at g
    rw [g]; trivial
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
  apply Submodule.mem_span_singleton.mpr
  have q := congrArg l ha
  rw [map_smul,hl,hl] at q
  exact ⟨a,q⟩

theorem pullGen (C : Data x) (c : StalkCoordinates (pb m.g (fixed x)))
    (pull : Pulls m C c) (hc : ∀ z, vol y c z = vol x C.whole (m.g z))
    {U : x.G.X.Opens} (s : Γ(fixed x,U)) (z : y.G.X) (h : m.g z ∈ U)
    (g : Generates (fixed x) s (m.g z) h) :
    IsUnit (c z (germ _ (upSec m s) z h)) := by
  have e := value y c z (show z ∈ m.g ⁻¹ᵁ U from h) (upSec m s)
  have v := value x C.whole (m.g z) h s
  rw [pull U (inside x ⟨⟨_,h⟩⟩),hc] at e
  have eq := mul_right_cancel₀ (vol_ne x C.whole (fixedLine x) (m.g z)) (e.symm.trans v)
  rw [← readPull m z] at eq
  rw [atField_inj y z eq]
  exact ((coordUnit C.whole _ _ _).mp g).map _

/-- The witness is the inverse image of one actual tensor. Every old
local generator can be paired with any available exceptional frame. -/
theorem viaTheta (D : Net x.G.Y) (E : Net y.G.Y) {b : ℕ}
    (hb : Incident a b) (he : Represents m E) (ih : LocalTest x (fixed x) (D.back x.G.j)) :
    LocalTest y (fixed y) ((advance m D E b).back y.G.j) := by
  let n := b+a.k-2
  let Q := power y E n
  let M := pb m.g (fixed x)
  obtain ⟨C⟩ := dataExists x
  obtain ⟨F⟩ := dataExists y
  obtain ⟨c,d,r,t,Θ,_,_,_,pull,hc,hd,act,send⟩ := genericTensor m C F E hb he
  obtain ⟨A,old⟩ := ih
  obtain ⟨V,h,s,q,_,_,new⟩ := send A
  let B := germ (fixed y) (Θ.inv.app V (pairSec M Q.L s q)) (ξ y) h
  refine ⟨B,fun z => ?_⟩
  obtain ⟨p,hp,U,k,u,gen,atOld⟩ := old (m.g z)
  obtain ⟨i,hi⟩ := Q.cover z
  let L := (m.g ⁻¹ᵁ U) ⊓ Q.U i
  let j : L ≤ m.g ⁻¹ᵁ U := inf_le_left
  let o : L ≤ Q.U i := inf_le_right
  have hz : z ∈ L := ⟨k,hi⟩
  let a' := cutM M j (upSec m u)
  let b' := cutM Q.L o (Q.base i)
  let w := pairSec M Q.L a' b'
  refine ⟨(p,i),⟨(backOpen m D p z).mpr hp,hi⟩,L,hz,Θ.inv.app L w,isoGen Θ w z hz ?_,?_⟩
  · obtain ⟨l⟩ := lawsOfLine _ Q.line
    apply (coordUnit (l.step c d) _ _ _).mpr
    unfold w a' b'
    erw [l.pairFormula c d,gcut M j z hz,gcut Q.L o z hz,hd]
    exact (pullGen m C c pull hc u z k gen).mul (Q.unit i z hi)
  intro η
  apply (F.whole (ξ y)).injective
  apply (rho y).injective
  have pp := inside x (U := U) ⟨⟨_,k⟩⟩
  have readA : readG y c (germ M a' (ξ y) η) = wt x (D.back x.G.j) p * readG x C.whole A := by
    unfold a'
    rw [gcut,pull U pp,atOld]
    unfold readG wt
    rw [map_smul,smul_eq_mul,map_mul]
  have readB : readG y d (germ Q.L b' (ξ y) η) = wt y (E.dual.back y.G.j) i ^ n := by
    unfold b' readG
    erw [gcut Q.L o,hd]
    change rho y ((y.G.j.stalkMap (ξ y)).hom (E.dual.f i _ ^ n)) = _
    rw [map_pow,map_pow]; rfl
  have main := act L η a' b'
  rw [readA,readB] at main
  refine main.trans ?_
  rw [map_smul (F.whole (ξ y)),smul_eq_mul,map_mul]
  change _ = wt y ((advance m D E b).back y.G.j) (p,i) * readG y F.whole B
  unfold B
  erw [new,productWeight m D E b p i]
  unfold n
  ring

end Application

theorem successor {f : BinaryPolynomial} {hn : 0 < f.totalDegree}
    {x y : State f} {a : Centre x} (m : Modification a y) (pres : Nonempty (Presentation a m))
    {D : Net x.G.Y} {E : Net y.G.Y} {b : ℕ} (prior : Built hn x D) (hb : Incident a b)
    (he : Represents m E) (plane : y.G.u.opensRange ≤ E.U E.o)
    (ih : LocalTest x (fixed x) (D.back x.G.j)) :
    LocalTest y (fixed y) ((advance m D E b).back y.G.j) := by
  have _history := Built.next m pres prior hb he plane
  exact viaTheta m D E hb he ih

end R27Step66
end
