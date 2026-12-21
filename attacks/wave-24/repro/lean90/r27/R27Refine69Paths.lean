import R27Refine69
/-! Simultaneous domination by closed point paths on the selected surface. -/
noncomputable section
namespace R27Refine69.Paths
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Area58 R27Plane65 R27Real66 Row27 Seat56 Filter
open R27Lists67 R27Model68 EndCharts64
open Seat58 Seat59 Origin62 Blowup60 Successor63 IsLocalRing
open scoped Topology Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat58.Patch.ring Seat58.Patch.op Seat58.Archimedean.fin Seat58.Base.openPlane ringTopology
attribute [local instance] Seat59.IntegralPlane.smooth Seat59.IntegralPlane.proper
  Seat59.IntegralPlane.integral Seat59.IntegralPlane.project Seat59.IntegralPlane.op
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 5500
local instance : NumberField ground := ⟨⟩

/-- Only the intermediate objects of a commuting square are unmarked.
The path at its top will be taken on the marked surface. -/
structure View where
  X : Scheme.{0}
  π : X ⟶ sp ℚ
  proper : IsProper π
  integral : AlgebraicGeometry.IsIntegral X
  i : sp BinaryPolynomial ⟶ X
  op : IsOpenImmersion i
attribute [local instance] View.proper View.integral View.op

abbrev see (G : IntegralPlane) : View := ⟨G.X,G.π,G.proper,G.integral,G.base.ι,G.base.openPlane⟩
variable {X Y Z W : View}
def Dom (X Y : View) : Prop := ∃ a : Y.X ⟶ X.X, Y.i ≫ a = X.i
def Place (X : View) (p : X.X) := IsClosed ({p} : Set X.X) ∧ p ∉ Set.range X.i
def Principal {S : Scheme.{0}} (I : S.IdealSheafData) : Prop :=
  ∀ z : S, ∃ d : O z, d ≠ 0 ∧ idealAt I z = Ideal.span {d}
def Solves (X : View) (I : X.X.IdealSheafData) (Y : View) : Prop :=
  ∃ a : Y.X ⟶ X.X, Y.i ≫ a = X.i ∧ Principal (I.comap a)
def Blow (X : View) (p : X.X) (Y : View) : Prop :=
  Place X p ∧ ∃ a : Y.X ⟶ X.X, Y.i ≫ a = X.i ∧ Blows (vanishing {p}) a

theorem Dom.id (X : View) : Dom X X := ⟨𝟙 _,Category.comp_id _⟩
theorem Dom.trans (h : Dom X Y) (e : Dom Y Z) : Dom X Z := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,e⟩ := e
  exact ⟨b ≫ a,by rw [← Category.assoc,e,h]⟩

theorem unique (a b : Y.X ⟶ X.X) (ha : Y.i ≫ a = X.i) (hb : Y.i ≫ b = X.i) : a = b := by
  have : IsDominant Y.i := ⟨Y.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  apply ext_of_isDominant_of_isSeparated X.π (R27Smooth62.ratUnique _ _) Y.i
  exact ha.trans hb.symm

theorem inject (a : Y.X ⟶ X.X) (ha : Y.i ≫ a = X.i) (z : Y.X) :
    Function.Injective (a.stalkMap z).hom := by
  have op : IsOpenImmersion (Y.i ≫ a) := ha.symm ▸ X.op
  have dense : DenseRange (Y.i ≫ a) := by
    rw [ha]
    exact X.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  obtain ⟨U,hu,s,rfl⟩ := X.X.presheaf.exists_germ_eq (x := a z) u
  have nul : (a.app U).hom s = 0 := by
    apply germ_injective_of_isIntegral Y.X z (show z ∈ a ⁻¹ᵁ U from hu)
    rw [map_zero,← a.germ_stalkMap_apply]
    exact h
  obtain ⟨p,hp⟩ := dense.exists_mem_open U.isOpen ⟨_,hu⟩
  have zero : s = 0 := by
    apply germ_injective_of_isIntegral X.X ((Y.i ≫ a) p) hp
    apply (ConcreteCategory.bijective_of_isIso ((Y.i ≫ a).stalkMap p)).injective
    rw [map_zero,map_zero,Scheme.Hom.stalkMap_comp]
    have eq := a.germ_stalkMap_apply U (Y.i p) hp s
    rw [nul,map_zero] at eq
    exact (congrArg (Y.i.stalkMap p).hom eq).trans (map_zero _)
  rw [zero,map_zero]

theorem Principal.pull {I : X.X.IdealSheafData} (h : Principal I)
    (a : Y.X ⟶ X.X) (ha : Y.i ≫ a = X.i) : Principal (I.comap a) := by
  intro z
  obtain ⟨d,hd,e⟩ := h (a z)
  refine ⟨_,(map_ne_zero_iff _ (inject a ha z)).mpr hd,?_⟩
  rw [pull_eq,e,Ideal.map_span,Set.image_singleton]

theorem Solves.up {I : X.X.IdealSheafData} (h : Solves X I Y) (a : Dom Y Z) :
    Solves X I Z := by
  obtain ⟨u,hu,p⟩ := h
  obtain ⟨v,hv⟩ := a
  exact ⟨v ≫ u,by rw [← Category.assoc,hv,hu],by rw [Scheme.IdealSheafData.comap_comp]; exact p.pull v hv⟩

theorem Solves.atMap {I : X.X.IdealSheafData} (h : Solves X I Y)
    (u : Y.X ⟶ X.X) (hu : Y.i ≫ u = X.i) : Principal (I.comap u) := by
  obtain ⟨v,hv,p⟩ := h
  rwa [unique u v hu hv]

theorem principal {S : Scheme.{0}} {I : S.IdealSheafData} (h : IsEffectiveCartier I) : Principal I := by
  intro z
  obtain ⟨a,ha,e⟩ := Division.generator I h z
  exact ⟨a,nonZeroDivisors.ne_zero ha,e⟩

theorem Blow.dom {p : X.X} (b : Blow X p Y) : Dom X Y := by
  obtain ⟨_,a,e,_⟩ := b
  exact ⟨a,e⟩

theorem Blow.cone {p : X.X} (b : Blow X p Y) : Dom Y Z ↔ Solves X (vanishing {p}) Z := by
  obtain ⟨⟨cl,out⟩,a,e,c⟩ := b
  constructor
  · exact fun d => Solves.up ⟨a,e,principal c.cartier⟩ d
  rintro ⟨u,hu,s⟩
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  obtain ⟨v,hv,_⟩ := c.universal u (.inr (Graph.cartier _ s))
  have unit : (vanishing {p}).comap X.i = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    apply bot_unique
    intro w hw
    have mem : X.i w ∈ ((vanishing {p}).support : Set X.X) := hw
    rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal,TopologicalSpace.Closeds.coe_closure,cl.closure_eq] at mem
    exact (out ⟨w,mem⟩).elim
  exact ⟨v,(c.universal _ (.inl unit)).unique (by rw [Category.assoc,hv,hu]) e⟩

theorem make {p : X.X} (h : Place X p) : ∃ Y, Blow X p Y := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.π
  obtain ⟨r⟩ := Global.field X.i Seat58.inc (IsFractionRing.injective _ _)
  obtain ⟨S,a,ha,c⟩ := Global.construct r (vanishing {p})
  have unit : (vanishing {p}).comap X.i = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    apply bot_unique
    intro w hw
    have mem : X.i w ∈ ((vanishing {p}).support : Set X.X) := hw
    rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal,TopologicalSpace.Closeds.coe_closure,h.1.closure_eq] at mem
    exact (h.2 ⟨w,mem⟩).elim
  obtain ⟨j,hj,sq⟩ := unchangedOpen c X.i unit
  exact ⟨⟨S,a ≫ X.π,inferInstance,Origin62.Integral.integral r c sq,j,hj⟩,
    h,a,sq.w.symm.trans (Category.id_comp _),c⟩

def Alone (X Y : View) (p : X.X) : Prop :=
  ∃ a : Y.X ⟶ X.X, Y.i ≫ a = X.i ∧ (∃! t, a t = p) ∧ ∀ t, a t = p → IsIso (a.stalkMap t)

theorem aloneIso (a : Dom X Y) (b : Dom Y X) (p : X.X) : Alone X Y p := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,e⟩ := b
  let d : Y.X ≅ X.X := ⟨f,g,unique (f ≫ g) _ (by rw [← Category.assoc,h,e]) (Category.comp_id Y.i),
    unique (g ≫ f) _ (by rw [← Category.assoc,e,h]) (Category.comp_id X.i)⟩
  have : IsIso f := d.isIso_hom
  refine ⟨f,h,⟨g p,?_,?_⟩,fun _ _ => inferInstance⟩
  · exact (Scheme.Hom.comp_apply g f p).symm.trans (by rw [show g ≫ f = 𝟙 _ from d.inv_hom_id];rfl)
  rintro y rfl
  exact ((Scheme.Hom.comp_apply f g y).symm.trans (by rw [show f ≫ g = 𝟙 _ from d.hom_inv_id];rfl)).symm

theorem Blow.alone {p q : X.X} (b : Blow X q Y) (ne : p ≠ q) : Alone X Y p := by
  obtain ⟨⟨cl,_⟩,a,h,c⟩ := b
  let U : X.X.Opens := ⟨{q}ᶜ,cl.isOpen_compl⟩
  have unit : (vanishing {q}).comap U.ι = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    apply bot_unique
    intro w hw
    have mem : U.ι w ∈ ((vanishing {q}).support : Set X.X) := hw
    rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal,TopologicalSpace.Closeds.coe_closure,cl.closure_eq] at mem
    exact (w.property mem).elim
  obtain ⟨v,hv,pb⟩ := unchangedOpen c U.ι unit
  let t : U.toScheme := ⟨p,ne⟩
  have e : v ≫ a = U.ι := pb.w.symm.trans (Category.id_comp _)
  have eq : a (v t) = p := (Scheme.Hom.comp_apply v a t).symm.trans (by rw [e]; rfl)
  have un (z : Y.X) (hz : a z = p) : z = v t := by
    obtain ⟨u,hu,hz⟩ := Scheme.exists_preimage_of_isPullback pb t z hz.symm
    exact hz.symm.trans (congrArg v (show u = t from hu))
  refine ⟨a,h,⟨v t,eq,un⟩,?_⟩
  intro z hz
  rw [un z hz]
  have op : IsOpenImmersion (v ≫ a) := e.symm ▸ inferInstanceAs (IsOpenImmersion U.ι)
  have ii : IsIso (v.stalkMap t) := IsOpenImmersion.instIsIsoCommRingCatStalkMap v t
  have jj : IsIso ((v ≫ a).stalkMap t) := IsOpenImmersion.instIsIsoCommRingCatStalkMap _ _
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ii jj (Scheme.Hom.stalkMap_comp v a t).symm

theorem Alone.reduce {p : X.X} (h : Place X p) (u : Alone X Y p) :
    ∃ q, Place Y q ∧ ∀ Z, Solves Y (vanishing {q}) Z ↔ Dom Y Z ∧ Solves X (vanishing {p}) Z := by
  obtain ⟨a,ha,⟨q,hq,un⟩,iso⟩ := u
  have cl : IsClosed ({q} : Set Y.X) := by
    have pre : a ⁻¹' ({p} : Set X.X) = {q} :=
      Set.ext fun z => ⟨fun k => un z k,fun k => (show z = q from k).symm ▸ hq⟩
    rw [← pre]; exact h.1.preimage a.continuous
  have cut (z : Y.X) : idealAt ((vanishing {p}).comap a) z = idealAt (vanishing {q}) z := by
    rw [pull_eq]
    by_cases e : a z = p
    · have top : idealAt (vanishing {p}) (a z) = maximalIdeal (O (a z)) := by
        rw [e]; exact Division.atClosed p h.1
      have bot : idealAt (vanishing {q}) z = maximalIdeal (O z) := by
        rw [un z e]; exact Division.atClosed q cl
      rw [top,bot]
      have := iso z e
      have sur : Function.Surjective (a.stalkMap z).hom :=
        (ConcreteCategory.bijective_of_isIso _).surjective
      rw [← Ideal.map_comap_of_surjective _ sur (maximalIdeal (O z)),maximalIdeal_comap]
    have ep : a z ∉ ((vanishing {p}).support : Set X.X) := by
      rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal,TopologicalSpace.Closeds.coe_closure,h.1.closure_eq];exact e
    have eq : z ∉ ((vanishing {q}).support : Set Y.X) := by
      rw [vanishing,Scheme.IdealSheafData.coe_support_vanishingIdeal,TopologicalSpace.Closeds.coe_closure,cl.closure_eq]
      exact fun k => e ((show z = q from k).symm ▸ hq)
    rw [offSupport _ _ ep,Ideal.map_top,offSupport _ _ eq]
  refine ⟨q,⟨cl,?_⟩,?_⟩
  · rintro ⟨w,rfl⟩
    exact h.2 ⟨w,by rw [← ha,Scheme.Hom.comp_apply,hq]⟩
  intro Z
  have law (v : Z.X ⟶ Y.X) : Principal ((vanishing {p}).comap (v ≫ a)) ↔
      Principal ((vanishing {q}).comap v) := by
    rw [Scheme.IdealSheafData.comap_comp]
    apply forall_congr'
    intro z
    simp only [pull_eq (vanishing {q}) v,pull_eq ((vanishing {p}).comap a) v,cut]
  constructor
  · rintro ⟨v,hv,pr⟩
    exact ⟨⟨v,hv⟩,v ≫ a,by rw [← Category.assoc,hv,ha],(law v).mpr pr⟩
  rintro ⟨⟨v,hv⟩,pr⟩
  exact ⟨v,hv,(law v).mp (pr.atMap _ (by rw [← Category.assoc,hv,ha]))⟩

def Link (X Y : View) := (Dom X Y ∧ Dom Y X) ∨ ∃ p, Blow X p Y
inductive Chain : View → View → Prop where
  | id (X : View) : Chain X X
  | more {X Y Z : View} : Link X Y → Chain Y Z → Chain X Z

theorem Link.chain (h : Link X Y) : Chain X Y := .more h (.id _)
theorem Blow.chain {p : X.X} (h : Blow X p Y) : Chain X Y := Link.chain (.inr ⟨p,h⟩)
theorem Chain.trans (u : Chain X Y) (v : Chain Y Z) : Chain X Z := by
  induction u with
  | id => exact v
  | more h _ ih => exact .more h (ih v)

theorem Chain.dom (u : Chain X Y) : Dom X Y := by
  induction u with
  | id => exact .id _
  | more h _ ih =>
    rcases h with ⟨a,_⟩|⟨p,a⟩
    · exact a.trans ih
    exact a.dom.trans ih

theorem same (h : ∀ W, Dom X W ↔ Dom Y W) : Chain X Y :=
  Link.chain (.inl ⟨(h Y).mpr (.id _),(h X).mp (.id _)⟩)

theorem square {p : X.X} (b : Blow X p Z) (j : Link X Y) :
    Chain Z Y ∨ ∃ (W : View) (q : Y.X), Blow Y q W ∧ Chain Z W := by
  have sq (iso : Alone X Y p) (cone : ∀ V, Dom Y V ∧ Solves X (vanishing {p}) V ↔
      Dom Z V ∧ Dom Y V) (h : ∃ W, Chain Z W ∧ ∀ V, Dom W V ↔ Dom Z V ∧ Dom Y V) :
      ∃ (W : View) (q : Y.X), Blow Y q W ∧ Chain Z W := by
    obtain ⟨q,cl,e⟩ := iso.reduce b.1
    obtain ⟨W,c⟩ := make cl
    obtain ⟨U,k,l⟩ := h
    refine ⟨W,q,c,k.trans (same fun V => ?_)⟩
    exact (l V).trans (((show Dom W V ↔ Solves Y (vanishing {q}) V from c.cone).trans ((e V).trans (cone V))).symm)
  have cone (V) : Dom Y V ∧ Solves X (vanishing {p}) V ↔ Dom Z V ∧ Dom Y V :=
    (and_congr_right fun _ => b.cone.symm).trans and_comm
  rcases j with ⟨a,c⟩|⟨r,d⟩
  · right
    apply sq (aloneIso a c p) cone
    exact ⟨Z,.id _,fun _ => ⟨fun t => ⟨t,c.trans (b.dom.trans t)⟩,And.left⟩⟩
  by_cases eq : p = r
  · subst r
    exact .inl (same fun V => b.cone.trans d.cone.symm)
  right
  apply sq (d.alone eq) cone
  obtain ⟨r',cl,e⟩ := (b.alone (Ne.symm eq)).reduce d.1
  obtain ⟨U,h⟩ := make cl
  exact ⟨U,h.chain,fun V => h.cone.trans ((e V).trans (and_congr_right fun _ => d.cone.symm))⟩

section Termination
variable {f : BinaryPolynomial}
abbrev origin := see Origin62.model

theorem single {x y : State f} {a : Centre x} (m : Modification a y) :
    Blow (see x.G) a.pt (see y.G) :=
  ⟨⟨x.closed _ a.mem,x.infinity _ a.mem⟩,m.g,m.plane,m.generic⟩

theorem oldTrace {hn : 0 < f.totalDegree} {x : State f} (h : Successor.valid f hn x) :
    Chain origin (see x.G) := by
  unfold Successor.valid at h
  induction h with
  | refl => exact .id _
  | tail _ last ih =>
    obtain ⟨_,_,_,m,_⟩ := last
    exact ih.trans (single m).chain

theorem stepBack {x y : State f} {a : Centre x} (m : Modification a y)
    (h : Solves (see y.G) y.Z W) : Solves (see x.G) x.Z W := by
  obtain ⟨v,hv,p⟩ := h
  have exc := Principal.pull (X := see y.G) (Y := W) (principal m.generic.cartier) v hv
  refine ⟨v ≫ m.g,by rw [← Category.assoc,hv]; exact m.plane,?_⟩
  intro z
  have eq : idealAt (x.Z.comap m.g) (v z) =
      idealAt ((vanishing {a.pt}).comap m.g) (v z) ^ a.k * idealAt y.Z (v z) := by
    rw [pull_eq];exact Successor.totalTransform a m _
  obtain ⟨d,hd,hD⟩ := exc z
  obtain ⟨t,ht,hT⟩ := p z
  rw [pull_eq] at hD hT
  refine ⟨d^a.k*t,mul_ne_zero (pow_ne_zero _ hd) ht,?_⟩
  rw [Scheme.IdealSheafData.comap_comp,pull_eq,eq,Ideal.map_mul,Ideal.map_pow,hD,hT,
    Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]

theorem finish (hn : 0 < f.totalDegree) (x : State f) (hx : Successor.valid f hn x) :
    ∃ W, Chain (see x.G) W ∧ Solves (see x.G) x.Z W := by
  by_cases h : (x.Z.support : Set x.G.X).Nonempty
  · obtain ⟨y,hy,a,m,b⟩ := Successor63.produce hn x hx h
    let _ := a.field
    let _ := a.alg
    let _ := a.fin
    obtain ⟨dp,kp,drop,_⟩ := stepLaw
      (show step x y (Module.finrank ℚ a.K) a.k from ⟨a,m,b,rfl,rfl⟩)
    have lt : mass y < mass x := by rw [← drop];exact Nat.lt_add_of_pos_right (Nat.mul_pos dp (pow_pos kp _))
    obtain ⟨W,t,p⟩ := finish hn y hy
    exact ⟨W,(single m).chain.trans t,stepBack m p⟩
  have unit : x.Z = ⊤ := (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    (bot_unique fun z hz => (h ⟨z,hz⟩).elim)
  refine ⟨_,.id _,𝟙 _,Category.comp_id _,?_⟩
  rw [unit,Scheme.IdealSheafData.comap_top]
  intro z
  exact ⟨1,one_ne_zero,by rw [Ideal.span_singleton_one];exact offSupport _ _ (by rw [(Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl];exact id)⟩
termination_by mass x

theorem pencil (Q : BinaryPolynomial) :
    ∃ W, Chain origin W ∧ Solves origin (centreIdeal Q) W := by
  by_cases h : 0 < Q.totalDegree
  · erw [centreIdeal,dite_eq_left h]
    exact finish h _ (Successor.begins h)
  erw [centreIdeal,dite_eq_right h]
  refine ⟨_,.id _,𝟙 _,Category.comp_id _,?_⟩
  rw [Scheme.IdealSheafData.comap_top]
  intro z
  exact ⟨1,one_ne_zero,by rw [Ideal.span_singleton_one];exact offSupport _ _ (by rw [(Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl];exact id)⟩
end Termination

section Slide
variable {f : BinaryPolynomial} {A : Seat59.Fixed f}
def Attained (A : Seat59.Fixed f) (V : View) : Prop :=
  ∃ (D : Stage f) (a : D.G.X ⟶ A.G.X), Travel.Path A D a ∧ see D.G = V

theorem slide (one : A.G.B = 1) (s : Selected.Start A) (u : Chain X Y)
    (h : Attained A Y) {p : X.X} (b : Blow X p Z) :
    ∃ V, Attained A V ∧ Chain Y V ∧ Chain Z V := by
  induction u generalizing Z with
  | id =>
    obtain ⟨D,a,path,rfl⟩ := h
    obtain ⟨t,rfl,ht,_⟩ := Travel.extend A one s path p b.1.1 b.1.2
    have c : Blow (see D.G) t.p (see t.nextStage.G) :=
      ⟨b.1,t.M.a,by change t.nextG.base.ι ≫ t.M.a = _; rw [t.plane];exact t.M.plane,t.M.generic⟩
    exact ⟨_,⟨_,_,ht,rfl⟩,c.chain,same fun _ => b.cone.trans c.cone.symm⟩
  | more j t ih =>
    rcases square b j with k|⟨U,q,c,d⟩
    · exact ⟨_,h,.id _,k.trans t⟩
    obtain ⟨V,v,e,l⟩ := ih h c
    exact ⟨V,v,e,d.trans l⟩

theorem common (one : A.G.B = 1) (s : Selected.Start A) (u : Chain X Y)
    (h : Attained A Y) (target : Chain X Z) :
    ∃ V, Attained A V ∧ Chain Y V ∧ Chain Z V := by
  induction target generalizing Y with
  | id => exact ⟨_,h,.id _,u⟩
  | more j _ ih =>
    rcases j with ⟨fwd,back⟩|⟨p,b⟩
    · exact ih ((Link.chain (.inl ⟨back,fwd⟩)).trans u) h
    obtain ⟨W,w,d,g⟩ := slide one s u h b
    obtain ⟨V,v,e,l⟩ := ih g w
    exact ⟨V,v,d.trans e,l⟩

/-- All rational pencils are dominated on one finite path over the selected marked model. -/
theorem many (one : A.G.B = 1) (s : Selected.Start A) (past : Chain origin (see A.G))
    (B : Finset BinaryPolynomial) :
    ∃ V, Attained A V ∧ Chain origin V ∧ ∀ Q ∈ B, Solves origin (centreIdeal Q) V := by
  induction B using Finset.induction_on with
  | empty => exact ⟨_,⟨initial A,_,.start,rfl⟩,past,by simp⟩
  | @insert P B _ ih =>
    obtain ⟨Y,h,t,r⟩ := ih
    obtain ⟨Z,u,p⟩ := pencil P
    obtain ⟨V,v,e,l⟩ := common one s t h u
    refine ⟨V,v,t.trans e,?_⟩
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl|hb
    · exact p.up l.dom
    exact (r Q hb).up e.dom

theorem past (tails : R27Canonical64.Tails) :
    OnChoice tails (fun A => Chain origin (see A.G)) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
  have u := oldTrace z.valid
  unfold Y
  split <;> exact u
end Slide
namespace Poles
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- Every nonunit factor of d has one of the two given nonunit divisors. -/
def Two (d : R) := ∃ x y : R, ∀ u, u ∣ d → ¬ IsUnit u →
  (¬ IsUnit x ∧ x ∣ u) ∨ (¬ IsUnit y ∧ y ∣ u)

omit [IsLocalRing R] in
theorem two {d x y : R} (px : Prime x) (py : Prime y) (n : ℕ) (h : d ∣ (x*y)^n) : Two d := by
  refine ⟨x,y,?_⟩
  intro a ha na
  have hd := ha.trans h
  clear h ha
  induction n with
  | zero =>
    rw [pow_zero] at hd
    exact (na (isUnit_of_dvd_one hd)).elim
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hd
    rcases peel (.inr px) hd with ⟨b,hb,_⟩|r
    · exact .inl ⟨px.not_isUnit,b,hb⟩
    rcases peel (.inr py) r with ⟨b,hb,_⟩|r
    · exact .inr ⟨py.not_isUnit,b,hb⟩
    exact ih r

omit [IsDomain R] in
theorem commonFactor {a b d : R} (t : Two d) (da : a ∣ d) (db : b ∣ d)
    (dc : a+b ∣ d) (na : ¬ IsUnit a) (nb : ¬ IsUnit b) :
    ∃ x, ¬ IsUnit x ∧ x ∣ a ∧ x ∣ b := by
  obtain ⟨x,y,e⟩ := t
  have nc : ¬ IsUnit (a+b) := (maximalIdeal R).add_mem na nb
  rcases e _ da na with ⟨nx,ax⟩|⟨ny,ay⟩ <;> rcases e _ db nb with ⟨nx',bx⟩|⟨ny',by'⟩
  · exact ⟨x,nx,ax,bx⟩
  · rcases e _ dc nc with ⟨_,c⟩|⟨_,c⟩
    · exact ⟨x,nx,ax,(dvd_add_right ax).mp c⟩
    exact ⟨y,ny',(dvd_add_left by').mp c,by'⟩
  · rcases e _ dc nc with ⟨_,c⟩|⟨_,c⟩
    · exact ⟨x,nx',(dvd_add_left bx).mp c,bx⟩
    exact ⟨y,ny,ay,(dvd_add_right ay).mp c⟩
  exact ⟨y,ny,ay,by'⟩

/-- Incomparability forces arbitrarily deep common divisibility. -/
theorem deep {a b d : R} (t : Two d) (nd : d ≠ 0) (da : a ∣ d) (db : b ∣ d)
    (dc : a+b ∣ d) (na : ¬ a ∣ b) (nb : ¬ b ∣ a) (n : ℕ) : d ∈ maximalIdeal R ^ n := by
  induction n generalizing a b d with
  | zero => simp
  | succ n ih =>
    obtain ⟨x,nx,⟨r,rfl⟩,s,rfl⟩ := commonFactor t da db dc
      (fun h => na h.dvd) (fun h => nb h.dvd)
    obtain ⟨k,hk⟩ := (dvd_mul_right x r).trans da
    subst d
    have p := left_ne_zero_of_mul nd
    rw [← mul_add] at dc
    have tk : Two k := by
      obtain ⟨u,v,h⟩ := t
      exact ⟨u,v,fun j e => h _ (e.trans (dvd_mul_left _ _))⟩
    rw [pow_succ']
    exact Ideal.mul_mem_mul (show x ∈ maximalIdeal R from nx) (ih tk (right_ne_zero_of_mul nd)
      ((mul_dvd_mul_iff_left p).mp da) ((mul_dvd_mul_iff_left p).mp db)
      ((mul_dvd_mul_iff_left p).mp dc) (fun h => na (mul_dvd_mul_left _ h))
      (fun h => nb (mul_dvd_mul_left _ h)))

theorem pair {a d : R} (h : ∃ e : R, e ≠ 0 ∧ Ideal.span {a,d} = Ideal.span {e}) :
    a ∣ d ∨ d ∣ a := by
  obtain ⟨e,ne,eq⟩ := h
  obtain ⟨c,b,hb,hc,u⟩ := Graph.divide (0 : ℕ) (fun _ => a) d e ne (by simpa using eq)
  rcases u with u|⟨j,u⟩
  · exact .inr (by rw [hb,hc 0]; exact mul_dvd_mul_left _ u.dvd)
  exact .inl (by rw [hb,hc j]; exact mul_dvd_mul_left _ u.dvd)

theorem order [IsNoetherianRing R] {a b d : R} (t : Two d) (nd : d ≠ 0)
    (ha : a ∣ d ∨ d ∣ a) (hb : b ∣ d ∨ d ∣ b) (hc : a+b ∣ d ∨ d ∣ a+b) :
    Ideal.span {a,d} ≤ Ideal.span {b,d} ∨ Ideal.span {b,d} ≤ Ideal.span {a,d} := by
  have le {u v : R} (h : u ∣ v) : Ideal.span {v,d} ≤ Ideal.span {u,d} := by
    rw [Ideal.span_insert,Ideal.span_insert]
    exact sup_le_sup_right ((Ideal.span_singleton_le_span_singleton.mpr h)) _
  rcases ha with da|da
  swap
  · left
    rw [Ideal.span_insert, sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr da)]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  rcases hb with db|db
  swap
  · right
    rw [Ideal.span_insert, sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr db)]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  rcases hc with dc|dc
  swap
  · exact .inr (le ((dvd_add_right (dvd_refl a)).mp (da.trans dc)))
  by_contra! fail
  apply nd
  rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
    (maximalIdeal.isMaximal R).ne_top,Submodule.mem_iInf]
  exact deep t nd da db dc (fun h => fail.2 (le h)) (fun h => fail.1 (le h))

theorem boundary [IsNoetherianRing R] (dim : ringKrullDim R ≤ 2) (I : Ideal R)
    (cross : Crossing I) (t : R) (le : I ≤ (Ideal.span {t}).radical) (d : ℕ) :
    Two (t^d) := by
  have reg : IsRegularLocalRing R := R27Marked61.Extension.fromParameters cross
  obtain ⟨ι,fi,z,_,gen,card,n,i,ii,e⟩ := cross
  let w : ι → maximalIdeal R := fun j => ⟨z j,gen.ge (Ideal.subset_span ⟨j,rfl⟩)⟩
  have li := Origin62.Residue.tangent w gen card
  have pr (j : ι) : Prime (z j) := by
    have non : z j ∉ maximalIdeal R ^ 2 :=
      fun h => li.ne_zero j (((maximalIdeal R).toCotangent_eq_zero (w j)).mpr h)
    exact (Ideal.span_singleton_prime (show z j ≠ 0 from fun h => non (h ▸ Ideal.zero_mem _))).mp
      (R27Terminal63.Critical.primeParameter dim _ (w j).property non)
  have size : n ≤ 2 := by
    have nk := Nat.card_le_card_of_injective _ ii
    rw [Nat.card_fin] at nk
    rw [card] at dim
    exact nk.trans (by exact_mod_cast dim)
  obtain ⟨m,h⟩ := le (e.ge (Ideal.subset_span (Set.mem_singleton _)))
  have div := pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.mp h) d
  rw [← pow_mul] at div
  interval_cases n
  · rw [Fin.prod_univ_zero,one_pow] at div
    exact ⟨1,1,fun a ha na => (na (isUnit_of_dvd_one (ha.trans div))).elim⟩
  · rw [Fin.prod_univ_one] at div
    exact two (pr (i 0)) (pr (i 0)) (m*d) (div.trans (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _))
  rw [Fin.prod_univ_two] at div
  exact two (pr (i 0)) (pr (i 1)) (m*d) div
end Poles

namespace Poles
open R27Initial66
variable {f : BinaryPolynomial} (Z : Stage f) (p : Z.G.X ⟶ model.X)

theorem support (e : Z.G.base.ι ≫ p = model.base.ι) (z : Z.G.X) (t : O (p z))
    (ht : idealAt (show model.X.IdealSheafData from Wall) (p z) = Ideal.span {t}) :
    idealAt (Closed.levelD Z) z ≤ (Ideal.span {(p.stalkMap z).hom t}).radical := by
  let W : model.X.IdealSheafData := Wall
  have wall : ((W.comap p).support : Set Z.G.X) ⊆ ((Closed.levelD Z).support : Set Z.G.X) := by
    rw [Scheme.IdealSheafData.support_comap]
    change p ⁻¹' ((vanishing (X := model.X) (Set.range (Successor63.entry model))ᶜ).support :
      Set model.X) ⊆ _
    rw [boundary_support]
    erw [Closed.levelD,Seat59.support]
    rintro _ h ⟨q,_,rfl⟩
    exact h ⟨q,by erw [← Scheme.Hom.comp_apply,e]⟩
  have eq : idealAt (W.comap p) z = Ideal.span {(p.stalkMap z).hom t} := by
    rw [pull_eq,ht,Ideal.map_span,Set.image_singleton]
  rw [← eq,← radical_stalk]
  conv_lhs => rw [show Closed.levelD Z = (Closed.levelD Z).radical from (Seat59.reduced _ _ _).symm]
  rw [← Scheme.IdealSheafData.vanishingIdeal_support,← Scheme.IdealSheafData.vanishingIdeal_support]
  obtain ⟨V,hV,hz,_⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : Z.G.X.Opens) from trivial)
  rw [idealAt_affine _ _ ⟨V,hV⟩ hz,idealAt_affine _ _ ⟨V,hV⟩ hz]
  apply Ideal.map_mono
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal,Scheme.IdealSheafData.vanishingIdeal_ideal]
  unfold PrimeSpectrum.vanishingIdeal
  apply iInf_mono
  intro q
  exact iInf_mono' (fun h => ⟨wall h,le_rfl⟩)

theorem greatest {ι : Type} {R : Type} [CommRing R] (J : ι → Ideal R)
    (ord : ∀ i j, J i ≤ J j ∨ J j ≤ J i) (s : Finset ι) (h : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, J j ≤ J i := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert a s _ ih =>
    by_cases n : s.Nonempty
    · obtain ⟨i,hi,b⟩ := ih n
      rcases ord a i with e|e
      · exact ⟨i,Finset.mem_insert_of_mem hi,fun j h =>
          (Finset.mem_insert.mp h).elim (fun eq => eq.symm ▸ e) (b j)⟩
      exact ⟨a,Finset.mem_insert_self _ _,fun j h =>
        (Finset.mem_insert.mp h).elim (fun eq => eq.symm ▸ le_rfl) (fun v => (b j v).trans e)⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp n]
    simp

/-- The mixed degree terms live in one power of the hyperplane line.
Each pairwise sum is included before blowing up the rational pencils. -/
theorem aggregate (e : Z.G.base.ι ≫ p = model.base.ι) (B : Finset BinaryPolynomial) (one : 1 ∈ B)
    (base : ∀ Q ∈ B, Principal ((centreIdeal Q).comap p))
    (sums : ∀ Q ∈ B, ∀ R ∈ B, Principal ((centreIdeal (Q+R)).comap p)) :
    Principal ((Graph.centre B).comap p) := by
  intro z
  have := LocallyOfFiniteType.isLocallyNoetherian Z.G.π
  let x := p z
  obtain ⟨i,h⟩ : ∃ i : Fin 3, x ∈ patchOf i := by
    obtain ⟨i,y,k⟩ := (coordCover ℚ).exists_eq x
    exact ⟨i,y,trivial,k⟩
  let r := (p.stalkMap z).hom
  let t := atO _ x h (den i)
  let n := B.sup MvPolynomial.totalDegree
  let a := fun Q : BinaryPolynomial => atO _ x h (Graph.num Q i) * t^(n-Q.totalDegree)
  let d := r t ^ n
  have inj := inject (X := origin) (Y := see Z.G) p e z
  have nt : r t ≠ 0 := (map_ne_zero_iff r inj).mpr (Graph.nz i x h)
  have nd : d ≠ 0 := pow_ne_zero _ nt
  have wall : idealAt (show model.X.IdealSheafData from Wall) x = Ideal.span {t} :=
    R27Initial66.reduced i x h
  have c := Z.dim
  rw [dimStalk] at c
  have dim : ringKrullDim (O z) ≤ 2 :=
    (le_iSup (fun w : Z.G.X => ringKrullDim (O w)) z).trans c.le
  have two : Two d := boundary dim _ (Z.crossing z) (r t) (support Z p e z t wall) n
  have law (Q : BinaryPolynomial) (le : Q.totalDegree ≤ n) :
      Ideal.map r (idealAt (Graph.weighted n Q) x) = Ideal.span {r (a Q),d} := by
    have old : idealAt (centreIdeal Q) x = Ideal.span {atO _ x h (Graph.num Q i),t^Q.totalDegree} :=
      Graph.pencil Q i x h
    rw [Graph.weighted,stalkProd,Graph.stalkPow,wall,old]
    have eq : Ideal.span {atO _ x h (Graph.num Q i),t^Q.totalDegree} * Ideal.span {t}^(n-Q.totalDegree) =
        Ideal.span {a Q,t^n} := Graph.scale le t _
    rw [eq,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_pow]
  have split (Q : BinaryPolynomial) (le : Q.totalDegree ≤ n)
      (hQ : Principal ((centreIdeal Q).comap p)) :
      ∃ u, u ≠ 0 ∧ Ideal.span {r (a Q),d} = Ideal.span {u} := by
    obtain ⟨u,nu,hu⟩ := hQ z
    rw [pull_eq] at hu
    refine ⟨u*(r t)^(n-Q.totalDegree),mul_ne_zero nu (pow_ne_zero _ nt),?_⟩
    rw [← law Q le,Graph.weighted,stalkProd,Graph.stalkPow,wall,Ideal.map_mul,
      Ideal.map_pow,hu,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
  have read (Q : BinaryPolynomial) (le : Q.totalDegree ≤ n) :
      Differential.atField Graph.base x (a Q) =
      Differential.atField Graph.base x (t^n) * Seat58.inc Q :=
    Graph.scaleRead (Differential.atField Graph.base x) le _ _ _ (Graph.cleared Q i x h)
  let J := fun Q : ↥B => Ideal.span {r (a Q),d}
  have ord (Q R : ↥B) : J Q ≤ J R ∨ J R ≤ J Q := by
    have lq : Q.val.totalDegree ≤ n := Finset.le_sup Q.property
    have lr : R.val.totalDegree ≤ n := Finset.le_sup R.property
    have l : (Q.val+R.val).totalDegree ≤ n := (MvPolynomial.totalDegree_add _ _).trans (max_le lq lr)
    have add : a (Q.val+R.val) = a Q + a R := by
      apply Differential.atField_inj Graph.base x
      refine (read _ l).trans (Eq.trans ?_ (map_add (Differential.atField Graph.base x) (a Q) (a R)).symm)
      refine Eq.trans ?_ (congrArg₂ (· + ·) (read _ lq) (read _ lr)).symm
      rw [map_add,mul_add]
    apply order two nd (pair (split _ lq (base _ Q.property))) (pair (split _ lr (base _ R.property)))
    rw [← map_add,← add]
    exact pair (split _ l (sums _ Q.property _ R.property))
  obtain ⟨Q,_,hQ⟩ := greatest J ord Finset.univ ⟨⟨1,one⟩,Finset.mem_univ _⟩
  have eq : idealAt ((Graph.centre B).comap p) z = J Q := by
    rw [pull_eq,Graph.centre,Graph.stalkSup,Ideal.map_iSup]
    refine le_antisymm (iSup_le fun R => ?_) (le_iSup_of_le Q ?_)
    · rw [law _ (Finset.le_sup R.property)]
      exact hQ _ (Finset.mem_univ _)
    exact (law _ (Finset.le_sup Q.property)).ge
  rw [eq]
  exact split _ (Finset.le_sup Q.property) (base _ Q.property)
end Poles

section Marked
variable {f A B : BinaryPolynomial} {Y : Seat59.Fixed f} {T : Tests}

theorem mul {S V : Scheme.{0}} [AlgebraicGeometry.IsIntegral S] (g : S ⟶ V) {I J : V.IdealSheafData}
    (h : Principal (I.comap g)) (k : Principal (J.comap g)) : Principal ((I*J).comap g) := by
  intro z
  obtain ⟨a,na,e⟩ := h z
  obtain ⟨b,nb,d⟩ := k z
  rw [pull_eq] at e d
  exact ⟨a*b,mul_ne_zero na nb,by rw [pull_eq,stalkProd,Ideal.map_mul,e,d,Ideal.span_singleton_mul_span_singleton]⟩

structure Refinement (U : Selected.Input Y A B T) where
  X : Stage f
  a : X.G.X ⟶ Y.G.X
  path : Travel.Path Y X a
  g : X.G.X ⟶ U.N.S
  above : g ≫ U.N.a = a
  plane : X.G.base.ι ≫ g = U.N.w

theorem resolve (one : Y.G.B = 1) (s : Selected.Start Y) (past : Chain origin (see Y.G))
    (U : Selected.Input Y A B T) : Nonempty (Refinement U) := by
  let L := U.C.B
  let F := insert A (insert B (insert f (L ∪ ((L ×ˢ L).image fun z => z.1+z.2))))
  obtain ⟨V,⟨X,a,path,rfl⟩,_,all⟩ := many one s past F
  have ready := Travel.carry Y one s.1 s.2 path
  let p := a ≫ U.ρ
  have plane : X.G.base.ι ≫ p = model.base.ι := by
    erw [show p = a ≫ U.ρ from rfl,← Category.assoc,ready.2.2.2.2.1,U.plane]
  have pr (Q : BinaryPolynomial) (h : Q ∈ F) : Principal ((centreIdeal Q).comap p) :=
    (all Q h).atMap p plane
  have axes : Principal ((baseNet A B f).comap p) := by
    exact mul p (mul p (pr A (by simp [F])) (pr B (by simp [F]))) (pr f (by simp [F]))
  have family : Principal ((Graph.centre L).comap p) := by
    apply Poles.aggregate X p plane _ U.C.one
    · exact fun Q h => pr Q (by simp [F,L,h])
    intro Q h R k
    apply pr
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(Q,R),Finset.mem_product.mpr ⟨h,k⟩,rfl⟩))))
  have both : Principal ((Graph.combined Y U.ρ A B U.C).comap a) := by
    rw [show p = a ≫ U.ρ from rfl,Scheme.IdealSheafData.comap_comp] at axes family
    exact mul a axes family
  have := LocallyOfFiniteType.isLocallyNoetherian X.G.π
  obtain ⟨g,hg,_⟩ := U.N.generic.universal a (.inr (Graph.cartier _ both))
  refine ⟨X,a,path,g,hg,?_⟩
  have off : (Graph.combined Y U.ρ A B U.C).comap Y.G.base.ι = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    erw [Scheme.IdealSheafData.support_comap]
    apply bot_unique
    intro w hw
    have h : Y.G.base.ι w ∈ ((Graph.combined Y U.ρ A B U.C).support : Set Y.G.X) := hw
    rw [Graph.combined,Scheme.IdealSheafData.support_mul] at h
    rcases h with h|h
    · exact (Graph.axesOff Y U.ρ U.plane A B w h).elim
    rw [Scheme.IdealSheafData.support_comap] at h
    change U.ρ (Y.G.base.ι w) ∈ (Graph.centre L).support at h
    erw [← Scheme.Hom.comp_apply,U.plane] at h
    exact (Graph.away L U.C.one w h).elim
  exact (U.N.generic.universal _ (.inl off)).unique (by erw [Category.assoc,hg]; exact ready.2.2.2.2.1) U.N.plane

theorem smoothFamily (one : Y.G.B = 1) (s : Selected.Start Y) (hist : Chain origin (see Y.G))
    (U : Selected.Input Y A B T) :
    ∃ D : Refinement U, (D.g ≫ U.g) ≫ U.axes.a = D.a ∧ D.X.G.base.ι ≫ D.g ≫ U.g = U.axes.w ∧
      Travel.Ready Y D.X D.a ∧ HasSimpleNormalCrossings (Closed.levelD D.X) ∧
      Graph.Resolved U.C (D.a ≫ U.ρ) := by
  obtain ⟨D⟩ := resolve one s hist U
  have ready := Travel.carry Y one s.1 s.2 D.path
  refine ⟨D,by rw [Category.assoc,U.above,D.above],by erw [← Category.assoc,D.plane,U.openMap],
    ready,D.X.crossing,?_⟩
  have := LocallyOfFiniteType.isLocallyNoetherian D.X.G.π
  apply Graph.resolve
  apply Graph.cartier
  have down := principal (Graph.split U.N).2
  let dst : View := ⟨U.N.S,U.N.a ≫ Y.G.π,by have := U.N.proper; infer_instance,U.N.domain,U.N.w,U.N.openQ⟩
  rw [← D.above,Category.assoc,Scheme.IdealSheafData.comap_comp,Scheme.IdealSheafData.comap_comp]
  exact Principal.pull (X := dst) (Y := see D.X.G) down D.g D.plane

def Geometry (Y : Seat59.Fixed f) : Prop := Selected.Available Y ∧
  ∀ (A B : BinaryPolynomial) (T : Tests) (U : Selected.Input Y A B T),
    ∃ D : Refinement U, (D.g ≫ U.g) ≫ U.axes.a = D.a ∧ D.X.G.base.ι ≫ D.g ≫ U.g = U.axes.w ∧
      Travel.Ready Y D.X D.a ∧ HasSimpleNormalCrossings (Closed.levelD D.X) ∧
      Graph.Resolved U.C (D.a ≫ U.ρ)

theorem geometry (tails : R27Canonical64.Tails) : OnChoice tails (@Geometry) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf
  have av := Selected.available tails cap f hf ns ng np nb nm cl gi cmp sm sf
  have tr := past tails cap f hf ns ng np nb nm cl gi cmp sm sf
  exact ⟨av,fun _ _ _ => smoothFamily av.1 av.2.1 tr⟩

def ChartAt (geom : Geometry Y) (one : Y.G.B = 1) (s : Selected.Start Y)
    (U : Selected.Input Y A B T) : Prop :=
  let D := (geom.2 A B T U).choose
  Selected.Samples U (Travel.carry Y one s.1 s.2 D.path) D.g

theorem allPrimes (geom : Geometry Y) (one : Y.G.B = 1) (s : Selected.Start Y)
    (U : Selected.Input Y A B T) :
    let D := (geom.2 A B T U).choose
    let P := Selected.tuple (Travel.carry Y one s.1 s.2 D.path)
    (Y.big → Big D.X.G.π D.X.bundle) ∧ ∀ H : Big D.X.G.π D.X.bundle,
      let F := Seat59.comparison ⟨Travel.area D.X,H⟩ P.W P.atlas P.metric
      F.Q = 1 ∧ ∀ z w e, Seat57.Frame P.m P.b ((show Surface f from ⟨Travel.area D.X,H⟩).pt z) w e →
        algebraMap ground (Kv w) (F.a z / e) ∈ Ov w ∧
        algebraMap ground (Kv w) (e / F.a z) ∈ Ov w := by
  let D := (geom.2 A B T U).choose
  let P := Selected.tuple (Travel.carry Y one s.1 s.2 D.path)
  exact ⟨fun big => (Travel.preserved Y one s D.path big).1,
    fun H => integralFrame ⟨Travel.area D.X,H⟩ P.m P.b P.W P.atlas P.metric⟩

theorem remaining {geom : Geometry Y} {one : Y.G.B = 1} {s : Selected.Start Y}
    {U : Selected.Input Y A B T} (h : ChartAt geom one s U) : Selected.Remaining one s U := by
  let D := (geom.2 A B T U).choose
  exact ⟨D.X,D.a,D.path,D.g,D.above,D.plane,h⟩

def Charts (Y : Seat59.Fixed f) : Prop :=
  ∀ (geom : Geometry Y) (s : Selected.Start Y) (h : SimultaneousAt Y) (_ : Y.big) (G : Area58.Lattice),
    Area58.reach G → ∀ (A B : BinaryPolynomial) (k : ℝ), |k| = 1 →
    elementary (fun x => (plain A x,plain B x)) k →
    (∀ z, (plain A (Area58.start.p z),plain B (Area58.start.p z)) = G.p z) →
    let make := (Selected.inputs Y s h A B).choose_spec.choose_spec
    (∀ o : OrbitList (axesList f A B), ChartAt geom h.1 s (make _ o).choose) ∧
      ∀ D : PairData, D.t = 0 → IsAlgebraic ℚ D.r → IsAlgebraic ℚ D.c → IsAlgebraic ℚ D.c' →
        Coefficients D → ∀ o : OrbitList (productList f A B D), ChartAt geom h.1 s (make _ o).choose

theorem reduce (tails : R27Canonical64.Tails) (w : OnChoice tails (@Charts)) :
    OnChoice tails (@Selected.Work) := by
  intro cap f hf ns ng np nb nm z P cl gi cmp sm hd t Y sf s h big G reach A B k hk el same
  have geom := geometry tails cap f hf ns ng np nb nm cl gi cmp sm sf
  obtain ⟨u,v⟩ := w cap f hf ns ng np nb nm cl gi cmp sm sf geom s h big G reach A B k hk el same
  exact ⟨fun o => remaining (u o),fun D ht hr hc he co o => remaining (v D ht hr hc he co o)⟩

theorem via (tails : R27Canonical64.Tails) (w : OnChoice tails (@Charts)) :
    OnChoice tails (fun Y => SimultaneousAt Y → Each Y) := Selected.via tails (reduce tails w)
theorem direct (tails : R27Canonical64.Tails) (w : OnChoice tails (@Charts)) :
    OnChoice tails (@Each) := Selected.direct tails (reduce tails w)
end Marked

end R27Refine69.Paths
end
