import R31Model59
import R31Packet59
import R31Atlas59

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Lines60
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
open R31Plane56 (trivialLine oneSection glue)
-- Generalization of the local sheaf argument in R31Plane56.Frames to any family size.
namespace Frames
open scoped Classical
variable {Y : Scheme.{0}}
variable {size : ℕ}
structure Data (Y : Scheme.{0}) (size : ℕ) where
  U : Fin size → Y.Opens
  cover : ∀ y, ∃ i, y ∈ U i
  s : Fin size → Y.Raw
  t : Fin size → Y.Raw
  unit (i) (y : Y) : y ∈ U i → t i y * s i y = 1
  reg (i j) : Y.RegOn (U i) (t i * s j)

variable (D : Data Y size)
abbrev Sections (V : Y.Opens) := (x : ↥V) → Y.Os x.val
def germMap (V : Y.Opens) : Γ(Y,V) →+* Sections V :=
  RingHom.pi fun x : ↥V => Y.germOs V x.val x.property
local instance modSec (V : Y.Opens) : Module Γ(Y,V) (Sections V) :=
  Module.compHom _ (germMap V)

def Nice (V : Y.Opens) (m : Sections V) : Prop :=
  ∀ i : Fin size, ∀ y : Y, y ∈ V → y ∈ D.U i →
    ∃ W : Y.Opens, y ∈ W ∧ ∃ r : Γ(Y,W), ∀ (z : Y) (hz : z ∈ W) (h : z ∈ V),
      D.t i z * m ⟨z,h⟩ = Y.germOs W z hz r

def sub (V : Y.Opens) : Submodule Γ(Y,V) (Sections V) where
  carrier := {m | Nice D V m}
  zero_mem' := by
    intro i y hy _
    refine ⟨V,hy,0,?_⟩
    intro z hz _
    change _ * 0 = _
    rw [mul_zero,map_zero]
  add_mem' := by
    intro m n hm hn i y hy hi
    obtain ⟨W,hw,r,hr⟩ := hm i y hy hi
    obtain ⟨U,hu,s,hs⟩ := hn i y hy hi
    refine ⟨W ⊓ U,⟨hw,hu⟩,Y.presheaf.map (homOfLE inf_le_left).op r +
      Y.presheaf.map (homOfLE inf_le_right).op s,?_⟩
    intro z hz h
    rw [Pi.add_apply,mul_add,map_add,hr z hz.1 h,hs z hz.2 h]
    exact congrArg₂ (· + ·) (Y.presheaf.germ_res_apply _ z hz r).symm
      (Y.presheaf.germ_res_apply _ z hz s).symm
  smul_mem' := by
    intro c m hm i y hy hi
    obtain ⟨W,hw,r,hr⟩ := hm i y hy hi
    refine ⟨V ⊓ W,⟨hy,hw⟩,Y.presheaf.map (homOfLE inf_le_left).op c *
      Y.presheaf.map (homOfLE inf_le_right).op r,?_⟩
    intro z hz h
    change D.t i z * (Y.germOs V z h c * m ⟨z,h⟩) = _
    rw [mul_left_comm,hr z hz.2 h,map_mul]
    exact congrArg₂ (· * ·) (Y.presheaf.germ_res_apply _ z hz c).symm
      (Y.presheaf.germ_res_apply _ z hz r).symm

def res {U V : Y.Opens} (f : V ⟶ U) (s : sub D U) : sub D V := by
  refine ⟨fun x => s.val ⟨x.val,f.le x.property⟩,?_⟩
  intro i y hy hi
  obtain ⟨W,hw,r,hr⟩ := s.property i y (f.le hy) hi
  exact ⟨W,hw,r,fun z hz h => hr z hz (f.le h)⟩

def pres : Y.Opensᵒᵖ ⥤ AddCommGrpCat where
  obj U := AddCommGrpCat.of ↥(sub D U.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := res D f.unop
      map_zero' := rfl
      map_add' := by intros; rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def pre : PresheafOfModules.{0} Y.ringCatSheaf.obj := by
  let _ : ∀ U, Module (Y.ringCatSheaf.obj.obj U) ((pres D).obj U) :=
    fun U => inferInstanceAs (Module Γ(Y,U.unop) ↥(sub D U.unop))
  refine PresheafOfModules.ofPresheaf (pres D) ?_
  intro U V f r m
  let a : sub D U.unop := m
  refine Subtype.ext (funext fun z => ?_)
  exact congrArg (fun c => c * a.val ⟨z.val,f.unop.le z.property⟩)
    (Y.presheaf.germ_res_apply f.unop z.val z.property r).symm

theorem sheaf : TopCat.Presheaf.IsSheaf (X := Y) (pre D).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf hc
  let s (i : ι) : sub D (U i) := sf i
  have hl (x : ↥(iSup U)) : ∃ i, x.val ∈ U i :=
    TopologicalSpace.Opens.mem_iSup.mp x.property
  choose k hk using hl
  let m : Sections (iSup U) := fun x => (s (k x)).val ⟨x.val,hk x⟩
  have hm (i : ι) (x : Y) (hx : x ∈ U i) (h : x ∈ iSup U) : m ⟨x,h⟩ = (s i).val ⟨x,hx⟩ := by
    let t := k ⟨x,h⟩
    exact congrArg (fun v : sub D (U t ⊓ U i) => v.val ⟨x,hk ⟨x,h⟩,hx⟩) (hc t i)
  have hv : Nice D (iSup U) m := by
    intro i y hy hi
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    obtain ⟨W,hw,r,hr⟩ := (s j).property i y hj hi
    refine ⟨W ⊓ U j,⟨hw,hj⟩,Y.presheaf.map (homOfLE inf_le_left).op r,?_⟩
    intro z hz h
    rw [hm j z hz.2 h,hr z hz.1 hz.2]
    exact (Y.presheaf.germ_res_apply _ z hz r).symm
  let g : sub D (iSup U) := ⟨m,hv⟩
  refine ⟨g,?_,?_⟩
  · intro i
    exact Subtype.ext (funext fun x => hm i x.val x.property (le_iSup U i x.property))
  · intro b hb
    apply Subtype.ext
    funext x
    exact congrArg (fun v : sub D (U (k x)) => v.val ⟨x.val,hk x⟩) (hb (k x))

def bundle : Y.Modules := ⟨pre D,sheaf D⟩


def basic (i : Fin size) (V : Y.Opens) : sub D V := by
  refine ⟨fun x => D.s i x.val,?_⟩
  intro j y _ hy
  obtain ⟨W,hw,r,hr⟩ := D.reg j i y hy
  exact ⟨W,hw,r,fun z hz _ => hr z hz⟩

def mult (i : Fin size) (V : Y.Opens) : Γ(Y,V) →ₗ[Γ(Y,V)] ↥(sub D V) :=
  (LinearMap.id : Γ(Y,V) →ₗ[Γ(Y,V)] Γ(Y,V)).smulRight (basic D i V)

def sectionMap (i : Fin size) : trivialLine Y ⟶ bundle D := by
  refine ⟨⟨fun U => ModuleCat.ofHom (R := Γ(Y,U.unop)) (X := ↥Γ(Y,U.unop)) (Y := ↥(sub D U.unop)) (mult D i U.unop),?_⟩⟩
  intro V W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  refine Subtype.ext (funext fun x => ?_)
  exact congrArg (fun r => r * D.s i x.val)
    (Y.presheaf.germ_res_apply f.unop x.val x.property c)

theorem on_open (i : Fin size) (V : Y.Opens) (hv : V ≤ D.U i) :
    Function.Bijective (mult D i V) := by
  constructor
  · intro c d he
    apply TopCat.Presheaf.section_ext Y.sheaf V
    intro x hx
    have eq : Y.germOs V x hx c * D.s i x = Y.germOs V x hx d * D.s i x :=
      congrArg (fun s : sub D V => s.val ⟨x,hx⟩) he
    have h := congrArg (· * D.t i x) eq
    rw [mul_assoc,mul_assoc,mul_comm (D.s i x),D.unit i x (hv hx),mul_one,mul_one] at h
    exact h
  · intro m
    let s : Y.Raw := fun x => if h : x ∈ V then D.t i x * m.val ⟨x,h⟩ else 0
    have h : Y.RegOn V s := by
      intro x hx
      obtain ⟨W,hw,r,hr⟩ := m.property i x hx (hv hx)
      refine ⟨W ⊓ V,⟨hw,hx⟩,Y.presheaf.map (homOfLE inf_le_left).op r,?_⟩
      intro z hz
      rw [show s z = _ from dite_eq_left hz.2,hr z hz.1 hz.2]
      exact (Y.presheaf.germ_res_apply _ z hz r).symm
    obtain ⟨c,hc⟩ := glue V s h
    refine ⟨c,Subtype.ext (funext fun x => ?_)⟩
    change Y.germOs V x.val x.property c * D.s i x.val = m.val x
    rw [hc x.val x.property,show s x.val = _ from dite_eq_left x.property,mul_right_comm,
      D.unit i x.val (hv x.property),one_mul]

theorem line : IsLine (bundle D) := by
  intro x
  obtain ⟨i,hx⟩ := D.cover x
  let R := Y.ringCatSheaf.over (D.U i)
  let f := (SheafOfModules.overFunctor Y.ringCatSheaf (D.U i)).map (sectionMap D i)
  have : IsIso f := by
    let H := SheafOfModules.forget.{0} R ⋙ PresheafOfModules.toPresheaf R.obj
    have : ∀ V, IsIso ((H.map f).app V) := by
      intro V
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact on_open D i V.unop.left V.unop.hom.le
    have := NatIso.isIso_of_isIso_app (H.map f)
    exact isIso_of_reflects_iso f H
  exact ⟨D.U i,hx,⟨(asIso f).symm⟩⟩

attribute [local instance] OAI.NumberTheory.Vojta.instModuleOStalk
def sec (i : Fin size) : Γ(bundle D,⊤) := basic D i ⊤

theorem generator (x : Y) (i : Fin size) (hx : x ∈ D.U i) :
    Generates (bundle D) (sec D i) x trivial := by
  apply top_unique
  intro m _
  apply Submodule.mem_span_singleton.mpr
  obtain ⟨W,hw,s,hs⟩ := (bundle D).presheaf.exists_germ_eq (x := x) m
  let V := W ⊓ D.U i
  have hv : x ∈ V := ⟨hw,hx⟩
  let j := homOfLE (show V ≤ W from inf_le_left)
  let k := homOfLE (show V ≤ ⊤ from le_top)
  obtain ⟨c,hc⟩ := (on_open D i V inf_le_right).2 ((bundle D).presheaf.map j.op s)
  refine ⟨Y.germOs V x hv c,?_⟩
  have h := PresheafOfModules.germ_smul (bundle D).val x V hv c
    ((bundle D).presheaf.map k.op (sec D i))
  unfold germ
  rw [← (bundle D).presheaf.germ_res_apply k x hv]
  refine h.symm.trans ?_
  exact (congrArg (fun a : sub D V => (bundle D).presheaf.germ V x hv a) hc).trans
    (((bundle D).presheaf.germ_res_apply j x hv s).trans hs)

def generated : Generator Y where
  L := bundle D
  line := line D
  n := size
  s := sec D
  gen x := by
    obtain ⟨i,hx⟩ := D.cover x
    exact ⟨i,generator D x i hx⟩

open Scheme.Modules
theorem pull_on (i : Fin size) {U : Y.Opens} (h : U ≤ D.U i) :
    IsIso ((Scheme.Modules.pullback U.ι).map (sectionMap D i)) := by
  rw [← NatIso.isIso_map_iff (restrictFunctorIsoPullback U.ι)]
  let R := U.toScheme.ringCatSheaf
  let H := SheafOfModules.forget.{0} R ⋙ PresheafOfModules.toPresheaf R.obj
  have hRefl : H.ReflectsIsomorphisms := by
    unfold H
    infer_instance
  let f := (restrictFunctor U.ι).map (sectionMap D i)
  have : ∀ V, IsIso ((H.map f).app V) := by
    intro V
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact on_open D i (U.ι ''ᵁ V.unop)
      (((U.ι.image_mono le_top).trans (Scheme.Opens.ι_image_top U).le).trans h)
  have hIso := NatIso.isIso_of_isIso_app (H.map f)
  exact @isIso_of_reflects_iso _ _ _ _ _ _ f H hIso hRefl
variable {m : ℕ}

variable [AlgebraicGeometry.IsIntegral Y]
abbrev η (Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral Y] : Y := genericPoint Y

theorem genMem {x : Y} {V : Y.Opens} (h : x ∈ V) : η Y ∈ V :=
  (genericPoint_specializes x).mem_open V.isOpen h

abbrev gr {V : Y.Opens} (h : η Y ∈ V) := Y.germOs V (η Y) h

theorem shrink {V : Y.Opens} (a : Γ(Y,V)) (x : Y) (hx : x ∈ V)
    (h : IsUnit (Y.germOs V x hx a)) :
    ∃ W : Y.Opens, x ∈ W ∧ ∃ k : W ≤ V, IsUnit (Y.presheaf.map (homOfLE k).op a) := by
  obtain ⟨b,hb⟩ := h.exists_right_inv
  obtain ⟨Z,hz,c,hc⟩ := Y.presheaf.exists_germ_eq (x := x) b
  let W := V ⊓ Z
  have hw : x ∈ W := ⟨hx,hz⟩
  refine ⟨W,hw,inf_le_left,IsUnit.of_mul_eq_one
    (Y.presheaf.map (homOfLE (show W ≤ Z from inf_le_right)).op c) ?_⟩
  apply germ_injective_of_isIntegral Y x hw
  rw [map_mul,map_one,Y.presheaf.germ_res_apply,Y.presheaf.germ_res_apply,hc]
  exact hb

/-- A regular tuple on a nonempty open with one distinguished invertible entry.
    The multiplier relating it to the fixed generic tuple is common to all positions. -/
structure Chart (F : Fin m → Y.Os (η Y)) (i : Fin m) where
  U : Y.Opens
  ne : η Y ∈ U
  a : Fin m → Γ(Y,U)
  unit : IsUnit (a i)
  c : (Y.Os (η Y))ˣ
  eqn (j) : gr ne (a j) = c.val * F j

variable {F : Fin m → Y.Os (η Y)} {i k : Fin m}

theorem compare (A : Chart F i) (B : Chart F k) (x : Y) (ha : x ∈ A.U) (hb : x ∈ B.U)
    (j l : Fin m) :
    Y.germOs A.U x ha (A.a j) * Y.germOs B.U x hb (B.a l) =
      Y.germOs A.U x ha (A.a l) * Y.germOs B.U x hb (B.a j) := by
  let W := A.U ⊓ B.U
  let p := homOfLE (show W ≤ A.U from inf_le_left)
  let q := homOfLE (show W ≤ B.U from inf_le_right)
  have hw : x ∈ W := ⟨ha,hb⟩
  let a := fun r => Y.presheaf.map p.op (A.a r)
  let b := fun r => Y.presheaf.map q.op (B.a r)
  have eq : a j * b l = a l * b j := by
    apply germ_injective_of_isIntegral Y (η Y) (genMem hw)
    simp only [a,b,map_mul,Y.presheaf.germ_res_apply]
    change gr A.ne (A.a j) * gr B.ne (B.a l) = gr A.ne (A.a l) * gr B.ne (B.a j)
    rw [A.eqn,A.eqn,B.eqn,B.eqn]
    ring
  have e := congrArg (Y.presheaf.germ W x hw) eq
  simp only [a,b,map_mul,Y.presheaf.germ_res_apply] at e
  exact e

def locus (F : Fin m → Y.Os (η Y)) (i : Fin m) : Y.Opens := ⨆ A : Chart F i, A.U

def Covered (F : Fin m → Y.Os (η Y)) : Prop := ∀ x : Y, ∃ i, x ∈ locus F i

theorem inside (A : Chart F i) : A.U ≤ locus F i := le_iSup (fun A : Chart F i => A.U) A

variable (H : Covered F)

def index (x : Y) := (H x).choose
def atPoint (x : Y) : Chart F (index H x) :=
  (TopologicalSpace.Opens.mem_iSup.mp (show x ∈ locus F (index H x) from (H x).choose_spec)).choose

theorem at_mem (x : Y) : x ∈ (atPoint H x).U :=
  (TopologicalSpace.Opens.mem_iSup.mp (show x ∈ locus F (index H x) from (H x).choose_spec)).choose_spec

def vals (j : Fin m) : Y.Raw :=
  fun x => Y.germOs (atPoint H x).U x (at_mem H x) ((atPoint H x).a j)

theorem coordinate (A : Chart F i) (x : Y) (h : x ∈ A.U) (j : Fin m) :
    vals H j x = (Y.germOs A.U x h (A.a j) *
      Y.germOs A.U x h (↑A.unit.unit⁻¹)) * vals H i x := by
  have hi := A.unit.map (Y.germOs A.U x h)
  apply hi.mul_left_cancel
  rw [← mul_assoc,mul_left_comm _ (Y.germOs A.U x h (A.a j)),
    ← map_mul,A.unit.mul_val_inv,map_one,mul_one]
  exact compare A (atPoint H x) x h (at_mem H x) i j

theorem invertible (i : Fin m) (x : Y) (h : x ∈ locus F i) : IsUnit (vals H i x) := by
  obtain ⟨A,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  have hu : IsUnit (vals H (index H x) x) := (atPoint H x).unit.map _
  rw [coordinate H A x ha] at hu
  exact isUnit_of_mul_isUnit_right hu

def invs (i : Fin m) : Y.Raw := fun x =>
  if h : x ∈ locus F i then ↑(invertible H i x h).unit⁻¹ else 0

theorem inverse (i : Fin m) (x : Y) (h : x ∈ locus F i) : invs H i x * vals H i x = 1 := by
  rw [invs,dite_eq_left h]
  exact (invertible H i x h).val_inv_mul

def glueData : Data Y m where
  U := locus F
  cover := H
  s := vals H
  t := invs H
  unit := inverse H
  reg i j := by
    intro x hx
    obtain ⟨A,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    refine ⟨A.U,ha,A.a j * ↑A.unit.unit⁻¹,?_⟩
    intro z hz
    change invs H i z * vals H j z = _
    rw [coordinate H A z hz,mul_left_comm,inverse H i z (inside A hz),mul_one,map_mul]

/-- The actual global sections have the local coefficients divided by the same pivot.
    Both the pullback isomorphism and the scalar comparison concern the same map. -/
theorem read_chart (A : Chart F i) :
    let D := glueData H
    let a := sectionMap D i
    IsIso ((Scheme.Modules.pullback A.U.ι).map a) ∧
    ∀ j, (bundle D).presheaf.map (homOfLE (show A.U ≤ ⊤ from le_top)).op (sec D j) =
      (A.a j * ↑A.unit.unit⁻¹) • (bundle D).presheaf.map
        (homOfLE (show A.U ≤ ⊤ from le_top)).op (a.app ⊤ (oneSection Y)) := by
  intro D a
  refine ⟨pull_on D i (inside A),?_⟩
  intro j
  apply Subtype.ext
  funext x
  change vals H j x.val = Y.germOs A.U x.val x.property (A.a j * ↑A.unit.unit⁻¹) *
    (Y.germOs ⊤ x.val trivial 1 * vals H i x.val)
  rw [map_mul,map_one,one_mul]
  exact coordinate H A x.val x.property j

end Frames

open R31Expand56 R31Producer57 R31Relations57 R31Places57 R31Walk57
open R31Query57 R31Target57 R31Expand56.Ready Row31 Row31.Machine Row31.Ladder
open R31Recipes58 R31Realize58 R31Model59
open R31Graph57 (Torus)

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {α : K} {σ : K →+* ℂ} {q : Request} {u : Cert}
  {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U : Y.Opens} {n r : ℕ}

namespace Ordered

variable {T : Torus π U n} {ps : Polys}

def entries (T : Torus π U n) (α : K) (ps : Polys) (i : Fin ps.length) :=
  T.ρ ((ps.get i).val α (n+1))

def Live (T : Torus π U n) (α : K) (ps : Polys) : Prop :=
  ∀ x : Y, ∀ hx : x ∈ U, ∃ i, IsUnit (Y.germOs U x hx (entries T α ps i))

theorem local_units [IsLocalRing R] (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) (y : ℕ → R) (ht : ev α y (torusEq q) = 0)
    (hd : 0 < dimQ q) :
    (∃ a ∈ positives q u.1.1, IsUnit (ev α y a)) ∧
    (∃ a ∈ negatives q u.1.1, IsUnit (ev α y a)) ∧
    ∃ a ∈ errorPlus q, IsUnit (ev α y a) := by
  have hs : ∃ a ∈ embedP q u.1.1, IsUnit (ev α y a) := by
    by_contra! h
    have hg : (torusEq q :: embedP q u.1.1,unitP) ∈ goalsFor q u :=
      List.mem_append_left _ List.mem_cons_self
    have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      rw [← ev_unit α y]
      apply task_mem hc hu hg
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · rw [ht];exact Ideal.zero_mem _
      · exact (IsLocalRing.mem_maximalIdeal _).mpr (h p hp)
    exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) h1
  obtain ⟨p,hp,hv⟩ := hs
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hp
  have hh := R31Packet59.repeated (m := widthQ q u.1.1) (i := i)
    (by rwa [← embed_len]) u.1.1.2.2
  have hn : ∃ a ∈ negatives q u.1.1, IsUnit (ev α y a) := by
    refine ⟨_,List.mem_map.mpr ⟨_,hh,rfl⟩,?_⟩
    rw [ev_prod hc,List.map_replicate,List.map_replicate,List.prod_replicate,
      getP,List.getElem?_eq_getElem hi,Option.getD_some,he]
    exact hv.pow _
  refine ⟨?_,hn,unitP,List.mem_cons_self,by rw [ev_unit];exact isUnit_one⟩
  obtain ⟨a,ha,he'⟩ := hn
  rw [R31Packet59.pos_order]
  refine ⟨_,List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)),?_⟩
  rw [ev_mul hc,shiftP,ev_atom]
  have hy := (tor_eq hc y).mp ht
  exact (List.prod_isUnit_iff.mp (IsUnit.of_mul_eq_one _ hy) _
    (List.mem_map_of_mem (List.mem_range.mpr (show dimQ q - 1 < dimQ q by omega)))).mul he'

open MvPolynomial in
theorem torus_read (T : Torus π U n) (α : K) (x : Y) (hx : x ∈ U) :
    let f := (Y.germOs U x hx).comp T.ρ
    let _alg : Algebra K (Y.Os x) := (f.comp C).toAlgebra
    ∃ y : ℕ → Y.Os x, ((List.range n).map y).prod * y n = 1 ∧
      ∀ p : Poly, f (p.val α (n+1)) = ev α y p := by
  intro f alg
  let y := fun i : ℕ => if h : i < n+1 then f (X ⟨i,h⟩) else 0
  refine ⟨y,?_,?_⟩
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
    have h : f = eval₂Hom (algebraMap K (Y.Os x)) (fun i : Fin (n+1) => y i) := by
      apply ringHom_ext
      · intro k
        rw [eval₂Hom_C];rfl
      · intro i
        rw [eval₂Hom_X']
        simp only [y,Fin.isLt,↓reduceDIte]
    rw [← ev_val y p (n := n+1) (by intro i hi; simp only [y,not_lt.mpr hi,↓reduceDIte]),aeval_def]
    exact DFunLike.congr_fun h _

theorem live (T : Torus π U n) (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) (hd : dimQ q = n) (hn : 0 < n) :
    Live T α (positives q u.1.1) ∧ Live T α (negatives q u.1.1) ∧ Live T α (errorPlus q) := by
  subst n
  have all (x : Y) (hx : x ∈ U) :
      let ok := fun l : Polys => ∃ i, IsUnit (Y.germOs U x hx (entries T α l i))
      ok (positives q u.1.1) ∧ ok (negatives q u.1.1) ∧ ok (errorPlus q) := by
    let f := (Y.germOs U x hx).comp T.ρ
    let _alg : Algebra K (Y.Os x) := (f.comp MvPolynomial.C).toAlgebra
    let loc : IsLocalRing (Y.Os x) := inferInstanceAs (IsLocalRing (Y.presheaf.stalk x))
    obtain ⟨y,he,hv⟩ := torus_read T α x hx
    have h := local_units hc hu y ((tor_eq hc y).mpr he) hn
    intro ok
    have aux (l : Polys) (a : ∃ p ∈ l, IsUnit (ev α y p)) : ok l := by
      obtain ⟨p,hp,hp'⟩ := a
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
      refine ⟨⟨i,hi⟩,?_⟩
      rw [← hv] at hp'
      exact hp'
    exact ⟨aux _ h.1,aux _ h.2.1,aux _ h.2.2⟩
  exact ⟨fun x hx => (all x hx).1,fun x hx => (all x hx).2.1,fun x hx => (all x hx).2.2⟩

open Frames
variable [AlgebraicGeometry.IsIntegral Y]

theorem generic_torus (T : Torus π U n) : η Y ∈ U := by
  obtain ⟨x,_,hx,_⟩ := T.point (fun _ => (1:K)) (by simp)
  exact genMem hx

def generic (T : Torus π U n) (α : K) (ps : Polys) (i : Fin ps.length) :=
  gr (generic_torus T) (entries T α ps i)

def line (H : Covered (generic T α ps)) := generated (glueData H)

theorem sections (H : Covered (generic T α ps)) (h : Live T α ps) :
    SectionData T α (line H) ps := by
  refine ⟨ps.get,List.ofFn_get _,?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := h y hy
  obtain ⟨V,hy',hv,hv'⟩ := shrink _ y hy hi
  let A : Frames.Chart (generic T α ps) i :=
    ⟨V,genMem hy',fun j => Y.presheaf.map (homOfLE hv).op (entries T α ps j),hv',1,by
      intro j
      rw [Units.val_one,one_mul]
      exact Y.presheaf.germ_res_apply (homOfLE hv) (η Y) (genMem hy') _⟩
  have hA := read_chart H A
  exact ⟨V,hy',hv,sectionMap (glueData H) i,↑hv'.unit⁻¹,Units.isUnit _,hA.1,hA.2⟩

theorem cover_point {m : ℕ} {F : Fin m → Y.Os (η Y)}
    {V : Y.Opens} (x : Y) (hx : x ∈ V) (a : Fin m → Γ(Y,V))
    (c : Y.Os (η Y)) (hc : IsUnit c)
    (he : ∀ j, gr (genMem hx) (a j) = c * F j)
    (hi : ∃ i, IsUnit (Y.germOs V x hx (a i))) :
    ∃ i, x ∈ locus F i := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨W,hw,hs,hu⟩ := shrink _ x hx hi
  let A : Frames.Chart F i :=
    ⟨W,genMem hw,fun j => Y.presheaf.map (homOfLE hs).op (a j),hu,hc.unit,by
      intro j
      exact (Y.presheaf.germ_res_apply (homOfLE hs) (η Y) (genMem hw) (a j)).trans (he j)⟩
  exact ⟨i,inside A hw⟩

end Ordered

namespace LocalCalculation
open Frames Ordered
variable {v : Pivot} {l : Site}

theorem lengths (hl : validSite q u v l) :
    l.1.2.length + dimQ q = widthQ q u.1.1 ∧
    (l.2.1.1 ++ l.2.1.2).length = dimQ q ∧
    l.2.2.length = (positives q u.1.1).length ∧
    ∀ p ∈ l.2.2, clean (widthQ q u.1.1+1) p = true := by
  have h := hl.2.1
  simp only [siteOK,same,decide_eq_true_eq,Bool.and_eq_true,neat,Bool.not_eq_true',
    List.any_eq_false,Bool.not_eq_false] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.2⟩

theorem word {d m : ℕ} {w : Words} (h : w ∈ Nat.repeat (nextWords m) d [[]]) :
    w.length = d ∧ ∀ i ∈ w, i < m := by
  induction d generalizing w with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    simp
  | succ d ih =>
    obtain ⟨a,ha,hw⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hl,hb⟩ := ih ha
    exact ⟨by simp [hl],by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact List.mem_range.mp (List.mem_filter.mp hi).1
      exact hb j hj⟩

theorem unit_of_span {A S : Type} [CommRing A] [Algebra K A] [CommRing S] [IsLocalRing S]
    (f : A →+* S) {x : ℕ → A} {a : Polys} (h : spanAt α x a = ⊤) :
    ∃ p ∈ a, IsUnit (f (ev α x p)) := by
  by_contra! hn
  have hi : spanAt α x a ≤ (IsLocalRing.maximalIdeal S).comap f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr (hn _ hp)
  have hh : f 1 ∈ IsLocalRing.maximalIdeal S := hi (by rw [h];trivial)
  rw [map_one] at hh
  exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) hh

theorem mapped_site {A : Type} [CommRing A] [Algebra K A]
    (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) (f : A →ₐ[K] R) {z : ℕ → A} {w : ℕ → R}
    (hz : ∀ p ∈ siteI q u.1.1 v l, ev α z p = 0)
    (hw : ∀ i < widthQ q u.1.1 + 1, w i = f (z i)) :
    ∀ p ∈ siteI q u.1.1 v l, ev α w p = 0 := by
  intro p hp
  rw [← map_zero f,← hz p hp, map_ev]
  obtain ⟨hb,hi⟩ := pivot_bounds hl.1
  have hs : ∀ i < widthQ q u.1.1, w i = (f ∘ z) i :=
    fun i h => hw i (Nat.lt_succ_of_lt h)
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [inverseEq,ev_sub,ev_sub,ev_mul hc,ev_mul hc,ev_atom,ev_atom,ev_unit,ev_unit,
      ev_bound ((site_shape hl).2 _ List.mem_cons_self) hs,hw _ (Nat.lt_succ_self _)]
    rfl
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [ev_sub,ev_sub,ev_atom,ev_atom,ev_unit,ev_unit,hs _ (slot_lt hb hi)]
  exact ev_bound ((shape_info hu).1 p hp).1 hs

/-- The verified round trip at the chosen generic point, without a second
    choice of torus coordinates. No ambient coordinate is divided by E. -/
theorem generic_pivot (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) {w : ℕ → R}
    (hw : ∀ p ∈ siteI q u.1.1 v l, ev α w p = 0)
    (hd : ev α w (divisorP q v) * w (widthQ q u.1.1 + 1) = 1) :
    let s := u.1.1
    let y := R31Model59.row α w (back q s v)
    let a := R31Model59.row α y (embedP q s)
    IsUnit (a (slot q v)) ∧
    ev α w (getP (forward q s v) (slot q v)) = a (slot q v) ∧
    ∀ i < widthQ q s, a i = w i * a (slot q v) := by
  intro s y a
  obtain ⟨hb,hi⟩ := pivot_bounds hl.1
  have hk := slot_lt hb hi
  obtain ⟨_,_,hin⟩ := chart_exists hl.1
  have ht : ∀ p ∈ torusI q s v, ev α w p = 0 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · rw [inverseEq,ev_sub,ev_mul hc,ev_atom,ev_unit,hd,sub_self]
    exact hw p (List.mem_cons_of_mem _ hp)
  have he (j : ℕ) (hj : j < widthQ q s) : ev α w (getP (forward q s v) j) = a j := by
    have h' : j < (embedP q s).length := by rwa [embed_len]
    simp only [forward,getP,a,R31Model59.row,List.getElem?_map,List.getElem?_eq_getElem h',
      Option.map_some,Option.getD_some,ev_subst hc]
    rfl
  have hm (j : ℕ) (hj : j < widthQ q s) : a j = w j * a (slot q v) := by
    have ht' : (torusI q s v, subP (getP (forward q s v) j)
        (mulP (fieldQ q) (atom j) (getP (forward q s v) (slot q v)))) ∈ goalsFor q u :=
      hin _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,rfl⟩)))
    have hr := task_eq hc hu ht' w ht
    rwa [ev_sub,ev_mul hc,ev_atom,he _ hj,he _ hk,sub_eq_zero] at hr
  refine ⟨?_,he _ hk,hm⟩
  have hunit : (torusEq q :: embedP q s,unitP) ∈ goalsFor q u :=
    List.mem_append_left _ List.mem_cons_self
  rw [← Ideal.span_singleton_eq_top,Ideal.eq_top_iff_one,← ev_unit α y]
  apply task_mem hc hu hunit
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [show ev α y (torusEq q) = 0 from (back_torus hc s v w hd).2]
    exact Ideal.zero_mem _
  obtain ⟨j,hj,hp⟩ := List.getElem_of_mem hp
  have h := hm j (by rwa [← embed_len])
  rw [show a j = ev α y p by simp [a,R31Model59.row,getP,List.getElem?_eq_getElem hj,hp]] at h
  exact Ideal.mem_span_singleton'.mpr ⟨w j,h.symm⟩

theorem factors (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) {w : ℕ → R}
    (hw : ∀ p ∈ siteI q u.1.1 v l, ev α w p = 0)
    (hd : ev α w (divisorP q v) * w (widthQ q u.1.1 + 1) = 1)
    (he : IsUnit (ev α w (reducedP q l))) :
    IsUnit (ev α w (factorRight q u.1.1 v l)) := by
  obtain ⟨hj,_,_,hb⟩ := site_tests hc hu hl w hw
  have hg := isUnit_of_dvd_unit hb (he.pow (u.2.2+1))
  rw [R31Recipes58.boundary,ev_mul hc,IsUnit.mul_iff] at hg
  have hD := hg.1
  rw [divisorP,ev_prod hc,List.map_cons,List.prod_cons,IsUnit.mul_iff] at hD
  obtain ⟨hp,hf,_⟩ := generic_pivot hc hu hl hw hd
  simp only [factorRight,ev_prod hc,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    ev_power hc,hf,mul_one]
  exact hj.mul ((hD.1.pow _).mul (hD.2.mul (hg.2.mul (hp.pow _))))

/-- At the generic point, generation forces the left factor to be a unit too.
    Thus the common multiplier is invertible before extending the sections. -/
theorem positive_scale [IsLocalRing R] (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) (hl : validSite q u v l) {w : ℕ → R}
    (hw : ∀ p ∈ siteI q u.1.1 v l, ev α w p = 0)
    (hd : ev α w (divisorP q v) * w (widthQ q u.1.1 + 1) = 1)
    (he : IsUnit (ev α w (reducedP q l))) :
    ∃ c : R, IsUnit c ∧ ∀ j < (positives q u.1.1).length,
      R31Model59.row α w l.2.2 j = c * R31Model59.row α (R31Model59.row α w (back q u.1.1 v)) (positives q u.1.1) j := by
  have hr := factors hc hu hl hw hd he
  obtain ⟨p,hp,hp'⟩ := unit_of_span (RingHom.id R) (site_tests hc hu hl w hw).2.1
  obtain ⟨j,hj,hp⟩ := List.getElem_of_mem hp
  have hs : IsUnit (R31Model59.row α w l.2.2 j) := by
    rw [R31Model59.row,getP,List.getElem?_eq_getElem hj,Option.getD_some,hp]
    exact hp'
  have hj' := hj
  rw [(lengths hl).2.2.1] at hj'
  have h := hr.mul hs
  rw [← division hc hu hl w hw hd hj'] at h
  refine ⟨↑hr.unit⁻¹ * ev α w (factorLeft q u.1.1 v l),
    (Units.isUnit _).mul (IsUnit.mul_iff.mp h).1,?_⟩
  intro i hi
  rw [mul_assoc,division hc hu hl w hw hd hi,← mul_assoc,hr.val_inv_mul,one_mul]

end LocalCalculation

namespace LocalCalculation
open Ordered Frames
variable [AlgebraicGeometry.IsIntegral Y] {T : Torus π U n}
  {v : Pivot} {l : Site} {A : Type} [CommRing A] [Algebra K A] {V : Y.Opens}
  {x : Y}

/-- The site ring and its map to the generic stalk. The structural map on the
    generic stalk is induced by the specified site identification. -/
def fieldMap (hx : x ∈ V) (e : A ≃+* Γ(Y,V)) : A →+* Y.Os (η Y) :=
  (gr (genMem hx)).comp e.toRingHom

theorem fieldInj (hx : x ∈ V) (e : A ≃+* Γ(Y,V)) :
    Function.Injective (fieldMap hx e) :=
  (germ_injective_of_isIntegral Y _ (genMem hx)).comp e.injective

theorem fieldUnit (hx : x ∈ V) (e : A ≃+* Γ(Y,V)) {a : A}
    (h : a ∈ nonZeroDivisors A) : IsUnit (fieldMap hx e a) := by
  have hi := fieldInj hx e
  let fld : Field (Y.Os (η Y)) := inferInstanceAs (Field Y.functionField)
  have nt : Nontrivial A := ⟨0,1,fun h0 => zero_ne_one
    (α := Y.Os (η Y)) (by have hh := congrArg (fieldMap hx e) h0; rw [map_zero,map_one] at hh; exact hh)⟩
  change IsUnit (fieldMap hx e a : Y.functionField)
  exact isUnit_iff_ne_zero.mpr (fun hh => nonZeroDivisors.ne_zero h
    (hi (hh.trans (map_zero _).symm)))

/-- The only torus compatibility required on this site: read back the original
    coordinates at the generic point on D ≠ 0. The inverse of h is not used here. -/
def PullsBack (T : Torus π U n) (α : K) (q : Request) (s : R31Recipes58.Spec)
    (v : Pivot) (hx : x ∈ V) (e : A ≃+* Γ(Y,V)) (a : ℕ → A) : Prop :=
  let f := fieldMap hx e
  let _alg : Algebra K (Y.Os (η Y)) := (f.comp (algebraMap K A)).toAlgebra
  ∀ w : ℕ → Y.Os (η Y), (∀ i < widthQ q s, w i = f (a i)) →
    ev α w (divisorP q v) * w (widthQ q s+1) = 1 →
    ∀ p : Poly, gr (generic_torus T) (T.ρ (p.val α (n+1))) =
      ev α (R31Model59.row α w (back q s v)) p

def Sites (T : Torus π U n) (α : K) (q : Request) (u : Cert) : Prop :=
  ∀ x : Y, ∃ (v : Pivot) (l : Site) (_ : validSite q u v l) (V : Y.Opens)
    (hx : x ∈ V) (e : (patch q u.1.1 l).RingOn α ≃+* Γ(Y,V)),
    PullsBack T α q u.1.1 v hx e ((patch q u.1.1 l).point α)

def Here (T : Torus π U n) (α : K) (ps : Polys) (x : Y) :=
  ∃ i, x ∈ locus (generic T α ps) i

theorem plus [Algebra K (Y.Os (η Y))] [IsLocalRing (Y.Os (η Y))]
    (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) (hx : x ∈ V) (e : A ≃+* Γ(Y,V))
    (f : A →ₐ[K] Y.Os (η Y)) (hf : ∀ a, f a = fieldMap hx e a)
    {z : ℕ → A} {w : ℕ → Y.Os (η Y)}
    (hz : ∀ p ∈ siteI q u.1.1 v l, ev α z p = 0)
    (hw : ∀ i < widthQ q u.1.1 + 1, w i = f (z i))
    (hd : ev α w (divisorP q v) * w (widthQ q u.1.1 + 1) = 1)
    (he : IsUnit (ev α w (reducedP q l)))
    (ht : ∀ p : Poly, gr (generic_torus T) (T.ρ (p.val α (n+1))) =
      ev α (R31Model59.row α w (back q u.1.1 v)) p) :
    Here T α (positives q u.1.1) x := by
  let ps := positives q u.1.1
  obtain ⟨c,hu',hs⟩ := positive_scale hc hu hl (mapped_site hc hu hl f hz hw) hd he
  apply cover_point x hx (fun i : Fin ps.length => e (R31Model59.row α z l.2.2 i)) c hu'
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

theorem others [Algebra K (Y.Os (η Y))] (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) (hl : validSite q u v l)
    (hx : x ∈ V) (e : A ≃+* Γ(Y,V)) {z : ℕ → A} {w : ℕ → Y.Os (η Y)}
    (hz : ∀ p ∈ siteI q u.1.1 v l, ev α z p = 0)
    (hw : ∀ i < widthQ q u.1.1 + 1, w i = fieldMap hx e (z i))
    (hw' : ∀ p ∈ siteI q u.1.1 v l, ev α w p = 0)
    (hd : ev α w (divisorP q v) * w (widthQ q u.1.1 + 1) = 1)
    (ht : ∀ p : Poly, gr (generic_torus T) (T.ρ (p.val α (n+1))) =
      ev α (R31Model59.row α w (back q u.1.1 v)) p) :
    Here T α (negatives q u.1.1) x ∧ Here T α (errorPlus q) x := by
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
  have h1 : a (slot q v) = 1 := by
    have h := hz _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [ev_sub,ev_atom,ev_unit,sub_eq_zero] at h
    exact (congrArg e h).trans (map_one e)
  constructor
  · let ps := negatives q s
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
    apply cover_point x hx loc (↑hpow.unit⁻¹) (Units.isUnit _)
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
  · let ps := errorPlus q
    have hlen : ps.length = dimQ q + 1 := by simp [ps,errorPlus]
    let b := fun j : Fin ps.length => a (slot q (v.1,j.val))
    let H := ev α y (getP s.1.1 v.1)
    have hH : IsUnit H := by
      have h : IsUnit (ev α y (getP (embedP q s) (slot q v))) := hp
      rw [get_embed hb hi,ev_mul hc] at h
      exact (IsUnit.mul_iff.mp h).1
    apply cover_point x hx b (↑hp.unit⁻¹ * H) ((Units.isUnit _).mul hH)
    · intro j
      have hj : j.val < dimQ q + 1 := hlen ▸ j.isLt
      have h := ha (slot q (v.1,j.val)) (slot_lt (v := (v.1,j.val)) hb hj)
      rw [get_embed (v := (v.1,j.val)) hb hj,ev_mul hc] at h
      have hget : getP ps j.val = ps.get j := by simp [getP]
      change gr _ (b j) = _ * gr _ (T.ρ ((ps.get j).val α (n+1)))
      rw [ht,← hget,mul_assoc]
      change gr _ (b j) = ↑hp.unit⁻¹ * (ev α y (getP s.1.1 v.1) * ev α y (getP ps j.val))
      rw [h,mul_left_comm,hp.val_inv_mul,mul_one]
    · have h : v.2 < ps.length := by rwa [hlen]
      refine ⟨⟨v.2,h⟩,?_⟩
      change IsUnit (Y.germOs V x hx (a (slot q v)))
      rw [h1,map_one]
      exact isUnit_one

/-- Density and regularity pay for the two generic units. Extend the site
    tuple by the single D inverse, leaving its h inverse and coefficients intact. -/
theorem here [CharZero K] (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) (sites : Sites T α q u) (x : Y) :
    Here T α (positives q u.1.1) x ∧ Here T α (negatives q u.1.1) x ∧ Here T α (errorPlus q) x := by
  obtain ⟨v,l,hl,V,hx,e,ht⟩ := sites x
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
  have he : IsUnit (ev α w (reducedP q l)) := by
    have heq : ev α w (reducedP q l) = f (ev α a (reducedP q l)) := by
      rw [map_ev,reducedP,ev_prod hc,ev_prod hc]
      apply congrArg List.prod
      apply List.map_congr_left
      intro p hp
      exact ev_bound ((site_shape hl).2 p (by simp [equations,hp])) hw'
    rw [heq]
    exact fieldUnit hx e hE
  have ht' := ht w hw' hd
  exact ⟨plus hc hu hl hx e f (fun _ => rfl) hi hw hd he ht',
    others hc hu hl hx e hi hw (mapped_site hc hu hl f hi hw) hd ht'⟩

theorem covers [CharZero K] (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) (sites : Sites T α q u) :
    Covered (generic T α (positives q u.1.1)) ∧
    Covered (generic T α (negatives q u.1.1)) ∧ Covered (generic T α (errorPlus q)) :=
  ⟨fun x => (here hc hu sites x).1,fun x => (here hc hu sites x).2.1,
    fun x => (here hc hu sites x).2.2⟩

theorem generators [CharZero K] (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) (sites : Sites T α q u)
    (hd : dimQ q = n) (hn : 0 < n) :
    let h := covers hc hu sites
    SectionData T α (line h.1) (positives q u.1.1) ∧
    SectionData T α (line h.2.1) (negatives q u.1.1) ∧
    SectionData T α (line h.2.2) (errorPlus q) := by
  have hv := Ordered.live T hc hu hd hn
  intro h
  exact ⟨sections h.1 hv.1,sections h.2.1 hv.2.1,sections h.2.2 hv.2.2⟩

end LocalCalculation

namespace Conormal
open Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

def merge : ((I → A) × (J → A)) ≃ₗ[A] ((I ⊕ J) → A) where
  toFun v := Sum.elim v.1 v.2
  invFun f := (fun i => f (.inl i), fun j => f (.inr j))
  left_inv _ := rfl
  right_inv _ := by funext x; cases x <;> rfl
  map_add' _ _ := by funext x; cases x <;> rfl
  map_smul' _ _ := by funext x; cases x <;> rfl

/-- Row vectors. The first summand is the list of conormal generators. -/
def change (B : Matrix (I ⊕ J) (I ⊕ J) A) (hB : IsUnit B.det) :
    ((I → A) × (J → A)) ≃ₗ[A] ((I ⊕ J) → A) :=
  merge.trans (LinearEquiv.ofBijective B.vecMulLinear (by
    have h₁ : Function.LeftInverse B⁻¹.vecMulLinear B.vecMulLinear := by
      intro x
      rw [vecMulLinear_apply,vecMulLinear_apply,vecMul_vecMul,mul_nonsing_inv B hB,vecMul_one]
    have h₂ : Function.RightInverse B⁻¹.vecMulLinear B.vecMulLinear := by
      intro x
      rw [vecMulLinear_apply,vecMulLinear_apply,vecMul_vecMul,nonsing_inv_mul B hB,vecMul_one]
    exact ⟨h₁.injective,h₂.surjective⟩))

def inc (B : Matrix (I ⊕ J) (I ⊕ J) A) (hB : IsUnit B.det) :=
  (change B hB).toLinearMap.comp (LinearMap.inl A (I → A) (J → A))

theorem first_rows (B : Matrix (I ⊕ J) (I ⊕ J) A) (hB : IsUnit B.det) (i : I) :
    inc B hB (Pi.single i 1) = B (Sum.inl i) := by
  have he : Sum.elim (Pi.single i (1:A)) (0 : J → A) = Pi.single (Sum.inl i) 1 := by
    funext k
    cases k <;> simp [Pi.single_apply]
  change vecMul (Sum.elim (Pi.single i 1) (0 : J → A)) B = _
  rw [he,single_vecMul,one_smul]
  rfl

omit [DecidableEq I] [DecidableEq J] in
theorem combination (B : Matrix (I ⊕ J) (I ⊕ J) A)
    (p : ((I ⊕ J) → A) →ₗ[A] M) (b : Module.Basis J A M)
    (hf : ∀ i, p (B (Sum.inl i)) = 0) (hw : ∀ j, p (B (Sum.inr j)) = b j)
    (v : (I ⊕ J) → A) :
    p (vecMul v B) = b.equivFun.symm (fun j => v (Sum.inr j)) := by
  rw [vecMul_eq_sum,map_sum,Fintype.sum_sum_type,Module.Basis.equivFun_symm_apply]
  simp only [map_smul,hf,hw,smul_zero,Finset.sum_const_zero,zero_add]

/-- For a map into a module with the indicated étale basis, the first rows are
    split injective, their image is the whole kernel, and the last rows split p. -/
theorem split (B : Matrix (I ⊕ J) (I ⊕ J) A) (hB : IsUnit B.det)
    (p : ((I ⊕ J) → A) →ₗ[A] M) (b : Module.Basis J A M)
    (hf : ∀ i, p (B (Sum.inl i)) = 0) (hw : ∀ j, p (B (Sum.inr j)) = b j) :
    (∃ f : ((I ⊕ J) → A) →ₗ[A] (I → A), f.comp (inc B hB) = LinearMap.id) ∧
    LinearMap.ker (inc B hB) = ⊥ ∧ LinearMap.range (inc B hB) = LinearMap.ker p ∧
    (∃ g : M →ₗ[A] ((I ⊕ J) → A), p.comp g = LinearMap.id) ∧ p.range = ⊤ := by
  let e := change B hB
  have he (v : (I → A) × (J → A)) : p (e v) = b.equivFun.symm v.2 :=
    combination B p b hf hw (Sum.elim v.1 v.2)
  let f := (LinearMap.fst A (I → A) (J → A)).comp e.symm.toLinearMap
  have hleft (x : I → A) : f (inc B hB x) = x := by
    change (e.symm (e (x,0))).1 = x
    rw [LinearEquiv.symm_apply_apply]
  let g := e.toLinearMap.comp ((LinearMap.inr A (I → A) (J → A)).comp b.equivFun.toLinearMap)
  have hright (x : M) : p (g x) = x := by
    change p (e (0,b.equivFun x)) = x
    rw [he,LinearEquiv.symm_apply_apply]
  refine ⟨⟨f,LinearMap.ext hleft⟩,LinearMap.ker_eq_bot.mpr
    (Function.LeftInverse.injective (f := inc B hB) (g := f) hleft),?_,
    ⟨g,LinearMap.ext hright⟩,LinearMap.range_eq_top.mpr (fun x => ⟨g x,hright x⟩)⟩
  ext x
  obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
  rw [LinearMap.mem_ker,he,EmbeddingLike.map_eq_zero_iff]
  constructor
  · rintro ⟨w,h⟩
    exact (congrArg Prod.snd (e.injective (show e (w,0) = e (u,v) from h))).symm
  · intro h
    change v = 0 at h
    exact ⟨u,by rw [h];rfl⟩

/-- No choice of signs: both determinants have the same initial rows.
    The wedge is evaluated by the determinant alternating form on the quotient. -/
theorem quotient (B P : Matrix (I ⊕ J) (I ⊕ J) A) (hB : IsUnit B.det)
    (same : ∀ i, P (Sum.inl i) = B (Sum.inl i))
    (p : ((I ⊕ J) → A) →ₗ[A] M) (b : Module.Basis J A M)
    (hf : ∀ i, p (B (Sum.inl i)) = 0) (hw : ∀ j, p (B (Sum.inr j)) = b j) :
    b.det (fun j => p (P (Sum.inr j))) * B.det = P.det := by
  let C := P * B⁻¹
  have hb : C * B = P := by rw [show C = _ from rfl,mul_assoc,nonsing_inv_mul B hB,mul_one]
  have hrow (i : I) (k : I ⊕ J) : C (Sum.inl i) k = (1 : Matrix (I ⊕ J) (I ⊕ J) A) (Sum.inl i) k := by
    change (P * B⁻¹) _ _ = _
    have he : (P * B⁻¹) (Sum.inl i) k = (B * B⁻¹) (Sum.inl i) k := by
      rw [Matrix.mul_apply,Matrix.mul_apply,same]
    rw [he,mul_nonsing_inv B hB]
  have h11 : C.toBlocks₁₁ = 1 := by
    ext i j
    change C (Sum.inl i) (Sum.inl j) = _
    rw [hrow];simp [Matrix.one_apply]
  have h12 : C.toBlocks₁₂ = 0 := by
    ext i j
    change C (Sum.inl i) (Sum.inr j) = _
    rw [hrow];simp
  have hd : C.det = C.toBlocks₂₂.det := by
    have hh := fromBlocks_toBlocks C
    rw [h11,h12] at hh
    exact (congrArg Matrix.det hh.symm).trans (by rw [det_fromBlocks_zero₁₂,det_one,one_mul])
  have hm : b.toMatrix (fun j => p (P (Sum.inr j))) = C.toBlocks₂₂.transpose := by
    ext i j
    have he : p (P (Sum.inr j)) = b.equivFun.symm (fun l => C (Sum.inr j) (Sum.inr l)) := by
      rw [← combination B p b hf hw (C (Sum.inr j))]
      exact congrArg p (congrArg (fun D => D (Sum.inr j)) hb.symm)
    rw [Module.Basis.toMatrix_apply,he]
    exact congrFun (b.equivFun.apply_symm_apply _) i
  rw [Module.Basis.det_apply,hm,det_transpose,← hd,← det_mul,hb]

def delta {Q : Y.Modules} (d : PresheafOfModulesOfCommRing.Derivation
    (F := TopologicalSpace.Opens.map π.base) Q.val π.c) (V : Y.Opens) :
    Γ(Y,V) →+ Γ(Q,V) := d.d (X := Opposite.op V)

/-- Specialization to sections of the actual differential sheaf, with the
    ordered basis on V and the two maps expressed on the original coordinates. -/
theorem differential {V : Y.Opens} {Q : Y.Modules}
    (d : PresheafOfModulesOfCommRing.Derivation
      (F := TopologicalSpace.Opens.map π.base) Q.val π.c)
    (B P : Matrix (I ⊕ J) (I ⊕ J) Γ(Y,V)) (hB : IsUnit B.det)
    (same : ∀ i, P (Sum.inl i) = B (Sum.inl i))
    (p : ((I ⊕ J) → Γ(Y,V)) →ₗ[Γ(Y,V)] Γ(Q,V)) (b : Module.Basis J Γ(Y,V) Γ(Q,V))
    (w a : J → Γ(Y,V)) (y : Γ(Y,V))
    (hf : ∀ i, p (B (Sum.inl i)) = 0)
    (hw : ∀ j, p (B (Sum.inr j)) = delta d V (w j))
    (hb : ∀ j, delta d V (w j) = b j)
    (hp : ∀ j, p (P (Sum.inr j)) = y • delta d V (a j) -
      a j • delta d V y) :
    LinearMap.range (inc B hB) = LinearMap.ker p ∧ p.range = ⊤ ∧
    b.det (fun j => y • delta d V (a j) -
      a j • delta d V y) * B.det = P.det := by
  have h j := (hw j).trans (hb j)
  have hs := split B hB p b hf h
  refine ⟨hs.2.2.1,hs.2.2.2.2,?_⟩
  simp_rw [← hp]
  exact quotient B P hB same p b hf h

end Conormal

namespace Conormal
open Matrix
variable {v : Pivot} {l : Site}

/-- One simultaneous reindexing of rows and columns, with no sign in the determinant. -/
abbrev both {s : R31Recipes58.Spec} (hl : l.1.2.length + dimQ q = widthQ q s) :=
  (finSumFinEquiv (m := l.1.2.length) (n := dimQ q)).trans (finCongr hl)

def array (α : K) (z : ℕ → R) (q : Request) (l : Site) (a : List Polys) :
    Matrix (Fin l.1.2.length ⊕ Fin (dimQ q)) (Fin l.1.2.length ⊕ Fin (dimQ q)) R :=
  Matrix.of fun i j => R31Model59.row α z (a[(finSumFinEquiv i).val]?.getD [])
    (finSumFinEquiv j).val

theorem encoded_det (hc : Isolates (fieldQ q) (σ α)) (hl : validSite q u v l)
    (z : ℕ → R) (a : List Polys) (ha : a.length = widthQ q u.1.1) :
    (array α z q l a).det = ev α z (detP (fieldQ q) a) := by
  rw [eval_det hc z a (widthQ q u.1.1) ha]
  exact Matrix.det_submatrix_equiv_self (both (l := l) (q := q)
    (LocalCalculation.lengths hl).1) (Matrix.of fun i j : Fin (widthQ q u.1.1) =>
      R31Model59.row α z (a[i.val]?.getD []) j.val)

def frameRows (q : Request) (s : R31Recipes58.Spec) (l : Site) :=
  (equations l).map (jac (widthQ q s))

def pullRows (q : Request) (s : R31Recipes58.Spec) (v : Pivot) (l : Site) :=
  l.1.2.map (jac (widthQ q s)) ++
    (tailY q v).map (logRow (fieldQ q) (widthQ q s) (y0 q v))

theorem encoded (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) (z : ℕ → R) (hz : ∀ p ∈ siteI q u.1.1 v l, ev α z p = 0) :
    let s := u.1.1
    let B := array α z q l (frameRows q s l)
    let P := array α z q l (pullRows q s v l)
    B.det = ev α z (frameJ q s l) ∧ P.det = ev α z (pullJ q s v l) ∧
    IsUnit B.det ∧ ∀ i, P (Sum.inl i) = B (Sum.inl i) := by
  intro s B P
  have hb : B.det = ev α z (frameJ q s l) :=
    encoded_det hc hl z (frameRows q s l) (by rw [frameRows,List.length_map,(site_shape hl).1])
  have hp : P.det = ev α z (pullJ q s v l) :=
    encoded_det hc hl z (pullRows q s v l) (by
      simp only [pullRows,List.length_append,List.length_map,tailY,List.length_range]
      exact (LocalCalculation.lengths hl).1)
  refine ⟨hb,hp,by rw [hb];exact (site_tests hc hu hl z hz).1,?_⟩
  intro i
  funext j
  simp only [P,B,array,Matrix.of_apply,finSumFinEquiv_apply_left,Fin.val_castAdd,
    pullRows,frameRows,equations,List.map_append,List.append_assoc,List.getElem?_append_left
      (show i.val < (l.1.2.map (jac (widthQ q s))).length by simp)]

/-- A determinant evaluated on the supplied chart over any K-algebra,
    with exactly the quotient coordinates provided by the last rows. -/
theorem pull (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) (z : ℕ → R) (hz : ∀ p ∈ siteI q u.1.1 v l, ev α z p = 0)
    {M : Type} [AddCommGroup M] [Module R M]
    (p : ((Fin l.1.2.length ⊕ Fin (dimQ q)) → R) →ₗ[R] M)
    (b : Module.Basis (Fin (dimQ q)) R M) :
    let s := u.1.1
    let B := array α z q l (frameRows q s l)
    let P := array α z q l (pullRows q s v l)
    (∀ i, p (B (Sum.inl i)) = 0) → (∀ j, p (B (Sum.inr j)) = b j) →
      b.det (fun j => p (P (Sum.inr j))) * ev α z (frameJ q s l) =
        ev α z (pullJ q s v l) := by
  intro s B P hf hw
  obtain ⟨hb,hp,hunit,hrow⟩ := encoded hc hu hl z hz
  rw [← hb,← hp]
  exact quotient B P hunit hrow p b hf hw

/-- Clear the logarithmic change of basis without dividing on the site. -/
theorem logarithmic {m : ℕ} {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (b : Module.Basis (Fin m) A M) (ω τ : Fin m → M) (Y₀ : A) (Yj : Fin m → A)
    (J₀ A₀ E G g : A) (d : ℕ) (hτ : ∀ i, τ i = (Y₀ * Yj i) • ω i)
    (hdet : b.det τ * J₀ = A₀) (hG : G = Y₀ ^ d * g) :
    (E * b.det ω) * (J₀ * Y₀ ^ m * (∏ i, Yj i) * G) =
      (E * A₀ * Y₀ ^ d) * g := by
  rw [funext hτ,AlternatingMap.map_smul_univ,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hdet
  rw [← hdet,hG]
  ring

end Conormal

/- Local bases need only exist on their defining opens for a Cartier divisor.
   The sheaf and stalk arguments generalize the pinned InverseCube and Divisor proofs. -/
namespace Cartier
open scoped Classical
open R31Plane56.Divisor (common local_eq og sh)
structure Data (Y : Scheme.{0}) where
  U : Y → Y.Opens
  cover : ∀ y, y ∈ U y
  s : Y → Y.Raw
  t : Y → Y.Raw
  unit (i) (y : Y) : y ∈ U i → t i y * s i y = 1
  reg (i j) : Y.RegOn (U i ⊓ U j) (t i * s j)

variable (D : Data Y)
abbrev Sections (V : Y.Opens) := (x : ↥V) → Y.Os x.val
def germMap (V : Y.Opens) : Γ(Y,V) →+* Sections V :=
  RingHom.pi fun x : ↥V => Y.germOs V x.val x.property
local instance modSec (V : Y.Opens) : Module Γ(Y,V) (Sections V) :=
  Module.compHom _ (germMap V)

def Nice (V : Y.Opens) (m : Sections V) : Prop :=
  ∀ i : Y, ∀ y : Y, y ∈ V → y ∈ D.U i →
    ∃ W : Y.Opens, y ∈ W ∧ ∃ r : Γ(Y,W), ∀ (z : Y) (hz : z ∈ W) (h : z ∈ V),
      D.t i z * m ⟨z,h⟩ = Y.germOs W z hz r

def sub (V : Y.Opens) : Submodule Γ(Y,V) (Sections V) where
  carrier := {m | Nice D V m}
  zero_mem' := by
    intro i y hy _
    refine ⟨V,hy,0,?_⟩
    intro z hz _
    change _ * 0 = _
    rw [mul_zero,map_zero]
  add_mem' := by
    intro m n hm hn i y hy hi
    obtain ⟨W,hw,r,hr⟩ := hm i y hy hi
    obtain ⟨U,hu,s,hs⟩ := hn i y hy hi
    refine ⟨W ⊓ U,⟨hw,hu⟩,Y.presheaf.map (homOfLE inf_le_left).op r +
      Y.presheaf.map (homOfLE inf_le_right).op s,?_⟩
    intro z hz h
    rw [Pi.add_apply,mul_add,map_add,hr z hz.1 h,hs z hz.2 h]
    exact congrArg₂ (· + ·) (Y.presheaf.germ_res_apply _ z hz r).symm
      (Y.presheaf.germ_res_apply _ z hz s).symm
  smul_mem' := by
    intro c m hm i y hy hi
    obtain ⟨W,hw,r,hr⟩ := hm i y hy hi
    refine ⟨V ⊓ W,⟨hy,hw⟩,Y.presheaf.map (homOfLE inf_le_left).op c *
      Y.presheaf.map (homOfLE inf_le_right).op r,?_⟩
    intro z hz h
    change D.t i z * (Y.germOs V z h c * m ⟨z,h⟩) = _
    rw [mul_left_comm,hr z hz.2 h,map_mul]
    exact congrArg₂ (· * ·) (Y.presheaf.germ_res_apply _ z hz c).symm
      (Y.presheaf.germ_res_apply _ z hz r).symm

def res {U V : Y.Opens} (f : V ⟶ U) (s : sub D U) : sub D V := by
  refine ⟨fun x => s.val ⟨x.val,f.le x.property⟩,?_⟩
  intro i y hy hi
  obtain ⟨W,hw,r,hr⟩ := s.property i y (f.le hy) hi
  exact ⟨W,hw,r,fun z hz h => hr z hz (f.le h)⟩

def pres : Y.Opensᵒᵖ ⥤ AddCommGrpCat where
  obj U := AddCommGrpCat.of ↥(sub D U.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := res D f.unop
      map_zero' := rfl
      map_add' := by intros; rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def pre : PresheafOfModules.{0} Y.ringCatSheaf.obj := by
  let _ : ∀ U, Module (Y.ringCatSheaf.obj.obj U) ((pres D).obj U) :=
    fun U => inferInstanceAs (Module Γ(Y,U.unop) ↥(sub D U.unop))
  refine PresheafOfModules.ofPresheaf (pres D) ?_
  intro U V f r m
  let a : sub D U.unop := m
  refine Subtype.ext (funext fun z => ?_)
  exact congrArg (fun c => c * a.val ⟨z.val,f.unop.le z.property⟩)
    (Y.presheaf.germ_res_apply f.unop z.val z.property r).symm

theorem sheaf : TopCat.Presheaf.IsSheaf (X := Y) (pre D).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf hc
  let s (i : ι) : sub D (U i) := sf i
  have hl (x : ↥(iSup U)) : ∃ i, x.val ∈ U i :=
    TopologicalSpace.Opens.mem_iSup.mp x.property
  choose k hk using hl
  let m : Sections (iSup U) := fun x => (s (k x)).val ⟨x.val,hk x⟩
  have hm (i : ι) (x : Y) (hx : x ∈ U i) (h : x ∈ iSup U) : m ⟨x,h⟩ = (s i).val ⟨x,hx⟩ := by
    let t := k ⟨x,h⟩
    exact congrArg (fun v : sub D (U t ⊓ U i) => v.val ⟨x,hk ⟨x,h⟩,hx⟩) (hc t i)
  have hv : Nice D (iSup U) m := by
    intro i y hy hi
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    obtain ⟨W,hw,r,hr⟩ := (s j).property i y hj hi
    refine ⟨W ⊓ U j,⟨hw,hj⟩,Y.presheaf.map (homOfLE inf_le_left).op r,?_⟩
    intro z hz h
    rw [hm j z hz.2 h,hr z hz.1 hz.2]
    exact (Y.presheaf.germ_res_apply _ z hz r).symm
  let g : sub D (iSup U) := ⟨m,hv⟩
  refine ⟨g,?_,?_⟩
  · intro i
    exact Subtype.ext (funext fun x => hm i x.val x.property (le_iSup U i x.property))
  · intro b hb
    apply Subtype.ext
    funext x
    exact congrArg (fun v : sub D (U (k x)) => v.val ⟨x.val,hk x⟩) (hb (k x))

def bundle : Y.Modules := ⟨pre D,sheaf D⟩


def basic (i : Y) (V : Y.Opens) (hv : V ≤ D.U i) : sub D V := by
  refine ⟨fun x => D.s i x.val,?_⟩
  intro j y hy hj
  obtain ⟨W,hw,r,hr⟩ := D.reg j i y ⟨hj,hv hy⟩
  exact ⟨W,hw,r,fun z hz _ => hr z hz⟩

def mult (i : Y) (V : Y.Opens) (hv : V ≤ D.U i) : Γ(Y,V) →ₗ[Γ(Y,V)] ↥(sub D V) :=
  (LinearMap.id : Γ(Y,V) →ₗ[Γ(Y,V)] Γ(Y,V)).smulRight (basic D i V hv)

theorem on_open (i : Y) (V : Y.Opens) (hv : V ≤ D.U i) :
    Function.Bijective (mult D i V hv) := by
  constructor
  · intro c d he
    apply TopCat.Presheaf.section_ext Y.sheaf V
    intro x hx
    have eq : Y.germOs V x hx c * D.s i x = Y.germOs V x hx d * D.s i x :=
      congrArg (fun s : sub D V => s.val ⟨x,hx⟩) he
    have h := congrArg (· * D.t i x) eq
    rw [mul_assoc,mul_assoc,mul_comm (D.s i x),D.unit i x (hv hx),mul_one,mul_one] at h
    exact h
  · intro m
    let s : Y.Raw := fun x => if h : x ∈ V then D.t i x * m.val ⟨x,h⟩ else 0
    have h : Y.RegOn V s := by
      intro x hx
      obtain ⟨W,hw,r,hr⟩ := m.property i x hx (hv hx)
      refine ⟨W ⊓ V,⟨hw,hx⟩,Y.presheaf.map (homOfLE inf_le_left).op r,?_⟩
      intro z hz
      rw [show s z = _ from dite_eq_left hz.2,hr z hz.1 hz.2]
      exact (Y.presheaf.germ_res_apply _ z hz r).symm
    obtain ⟨c,hc⟩ := glue V s h
    refine ⟨c,Subtype.ext (funext fun x => ?_)⟩
    change Y.germOs V x.val x.property c * D.s i x.val = m.val x
    rw [hc x.val x.property,show s x.val = _ from dite_eq_left x.property,mul_right_comm,
      D.unit i x.val (hv x.property),one_mul]

def localMap (i : Y) : SheafOfModules.unit (Y.ringCatSheaf.over (D.U i)) ⟶
    SheafOfModules.over (bundle D) (D.U i) := by
  refine ⟨⟨fun U => ModuleCat.ofHom (R := Γ(Y,U.unop.left)) (X := ↥Γ(Y,U.unop.left))
    (Y := ↥(sub D U.unop.left)) (mult D i U.unop.left U.unop.hom.le),?_⟩⟩
  intro V W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  refine Subtype.ext (funext fun x => ?_)
  exact congrArg (fun r => r * D.s i x.val)
    (Y.presheaf.germ_res_apply f.unop.left x.val x.property c)
theorem line : IsLine (bundle D) := by
  intro x
  let i := x
  have hx := D.cover x
  let R := Y.ringCatSheaf.over (D.U i)
  let f := localMap D i
  have : IsIso f := by
    let H := SheafOfModules.forget.{0} R ⋙ PresheafOfModules.toPresheaf R.obj
    have : ∀ V, IsIso ((H.map f).app V) := by
      intro V
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact on_open D i V.unop.left V.unop.hom.le
    have := NatIso.isIso_of_isIso_app (H.map f)
    exact isIso_of_reflects_iso f H
  exact ⟨D.U i,hx,⟨(asIso f).symm⟩⟩
attribute [local instance] OAI.NumberTheory.Vojta.instModuleOStalk
def sec (i : Y) : Γ(bundle D,D.U i) := basic D i (D.U i) le_rfl

theorem generator (x : Y) (i : Y) (hx : x ∈ D.U i) :
    Generates (bundle D) (sec D i) x hx := by
  apply top_unique
  intro m _
  apply Submodule.mem_span_singleton.mpr
  obtain ⟨W,hw,s,hs⟩ := (bundle D).presheaf.exists_germ_eq (x := x) m
  let V := W ⊓ D.U i
  have hv : x ∈ V := ⟨hw,hx⟩
  let j := homOfLE (show V ≤ W from inf_le_left)
  let k := homOfLE (show V ≤ D.U i from inf_le_right)
  obtain ⟨c,hc⟩ := (on_open D i V inf_le_right).2 ((bundle D).presheaf.map j.op s)
  refine ⟨Y.germOs V x hv c,?_⟩
  have h := PresheafOfModules.germ_smul (bundle D).val x V hv c
    ((bundle D).presheaf.map k.op (sec D i))
  unfold germ
  rw [← (bundle D).presheaf.germ_res_apply k x hv]
  refine h.symm.trans ?_
  exact (congrArg (fun a : sub D V => (bundle D).presheaf.germ V x hv a) hc).trans
    (((bundle D).presheaf.germ_res_apply j x hv s).trans hs)

theorem identify (D : Data Y) (x : Y) (i : Y) (hx : x ∈ D.U i) :
    ∃ e : stalk (bundle D) x ≃ₗ[O x] O x,
      e (germ (bundle D) (sec D i) x hx) = 1 := by
  let L := bundle D
  let s := sec D i
  let m := germ L s x hx
  let f : O x →ₗ[O x] stalk L x := (LinearMap.id : O x →ₗ[O x] O x).smulRight m
  have hs : Function.Surjective f := by
    intro z
    apply (Submodule.mem_span_singleton (R := O x) (y := m)).mp
    rw [show Submodule.span (O x) {m} = ⊤ from generator D x i hx]
    trivial
  have hi : Function.Injective f := by
    intro a b hab
    obtain ⟨U,hu,r,c,rfl,rfl⟩ := common a b
    have he := local_eq (M := L) (V := D.U i) (W := D.U i) x hu hx hx r c s s hab
    obtain ⟨W,hw,hW,hg⟩ := he
    let V := W ⊓ D.U i
    have hv : x ∈ V := ⟨hw,hx⟩
    let k := homOfLE (show V ≤ U from inf_le_left.trans (hW.trans
      (inf_le_left.trans inf_le_left)))
    let j := homOfLE (show V ≤ D.U i from inf_le_right)
    have hh : Y.presheaf.map k.op r = Y.presheaf.map k.op c := by
      apply (on_open D i V inf_le_right).1
      change Y.presheaf.map k.op r • L.presheaf.map j.op s =
        Y.presheaf.map k.op c • L.presheaf.map j.op s
      apply TopCat.Presheaf.section_ext (sh L)
      intro y hy
      have eq (d : Γ(Y,U)) :
          germ L (Y.presheaf.map k.op d • L.presheaf.map j.op s) y hy =
          og U y (k.le hy) d • germ L s y hy.2 := by
        refine (PresheafOfModules.germ_smul L.val y V hy _ _).trans ?_
        exact congrArg₂ (fun (a : O y) (b : stalk L y) => a • b)
          (Y.presheaf.germ_res_apply k y hy d) (L.presheaf.germ_res_apply j y hy s)
      exact (eq r).trans ((hg y hy.1 (k.le hy) hy.2 hy.2).trans (eq c).symm)
    exact (Y.presheaf.germ_res_apply k x hv r).symm.trans
      ((congrArg (Y.presheaf.germ V x hv) hh).trans (Y.presheaf.germ_res_apply k x hv c))
  let e := LinearEquiv.ofBijective f ⟨hi,hs⟩
  refine ⟨e.symm,?_⟩
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (one_smul (O x) m).symm

variable {D₀ : Y.IdealSheafData} [AlgebraicGeometry.IsIntegral Y]

structure Equations (D₀ : Y.IdealSheafData) where
  U : Y → Y.Opens
  covers (i : Y) : i ∈ U i
  a (i : Y) : Γ(Y,U i)
  ideal (i x : Y) (h : x ∈ U i) : idealAt D₀ x = Ideal.span {og (U i) x h (a i)}
  reg (i x : Y) (h : x ∈ U i) : og (U i) x h (a i) ∈ nonZeroDivisors (O x)

variable (C : Equations D₀)

def coeff : Y.Raw := fun x => Y.germOs (C.U x) x (C.covers x) (C.a x)

theorem assoc (i x : Y) (h : x ∈ C.U i) :
    ∃ u : (Y.Os x)ˣ, coeff C x * ↑u = Y.germOs (C.U i) x h (C.a i) := by
  let dom : IsDomain (Y.Os x) := inferInstanceAs (IsDomain (O x))
  have he := (C.ideal x x (C.covers x)).symm.trans (C.ideal i x h)
  exact Ideal.span_singleton_eq_span_singleton.mp he

def transition (i x : Y) : (Y.Os x)ˣ :=
  if h : x ∈ C.U i then (assoc C i x h).choose else 1

theorem trans_eq (i x : Y) (h : x ∈ C.U i) :
    coeff C x * ↑(transition C i x) = Y.germOs (C.U i) x h (C.a i) := by
  rw [transition,dite_eq_left h]
  exact (assoc C i x h).choose_spec

def ratio (i j : Y) : Y.Raw := fun x => ↑(transition C i x) * ↑(transition C j x)⁻¹

theorem ratio_eq (i j x : Y) (hi : x ∈ C.U i) (hj : x ∈ C.U j) :
    Y.germOs (C.U j) x hj (C.a j) * ratio C i j x =
    Y.germOs (C.U i) x hi (C.a i) := by
  rw [← trans_eq,← trans_eq,ratio,mul_assoc,mul_left_comm (↑(transition C j x) : Y.Os x),
    Units.mul_inv,mul_one]

theorem regular (i j : Y) : Y.RegOn (C.U i ⊓ C.U j) (ratio C i j) := by
  intro x hx
  obtain ⟨W,hw,r,hr⟩ := Y.presheaf.exists_germ_eq (x := x) (ratio C i j x)
  let V := C.U i ⊓ C.U j ⊓ W
  have hv : x ∈ V := ⟨hx,hw⟩
  let f := homOfLE (show V ≤ C.U i from inf_le_left.trans inf_le_left)
  let g := homOfLE (show V ≤ C.U j from inf_le_left.trans inf_le_right)
  let k := homOfLE (show V ≤ W from inf_le_right)
  have he : Y.presheaf.map g.op (C.a j) * Y.presheaf.map k.op r =
      Y.presheaf.map f.op (C.a i) := by
    apply germ_injective_of_isIntegral Y x hv
    rw [map_mul,Y.presheaf.germ_res_apply g,Y.presheaf.germ_res_apply k,
      Y.presheaf.germ_res_apply f,hr]
    exact ratio_eq C i j x hx.1 hx.2
  refine ⟨V,hv,Y.presheaf.map k.op r,?_⟩
  intro y hy
  have hh := congrArg (Y.presheaf.germ V y hy) he
  rw [map_mul,Y.presheaf.germ_res_apply g,Y.presheaf.germ_res_apply f] at hh
  have cancel {a b : O y} (h : og (C.U j) y hy.1.2 (C.a j) * a =
      og (C.U j) y hy.1.2 (C.a j) * b) : a = b :=
    mul_left_cancel₀ (nonZeroDivisors.ne_zero (C.reg j y hy.1.2)) h
  exact cancel
    ((ratio_eq C i j y hy.1.1 hy.1.2).trans hh.symm)

def atlas : Data Y where
  U := C.U
  cover := C.covers
  t i x := ↑(transition C i x)
  s i x := ↑(transition C i x)⁻¹
  unit i x _ := Units.mul_inv (transition C i x)
  reg := regular C

def cut : Γ(bundle (atlas C),⊤) := by
  refine (⟨fun x => coeff C x.val,?_⟩ : sub (atlas C) ⊤)
  intro i y _ hy
  refine ⟨C.U i,hy,C.a i,?_⟩
  intro z hz _
  exact (mul_comm _ _).trans (trans_eq C i z hz)

theorem boundary_line : LineOf D₀ (bundle (atlas C)) := by
  refine ⟨line _,cut C,?_⟩
  intro x
  let L := bundle (atlas C)
  let V := C.U x
  have hx := C.covers x
  let s : Γ(L,V) := sec (atlas C) x
  let j := homOfLE (show V ≤ ⊤ from le_top)
  obtain ⟨e,he⟩ := identify (atlas C) x x hx
  have eq : L.presheaf.map j.op (cut C) = C.a x • s := by
    apply Subtype.ext
    funext z
    change coeff C z.val = Y.germOs _ z.val z.property (C.a x) * ↑(transition C x z.val)⁻¹
    rw [← trans_eq,mul_assoc,Units.mul_inv,mul_one]
  have hg : germ L (cut C) x trivial = og V x hx (C.a x) • germ L s x hx := by
    refine (L.presheaf.germ_res_apply j x hx (cut C)).symm.trans ?_
    rw [eq]
    exact PresheafOfModules.germ_smul L.val x V hx (C.a x) s
  have ho : e (germ L (cut C) x trivial) = og V x hx (C.a x) := by
    change e (germ L s x hx) = 1 at he
    rw [hg,map_smul,he,smul_eq_mul,mul_one]
  refine ⟨e,?_⟩
  dsimp only
  rw [ho]
  exact ⟨C.ideal x x hx,C.reg x x hx⟩

end Cartier

namespace Cartier

open R31Plane56.InverseCube (raw_iso)
variable {m : ℕ}

/-- Changing from the finite family of generating opens to one neighbourhood
    per point does not change the sheaf. -/
def refineData (D : Frames.Data Y m) : Data Y where
  U i := D.U (D.cover i).choose
  cover i := (D.cover i).choose_spec
  t i := D.t (D.cover i).choose
  s i := D.s (D.cover i).choose
  unit i := D.unit (D.cover i).choose
  reg i j x h := D.reg (D.cover i).choose (D.cover j).choose x h.1

theorem nice_iff (D : Frames.Data Y m) (V : Y.Opens) (a : Sections V) :
    Nice (refineData D) V a ↔ Frames.Nice D V a := by
  constructor
  · intro h i y hy hi
    let j := (D.cover y).choose
    have hj : y ∈ D.U j := (D.cover y).choose_spec
    obtain ⟨W,hw,b,hb⟩ := h y y hy hj
    obtain ⟨Z,hz,c,hc⟩ := D.reg i j y hi
    let T := W ⊓ Z ⊓ D.U j
    let p := homOfLE (show T ≤ W from inf_le_left.trans inf_le_left)
    let q := homOfLE (show T ≤ Z from inf_le_left.trans inf_le_right)
    refine ⟨T,⟨⟨hw,hz⟩,hj⟩,Y.presheaf.map p.op b * Y.presheaf.map q.op c,?_⟩
    intro x hx hv
    rw [map_mul]
    refine Eq.trans ?_ (congrArg₂ (· * ·) (Y.presheaf.germ_res_apply p x hx b).symm
      (Y.presheaf.germ_res_apply q x hx c).symm)
    refine Eq.trans ?_ (congrArg₂ (· * ·) (hb x hx.1.1 hv) (hc x hx.1.2))
    change D.t i x * a ⟨x,hv⟩ = D.t j x * a ⟨x,hv⟩ * (D.t i x * D.s j x)
    calc
      _ = D.t j x * D.s j x * (D.t i x * a ⟨x,hv⟩) := by rw [D.unit j x hx.2,one_mul]
      _ = _ := by ring
  · exact fun h i => h (D.cover i).choose

def refineIso (D : Frames.Data Y m) : bundle (refineData D) ≅ Frames.bundle D where
  hom := by
    refine ⟨⟨fun U => ModuleCat.ofHom (R := Γ(Y,U.unop)) (X := ↥(sub (refineData D) U.unop))
      (Y := ↥(Frames.sub D U.unop)) { toFun := fun s => ⟨s.val,(nice_iff D _ _).mp s.property⟩, map_add' := by intros; rfl, map_smul' := by intros; rfl },?_⟩⟩
    intros; rfl
  inv := by
    refine ⟨⟨fun U => ModuleCat.ofHom (R := Γ(Y,U.unop)) (X := ↥(Frames.sub D U.unop))
      (Y := ↥(sub (refineData D) U.unop)) { toFun := fun s => ⟨s.val,(nice_iff D _ _).mpr s.property⟩, map_add' := by intros; rfl, map_smul' := by intros; rfl },?_⟩⟩
    intros; rfl
  hom_inv_id := by rfl
  inv_hom_id := by rfl

variable (D B : Data Y)

def quotient : Data Y where
  U i := D.U i ⊓ B.U i
  cover i := ⟨D.cover i,B.cover i⟩
  s i := D.s i * B.t i
  t i := D.t i * B.s i
  unit i x h := by
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm,D.unit i x h.1,mul_comm (B.s i x),B.unit i x h.2,one_mul]
  reg i j y h := by
    obtain ⟨W,hw,b,hb⟩ := D.reg i j y ⟨h.1.1,h.2.1⟩
    obtain ⟨Z,hz,c,hc⟩ := B.reg j i y ⟨h.2.2,h.1.2⟩
    refine ⟨W ⊓ Z,⟨hw,hz⟩,Y.presheaf.map (homOfLE inf_le_left).op b *
      Y.presheaf.map (homOfLE inf_le_right).op c,?_⟩
    intro x hx
    rw [map_mul]
    refine Eq.trans ?_ (congrArg₂ (· * ·) (Y.presheaf.germ_res_apply _ x hx b).symm
      (Y.presheaf.germ_res_apply _ x hx c).symm)
    refine Eq.trans ?_ (congrArg₂ (· * ·) (hb x hx.1) (hc x hx.2))
    simp only [Pi.mul_apply]
    ring

abbrev left (V : Y.Opens) := sub (quotient D B) V
abbrev right (V : Y.Opens) := sub B V
abbrev out (V : Y.Opens) := sub D V

def product (V : Y.Opens) (a : left D B V) (b : right B V) : out D V := by
  refine ⟨fun x => a.val x * b.val x,?_⟩
  intro i y hy hi
  obtain ⟨W,hw,r,hr⟩ := a.property y y hy ((quotient D B).cover y)
  obtain ⟨T,ht,c,hc⟩ := b.property y y hy (B.cover y)
  obtain ⟨Z,hz,d,hd⟩ := D.reg i y y ⟨hi,D.cover y⟩
  let V' := (W ⊓ T) ⊓ Z ⊓ (D.U y ⊓ B.U y)
  let j := homOfLE (show V' ≤ W from inf_le_left.trans (inf_le_left.trans inf_le_left))
  let k := homOfLE (show V' ≤ T from inf_le_left.trans (inf_le_left.trans inf_le_right))
  let l := homOfLE (show V' ≤ Z from inf_le_left.trans inf_le_right)
  refine ⟨V',⟨⟨⟨hw,ht⟩,hz⟩,D.cover y,B.cover y⟩,Y.presheaf.map j.op r * Y.presheaf.map k.op c *
    Y.presheaf.map l.op d,?_⟩
  intro z h hv
  rw [map_mul,map_mul]
  have er : Y.germOs V' z h (Y.presheaf.map j.op r) = (quotient D B).t y z * a.val ⟨z,hv⟩ :=
    (Y.presheaf.germ_res_apply j z h r).trans (hr z h.1.1.1 hv).symm
  have ec : Y.germOs V' z h (Y.presheaf.map k.op c) = B.t y z * b.val ⟨z,hv⟩ :=
    (Y.presheaf.germ_res_apply k z h c).trans (hc z h.1.1.2 hv).symm
  have ed : Y.germOs V' z h (Y.presheaf.map l.op d) = D.t i z * D.s y z :=
    (Y.presheaf.germ_res_apply l z h d).trans (hd z h.1.2).symm
  rw [er,ec,ed]
  change D.t i z * (a.val ⟨z,hv⟩ * b.val ⟨z,hv⟩) =
    D.t y z * B.s y z * a.val ⟨z,hv⟩ * (B.t y z * b.val ⟨z,hv⟩) * (D.t i z * D.s y z)
  calc
    _ = (D.t y z * D.s y z) * (B.t y z * B.s y z) *
        (D.t i z * (a.val ⟨z,hv⟩ * b.val ⟨z,hv⟩)) := by
          rw [D.unit y z h.2.1,B.unit y z h.2.2,one_mul,one_mul]
    _ = _ := by ring

def bilinear (V : Y.Opens) :
    ↥(left D B V) →ₗ[Γ(Y,V)] ↥(right B V) →ₗ[Γ(Y,V)] ↥(out D V) where
  toFun a :=
    { toFun := product D B V a
      map_add' := fun b c => Subtype.ext (funext fun x => mul_add _ _ _)
      map_smul' := fun r b => Subtype.ext (funext fun x =>
        mul_left_comm (a.val x) (Y.germOs V x.val x.property r) (b.val x)) }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    exact Subtype.ext (funext fun x => add_mul _ _ _)
  map_smul' r a := by
    apply LinearMap.ext
    intro b
    exact Subtype.ext (funext fun x => mul_assoc (Y.germOs V x.val x.property r)
      (a.val x) (b.val x))

abbrev source := R31Plane56.Powers.rawTensor (bundle (quotient D B)) (bundle B)
def pairing : source D B ⟶ (bundle D).val where
  app V := ModuleCat.ofHom (R := Γ(Y,V.unop))
    (X := TensorProduct Γ(Y,V.unop) ↥(left D B V.unop) ↥(right B V.unop))
    (Y := ↥(out D V.unop)) (TensorProduct.lift (bilinear D B V.unop))
  naturality := by
    intro V W i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    revert m
    change ∀ m : TensorProduct Γ(Y,V.unop) ↥(left D B V.unop) ↥(right B V.unop), _
    intro m
    induction m using TensorProduct.inductionOn with
    | add a b ha hb => erw [map_add,map_add,ha,hb]
    | tmul a b => rfl

theorem local_pairing (i : Y) (V : Y.Opens) (hv : V ≤ (quotient D B).U i) :
    Function.Bijective ⇑((pairing D B).app (Opposite.op V)).hom := by
  have hD : V ≤ D.U i := hv.trans inf_le_left
  have hB : V ≤ B.U i := hv.trans inf_le_right
  let a := basic (quotient D B) i V hv
  let b := basic B i V hB
  let c := basic D i V hD
  have eq : product D B V a b = c := by
    apply Subtype.ext
    funext x
    change D.s i x.val * B.t i x.val * B.s i x.val = D.s i x.val
    rw [mul_assoc,B.unit i x.val (hB x.property),mul_one]
  let f := TensorProduct.lift (bilinear D B V)
  let g := fun r : Γ(Y,V) => r • TensorProduct.tmul Γ(Y,V) a b
  have hg : Function.Bijective g := R31Plane56.Powers.bijective_pure a b
    (on_open _ _ _ hv) (on_open _ _ _ hB)
  have he : f ∘ g = (fun r : Γ(Y,V) => r • c) := by
    funext r
    change f (r • _) = _
    rw [map_smul]
    exact congrArg (r • ·) eq
  have h : Function.Bijective (f ∘ g) := by
    rw [he]
    exact on_open _ _ _ hD
  exact (Function.Bijective.of_comp_iff f hg).mp h

theorem cancellation :
    Nonempty (tensor (bundle (quotient D B)) (bundle B) ≅ bundle D) := by
  apply raw_iso (M := bundle D) (pairing D B)
  intro V x hx
  exact ⟨V ⊓ (quotient D B).U x,⟨hx,(quotient D B).cover x⟩,inf_le_left,
    local_pairing D B x _ inf_le_right⟩

variable {a b : ℕ} (P : Frames.Data Y a) (N : Frames.Data Y b)

/-- The ratio with the boundary removed. Its identification with the actual
    determinant line is a separate geometric assertion. -/
def candidate := quotient (quotient (refineData P) (refineData N)) B

theorem twist : Nonempty
    (tensor (tensor (bundle (candidate B P N)) (bundle B)) (Frames.bundle N) ≅ Frames.bundle P) := by
  obtain ⟨f⟩ := cancellation (quotient (refineData P) (refineData N)) B
  obtain ⟨g⟩ := cancellation (refineData P) (refineData N)
  exact ⟨R31Plane56.Canon.tensorIso f (refineIso N).symm ≪≫ g ≪≫ refineIso P⟩

end Cartier

namespace Exterior
open R31Plane56.Divisor (sh og)
variable {Q : Y.Modules} {D : Cartier.Data Y} [AlgebraicGeometry.IsIntegral Y]

/-- A frame of the actual sheaf on each neighbourhood with the single change
    of determinant tested only at the generic point of nonempty overlaps. -/
structure Charts (Q : Y.Modules) (D : Cartier.Data Y) (n : ℕ) where
  dom : Y → Y.Opens
  mem (x : Y) : x ∈ dom x
  sub (x : Y) : dom x ≤ D.U x
  basis {V : Y.Opens} {i : Y} : V ≤ dom i → Module.Basis (Fin n) Γ(Y,V) Γ(Q,V)
  res {V W : Y.Opens} {i : Y} (h : V ≤ dom i) (k : W ⟶ V) (j : Fin n) :
    Q.presheaf.map k.op (basis h j) = basis (k.le.trans h) j
  scale (i : Y) : (Γ(Y,dom i))ˣ
  orientation {V : Y.Opens} {i j : Y} (hi : V ≤ dom i) (hj : V ≤ dom j) (h : Frames.η Y ∈ V) :
    Frames.gr (hi h) (scale i).val * D.s i (Frames.η Y) =
      Frames.gr h ((basis hj).det (basis hi)) *
        (Frames.gr (hj h) (scale j).val * D.s j (Frames.η Y))

variable (c : Charts Q D n)
abbrev L (_c : Charts Q D n) := Cartier.bundle D
abbrev DX (_c : Charts Q D n) (V : Y.Opens) := ↑Γ(Q,V)
abbrev OX (_c : Charts Q D n) (V : Y.Opens) := ↑Γ(Y,V)
abbrev xform {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) := ⇑(c.basis h)
abbrev det {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) := (c.basis h).det
abbrev rst (_c : Charts Q D n) {M : Y.Modules} {V W : Y.Opens} (k : W ⟶ V)
    (v : Fin n → Γ(M,V)) := fun j => M.presheaf.map k.op (v j)
theorem xres {V W : Y.Opens} {i : Y} (h : V ≤ c.dom i) (k : W ⟶ V) (j : Fin n) :
    Q.presheaf.map k.op (xform c h j) = xform c (k.le.trans h) j := c.res h k j

theorem det_self {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) :
    det c h (xform c h) = 1 := (c.basis h).det_self

theorem top_rule {V : Y.Opens} {i : Y} (h : V ≤ c.dom i)
    {N : Type} [AddCommGroup N] [Module Γ(Y,V) N]
    (a : DX c V [⋀^Fin n]→ₗ[Γ(Y,V)] N) (v : Fin n → DX c V) :
    a v = det c h v • a (xform c h) := by
  let b := c.basis h
  let t := b.det.smulRight (a b)
  have e : a = t := by
    apply b.ext_alternating
    intro f hf
    let u := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,rfl⟩)
    change a (b ∘ u) = t (b ∘ u)
    have he : t b = a b := by rw [show t = _ from rfl,AlternatingMap.smulRight_apply,
      Module.Basis.det_self,one_smul]
    rw [a.map_perm,t.map_perm,he]
  exact DFunLike.congr_fun e v

theorem expand_res {V W : Y.Opens} {i : Y} (h : V ≤ c.dom i) (k : W ⟶ V)
    (p : Fin n → Γ(Y,V)) :
    Q.presheaf.map k.op ((c.basis h).equivFun.symm p) =
      (c.basis (k.le.trans h)).equivFun.symm (fun i => Y.presheaf.map k.op (p i)) := by
  rw [Module.Basis.equivFun_symm_apply,Module.Basis.equivFun_symm_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Scheme.Modules.map_smul,c.res]

theorem coord_res {V W : Y.Opens} {i : Y} (h : V ≤ c.dom i) (k : W ⟶ V) (z : DX c V) :
    (c.basis (k.le.trans h)).equivFun (Q.presheaf.map k.op z) =
      fun i => Y.presheaf.map k.op ((c.basis h).equivFun z i) := by
  apply (c.basis (k.le.trans h)).equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,← expand_res c h k,LinearEquiv.symm_apply_apply]

theorem det_res {V W : Y.Opens} {i : Y} (h : V ≤ c.dom i) (k : W ⟶ V)
    (v : Fin n → DX c V) :
    Y.presheaf.map k.op (det c h v) = det c (k.le.trans h) (rst c (M := Q) k v) := by
  rw [det,det,Module.Basis.det_apply,Module.Basis.det_apply]
  refine ((Y.presheaf.map k.op).hom.map_det _).trans ?_
  apply congrArg Matrix.det
  ext a b
  exact (congrFun (coord_res c h k (v b)) a).symm

def scaleAt {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) :=
  Y.presheaf.map (homOfLE h).op (c.scale i).val

def rawFrame {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) : Γ(L c,V) :=
  Cartier.basic D i V (h.trans (c.sub i))

def frame {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) : Γ(L c,V) :=
  scaleAt c h • rawFrame c h

theorem frame_res {V W : Y.Opens} {i : Y} (h : V ≤ c.dom i) (k : W ⟶ V) :
    (L c).presheaf.map k.op (frame c h) = frame c (k.le.trans h) := by
  rw [frame,Scheme.Modules.map_smul,frame]
  exact congrArg (fun r : Γ(Y,W) => r • (Cartier.basic D i W
    (k.le.trans (h.trans (c.sub i))) : Γ(L c,W)))
    (ConcreteCategory.congr_hom (Y.presheaf.map_comp (homOfLE h).op k.op) (c.scale i).val).symm

theorem isFrame {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) :
    Function.Bijective (fun r : OX c V => r • frame c h) := by
  have hu : IsUnit (scaleAt c h) := (c.scale i).isUnit.map (Y.presheaf.map (homOfLE h).op).hom
  have hg : Function.Bijective (fun r : Γ(Y,V) => r * scaleAt c h) :=
    ⟨fun _ _ e => hu.mul_right_cancel e,fun a => ⟨a * ↑hu.unit⁻¹,by
      dsimp only; rw [mul_assoc,hu.val_inv_mul,mul_one]⟩⟩
  simp only [frame,smul_smul]
  exact (Cartier.on_open D i V (h.trans (c.sub i))).comp hg

theorem frame_change {V : Y.Opens} {i j : Y} (hi : V ≤ c.dom i) (hj : V ≤ c.dom j) :
    frame c hi = det c hj (xform c hi) • frame c hj := by
  obtain ⟨r,hr⟩ := (isFrame c hj).2 (frame c hi)
  dsimp only at hr
  rw [← hr]
  apply congrArg (· • frame c hj)
  apply TopCat.Presheaf.section_ext Y.sheaf V
  intro x hx
  have h := Frames.genMem hx
  have he := congrArg (fun v : Cartier.sub D V => v.val ⟨Frames.η Y,h⟩) hr
  change Frames.gr h r * (Frames.gr h (scaleAt c hj) * D.s j (Frames.η Y)) =
    Frames.gr h (scaleAt c hi) * D.s i (Frames.η Y) at he
  have hs {l : Y} (hl : V ≤ c.dom l) :
      Frames.gr h (scaleAt c hl) = Frames.gr (hl h) (c.scale l).val :=
    Y.presheaf.germ_res_apply _ _ h _
  rw [hs,hs,c.orientation hi hj h] at he
  have hu := ((c.scale j).isUnit.map (Frames.gr (hj h))).mul
    (IsUnit.mul_iff.mp (show IsUnit (D.t j (Frames.η Y) * D.s j (Frames.η Y)) from
      by rw [D.unit j _ (c.sub j (hj h))];exact isUnit_one)).2
  exact congrArg (Y.presheaf.germ V x hx)
    (germ_injective_of_isIntegral Y (Frames.η Y) h (hu.mul_right_cancel he))

theorem transition {V : Y.Opens} {i j : Y} (hi : V ≤ c.dom i) (hj : V ≤ c.dom j)
    {N : Type} [AddCommGroup N] [Module Γ(Y,V) N] (a : DX c V [⋀^Fin n]→ₗ[Γ(Y,V)] N) :
    a (xform c hi) = det c hj (xform c hi) • a (xform c hj) :=
  top_rule c hj a _

theorem agree {V : Y.Opens} {i j : Y} (hi : V ≤ c.dom i) (hj : V ≤ c.dom j)
    (v : Fin n → DX c V) :
    det c hi v • frame c hi = det c hj v • frame c hj := by
  have h := top_rule c hi (det c hj) v
  rw [smul_eq_mul] at h
  rw [frame_change c hi hj,← mul_smul,← h]
variable {M : Y.Modules} {V W : Y.Opens}

theorem by_chart (s t : Γ(M,V))
    (e : ∀ (i : Y) (T : Y.Opens) (k : T ⟶ V), T ≤ c.dom i →
      M.presheaf.map k.op s = M.presheaf.map k.op t) : s = t := by
  apply TopCat.Presheaf.section_ext (sh M) V
  intro x hx
  let i := x
  have hi := c.mem x
  let T := V ⊓ c.dom i
  let k := homOfLE (show T ≤ V from inf_le_left)
  have h : x ∈ T := ⟨hx,hi⟩
  exact (M.presheaf.germ_res_apply k x h s).symm.trans
    ((congrArg (M.presheaf.germ T x h) (e i T k inf_le_right)).trans
      (M.presheaf.germ_res_apply k x h t))

theorem paste (f : ∀ (i : Y) (W : Y.Opens) (_ : W ⟶ V), W ≤ c.dom i → Γ(M,W))
    (hc : ∀ (i : Y) (W : Y.Opens) (k : W ⟶ V) (hi : W ≤ c.dom i)
      (j : Y) (T : Y.Opens) (l : T ⟶ W) (hj : T ≤ c.dom j),
      M.presheaf.map l.op (f i W k hi) = f j T (l ≫ k) hj) :
    ∃ s : Γ(M,V), ∀ (i : Y) (W : Y.Opens) (k : W ⟶ V) (hi : W ≤ c.dom i),
      M.presheaf.map k.op s = f i W k hi := by
  let O (i : Y) := V ⊓ c.dom i
  let k (i : Y) := homOfLE (show O i ≤ V from inf_le_left)
  let t (i : Y) := f i (O i) (k i) inf_le_right
  have hl : V ≤ iSup O := by
    intro x hx
    let i := x
    have hi := c.mem x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hx,hi⟩
  have hcomp : TopCat.Presheaf.IsCompatible M.presheaf O t := by
    intro i j
    exact (hc i _ (k i) inf_le_right i (O i ⊓ O j) (homOfLE inf_le_left)
      (inf_le_left.trans inf_le_right)).trans
        (hc j _ (k j) inf_le_right i _ (homOfLE inf_le_right) _).symm
  obtain ⟨s,hs,_⟩ := (sh M).existsUnique_gluing' O V k hl t hcomp
  refine ⟨s,?_⟩
  intro i W u hi
  let l := homOfLE (show W ≤ O i from le_inf u.le hi)
  exact (ConcreteCategory.congr_hom (M.presheaf.map_comp (k i).op l.op) s).trans
    ((congrArg (M.presheaf.map l.op) (hs i)).trans (hc i _ (k i) inf_le_right i W l hi))



theorem restr {M : Y.Modules} {T V W : Y.Opens} (k : W ⟶ V) (l : T ⟶ W)
    (v : Fin n → Γ(M,V)) : rst c l (rst c k v) = rst c (l ≫ k) v :=
  funext fun i => (ConcreteCategory.congr_hom (M.presheaf.map_comp k.op l.op) (v i)).symm

theorem top_exists {V : Y.Opens} (v : Fin n → DX c V) :
    ∃ s : Γ(L c,V), ∀ (i : Y) (W : Y.Opens) (k : W ⟶ V) (hi : W ≤ c.dom i),
      (L c).presheaf.map k.op s = det c hi (rst c k v) • frame c hi := by
  apply paste c (M := L c) (V := V) (fun _ _ k hi => det c hi (rst c k v) • frame c hi)
  intro i W k hi j T l hj
  rw [Scheme.Modules.map_smul,det_res,frame_res,restr]
  exact agree c _ _ _

def top {V : Y.Opens} (v : Fin n → DX c V) := (top_exists c v).choose
theorem top_res {V : Y.Opens} (v : Fin n → DX c V)
    (i : Y) (W : Y.Opens) (k : W ⟶ V) (hi : W ≤ c.dom i) :
    (L c).presheaf.map k.op (top c v) = det c hi (rst c k v) • frame c hi :=
  (top_exists c v).choose_spec _ _ _ _

theorem top_nat {V W : Y.Opens} (k : W ⟶ V) (v : Fin n → DX c V) :
    (L c).presheaf.map k.op (top c v) = top c (rst c k v) := by
  apply by_chart c
  intro i T l hi
  exact (ConcreteCategory.congr_hom ((L c).presheaf.map_comp k.op l.op) (top c v)).symm.trans
    ((top_res c v i T (l ≫ k) hi).trans (by rw [top_res _ _ i T l hi,restr]))

theorem top_local {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) (v : Fin n → DX c V) :
    top c v = det c h v • frame c h := by
  have e := top_res c v i V (𝟙 _) h
  have er : rst c (𝟙 V) v = v := by
    funext j
    exact ConcreteCategory.congr_hom (Q.presheaf.map_id _) (v j)
  rw [er] at e
  exact (ConcreteCategory.congr_hom ((L c).presheaf.map_id _) (top c v)).symm.trans e

theorem update [DecidableEq (Fin n)] {V W : Y.Opens} (k : W ⟶ V) (v : Fin n → DX c V)
    (m : Fin n) (z : DX c V) : rst c k (Function.update v m z) =
    Function.update (rst c k v) m (Q.presheaf.map k.op z) := by
  funext i
  by_cases h : i = m <;> simp [rst,Function.update,h]

def wedge : Alt Q (L c) n where
  app V := {
    toFun := top c
    map_update_add' := by
      intro inst v m z z'
      apply by_chart c
      intro i W k hi
      rw [map_add,top_res c _ _ _ _ hi,top_res c _ _ _ _ hi,top_res c _ _ _ _ hi,
        update,update,update,map_add,AlternatingMap.map_update_add,add_smul]
    map_update_smul' := by
      intro inst v m r z
      apply by_chart c
      intro i W k hi
      rw [Scheme.Modules.map_smul,top_res c _ _ _ _ hi,top_res c _ _ _ _ hi,
        update,update,Scheme.Modules.map_smul,AlternatingMap.map_update_smul,
        smul_eq_mul,mul_smul]
    map_eq_zero_of_eq' := by
      intro v l m he hn
      apply by_chart c
      intro i W k hi
      rw [map_zero,top_res c _ _ _ _ hi,(det c hi).map_eq_zero_of_eq (rst c k v) (i := l) (j := m)
        (congrArg (Q.presheaf.map k.op) he) hn,zero_smul]
  }
  natural k v := top_nat c k v

theorem wedge_frame {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) :
    (wedge c).app V (xform c h) = frame c h := by
  change top c _ = _
  rw [top_local c h,det_self,one_smul]

def scalar {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) (s : Γ(L c,V)) :=
  ((isFrame c h).2 s).choose

theorem scalar_eq {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) (s : Γ(L c,V)) :
    scalar c h s • frame c h = s := ((isFrame c h).2 s).choose_spec

theorem scalar_res {V W : Y.Opens} {i : Y} (h : V ≤ c.dom i) (k : W ⟶ V) (s : Γ(L c,V)) :
    Y.presheaf.map k.op (scalar c h s) =
    scalar c (k.le.trans h) ((L c).presheaf.map k.op s) := by
  apply (isFrame c (k.le.trans h)).1
  dsimp only
  rw [scalar_eq,← frame_res c h k,← Scheme.Modules.map_smul,scalar_eq]


theorem scalar_transition {V : Y.Opens} {i j : Y} (h : V ≤ c.dom i) (g : V ≤ c.dom j)
    (s : Γ(L c,V)) : scalar c h s = scalar c g s * det c h (xform c g) := by
  apply (isFrame c h).1
  dsimp only
  rw [scalar_eq,← smul_smul,← frame_change c g h,scalar_eq]

variable {N : Y.Modules} (a : Alt Q N n)

theorem ext_exists {V : Y.Opens} (s : Γ(L c,V)) :
    ∃ t : Γ(N,V), ∀ (i : Y) (W : Y.Opens) (k : W ⟶ V) (hi : W ≤ c.dom i),
      N.presheaf.map k.op t =
        scalar c hi ((L c).presheaf.map k.op s) • a.app W (xform c hi) := by
  apply paste c (M := N) (V := V) (fun _ W k hi =>
    scalar c hi ((L c).presheaf.map k.op s) • a.app W (xform c hi))
  intro i W k hi j T l hj
  have he : (L c).presheaf.map l.op ((L c).presheaf.map k.op s) =
      (L c).presheaf.map (l ≫ k).op s :=
    (ConcreteCategory.congr_hom ((L c).presheaf.map_comp k.op l.op) s).symm
  rw [Scheme.Modules.map_smul,scalar_res,he,a.natural,
    show (fun n => Q.presheaf.map l.op (xform c hi n)) = xform c (l.le.trans hi)
      from funext (xres c hi l),
    scalar_transition c (l.le.trans hi) hj,transition c hj (l.le.trans hi) (a.app T),mul_smul]

def lift {V : Y.Opens} (s : Γ(L c,V)) : Γ(N,V) := (ext_exists c a s).choose

theorem lift_res {V : Y.Opens} (s : Γ(L c,V))
    (i : Y) (W : Y.Opens) (k : W ⟶ V) (hi : W ≤ c.dom i) :
    N.presheaf.map k.op (lift c a s) =
      scalar c hi ((L c).presheaf.map k.op s) • a.app W (xform c hi) :=
  (ext_exists c a s).choose_spec _ _ _ _

theorem lift_add {V : Y.Opens} (s t : Γ(L c,V)) :
    lift c a (s+t) = lift c a s + lift c a t := by
  apply by_chart c
  intro i W k hi
  rw [map_add,lift_res c _ _ i W k hi,lift_res c _ _ i W k hi,lift_res c _ _ i W k hi,
    map_add,← add_smul]
  apply congrArg (· • _)
  apply (isFrame c hi).1
  dsimp only
  rw [scalar_eq,add_smul,scalar_eq,scalar_eq]

theorem lift_smul {V : Y.Opens} (z : OX c V) (s : Γ(L c,V)) :
    lift c a (z • s) = z • lift c a s := by
  apply by_chart c
  intro i W k hi
  rw [Scheme.Modules.map_smul,lift_res c _ _ i W k hi,lift_res c _ _ i W k hi,
    Scheme.Modules.map_smul,← mul_smul]
  apply congrArg (· • _)
  apply (isFrame c hi).1
  dsimp only
  rw [scalar_eq,← smul_smul,scalar_eq]

theorem lift_nat {V W : Y.Opens} (k : W ⟶ V) (s : Γ(L c,V)) :
    lift c a ((L c).presheaf.map k.op s) = N.presheaf.map k.op (lift c a s) := by
  apply by_chart c
  intro i T l hi
  refine (lift_res c a _ i T l hi).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (N.presheaf.map_comp k.op l.op) (lift c a s))
  have he : (L c).presheaf.map l.op ((L c).presheaf.map k.op s) =
      (L c).presheaf.map (l ≫ k).op s :=
    (ConcreteCategory.congr_hom ((L c).presheaf.map_comp k.op l.op) s).symm
  rw [he]
  exact (lift_res c a s i T (l ≫ k) hi).symm

def morphism (a : Alt Q N n) : L c ⟶ N where
  val := {
    app := fun U => ModuleCat.ofHom (R := OX c U.unop)
      (X := ↥Γ(L c,U.unop)) (Y := ↥Γ(N,U.unop))
      { toFun := fun s => lift c a (V := U.unop) s
        map_add' := lift_add c a
        map_smul' := lift_smul c a }
    naturality := by
      intro U V f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact lift_nat c a f.unop s
  }

theorem fac (V : Y.Opens) (v : Fin n → DX c V) :
    (morphism c a).app V ((wedge c).app V v) = a.app V v := by
  change lift c a (top c v) = _
  apply by_chart c
  intro i W k hi
  rw [lift_res c a _ i W k hi,top_res c v i W k hi,a.natural,
    top_rule c hi (a.app W) (rst c k v)]
  apply congrArg (· • _)
  apply (isFrame c hi).1
  exact scalar_eq c hi _

theorem unique_lift (f g : L c ⟶ N)
    (hf : ∀ V v, f.app V ((wedge c).app V v) = a.app V v)
    (hg : ∀ V v, g.app V ((wedge c).app V v) = a.app V v) : f = g := by
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro s
  apply by_chart c
  intro i W k hi
  have h (u : L c ⟶ N)
      (hu : ∀ V v, u.app V ((wedge c).app V v) = a.app V v) :
      N.presheaf.map k.op (u.app V s) =
        scalar c hi ((L c).presheaf.map k.op s) • a.app W (xform c hi) := by
    have e : u.app W (frame c hi) = a.app W (xform c hi) := by
      rw [← wedge_frame c hi,hu]
    refine (ConcreteCategory.congr_hom (u.val.naturality k.op) s).symm.trans ?_
    let t := (L c).presheaf.map k.op s
    let r := scalar c hi t
    change u.app W t = r • _
    have eq : u.app W (r • frame c hi) = r • u.app W (frame c hi) :=
      (u.val.app (Opposite.op W)).hom.map_smul r _
    exact (congrArg (u.app W) (scalar_eq c hi t)).symm.trans
      (eq.trans (congrArg (r • ·) e))
  exact (h f hf).trans (h g hg).symm

theorem exterior : IsExteriorPower Q (L c) n :=
  ⟨wedge c,fun _ b => ⟨morphism c b,fac c b,fun f hf => unique_lift c b f _ hf (fac c b)⟩⟩

attribute [local instance] OAI.NumberTheory.Vojta.instModuleOStalk
def stalkMap (i y : Y) (hy : y ∈ c.dom i) : (Fin n → O y) →ₗ[O y] stalk Q y :=
  ∑ j : Fin n, (LinearMap.proj j : (Fin n → O y) →ₗ[O y] O y).smulRight
    (germ Q (c.basis (i := i) le_rfl j) y hy)

theorem stalkMap_apply (i y : Y) (hy : y ∈ c.dom i) (p : Fin n → O y) :
    stalkMap c i y hy p = ∑ j, p j • germ Q (c.basis (i := i) le_rfl j) y hy := by
  rw [stalkMap,LinearMap.sum_apply]
  rfl

theorem st_coord {i : Y} {V : Y.Opens} (h : V ≤ c.dom i) (y : Y) (hy : y ∈ V)
    (p : Fin n → Γ(Y,V)) :
    germ Q ((c.basis h).equivFun.symm p) y hy =
      stalkMap c i y (h hy) (fun j => og V y hy (p j)) := by
  rw [stalkMap_apply,Module.Basis.equivFun_symm_apply,germ,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  refine (PresheafOfModules.germ_smul Q.val y V hy (p j) (c.basis h j)).trans ?_
  have he : germ Q (c.basis h j) y hy = germ Q (c.basis (i := i) le_rfl j) y (h hy) := by
    have hh : Q.presheaf.map (homOfLE h).op (c.basis (i := i) le_rfl j) = c.basis h j :=
      c.res le_rfl (homOfLE h) j
    rw [← hh]
    exact Q.presheaf.germ_res_apply _ y hy _
  exact congrArg (fun t : stalk Q y => og V y hy (p j) • t) he

include c in
theorem rank : IsLocallyFreeOfRank Q n := by
  intro i
  refine ⟨c.dom i,c.mem i,c.basis (i := i) le_rfl,?_⟩
  intro y hy
  let f := stalkMap c i y hy
  have hin : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    choose W hw a ha using fun j => Y.presheaf.exists_germ_eq (x := y) (p j)
    let V := c.dom i ⊓ iInf W
    have hv : y ∈ V := by
      refine ⟨hy,?_⟩
      change y ∈ ((iInf W : Y.Opens) : Set Y)
      rw [TopologicalSpace.Opens.coe_iInf]
      exact Set.mem_iInter.mpr hw
    let h : V ≤ c.dom i := inf_le_left
    let l := fun j => homOfLE (show V ≤ W j from inf_le_right.trans (iInf_le W j))
    let b := fun j => Y.presheaf.map (l j).op (a j)
    have hb : (fun j => og V y hv (b j)) = p :=
      funext fun j => (Y.presheaf.germ_res_apply (l j) y hv (a j)).trans (ha j)
    have he : germ Q ((c.basis h).equivFun.symm b) y hv = germ Q 0 y hv := by
      rw [st_coord c h,hb]
      exact hp.trans (map_zero (Q.presheaf.germ V y hv).hom).symm
    obtain ⟨T,ht,k,k',hk⟩ := Q.presheaf.germ_eq y hv hv _ _ he
    have hz : (fun j => Y.presheaf.map k.op (b j)) = 0 := by
      apply (c.basis (k.le.trans h)).equivFun.symm.injective
      rw [← expand_res c h k,map_zero]
      exact hk.trans (map_zero _)
    rw [← hb]
    funext j
    exact (Y.presheaf.germ_res_apply k y ht (b j)).symm.trans
      ((congrArg (Y.presheaf.germ T y ht) (congrFun hz j)).trans (map_zero _))
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨W,hw,t,ht⟩ := Q.presheaf.exists_germ_eq (x := y) z
    let V := W ⊓ c.dom i
    have hv : y ∈ V := ⟨hw,hy⟩
    let j := homOfLE (show V ≤ W from inf_le_left)
    have h : V ≤ c.dom i := inf_le_right
    let p := (c.basis h).equivFun (Q.presheaf.map j.op t)
    have e := st_coord c h y hv p
    dsimp only [p] at e
    rw [LinearEquiv.symm_apply_apply] at e
    exact ⟨_,e.symm.trans ((Q.presheaf.germ_res_apply j y hv t).trans ht)⟩
  let e := LinearEquiv.ofBijective f ⟨hin,hsurj⟩
  refine ⟨(Pi.basisFun (O y) (Fin n)).map e,?_⟩
  intro j
  rw [Module.Basis.map_apply,Pi.basisFun_apply]
  change stalkMap c i y hy (Pi.single j 1) = _
  rw [stalkMap_apply]
  simp [Pi.single_apply,ite_smul]

theorem canonical (hd : topologicalKrullDim Y = n) (hQ : IsKaehlerDifferentialSheaf π Q) :
    FixedRank.Canonical π (L c) :=
  ⟨Cartier.line _,n,Q,hd,hQ,rank c,exterior c⟩

end Exterior

namespace Growth
open R31Plane56.Powers
open MvPolynomial
variable {L : Y.Modules} {F : Type} [Field F] [Algebra K F]

theorem monomials (s : Γ(L,⊤)) (b : Fin n → Γ(L,⊤)) (t : Fin n → Γ(Y,U))
    (h : ∀ j, raw (b j) U = t j • raw s U) (d : ℕ) (m : Fin n → ℕ)
    (a : Finset (Fin n)) (hd : ∑ j ∈ a, m j ≤ d) :
    ∃ w : Γ(tp L d,⊤), raw w U = (∏ j ∈ a, t j ^ m j) • raw (power Y s d) U := by
  induction d generalizing m with
  | zero =>
    have hm (i) (hi : i ∈ a) : m i = 0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := m) (fun j _ => Nat.zero_le _) hi).trans hd)
    exact ⟨power Y s 0,by rw [Finset.prod_eq_one (fun i hi => by rw [hm i hi,pow_zero]),one_smul]⟩
  | succ d ih =>
    by_cases he : ∀ i ∈ a, m i = 0
    · exact ⟨power Y s (d+1),by
        rw [Finset.prod_eq_one (fun i hi => by rw [he i hi,pow_zero]),one_smul]⟩
    push Not at he
    obtain ⟨i,hi,hm⟩ := he
    let m' := Function.update m i (m i - 1)
    have hg (j) : m j = m' j + if i = j then 1 else 0 := by
      by_cases h' : j = i
      · subst j; simp [m',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]
      · simp [m',h',Ne.symm h']
    have hd' : ∑ j ∈ a, m' j ≤ d := by
      rw [Finset.sum_congr rfl (fun j _ => hg j),Finset.sum_add_distrib,Finset.sum_ite_eq,
        ite_eq_left hi] at hd
      exact Nat.le_of_succ_le_succ hd
    obtain ⟨w,hw⟩ := ih m' hd'
    have hp : (∏ j ∈ a, t j ^ m j) = (∏ j ∈ a, t j ^ m' j) * t i := by
      rw [Finset.prod_congr rfl (fun j _ => congrArg (t j ^ ·) (hg j))]
      simp only [pow_add,Finset.prod_mul_distrib,pow_ite,pow_one,pow_zero,Finset.prod_ite_eq,ite_eq_left hi]
    refine ⟨mul w (b i),?_⟩
    change raw (mul w (b i)) U = _ • raw (mul (power Y s d) s) U
    rw [raw_mul,raw_mul,hw,h,R31Plane56.Powers.mul_smul,hp]
    rfl

theorem read_base (π : Y ⟶ Sp K) (x : Y.pt F) (hx : x.support ∈ U)
    (he : π.pt x = Sp.pt (algebraMap K F)) (r : K) :
    R31Model59.read x.hom (all_spec x hx)
      (Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (π.appTop (Sp.global r))) =
        algebraMap K F r := by
  rw [read_res]
  have hh : x.hom ≫ π = Sp.map (algebraMap K F) := congrArg Scheme.pt.hom he
  have h : π.appTop ≫ x.hom.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom =
      (Scheme.ΓSpecIso (.of K)).hom ≫ CommRingCat.ofHom (algebraMap K F) := by
    rw [← Category.assoc,← Scheme.Hom.comp_appTop,hh]
    exact Scheme.ΓSpecIso_naturality _
  have hr := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) (Sp.global r)
  exact hr.trans (congrArg (algebraMap K F) (Sp.global.symm_apply_apply r))

def evaluate (π : Y ⟶ Sp K) (x : Y.pt F) (hx : x.support ∈ U)
    (he : π.pt x = Sp.pt (algebraMap K F)) {s : Γ(L,⊤)} (h : FreeOn s U) :
    let _mod := globals π L
    Γ(L,⊤) →ₗ[K] F :=
  let _mod := globals π L
  { toFun := fun w => R31Model59.read x.hom (all_spec x hx) (coeff h w)
    map_add' := by
      intro w w'
      rw [← map_add]
      apply congrArg (R31Model59.read _ _)
      apply (h U le_rfl).1
      dsimp only
      rw [add_smul,coeff_spec,coeff_spec,coeff_spec]
      exact map_add _ _ _
    map_smul' := by
      intro r w
      change R31Model59.read x.hom (all_spec x hx) (coeff h (π.appTop (Sp.global r) • w)) =
        r • R31Model59.read x.hom (all_spec x hx) (coeff h w)
      rw [Algebra.smul_def,← read_base π x hx he,← map_mul]
      apply congrArg (R31Model59.read _ _)
      apply (h U le_rfl).1
      dsimp only
      rw [coeff_spec,← smul_smul,coeff_spec]
      exact Scheme.Modules.map_smul _ _ _ _ }

abbrev P (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
abbrev FF (K : Type) [Field K] (n : ℕ) := FractionRing (P K n)
abbrev emb (K : Type) [Field K] (n : ℕ) := IsScalarTower.toAlgHom K (P K n) (FF K n)
def xx (K : Type) [Field K] (n : ℕ) (j : Fin n) := emb K n (X j)

theorem torus_variables (T : Torus π U n) (α : K) :
    ∃ x : Y.pt (FF K n), π.pt x = Sp.pt (algebraMap K (FF K n)) ∧
      ∃ hx : x.support ∈ U, ∀ j : Fin n,
        R31Model59.read x.hom (all_spec x hx) (T.ρ ((atom j.val).val α (n+1))) = xx K n j := by
  let z : Fin (n+1) → FF K n := Fin.snoc (xx K n) (∏ i, xx K n i)⁻¹
  have hn : (∏ i, xx K n i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro i _
    exact (map_ne_zero_iff _ (IsFractionRing.injective (P K n) (FF K n))).mpr (X_ne_zero i))
  have hz : ∏ i, z i = 1 := by
    rw [Fin.prod_univ_castSucc]
    simp only [z,Fin.snoc_castSucc,Fin.snoc_last,mul_inv_cancel₀ hn]
  obtain ⟨x,he,hx,ht⟩ := T.point z hz
  refine ⟨x,he,hx,fun j => ?_⟩
  rw [read_torus T α x hx,ht]
  simp only [atom,Poly.eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Coeff.eval,List.foldr_cons,List.foldr_nil,List.prod_cons,List.prod_nil,List.getElem?_ofFn,
    show j.val < n+1 from Nat.lt_succ_of_lt j.isLt,↓reduceDIte,Option.getD_some]
  have h : z j.castSucc = xx K n j := Fin.snoc_castSucc _ _ _
  change _ * (z j.castSucc * 1) + 0 = _
  rw [h]
  norm_num

def exponents {m : ℕ} (p : Fin n → Fin (m+1)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (p j).val)

theorem exp_inj (n m : ℕ) : Function.Injective (exponents (n := n) (m := m)) := by
  intro p q h
  have hh := Finsupp.equivFunOnFinite.symm.injective h
  exact funext fun j => Fin.ext (congrFun hh j)

theorem eval_monomial {m : ℕ} (p : Fin n → Fin (m+1)) :
    (∏ j, xx K n j ^ (p j).val) = emb K n (basisMonomials (Fin n) K (exponents p)) := by
  change _ = emb K n (monomial (exponents p) 1)
  rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  rfl

def FiniteSections (π : Y ⟶ Sp K) (L : Y.Modules) : Prop :=
  ∀ d : ℕ, let _mod := globals π (tp L d)
           Module.Finite K Γ(tp L d,⊤)

theorem lower (T : Torus π U n) (α : K) (s : Γ(L,⊤)) (b : Fin n → Γ(L,⊤))
    (hs : FreeOn s U)
    (he : ∀ j, raw (b j) U = T.ρ ((atom j.val).val α (n+1)) • raw s U)
    (hf : FiniteSections π L) (m : ℕ) :
    (m+1)^n ≤ dimensionOfSections π (tensorPow L (n*m)) := by
  rw [tp_eq]
  let d := n*m
  let t := fun j : Fin n => T.ρ ((atom j.val).val α (n+1))
  let modG := globals π (tp L d)
  have fin : Module.Finite K Γ(tp L d,⊤) := hf d
  obtain ⟨x,hx,hu,ht⟩ := torus_variables T α
  let h := power_free s hs d
  let φ : Γ(tp L d,⊤) →ₗ[K] FF K n := evaluate π x hu hx h
  have ex (p : Fin n → Fin (m+1)) :
      ∃ w : Γ(tp L d,⊤), φ w = emb K n (basisMonomials (Fin n) K (exponents p)) := by
    have hd : ∑ j, (p j).val ≤ d := by
      simpa only [d,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
        Finset.sum_le_card_nsmul Finset.univ (fun j => (p j).val) m
          (fun i _ => Nat.le_of_lt_succ (p i).isLt)
    obtain ⟨w,hw⟩ := monomials s b t he d _ _ hd
    have hw' : R31Plane56.Powers.coeff h w = ∏ j, t j ^ (p j).val := by
      apply (h U le_rfl).1
      exact (coeff_spec _ _).trans hw
    refine ⟨w,?_⟩
    change R31Model59.read x.hom (all_spec x hu) (R31Plane56.Powers.coeff h w) = _
    rw [hw',map_prod,← eval_monomial]
    exact Finset.prod_congr rfl fun j _ => by rw [map_pow,show _ = xx K n j from ht j]
  choose w hw using ex
  have hi : LinearIndependent K w := by
    apply LinearIndependent.of_comp φ
    let f := (emb K n).toLinearMap
    have hin : Function.Injective f := IsFractionRing.injective (P K n) (FF K n)
    rw [show φ ∘ w = f ∘ basisMonomials (Fin n) K ∘ exponents from funext hw]
    exact ((basisMonomials (Fin n) K).linearIndependent.comp _ (exp_inj n m)).map' f
      (LinearMap.ker_eq_bot.mpr hin)
  have hc := hi.fintype_card_le_finrank
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  exact hc

open Ordered
variable [AlgebraicGeometry.IsIntegral Y]
theorem big {T : Torus π U n} (hn : dimQ q = n) (hn' : 0 < n)
    (H : Frames.Covered (generic T α (errorPlus q)))
    (hd : topologicalKrullDim Y = n) (hf : FiniteSections π (line H).L) :
    Big π (line H).L := by
  subst n
  let ps := errorPlus q
  let i : Fin ps.length := ⟨0,by simp [ps,errorPlus]⟩
  let j : Fin (dimQ q) → Fin ps.length := fun a => ⟨a.val+1,by simp [ps,errorPlus]⟩
  have h1 : entries T α ps i = 1 := by
    change T.ρ (unitP.val α (dimQ q + 1)) = _
    simp [unitP,Poly.val,OAI.NumberTheory.Transcendence.Effective.decodePoly,Coeff.eval]
  let hunit : IsUnit (entries T α ps i) := h1.symm ▸ isUnit_one
  let A : Frames.Chart (generic T α ps) i :=
    ⟨U,generic_torus T,entries T α ps,hunit,1,by intro l;rw [Units.val_one,one_mul];rfl⟩
  let D := Frames.glueData H
  let s := Frames.sec D i
  let b := fun a => Frames.sec D (j a)
  have hs : FreeOn s U := fun V hv => Frames.on_open D i V (hv.trans (Frames.inside A))
  have he (a : Fin (dimQ q)) :
      raw (b a) U = T.ρ ((atom a.val).val α (dimQ q + 1)) • raw s U := by
    have hv : entries T α ps (j a) = T.ρ ((atom a.val).val α (dimQ q + 1)) := by
      simp [entries,j,ps,errorPlus]
    have he' : (↑hunit.unit⁻¹ : Γ(Y,U)) = 1 := by
      have h := hunit.val_inv_mul
      exact (mul_one _).symm.trans ((congrArg (fun r => (↑hunit.unit⁻¹ : Γ(Y,U)) * r) h1.symm).trans h)
    apply Subtype.ext
    funext y
    have h := Frames.coordinate H A y.val y.property (j a)
    change _ = (Y.germOs U _ _ (entries T α ps (j a)) *
      Y.germOs U _ _ (↑hunit.unit⁻¹)) * _ at h
    rw [hv,he',map_one,mul_one] at h
    exact h
  refine ⟨dimQ q,hd,(dimQ q)^(dimQ q),Filter.frequently_atTop.mpr ?_⟩
  intro m
  refine ⟨dimQ q*m,Nat.le_mul_of_pos_left _ hn',?_⟩
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ m) _).trans
    (lower T α s b hs he hf m))

end Growth

section Assembly
open LocalCalculation Ordered
open R31Roots57 R31Disc57
open R31Plane56.Divisor (og)

/-- Restrict the verified pivot quotient to its indicated h-open. Supply one
    such chart through each point, the normalized coordinate law and the literal
    boundary ideal on this chart. The ring on the left is the actual f-localization. -/
structure Standard [AlgebraicGeometry.IsIntegral Y] (T : Torus π U n) (α : K)
    (q : Request) (u : Cert) (D : Y.IdealSheafData) where
  v : Y → Pivot
  l : Y → Site
  valid (x : Y) : validSite q u (v x) (l x)
  V : Y → Y.Opens
  mem (x : Y) : x ∈ V x
  chart (x : Y) : (patch q u.1.1 (l x)).RingOn α ≃+* Γ(Y,V x)
  normalized (x : Y) : PullsBack T α q u.1.1 (v x) (mem x) (chart x)
    ((patch q u.1.1 (l x)).point α)
  reduced (x y : Y) (hy : y ∈ V x) :
    idealAt D y = Ideal.span {og (V x) y hy (chart x
      (ev α ((patch q u.1.1 (l x)).point α) (reducedP q (l x))))}

namespace Standard
variable [AlgebraicGeometry.IsIntegral Y] {T : Torus π U n} {D : Y.IdealSheafData}
  (S : Standard T α q u D)

include S in
theorem sites : Sites T α q u := fun x =>
  ⟨S.v x,S.l x,S.valid x,S.V x,S.mem x,S.chart x,S.normalized x⟩

def equations [CharZero K] (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) : Cartier.Equations D where
  U := S.V
  covers := S.mem
  a x := S.chart x (ev α ((patch q u.1.1 (S.l x)).point α) (reducedP q (S.l x)))
  ideal := S.reduced
  reg x y hy := by
    have h := fieldUnit (S.mem x) (S.chart x) (site_regular hc hu (S.valid x)).1
    apply mem_nonZeroDivisors_of_ne_zero
    intro hz
    have he := germ_injective_of_isIntegral Y y hy (hz.trans (map_zero _).symm)
    have nt : Nontrivial (Y.Os (Frames.η Y)) :=
      inferInstanceAs (Nontrivial (O (Frames.η Y)))
    apply h.ne_zero
    exact (congrArg (Frames.gr (Frames.genMem (S.mem x))) he).trans (map_zero _)

end Standard

def differentials (π : Y ⟶ Sp K) := (R31Plane56.Differential.over_field π).choose

theorem universal (π : Y ⟶ Sp K) : IsKaehlerDifferentialSheaf π (differentials π) :=
  (R31Plane56.Differential.over_field π).choose_spec

/-- What remains after taking the stated geometric prefix. There are no line
    bundles, generators or fibre data to supply. The local transition and global
    finiteness assertions concern the concrete sheaves constructed above. -/
def Remaining [CharZero K] [AlgebraicGeometry.IsIntegral Y]
    (T : Torus π U n) (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) (D : Y.IdealSheafData) :=
  ∃ S : Standard T α q u D,
    let h := covers hc hu S.sites
    let B := Cartier.atlas (S.equations hc hu)
    let C := Cartier.candidate B (Frames.glueData h.1) (Frames.glueData h.2.1)
    topologicalKrullDim Y = n ∧
    Nonempty (Exterior.Charts (differentials π) C n) ∧
    Growth.FiniteSections π (line h.2.2).L

def Geometry [CharZero K] (r : ℕ) (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) : Prop :=
  let s := u.1.1
  ∃ (Y : Scheme.{0}) (π : Y ⟶ Sp K) (U : Y.Opens) (T : Torus π U (r+2))
    (e : ProjectiveEmbedding π) (ρ : Y ⟶ PSpace (Fin (r+3)))
    (hn : dimQ q = r+2) (he : e.n = widthQ q s),
    let D := R31Realize58.boundary (T.patch.outside α (graphWord r q.2.2.2.1.1))
    IsProper π ∧ Smooth π ∧ ∃ _hi : AlgebraicGeometry.IsIntegral Y,
    (∀ x, ∃ (Z : Scheme.{0}) (p : Z ⟶ Y), Etale p ∧
      ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)) ∧
    Incidence q s α U (project s e ρ hn he) ∧ RatioData T α e (embedP q s) ∧
    Remaining T hc hu D

theorem global [CharZero K] (hc : Isolates (fieldQ q) (σ α))
    (hu : R31Recipes58.verify q u = true) (h : Geometry r hc hu) :
    GlobalData α r q u.1.1 := by
  obtain ⟨Y,π,U,T,e,ρ,hn,he,hp,hs,hi,hnc,hinc,hr,S,hd,⟨c⟩,hf⟩ := h
  let hcov := covers hc hu S.sites
  let B := Cartier.atlas (S.equations hc hu)
  let C := Cartier.candidate B (Frames.glueData hcov.1) (Frames.glueData hcov.2.1)
  have hgen := generators hc hu S.sites hn (by omega)
  exact ⟨Y,π,U,T,e,ρ,Cartier.bundle C,Cartier.bundle B,line hcov.1,line hcov.2.1,
    line hcov.2.2,hn,he,hp,hs,hi,hnc,Exterior.canonical c hd (universal π),
    Cartier.boundary_line _,Cartier.twist B _ _,Growth.big hn (by omega) hcov.2.2 hd hf,
    hinc,hr,hgen⟩

/-- Keep the ordered words, the same uniform coordinate field and all three frames. -/
theorem projectOutput (h : Output α r q u.1.1) :
    ∃ M : Model α r q.2.2.2.1.1, R31Packet59.Frames q u M := by
  obtain ⟨M,hw,_,_,_,hc,ha,hb,hd⟩ := h
  exact ⟨M,hw,hc,ha,hb,hd⟩

/-- The only unapplied geometric producer, at exactly the original binders. -/
def Producers : Prop :=
  ∀ f : Solver, Partrec f → Positive f →
  ∀ t, R31Roots57.Path f (serve service) discriminant t →
  ∀ a ∈ openState (install (payload t)), alone a.1.2.1 = false →
  ∀ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (α : K) (z : ℂ)
    (c : FieldCode) (o : List Fr) (n : ℕ) (ambient : Fin n → Kˣ)
    (V : ℕ → AbsoluteValue K ℝ) (v : AbsoluteValue K ℝ)
    (p : ℕ → Polynomial K) (b : ℕ → K) (G : Subgroup Kˣ) (r : ℕ) (g : Fin r → Kˣ),
    Fixed σ α z c o ambient V v → Local σ z c o ambient V v a.1 a.2 p b G g →
    ∀ u, ∀ hu : R31Recipes58.verify (ask a) u = true,
      AffineResult α (ask a) u → ∀ hc : Isolates (fieldQ (ask a)) (σ α), Geometry r hc hu

theorem builders (produce : Producers) : R31Packet59.Builders := by
  intro f hrec hpos t ht a ha hn K hK hN σ α z c o n ambient V v p b G r g hf hx u hu
  have hc : Isolates (fieldQ (ask a)) (σ α) := by
    change Isolates a.2.1 (σ α)
    rw [hx.1,hf.1.2.1];exact hf.1.1
  obtain ⟨hA,applyModel⟩ := R31Model59.application f t ht a ha hn K hK hN σ α z c o n
    ambient V v p b G r g hf hx u hu
  have H := produce f hrec hpos t ht a ha hn K hK hN σ α z c o n ambient V v p b G r g
    hf hx u hu hA hc
  exact projectOutput (q := ask a) (u := u) (applyModel (global hc hu H))

theorem persistent (resolve : R31Atlas59.Resolution) (produce : Producers)
    (hs : solveSpec) : Row31.PersistentLast :=
  R31Packet59.persistent (R31Atlas59.hc resolve) (builders produce) hs

theorem strict (resolve : R31Atlas59.Resolution) (produce : Producers) (hs : solveSpec) :
    ∃ B : Datum → ℕ, Computable B ∧
      ∀ d, live d = true → ∀ m, B d < m → test d (B d,m) = false :=
  persistent resolve produce hs

theorem application (resolve : R31Atlas59.Resolution) (produce : Producers) :
    solveSpec → SkolemPositivity.Statement :=
  R31Packet59.consumer (R31Atlas59.hc resolve) (builders produce)

end Assembly

namespace Conormal

/-- For x = Yj / Y₀, the row for the pulled coordinate in logarithmic
    differentials has the two factors Y₀ and Yj, in this order. -/
theorem log_row {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (d : A →+ M) (leibniz : ∀ x y, d (x*y) = x • d y + y • d x)
    (Y₀ Yj x : A) (ω : M) (hy : Yj = Y₀ * x) (hω : d x = x • ω) :
    Y₀ • d Yj - Yj • d Y₀ = (Y₀ * Yj) • ω := by
  rw [hy,leibniz,hω,smul_add,smul_smul,smul_smul,smul_smul,add_sub_cancel_right,mul_assoc]

/-- Literal comparison of the checked division with the determinant wedge
    after clearing all denominators. No hypothesis of a nonempty site is
    required for the cleared equation. -/
theorem cleared {v : Pivot} {l : Site} {M : Type} [AddCommGroup M] [Module R M]
    (hc : Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) (z : ℕ → R)
    (hz : ∀ p ∈ siteI q u.1.1 v l, ev α z p = 0)
    (hd : ev α z (divisorP q v) * z (widthQ q u.1.1+1) = 1)
    (b : Module.Basis (Fin (dimQ q)) R M) (ω τ : Fin (dimQ q) → M)
    (Yj : Fin (dimQ q) → R) (g : R)
    (ht : ∏ j, Yj j = ev α z (prodP (fieldQ q) (tailY q v)))
    (hτ : ∀ j, τ j = (ev α z (y0 q v) * Yj j) • ω j)
    (hdet : b.det τ * ev α z (frameJ q u.1.1 l) = ev α z (pullJ q u.1.1 v l))
    (hG : ev α z (graphHom q v) = ev α z (y0 q v) ^ degreeP (graphP q) * g)
    {i : ℕ} (hi : i < (positives q u.1.1).length) :
    let s := u.1.1
    let y := R31Model59.row α z (back q s v)
    let Uₖ := R31Model59.row α y (embedP q s) (slot q v)
    let F := ev α z (frameJ q s l) * ev α z (y0 q v) ^ dimQ q *
      (∏ j, Yj j) * ev α z (graphHom q v)
    F * ((ev α z (reducedP q l) * b.det ω) * R31Model59.row α y (positives q s) i) =
      F * (g * Uₖ ^ s.2.2 * R31Model59.row α z l.2.2 i) := by
  intro s y Uₖ F
  have h := logarithmic b ω τ _ Yj _ _ (ev α z (reducedP q l)) _ g _ hτ hdet hG
  have he := division hc hu hl z hz hd hi
  obtain ⟨_,hp,_⟩ := LocalCalculation.generic_pivot hc hu hl hz hd
  have hl' : ev α z (factorLeft q s v l) =
      ev α z (reducedP q l) * ev α z (pullJ q s v l) * ev α z (y0 q v) ^ degreeP (graphP q) := by
    simp only [factorLeft,ev_prod hc,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      ev_power hc,mul_one,mul_assoc]
  have hr' : ev α z (factorRight q s v l) = F * Uₖ ^ s.2.2 := by
    unfold F Uₖ y
    rw [ht]
    simp only [s,factorRight,ev_prod hc,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      ev_power hc,hp,mul_one,mul_assoc]
  rw [show ev α z (factorLeft q u.1.1 v l) = _ from hl',
    show ev α z (factorRight q u.1.1 v l) = _ from hr'] at he
  rw [← mul_assoc,mul_comm F,show ev α z (reducedP q l) * b.det ω * F = _ from h,
    mul_right_comm,he]
  ring

end Conormal

section Controls

theorem halfRoot :
    let a := (1:ℚ)/2
    2*a - 1 = 0 ∧ ¬ IsIntegral ℤ a ∧ ¬ IsIntegral ℤ (2*a^5) ∧
      IsIntegral ℤ ((2:ℚ)^(4+1)*a^5) := by
  intro a
  simp only [a,IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)]
  refine ⟨by norm_num,?_,?_,⟨1,by norm_num⟩⟩
  · rintro ⟨z,hz⟩
    have h : 2*z = (1:ℤ) := by
      have he : 2*(z:ℚ) = 1 := by change (z:ℚ) = 1/2 at hz; rw [hz]; norm_num
      exact_mod_cast he
    omega
  · rintro ⟨z,hz⟩
    have h : 16*z = (1:ℤ) := by
      have he : 16*(z:ℚ) = 1 := by change (z:ℚ) = 2*(1/2)^5 at hz; rw [hz]; norm_num
      exact_mod_cast he
    omega

theorem sign (a b : ℚ) (h : a = b) (ha : a ≠ 0) :
    -a = -b ∧ -a ≠ b ∧ a ≠ -b := by
  subst b
  exact ⟨rfl,fun e => ha (by linarith),fun e => ha (by linarith)⟩

theorem duplicated {m : ℕ} (i j : Fin m) (hne : i ≠ j) (w : Fin m → Poly)
    (h : w i = w j) :
    i.val ≠ j.val ∧ (List.ofFn w)[i.val]? = (List.ofFn w)[j.val]? := by
  refine ⟨fun he => hne (Fin.ext he),?_⟩
  simpa only [List.getElem?_ofFn,Fin.isLt,↓reduceDIte] using congrArg some h

end Controls
end R31Lines60
