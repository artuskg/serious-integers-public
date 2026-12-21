import R31Lines60

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 6000
open OAI.NumberTheory.EffectiveVojta.Solvers
open R31Lines60

noncomputable section
namespace R31Lines60.LocalLog
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Frames
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
variable {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] {Q : Y.Modules}
  {D : Y.IdealSheafData} {p m n : ℕ} {F : Fin p → Y.Os (η Y)} {G : Fin m → Y.Os (η Y)}
  {P : Covered F} {N : Covered G} {E : Cartier.Equations D}

abbrev target (P : Covered F) (N : Covered G) (E : Cartier.Equations D) :=
  Cartier.candidate (Cartier.atlas E) (glueData P) (glueData N)

/-- One local calculation per point. No scales in the candidate, double
    intersections, cocycles or transition determinants are given. The two
    charts are normalized by their own site coefficients, so their generic
    factors are c = E det(ω)/(g U^e) and d = 1/U^e, respectively. -/
structure Sites (Q : Y.Modules) (P : Covered F) (N : Covered G)
    (E : Cartier.Equations D) (n : ℕ) where
  dom : Y → Y.Opens
  mem (i : Y) : i ∈ dom i
  pos (i : Y) : Frames.Chart F (index P i)
  neg (i : Y) : Frames.Chart G (index N i)
  hP (i : Y) : dom i ≤ (pos i).U
  hN (i : Y) : dom i ≤ (neg i).U
  hB (i : Y) : dom i ≤ E.U i
  basis {V : Y.Opens} {i : Y} : V ≤ dom i → Module.Basis (Fin n) Γ(Y,V) Γ(Q,V)
  res {V W : Y.Opens} {i : Y} (h : V ≤ dom i) (k : W ⟶ V) (j : Fin n) :
    Q.presheaf.map k.op (basis h j) = basis (k.le.trans h) j
  tor : Y.Opens
  dense : η Y ∈ tor
  omega : Fin n → Γ(Q,tor)
  g : (Y.Os (η Y))ˣ
  local_eq {V : Y.Opens} {i : Y} (h : V ≤ dom i) (w : V ≤ tor) (hv : η Y ∈ V) :
    gr (hB i (h hv)) (E.a i) *
      gr hv ((basis h).det (fun j => Q.presheaf.map (homOfLE w).op (omega j))) *
      (neg i).c.val = g.val * (pos i).c.val

variable (s : Sites Q P N E n)

theorem sub (i : Y) : s.dom i ≤ (target P N E).U i :=
  fun _ h => ⟨⟨inside (s.pos i) (s.hP i h),inside (s.neg i) (s.hN i h)⟩,s.hB i h⟩

def scale (i : Y) : (Γ(Y,s.dom i))ˣ :=
  ((s.neg i).unit.map (Y.presheaf.map (homOfLE (s.hN i)).op).hom).unit *
    ((s.pos i).unit.map (Y.presheaf.map (homOfLE (s.hP i)).op).hom).unit⁻¹

theorem valAt {a : ℕ} {f : Fin a → Y.Os (η Y)} (H : Covered f) (j : Fin a) :
    vals H j (η Y) = (atPoint H (η Y)).c.val * f j :=
  (atPoint H (η Y)).eqn j

theorem scale_eq (i : Y) (hi : η Y ∈ s.dom i) :
    gr hi (scale s i).val * ((s.pos i).c.val * F (index P i)) =
      (s.neg i).c.val * G (index N i) := by
  rw [← (s.pos i).eqn,← (s.neg i).eqn]
  have a := (s.pos i).unit.map (Y.presheaf.map (homOfLE (s.hP i)).op).hom
  have b := (s.neg i).unit.map (Y.presheaf.map (homOfLE (s.hN i)).op).hom
  have h : (scale s i).val * a.unit.val = b.unit.val := by
    change (b.unit.val * ↑a.unit⁻¹) * a.unit.val = _
    rw [mul_assoc,Units.inv_mul,mul_one]
  have hr := congrArg (gr hi) h
  rw [map_mul] at hr

  have ha : gr hi a.unit.val = gr (s.pos i).ne ((s.pos i).a (index P i)) :=
    Y.presheaf.germ_res_apply (homOfLE (s.hP i)) _ hi _
  have hb : gr hi b.unit.val = gr (s.neg i).ne ((s.neg i).a (index N i)) :=
    Y.presheaf.germ_res_apply (homOfLE (s.hN i)) _ hi _
  rwa [ha,hb] at hr

theorem calc_scale {A : Type} [CommRing A] (a f b z t e l g p₀ n₀ c d : A)
    (hc : IsUnit c) (ha : a * (c * f) = d * b) (hz : z * (n₀ * b) = 1)
    (hl : e * t * l * d = g * c) :
    (l * (a * ((p₀ * f * z) * t))) * (e * n₀) = p₀ * g := by
  apply hc.mul_right_cancel
  calc
    _ = p₀ * z * n₀ * (e * t * l) * (a * (c * f)) := by ring
    _ = p₀ * (e * t * l * d) * (z * (n₀ * b)) := by rw [ha];ring
    _ = _ := by rw [hl,hz];ring

def frame (i : Y) : Y.Os (η Y) :=
  gr (genMem (s.mem i)) (scale s i).val * (target P N E).s i (η Y)

theorem product {V : Y.Opens} {i : Y} (h : V ≤ s.dom i) (w : V ≤ s.tor) (hv : η Y ∈ V) :
    let a := fun j => Q.presheaf.map (homOfLE w).op (s.omega j)
    (gr hv ((s.basis h).det a) * frame s i) *
      (Cartier.coeff E (η Y) * (atPoint N (η Y)).c.val) = (atPoint P (η Y)).c.val * s.g.val := by
  intro a
  have hb := inverse N (index N i) _ (inside (s.neg i) (s.hN i (h hv)))
  rw [valAt] at hb
  have he := s.local_eq h w hv
  rw [← Cartier.trans_eq E i _ (s.hB i (h hv))] at he
  change (gr hv ((s.basis h).det a) * (gr (h hv) (scale s i).val *
    ((vals P (index P i) (η Y) * invs N (index N i) (η Y)) *
    ↑(Cartier.transition E i (η Y))))) * _ = _
  rw [valAt]
  exact calc_scale _ _ _ _ _ _ _ _ _ _ _ _ (s.pos i).c.isUnit (scale_eq s i (h hv)) hb he

variable (c : Sites Q P N E n)
abbrev DX (_c : Sites Q P N E n) (V : Y.Opens) := ↑Γ(Q,V)
abbrev OX (_c : Sites Q P N E n) (V : Y.Opens) := ↑Γ(Y,V)
abbrev xform {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) := ⇑(c.basis h)
abbrev det {V : Y.Opens} {i : Y} (h : V ≤ c.dom i) := (c.basis h).det
abbrev rst (_c : Sites Q P N E n) {M : Y.Modules} {V W : Y.Opens} (k : W ⟶ V)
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

theorem orient_cancel {A : Type} [CommRing A] {a b x y u t v : A} (hv : IsUnit v)
    (h : (a * x) * u = v) (k : (b * y) * u = v) (e : b = a * t) : x = t * y := by
  have hu := IsUnit.mul_iff.mp (h.symm ▸ hv : IsUnit (a * x * u))
  apply (IsUnit.mul_iff.mp hu.1).1.mul_left_cancel
  apply hu.2.mul_right_cancel
  rw [h,← k,e,mul_assoc a t y]

def charts : Exterior.Charts Q (target P N E) n where
  dom := s.dom
  mem := s.mem
  sub := sub s
  basis := s.basis
  res := s.res
  scale := scale s
  orientation := by
    intro V i j hi hj h
    let W := V ⊓ s.tor
    let k := homOfLE (show W ≤ V from inf_le_left)
    have ht : W ≤ s.tor := inf_le_right
    have hw : η Y ∈ W := ⟨h,s.dense⟩
    let a := fun l => Q.presheaf.map (homOfLE ht).op (s.omega l)
    apply orient_cancel ((atPoint P (η Y)).c.isUnit.mul s.g.isUnit)
      (product s (k.le.trans hi) ht hw) (product s (k.le.trans hj) ht hw)
    have he := top_rule s (k.le.trans hi) (det s (k.le.trans hj)) a
    have hd : gr h ((s.basis hj).det (s.basis hi)) =
        gr hw ((s.basis (k.le.trans hj)).det (s.basis (k.le.trans hi))) := by
      have e := det_res s hj k (s.basis hi)
      rw [show rst s (M := Q) k (s.basis hi) = (s.basis (k.le.trans hi) : Fin n → _) from
        funext (s.res hi k)] at e
      exact (Y.presheaf.germ_res_apply k _ hw _).symm.trans (congrArg (gr hw) e)
    rw [hd]
    exact (congrArg (gr hw) he).trans (map_mul (gr hw) _ _)

end R31Lines60.LocalLog
end

namespace R31Lines60.LocalLog
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open R31Expand56 R31Query57
open R31Graph57 (Torus)
open R31Recipes58 R31Model59 Conormal

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {α : K} {σ : K →+* ℂ} {q : R31Query57.Request} {u : Cert}
  {Y : Scheme.{0}} {π : Y ⟶ Sp K} {U : Y.Opens} {n : ℕ}

/-- A single generating position suffices to pay the local equation.
    p is the ambient cotangent map after passage to the generic point. -/
theorem from_rows {v : Pivot} {l : Site} {M : Type} [AddCommGroup M] [Module R M]
    (hc : R31Expand56.Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (hl : validSite q u v l) (z : ℕ → R)
    (hz : ∀ p ∈ siteI q u.1.1 v l, ev α z p = 0)
    (hd : ev α z (divisorP q v) * z (widthQ q u.1.1+1) = 1)
    (he : IsUnit (ev α z (reducedP q l)))
    (b : Module.Basis (Fin (dimQ q)) R M) (ω : Fin (dimQ q) → M)
    (p : ((Fin l.1.2.length ⊕ Fin (dimQ q)) → R) →ₗ[R] M)
    (Yj : Fin (dimQ q) → R) (g c d : R)
    (ht : ∏ j, Yj j = ev α z (prodP (fieldQ q) (tailY q v)))
    (hG : ev α z (graphHom q v) = ev α z (y0 q v) ^ degreeP (graphP q) * g)
    {i : ℕ} (hi : i < (positives q u.1.1).length) :
    let s := u.1.1
    let y := R31Model59.row α z (back q s v)
    let Uₖ := R31Model59.row α y (embedP q s) (slot q v)
    let B := array α z q l (frameRows q s l)
    let A := array α z q l (pullRows q s v l)
    let a := R31Model59.row α z l.2.2 i
    (∀ k, p (B (Sum.inl k)) = 0) → (∀ j, p (B (Sum.inr j)) = b j) →
    (∀ j, p (A (Sum.inr j)) = (ev α z (y0 q v) * Yj j) • ω j) →
    IsUnit a → a = c * R31Model59.row α y (positives q s) i → d * Uₖ ^ s.2.2 = 1 →
      ev α z (reducedP q l) * b.det ω * d = g * c := by
  intro s y Uₖ B A a hf hw hτ ha hp hn
  have hu' := LocalCalculation.factors hc hu hl hz hd he
  obtain ⟨_,hpiv,_⟩ := LocalCalculation.generic_pivot hc hu hl hz hd
  have htt := ht
  rw [ev_prod hc] at htt
  simp only [factorRight,ev_prod hc,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    ev_power hc,hpiv,mul_one,← htt,← mul_assoc] at hu'
  have hdet := Conormal.pull hc hu hl z hz p b hf hw
  have ha' := IsUnit.mul_iff.mp (hp ▸ ha : IsUnit (c * R31Model59.row α y (positives q s) i))
  have h := Conormal.cleared hc hu hl z hz hd b ω _ Yj g ht hτ hdet hG hi
  have hh := (IsUnit.mul_iff.mp hu').1.mul_left_cancel h
  change _ = g * Uₖ ^ s.2.2 * a at hh
  rw [hp,← mul_assoc] at hh
  rw [ha'.2.mul_right_cancel hh]
  calc
    _ = g * c * (d * Uₖ ^ s.2.2) := by ring
    _ = _ := by rw [hn,mul_one]

theorem sufficient [CharZero K] [AlgebraicGeometry.IsIntegral Y]
    {T : Torus π U n} {D : Y.IdealSheafData}
    (hc : R31Expand56.Isolates (fieldQ q) (σ α)) (hu : R31Recipes58.verify q u = true)
    (S : Standard T α q u D) (hd : topologicalKrullDim Y = n) :
    let h := LocalCalculation.covers hc hu S.sites
    Sites (differentials π) h.1 h.2.1 (S.equations hc hu) n →
      Growth.FiniteSections π (Ordered.line h.2.2).L → Remaining T hc hu D := by
  intro _ s hf
  exact ⟨S,hd,⟨charts s⟩,hf⟩

end R31Lines60.LocalLog

namespace R31Application60

theorem endpoint (resolve : R31Atlas59.Resolution) (produce : Producers) :
    solveSpec → SkolemPositivity.Statement :=
  R31Packet59.consumer (R31Atlas59.hc resolve) (builders produce)

set_option pp.universes true
set_option pp.proofs true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
#check Frozen.satisfier
#check Frozen.boundary
#check Frozen.excluded
#check R31Packet59.live_control
#check R31Packet59.zero_twist
#check R31Model59.application
#check R31Lines60.global
#check R31Lines60.projectOutput
#check R31Lines60.builders
#check R31Packet59.consumer
#check (fun (resolve : R31Atlas59.Resolution) (produce : Producers) =>
  R31Packet59.consumer (R31Atlas59.hc resolve) (builders produce) :
    R31Atlas59.Resolution → Producers → solveSpec → SkolemPositivity.Statement)
#check R31Application60.endpoint
#print R31Atlas59.Resolution
#print R31Lines60.Standard
#print R31Lines60.LocalCalculation.PullsBack
#print R31Lines60.Exterior.Charts
#print R31Lines60.LocalLog.Sites
#check R31Lines60.LocalLog.from_rows
#check R31Lines60.LocalLog.sufficient
#print R31Lines60.Growth.FiniteSections
#print R31Lines60.Remaining
#print R31Lines60.Geometry
#print R31Lines60.Producers
#print R31Lines60.global
#print R31Lines60.projectOutput
#print R31Lines60.builders
#print R31Packet59.Builders
#print R31Packet59.Frames
#print R31Packet59.invoiced
#print R31Packet59.supply
#print R31Packet59.normalized
#print R31Packet59.persistent
#print R31Lines60.persistent
#print Row31.PersistentLast
#print R31Lines60.strict
#print Frozen.direct
#print R31Packet59.consumer
#print R31Lines60.application
#print OAI.NumberTheory.EffectiveVojta.Solvers.solveSpec
#print SkolemPositivity.Statement
#print R31Application60.endpoint
#print axioms R31Lines60.Frames.read_chart
#print axioms R31Lines60.LocalCalculation.positive_scale
#print axioms R31Lines60.LocalCalculation.generators
#print axioms R31Lines60.Conormal.split
#print axioms R31Lines60.Conormal.differential
#print axioms R31Lines60.Conormal.pull
#print axioms R31Lines60.Conormal.cleared
#print axioms R31Lines60.Cartier.boundary_line
#print axioms R31Lines60.Cartier.twist
#print axioms R31Lines60.Exterior.canonical
#print axioms R31Lines60.LocalLog.from_rows
#print axioms R31Lines60.LocalLog.charts
#print axioms R31Lines60.LocalLog.sufficient
#print axioms R31Lines60.Growth.big
#print axioms Frozen.satisfier
#print axioms Frozen.boundary
#print axioms Frozen.excluded
#print axioms R31Packet59.live_control
#print axioms R31Packet59.zero_twist
#print axioms R31Lines60.duplicated
#print axioms R31Lines60.halfRoot
#print axioms R31Lines60.sign
#print axioms R31Lines60.global
#print axioms R31Lines60.builders
#print axioms R31Lines60.strict
#print axioms R31Lines60.application
#print axioms R31Application60.endpoint
end R31Application60
