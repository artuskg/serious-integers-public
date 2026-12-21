import R27Canonical64
import R27EndCharts64

/-! Tensor -/

noncomputable section
namespace R27Line65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

open R27Canonical64.Forms
variable {S : Scheme.{0}} (M : S.Modules) {U V W : S.Opens}

abbrev cutM (h : V ≤ U) (s : Γ(M,U)) : Γ(M,V) :=
  M.presheaf.map (homOfLE h).op s

theorem gcut (h : V ≤ U) (x : S) (hx : x ∈ V) (s : Γ(M,U)) :
    germ M (cutM M h s) x hx = germ M s x (h hx) :=
  M.presheaf.germ_res_apply (homOfLE h) x hx s

theorem gsmul (x : S) (hx : x ∈ V) (a : Γ(S,V)) (s : Γ(M,V)) :
    germ M (a • s) x hx = atO V x hx a • germ M s x hx :=
  M.val.germ_smul (R := S.presheaf) x V hx a s

theorem near (x : S) (hx : x ∈ W) (z : stalk M x) :
    ∃ U : S.Opens, U ≤ W ∧ ∃ h : x ∈ U, ∃ s : Γ(M,U), germ M s x h = z := by
  obtain ⟨V,hv,t,rfl⟩ := M.presheaf.exists_germ_eq (x := x) z
  exact ⟨V ⊓ W,inf_le_right,⟨hv,hx⟩,cutM M inf_le_left t,gcut M _ _ _ _⟩

/-- A compatible formula on a neighbourhood basis induces a linear stalk map. -/
theorem induce (x : S) (hx : x ∈ W) {N : Type} [AddCommGroup N] [Module (O x) N]
    (v : ∀ U : S.Opens, U ≤ W → x ∈ U → Γ(M,U) → N)
    (nat : ∀ {U V : S.Opens} (i : V ≤ U) (k : U ≤ W) (h : x ∈ V) (s : Γ(M,U)),
      v V (i.trans k) h (cutM M i s) = v U k (i h) s)
    (add : ∀ U k h (s t : Γ(M,U)), v U k h (s+t) = v U k h s + v U k h t)
    (mul : ∀ U k h (a : Γ(S,U)) (s : Γ(M,U)), v U k h (a • s) = atO U x h a • v U k h s) :
    ∃ g : stalk M x →ₗ[O x] N, ∀ U k h (s : Γ(M,U)), g (germ M s x h) = v U k h s := by
  have aux (z : stalk M x) : ∃ w : N, ∀ U k h (s : Γ(M,U)), germ M s x h = z → w = v U k h s := by
    obtain ⟨V,l,p,t,rfl⟩ := near M x hx z
    refine ⟨v V l p t,fun U k h s eq => ?_⟩
    obtain ⟨T,hT,i,j,e⟩ := M.presheaf.germ_eq x h p s t eq
    exact (nat j.le l hT t).symm.trans
      ((congrArg (v T (i.le.trans k) hT) e.symm).trans (nat i.le k hT s))
  choose g hg using aux
  have rule (U : S.Opens) (k : U ≤ W) (h : x ∈ U) (s : Γ(M,U)) :
      g (germ M s x h) = v U k h s := hg _ U k h s rfl
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ },rule⟩
  · intro a b
    obtain ⟨U,k,h,s,rfl⟩ := near M x hx a
    obtain ⟨V,i,p,t,rfl⟩ := near M x h b
    have eq : germ M (cutM M i s + t) x p = germ M s x h + germ M t x p :=
      (map_add (M.presheaf.germ V x p).hom _ _).trans (congrArg (· + _) (gcut M i x p s))
    rw [← eq,rule V (i.trans k),add,nat,rule U k,rule V (i.trans k)]
  · intro a b
    obtain ⟨T,p,c,rfl⟩ := S.presheaf.exists_germ_eq (x := x) a
    obtain ⟨V,i,h,t,rfl⟩ := near M x (show x ∈ T ⊓ W from ⟨p,hx⟩) b
    let k : V ≤ W := i.trans inf_le_right
    let j : V ≤ T := i.trans inf_le_left
    change g (atO T x p c • germ M t x h) = atO T x p c • g (germ M t x h)
    rw [← at_res j x h,← gsmul,rule V k,mul,rule V k]

theorem coord (L : S.Modules) (e : SheafOfModules.unit _ ≅ SheafOfModules.over L W)
    (x : S) (hx : x ∈ W) :
    ∃ b : stalk L x ≃ₗ[O x] O x, b (germ L (Frames.frame L W e) x hx) = 1 := by
  let z := germ L (Frames.frame L W e) x hx
  let b := basisOf z (Frames.generator L W e x hx) (Frames.independent L W e x hx)
  exact ⟨b,b.symm.injective ((b.symm_apply_apply z).trans (one_smul (O x) z).symm)⟩

theorem atUnit (x : S) :
    let L : S.Modules := SheafOfModules.unit S.ringCatSheaf
    ∃ b : stalk L x ≃ₗ[O x] O x, ∀ U (h : x ∈ U), b (germ L (1 : Γ(S,U)) x h) = 1 := by
  intro L
  let e : SheafOfModules.unit _ ≅ SheafOfModules.over L ⊤ := Iso.refl _
  obtain ⟨b,hb⟩ := coord L e x trivial
  refine ⟨b,fun U h => ?_⟩
  have eq : cutM L (show U ≤ ⊤ from le_top) (Frames.frame L ⊤ e) = (1 : Γ(S,U)) :=
    map_one (S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
  exact (congrArg b ((congrArg (fun a => germ L a x h) eq.symm).trans (gcut L _ x h _))).trans hb

section Column
variable (L : S.Modules) (e : SheafOfModules.unit _ ≅ SheafOfModules.over L W)
abbrev rawPair := PresheafOfModulesOfCommRing.Monoidal.tensorObj
  (R := S.presheaf) (presheaf M) (presheaf L)
abbrev column (k : U ≤ W) (s : Γ(M,U)) : Sec (rawPair M L) U :=
  s ⊗ₜ[Γ(S,U)] Frames.times L W e k 1

theorem colRes (i : V ≤ U) (k : U ≤ W) (s : Γ(M,U)) :
    R27Canonical64.Forms.res (rawPair M L) i (column M L e k s) =
      column M L e (i.trans k) (cutM M i s) := by
  have a := Frames.res L W e i k 1
  rw [map_one] at a
  exact (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (R := S.presheaf)
    (M₁ := presheaf M) (M₂ := presheaf L) (homOfLE i).op _ _).trans
      (congrArg (fun t => cutM M i s ⊗ₜ[Γ(S,V)] t) a.symm)

theorem colBij (k : U ≤ W) : Function.Bijective (column M L e k) := by
  let b := LinearEquiv.ofBijective _ (Frames.bij L W e k)
  let a := (TensorProduct.rid Γ(S,U) Γ(M,U)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl _ _) b)
  have eq : column M L e k = ⇑a := by
    funext s
    dsimp only [a]
    rw [LinearEquiv.trans_apply,TensorProduct.rid_symm_apply,TensorProduct.congr_tmul]
    rfl
  rw [eq]
  exact a.bijective

abbrev put (k : U ≤ W) (s : Γ(M,U)) : Γ(tensor M L,U) :=
  embed (rawPair M L) U (column M L e k s)

theorem putRes (i : V ≤ U) (k : U ≤ W) (s : Γ(M,U)) :
    cutM (tensor M L) i (put M L e k s) = put M L e (i.trans k) (cutM M i s) :=
  (embedRes (rawPair M L) i _).trans (congrArg (embed _ V) (colRes M L e i k s))

theorem putInj (k : U ≤ W) : Function.Injective (put M L e k) := by
  intro s t eq
  apply germ_ext M
  intro x hx
  obtain ⟨V,i,h,a⟩ := locallyEqual (rawPair M L) _ _ eq x hx
  rw [colRes,colRes] at a
  have b := (colBij M L e (i.trans k)).injective a
  exact (gcut M i x h s).symm.trans ((congrArg (fun u => germ M u x h) b).trans (gcut M i x h t))

theorem putStalk (x : S) (hx : x ∈ W) :
    ∃ d : stalk M x ≃ₗ[O x] stalk (tensor M L) x, ∀ U (k : U ≤ W) (h : x ∈ U) (s : Γ(M,U)),
      d (germ M s x h) = germ (tensor M L) (put M L e k s) x h := by
  let P := tensor M L
  let v := fun U (k : U ≤ W) (h : x ∈ U) (s : Γ(M,U)) => germ P (put M L e k s) x h
  have nat {U V : S.Opens} (i : V ≤ U) (k : U ≤ W) (h : x ∈ V) (s : Γ(M,U)) :
      v V (i.trans k) h (cutM M i s) = v U k (i h) s :=
    (congrArg (fun z => germ P z x h) (putRes M L e i k s).symm).trans (gcut P i x h _)
  have add (U : S.Opens) (k : U ≤ W) (h : x ∈ U) (s t : Γ(M,U)) :
      v U k h (s+t) = v U k h s + v U k h t := by
    have eq : put M L e k (s+t) = put M L e k s + put M L e k t :=
      (congrArg (embed (rawPair M L) U) (TensorProduct.add_tmul _ _ _)).trans (map_add _ _ _)
    exact (congrArg (fun z => germ P z x h) eq).trans (map_add (P.presheaf.germ U x h).hom _ _)
  have mul (U : S.Opens) (k : U ≤ W) (h : x ∈ U) (a : Γ(S,U)) (s : Γ(M,U)) :
      v U k h (a • s) = atO U x h a • v U k h s := by
    have eq : put M L e k (a • s) = a • put M L e k s :=
      (congrArg (embed (rawPair M L) U) (TensorProduct.smul_tmul' (R := Γ(S,U)) a s (Frames.times L W e k 1)).symm).trans
        (map_smul (embed (rawPair M L) U) a (column M L e k s))
    exact (congrArg (fun z => germ P z x h) eq).trans (gsmul P x h a _)
  obtain ⟨d,hd⟩ := induce M x hx v nat add mul
  suffices bij : Function.Bijective d from ⟨LinearEquiv.ofBijective d bij,hd⟩
  constructor
  · intro a b eq
    obtain ⟨U,k,h,s,rfl⟩ := near M x hx a
    obtain ⟨V,l,p,t,rfl⟩ := near M x hx b
    rw [hd U k,hd V l] at eq
    obtain ⟨T,q,i,j,g⟩ := P.presheaf.germ_eq x h p (put M L e k s) (put M L e l t) eq
    have cut := (putRes M L e i.le k s).symm.trans (g.trans (putRes M L e j.le l t))
    have a := (putInj M L e (i.le.trans k)) cut
    exact (gcut M i.le x q s).symm.trans
      ((congrArg (fun z => germ M z x q) a).trans (gcut M j.le x q t))
  intro a
  obtain ⟨U,k,h,s,rfl⟩ := near P x hx a
  obtain ⟨V,i,p,z,hz⟩ := locallyLift (rawPair M L) s x h
  obtain ⟨t,rfl⟩ := (colBij M L e (i.trans k)).surjective z
  refine ⟨germ M t x p,(hd V (i.trans k) p t).trans ?_⟩
  exact (congrArg (fun w => germ P w x p) hz).trans (gcut P i x p s)

theorem restrictPair (i : V ≤ U) (s : Γ(M,U)) (t : Γ(L,U)) :
    cutM (tensor M L) i (pairSec M L s t) = pairSec M L (cutM M i s) (cutM L i t) :=
  (embedRes (rawPair M L) i (s ⊗ₜ[Γ(S,U)] t)).trans
    (congrArg (embed (rawPair M L) V)
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (R := S.presheaf)
        (M₁ := presheaf M) (M₂ := presheaf L) (homOfLE i).op _ _))

theorem pairStalk (line : IsLine L) (x : S) :
    ∃ p : stalk (tensor M L) x ≃ₗ[O x] (stalk M x ⊗[O x] stalk L x),
      ∀ U (s : Γ(M,U)) (t : Γ(L,U)) (h : x ∈ U),
        p (germ _ (pairSec M L s t) x h) = germ M s x h ⊗ₜ[O x] germ L t x h := by
  obtain ⟨W,hx,⟨w⟩⟩ := line x
  obtain ⟨d,hd⟩ := putStalk M L w.symm x hx
  obtain ⟨b,hb⟩ := coord L w.symm x hx
  let l := (TensorProduct.congr (LinearEquiv.refl (O x) (stalk M x)) b).trans
    (TensorProduct.rid (O x) (stalk M x))
  refine ⟨d.symm.trans l.symm,fun U s t h => ?_⟩
  let V := U ⊓ W
  let i : V ≤ U := inf_le_left
  let k : V ≤ W := inf_le_right
  have hv : x ∈ V := ⟨h,hx⟩
  obtain ⟨a,ha⟩ := (Frames.bij L W w.symm k).surjective (cutM L i t)
  have eq : pairSec M L (cutM M i s) (cutM L i t) = put M L w.symm k (a • cutM M i s) := by
    rw [← ha]
    apply congrArg (embed (rawPair M L) V)
    unfold column
    erw [TensorProduct.smul_tmul (R := Γ(S,V)) a (cutM M i s) (Frames.times L W w.symm k 1),← map_smul,smul_eq_mul,mul_one]
    rfl
  have bt : b (germ L t x h) = atO V x hv a := by
    rw [← gcut L i x hv,← ha,Frames.at_times,map_smul,hb,smul_eq_mul,mul_one]
  rw [← gcut (tensor M L) i x hv,restrictPair,eq,← hd V k,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,gsmul,gcut]
  apply l.injective
  rw [LinearEquiv.apply_symm_apply]
  dsimp only [l]
  rw [LinearEquiv.trans_apply,TensorProduct.congr_tmul,TensorProduct.rid_tmul,bt]
  rfl
end Column

theorem lawsOfLine (line : IsLine M) : Nonempty (TensorLaws M) := by
  choose u hu using (fun x : S => atUnit x)
  choose p hp using (fun (N : S.Modules) (x : S) => pairStalk N M line x)
  exact ⟨u,fun U x hx => hu x U hx,p,fun N U s t x h => hp N x U s t h⟩

end R27Line65
end

/-! Unique -/

noncomputable section
namespace R27Line65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

variable {S : Scheme.{0}} {M N : S.Modules}

theorem liftMap (g : M ⟶ N) (x : S) :
    ∃ t : stalk M x →ₗ[O x] stalk N x,
      ∀ U (h : x ∈ U) (s : Γ(M,U)), t (germ M s x h) = germ N (g.app U s) x h := by
  let v := fun U (_ : U ≤ ⊤) (h : x ∈ U) (s : Γ(M,U)) => germ N (g.app U s) x h
  obtain ⟨t,ht⟩ := induce M x (show x ∈ (⊤ : S.Opens) from trivial) v
    (fun i k h s => (congrArg (fun z => germ N z x h) (Net.comm g i s)).trans (gcut N i x h _))
    (fun U k h s t => (congrArg (fun z => germ N z x h) (map_add (g.app U).hom s t)).trans
      (map_add (N.presheaf.germ U x h).hom _ _))
    (fun U k h a s => (congrArg (fun z => germ N z x h)
      (Scheme.Modules.Hom.app_smul g a s)).trans (gsmul N x h _ _))
  exact ⟨t,fun U h s => ht U le_top h s⟩

theorem stalkCongr (g : M ≅ N) (x : S) : Nonempty (stalk M x ≃ₗ[O x] stalk N x) := by
  obtain ⟨t,ht⟩ := liftMap g.hom x
  obtain ⟨u,hu⟩ := liftMap g.inv x
  refine ⟨{t with invFun := u, left_inv := ?_, right_inv := ?_}⟩
  · intro z
    obtain ⟨U,h,s,rfl⟩ := M.presheaf.exists_germ_eq (x := x) z
    change u (t (germ M s x h)) = germ M s x h
    rw [ht,hu]
    exact congrArg (fun a => germ M a x h) (ConcreteCategory.congr_hom
      (((SheafOfModules.evaluation _ (Opposite.op U)).mapIso g).hom_inv_id) s)
  intro z
  obtain ⟨U,h,s,rfl⟩ := N.presheaf.exists_germ_eq (x := x) z
  change t (u (germ N s x h)) = germ N s x h
  rw [hu,ht]
  exact congrArg (fun a => germ N a x h) (ConcreteCategory.congr_hom
    (((SheafOfModules.evaluation _ (Opposite.op U)).mapIso g).inv_hom_id) s)

theorem omegaUnique {π : S ⟶ sp ℚ} (h : IsKaehlerDifferentialSheaf π M)
    (k : IsKaehlerDifferentialSheaf π N) : Nonempty (M ≅ N) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  obtain ⟨g,hg⟩ := (hd N).surjective e
  obtain ⟨u,hu⟩ := (he M).surjective d
  change d.postcomp g.val = e at hg
  change e.postcomp u.val = d at hu
  refine ⟨g,u,(hd M).injective ?_,(he N).injective ?_⟩
  · change (d.postcomp g.val).postcomp u.val = d
    rw [hg,hu]
  change (e.postcomp u.val).postcomp g.val = e
  rw [hu,hg]

def moveAlt {P : S.Modules} {n : ℕ} (g : M ⟶ N) (b : Alt N P n) : Alt M P n where
  app U := (b.app U).compLinearMap (g.val.app (Opposite.op U)).hom
  natural {U V} i a := by
    refine (b.natural i (fun j => (g.app U).hom (a j))).trans ?_
    exact congrArg (b.app V) (funext fun j => (Net.comm g i.le (a j)).symm)

theorem detUnique {n : ℕ} {K L : S.Modules} (g : M ≅ N)
    (h : IsExteriorPower M K n) (k : IsExteriorPower N L n) : Nonempty (K ≅ L) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  obtain ⟨p,hp,_⟩ := ha L (moveAlt g.hom b)
  obtain ⟨q,hq,_⟩ := hb K (moveAlt g.inv a)
  refine ⟨p,q,(ha K a).unique ?_ (fun _ _ => rfl),(hb L b).unique ?_ (fun _ _ => rfl)⟩
  · intro U v
    change q.app U (p.app U (a.app U v)) = _
    rw [hp]
    change q.app U (b.app U (fun j => g.hom.app U (v j))) = _
    rw [hq]
    exact congrArg (a.app U) (funext fun j => ConcreteCategory.congr_hom
      (((SheafOfModules.evaluation _ (Opposite.op U)).mapIso g).hom_inv_id) (v j))
  intro U v
  change p.app U (q.app U (b.app U v)) = _
  rw [hq]
  change p.app U (a.app U (fun j => g.inv.app U (v j))) = _
  rw [hp]
  exact congrArg (b.app U) (funext fun j => ConcreteCategory.congr_hom
    (((SheafOfModules.evaluation _ (Opposite.op U)).mapIso g).inv_hom_id) (v j))

theorem canonicalUnique {π : S ⟶ sp ℚ} (x : S) (h : Canonical π M)
    (k : Canonical π N) : Nonempty (M ≅ N) := by
  obtain ⟨_,n,P,a,b,c⟩ := h
  obtain ⟨_,m,Q,d,e,f⟩ := k
  obtain ⟨g⟩ := omegaUnique a d
  obtain ⟨l⟩ := stalkCongr g x
  obtain ⟨U,hu,_,pu⟩ := b x
  obtain ⟨V,hv,_,qv⟩ := e x
  obtain ⟨p,_⟩ := pu x hu
  obtain ⟨q,_⟩ := qv x hv
  have eq : n = m := by
    simpa using (Module.finrank_eq_card_basis (p.map l)).symm.trans
      (Module.finrank_eq_card_basis q)
  subst m
  exact detUnique g c f

open MonoidalCategory in
def tensors {P Q : S.Modules} (g : M ≅ N) (h : P ≅ Q) : tensor M P ≅ tensor N Q :=
  (PresheafOfModules.sheafification (𝟙 S.ringCatSheaf.obj)).mapIso
    ((show presheaf M ≅ presheaf N from
      ⟨g.hom.val,g.inv.val,congrArg (fun a => a.val) g.hom_inv_id,
        congrArg (fun a => a.val) g.inv_hom_id⟩) ⊗ᵢ
      (show presheaf P ≅ presheaf Q from
        ⟨h.hom.val,h.inv.val,congrArg (fun a => a.val) h.hom_inv_id,
         congrArg (fun a => a.val) h.inv_hom_id⟩))

section Divisor
variable [AlgebraicGeometry.IsIntegral S]
omit [AlgebraicGeometry.IsIntegral S] in
theorem spreadEq {U : S.Opens} (x : S) (h : x ∈ U) {s t : Γ(M,U)}
    (eq : germ M s x h = germ M t x h) :
    ∃ V : S.Opens, ∃ i : V ≤ U, x ∈ V ∧ ∀ y (p : y ∈ V), germ M s y (i p) = germ M t y (i p) := by
  obtain ⟨V,hv,i,j,e⟩ := M.presheaf.germ_eq x h h s t eq
  rw [Subsingleton.elim j i] at e
  refine ⟨V,i.le,hv,fun y p => ?_⟩
  exact (gcut M i.le y p s).symm.trans
    ((congrArg (fun z => germ M z y p) e).trans (gcut M i.le y p t))

/-- The two regular sections determine the comparison, even on their zero set. -/
theorem extend (s : Γ(M,⊤)) (t : Γ(N,⊤)) (b : StalkCoordinates M)
    (hb : ∀ x, b x (germ M s x trivial) ∈ (O x)⁰)
    (g : ∀ x, stalk M x ≃ₗ[O x] stalk N x)
    (matchAt : ∀ x, g x (germ M s x trivial) = germ N t x trivial)
    (U : S.Opens) (z : Γ(M,U)) :
    ∃ w : Γ(N,U), ∀ x (h : x ∈ U), germ N w x h = g x (germ M z x h) := by
  apply realizeByGerms N (fun x : ↥U => g x.val (germ M z x.val x.property))
  rintro ⟨x,hx⟩
  obtain ⟨A,ha,a,ea⟩ := S.presheaf.exists_germ_eq (x := x) (b x (germ M s x trivial))
  obtain ⟨B,hb',c,ec⟩ := S.presheaf.exists_germ_eq (x := x) (b x (germ M z x hx))
  obtain ⟨D,hd,d,ed⟩ := N.presheaf.exists_germ_eq (x := x) (g x (germ M z x hx))
  let W := (U ⊓ A) ⊓ (B ⊓ D)
  have h : x ∈ W := ⟨⟨hx,ha⟩,hb',hd⟩
  let u : W ≤ U := inf_le_left.trans inf_le_left
  let i : W ≤ A := inf_le_left.trans inf_le_right
  let j : W ≤ B := inf_le_right.trans inf_le_left
  let k : W ≤ D := inf_le_right.trans inf_le_right
  let a' := EndCharts64.res i a
  let c' := EndCharts64.res j c
  let w := cutM N k d
  have aeq : atO W x h a' = b x (germ M s x trivial) := (at_res i x h a).trans ea
  have ceq : atO W x h c' = b x (germ M z x hx) := (at_res j x h c).trans ec
  have source : atO W x h a' • germ M z x hx = atO W x h c' • germ M s x trivial := by
    apply (b x).injective
    rw [map_smul,map_smul,aeq,ceq,smul_eq_mul,smul_eq_mul,mul_comm]
  have src : germ M (a' • cutM M u z) x h = germ M (c' • cutM M le_top s) x h := by
    rw [gsmul,gsmul,gcut,gcut]; exact source
  have dst : germ N (a' • w) x h = germ N (c' • cutM N le_top t) x h := by
    change germ N d x hd = g x (germ M z x hx) at ed
    unfold w
    rw [gsmul,gsmul,gcut,gcut,ed,← matchAt,← map_smul (g x),← map_smul (g x)]
    exact congrArg (g x) source
  obtain ⟨P,p,hp,src'⟩ := spreadEq x h src
  obtain ⟨Q,q,hq,dst'⟩ := spreadEq x h dst
  refine ⟨P ⊓ Q,(inf_le_left.trans p).trans u,⟨hp,hq⟩,
    cutM N (inf_le_right.trans q) w,fun y hy => ?_⟩
  have e := src' y hy.1
  have f := dst' y hy.2
  rw [gsmul,gsmul,gcut,gcut] at e
  rw [gsmul,gsmul,gcut N (V := W) le_top] at f
  have n : a' ≠ 0 := by
    intro r
    have H := hb x
    rw [← aeq,r,map_zero] at H
    exact (mem_nonZeroDivisors_iff_ne_zero.mp H) rfl
  have : Nonempty ↥W := ⟨⟨x,h⟩⟩
  have nz : atO W y (p hy.1) a' ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral _ y (p hy.1))).mpr n
  rw [gcut]
  apply (g y).symm.injective
  apply (b y).injective
  apply mul_left_cancel₀ nz
  simp only [← smul_eq_mul,← map_smul]
  rw [f,← matchAt,← map_smul,← e]

omit [AlgebraicGeometry.IsIntegral S] in
theorem glueIso (g : ∀ x, stalk M x ≃ₗ[O x] stalk N x)
    (fwd : ∀ U (s : Γ(M,U)), ∃ t : Γ(N,U), ∀ x (h : x ∈ U), germ N t x h = g x (germ M s x h))
    (rev : ∀ U (t : Γ(N,U)), ∃ s : Γ(M,U), ∀ x (h : x ∈ U), germ M s x h = (g x).symm (germ N t x h)) :
    Nonempty (M ≅ N) := by
  choose F H using fwd
  choose G J using rev
  let A (U : S.Opens) : Γ(M,U) ≃ₗ[Γ(S,U)] Γ(N,U) :=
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
  refine ⟨liftSheafIso M (PresheafOfModules.isoMk (fun U => (A U.unop).toModuleIso) ?_)⟩
  intro U V i
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
  apply germ_ext N; intro x h
  change germ N (F V.unop (cutM M i.unop.le t)) x h =
    germ N (cutM N i.unop.le (F U.unop t)) x h
  erw [H,gcut M i.unop.le x h t,gcut N i.unop.le x h,H]

theorem divisorUnique {I : S.IdealSheafData} (h : LineOf I M) (k : LineOf I N) :
    Nonempty (M ≅ N) := by
  obtain ⟨_,s,hs⟩ := h
  obtain ⟨_,t,ht⟩ := k
  choose a ha using hs
  choose b hb using ht
  have aux (x : S) : ∃ g : stalk M x ≃ₗ[O x] stalk N x,
      g (germ M s x trivial) = germ N t x trivial := by
    obtain ⟨u,hu,eq⟩ := Division.generators (ha x).2 ((ha x).1.symm.trans (hb x).1)
    refine ⟨((a x).trans (LinearEquiv.smulOfUnit (M := O x) hu.unit)).trans (b x).symm,?_⟩
    apply (b x).injective
    rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact (mul_comm u _).trans eq.symm
  choose g hg using aux
  exact glueIso g (extend s t a (fun x => (ha x).2) g hg)
    (extend t s b (fun x => (hb x).2) (fun x => (g x).symm)
      (fun x => (g x).symm_apply_eq.mpr (hg x).symm))

theorem selectedIso {π : S ⟶ sp ℚ} {I : S.IdealSheafData} {L : S.Modules}
    (x : S) (log : IsLogCanonicalBundle π I L) (h : Canonical π M) (k : LineOf I N) :
    Nonempty (L ≅ tensor M N) := by
  obtain ⟨P,Q,hp,hq,⟨e⟩⟩ := log
  obtain ⟨a⟩ := canonicalUnique x hp h
  obtain ⟨b⟩ := divisorUnique hq k
  exact ⟨e ≪≫ tensors a b⟩
end Divisor
end R27Line65
end

/-! Fibre -/
noncomputable section
namespace R27Line65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

open R27Smooth62 IsLocalRing Polynomial
attribute [local instance] IntegralPlane.integral IntegralPlane.proper Seat58.Base.openPlane

variable {f : BinaryPolynomial} (y : State f) (hy : free y)

theorem finiteAt (x : y.G.X) (den : ∃ e : stalk y.L x ≃ₗ[O x] O x,
    IsUnit (e (val y x true))) :
    ∃ b : ℚ[X] →+* O x, Eqn y x false (b X) ∧
      y.G.X.fromSpecStalk x ≫ morphism y hy = spMap b ≫ target.chart false := by
  obtain ⟨a,hx,hi,eq⟩ := (R27Terminal63.chart y hy false x).mp den
  refine ⟨pointPoly y a x hx,hi ▸ readX y a x hx,?_⟩
  have h := patchEquation y target a x hx
  rw [hi] at h
  rw [← a.U.fromSpecStalkOfMem_ι x hx,Category.assoc,(actual y hy).1 a,h]

theorem unitDomain (x : y.G.X) (den : ∃ e : stalk y.L x ≃ₗ[O x] O x,
    IsUnit (e (val y x true))) : x ∈ finiteDomain y hy := by
  obtain ⟨b,_,e⟩ := finiteAt y hy x den
  refine ⟨spMap b (closedPoint (O x)),?_⟩
  erw [← Scheme.Hom.comp_apply,← e,Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint]

theorem planeDen : ∃ e : stalk y.L (ξ y) ≃ₗ[O (ξ y)] O (ξ y),
    IsUnit (e (val y (ξ y) true)) := by
  have aux (z : y.G.X) (hz : z ∈ planeU y) :
      ∃ e : stalk y.L z ≃ₗ[O z] O z, IsUnit (e (val y z true)) := by
    obtain ⟨p,_,rfl⟩ := hz
    obtain ⟨e,h,_⟩ := y.ratio p
    exact ⟨e,(MulEquiv.isUnit_map (asIso (y.G.base.ι.stalkMap p)).commRingCatIsoToRingEquiv).mp h⟩
  exact aux _ (inside y (plane_ne y))

theorem denseLine (M : y.G.X.Modules) (line : IsLine M) {U : y.G.X.Opens} (h : ξ y ∈ U) {s t : Γ(M,U)}
    (eq : germ M s (ξ y) h = germ M t (ξ y) h) : s = t := by
  apply germ_ext M
  intro x hx
  obtain ⟨V,hv,⟨e⟩⟩ := line x
  let W := U ⊓ V
  let i : W ≤ U := inf_le_left
  let j : W ≤ V := inf_le_right
  have nw : Nonempty ↥W := ⟨⟨x,hx,hv⟩⟩
  have hw := inside y nw
  obtain ⟨a,ha⟩ := (Frames.bij M V e.symm j).surjective (cutM M i s)
  obtain ⟨b,hb⟩ := (Frames.bij M V e.symm j).surjective (cutM M i t)
  obtain ⟨c,hc⟩ := coord M e.symm (ξ y) (j hw)
  have E : germ M (Frames.times M V e.symm j a) (ξ y) hw =
      germ M (Frames.times M V e.symm j b) (ξ y) hw := by
    rw [ha,hb,gcut,gcut]; exact eq
  rw [Frames.at_times,Frames.at_times] at E
  have H := congrArg c E
  rw [map_smul,map_smul,hc,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at H
  have ab : a = b := germ_injective_of_isIntegral _ (ξ y) hw H
  have H' := ha.symm.trans ((congrArg (Frames.times M V e.symm j) ab).trans hb)
  rw [← gcut M i x (show x ∈ W from ⟨hx,hv⟩),H',gcut]

variable (U : Aff y hy)
abbrev q := R27Terminal63.Critical.coord y hy U

theorem finiteEq (x : y.G.X) (hx : x ∈ U.val.val) :
    Eqn y x false (atO U.val.val x hx (q y hy U)) := by
  let V := U.val.val
  have hp : ξ y ∈ V := inside y ⟨⟨x,hx⟩⟩
  obtain ⟨b,hb,eq⟩ := finiteAt y hy (ξ y) (planeDen y)
  let a := (readAffine y hy U).choose
  let r := atO V (ξ y) hp
  have atSpec : spMap r ≫ U.val.property.fromSpec = y.G.X.fromSpecStalk (ξ y) := by
    change Spec.map (y.G.X.presheaf.germ V (ξ y) hp) ≫ U.val.property.fromSpec = _
    rw [← V.fromSpecStalkOfMem_toSpecΓ (ξ y) hp,Category.assoc]
    exact (congrArg (V.fromSpecStalkOfMem (ξ y) hp ≫ ·)
      U.val.property.toSpecΓ_fromSpec).trans (V.fromSpecStalkOfMem_ι _ _)
  have := target.op false
  have comp : spMap (r.comp a) ≫ target.chart false = spMap b ≫ target.chart false := by
    rw [spMap,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
    exact (congrArg (spMap r ≫ ·) (readAffine y hy U).choose_spec.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ morphism y hy) atSpec).trans eq))
  have ab : r.comp a = b := congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((cancel_mono (target.chart false)).mp comp))
  let s := cutM y.L (show V ≤ ⊤ from le_top) (y.s 0)
  let t := cutM y.L (show V ≤ ⊤ from le_top) (y.s 1)
  have H : s = q y hy U • t := by
    apply denseLine y y.L y.line hp
    unfold s t
    rw [gsmul,gcut,gcut]
    change Eqn y (ξ y) false ((r.comp a) X)
    rw [ab]; exact hb
  have E := congrArg (fun z => germ y.L z x hx) H
  unfold s t at E
  rw [gsmul,gcut,gcut] at E
  exact E

theorem finiteHit (x : y.G.X) (hx : x ∈ U.val.val) (r : ℕ) :
    x ∈ fibre y hy r ↔ atO U.val.val x hx (q y hy U - r) ∈ maximalIdeal (O x) := by
  let t : U.val.val := ⟨x,hx⟩
  let p := U.val.property.primeIdealOf t
  let alg : Algebra (ringU y hy U) (O x) := (atO U.val.val x hx).toAlgebra
  have loc : IsLocalization.AtPrime (O x) p.asIdeal := U.val.property.isLocalization_stalk t
  have e : U.val.property.fromSpec p = x := U.val.property.fromSpec_primeIdealOf t
  have eq : x ∈ fibre y hy r ↔ p ∈ U.val.property.fromSpec ⁻¹' fibre y hy r := by
    change _ ↔ U.val.property.fromSpec p ∈ fibre y hy r
    rw [e]
  rw [eq,onChart]
  exact (Ideal.span_singleton_le_iff_mem _).trans
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (O x) p.asIdeal _).symm

def sectionAt (r : ℕ) : Γ(y.L,⊤) := y.s 0 - (r : Γ(y.G.X,⊤)) • y.s 1

theorem secEq (r : ℕ) (x : y.G.X) (e : stalk y.L x ≃ₗ[O x] O x) :
    e (germ y.L (sectionAt y r) x trivial) =
      e (val y x false) - r * e (val y x true) := by
  unfold sectionAt
  have sub (p q : Γ(y.L,⊤)) : germ y.L (p-q) x trivial =
      germ y.L p x trivial - germ y.L q x trivial :=
    map_sub (y.L.presheaf.germ ⊤ x trivial).hom _ _
  rw [sub,map_sub]
  apply congrArg (e (val y x false) - ·)
  have eq := gsmul y.L (V := ⊤) x trivial (r : Γ(y.G.X,⊤)) (y.s 1)
  rw [map_natCast] at eq
  exact (congrArg e eq).trans (map_smul e (r : O x) _)

theorem onFinite (r : ℕ) (x : y.G.X) (hx : x ∈ U.val.val) :
    ∃ e : stalk y.L x ≃ₗ[O x] O x, IsUnit (e (val y x true)) ∧
      e (germ y.L (sectionAt y r) x trivial) =
        atO U.val.val x hx (q y hy U - r) * e (val y x true) := by
  have eq := finiteEq y hy U x hx
  obtain ⟨e,h⟩ := denominator y hy x false eq
  refine ⟨e,h,?_⟩
  rw [secEq,show val y x false = _ from eq,map_smul,smul_eq_mul,map_sub,map_natCast,sub_mul]
  rfl

theorem off (r : ℕ) (x : y.G.X) (miss : x ∉ fibre y hy r) :
    ∃ e : stalk y.L x ≃ₗ[O x] O x, IsUnit (e (germ y.L (sectionAt y r) x trivial)) := by
  obtain ⟨e,h⟩ := unitPair y hy x
  by_cases u : IsUnit (e (val y x true))
  · obtain ⟨V,hV⟩ := Set.mem_iUnion.mp ((coverFinite y hy).choose_spec (unitDomain y hy x ⟨e,u⟩))
    obtain ⟨_,hx⟩ := Set.mem_iUnion.mp hV
    obtain ⟨b,v,eq⟩ := onFinite y hy V r x hx
    have a : IsUnit (atO V.val.val x hx (q y hy V - r)) :=
      of_not_not (fun h' => miss ((finiteHit y hy V x hx r).mpr h'))
    exact ⟨b,eq.symm ▸ a.mul v⟩
  refine ⟨e,?_⟩
  rw [secEq]
  by_contra bad
  have mem := (maximalIdeal (O x)).add_mem
    (show e (val y x false) - r * e (val y x true) ∈ maximalIdeal (O x) from bad)
    ((maximalIdeal (O x)).mul_mem_left (r : O x) u)
  rw [sub_add_cancel] at mem
  exact mem (h.resolve_right u)

theorem transversalProduct {R : Type} [CommRing R] (I : Ideal R) (pr : I.IsPrime)
    (d : R) (hd : d ∉ I) : I ⊓ Ideal.span {d} = I * Ideal.span {d} := by
  refine le_antisymm ?_ (le_inf Ideal.mul_le_left Ideal.mul_le_right)
  rintro z ⟨hz,he⟩
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp he
  rw [mul_comm d c]
  exact Ideal.mul_mem_mul ((pr.mem_or_mem hz).resolve_left hd) (Ideal.subset_span (Set.mem_singleton _))

theorem productAt (r : ℕ) (hr : ∀ i, r ∉ three y hy i) (x : y.G.X) :
    ∃ e : stalk y.L x ≃ₗ[O x] O x,
      let z := e (germ y.L (sectionAt y r) x trivial)
      z ∈ (O x)⁰ ∧ @idealAt y.G.X (Seat59.divisor y.G.base f r) x =
        idealAt (vanishing (infinitySet y)) x * Ideal.span {z} := by
  by_cases hit : x ∈ fibre y hy r
  · have mem : x ∈ finiteDomain y hy := ⟨_,(show morphism y hy x = level r from hit).symm⟩
    obtain ⟨V,hV⟩ := Set.mem_iUnion.mp ((coverFinite y hy).choose_spec mem)
    obtain ⟨inS,hx⟩ := Set.mem_iUnion.mp hV
    have avoid : r ∉ vertical y hy ∪ atCorner y hy := hr 1
    have := LocallyOfFiniteType.isLocallyNoetherian y.G.π
    have reg : IsRegularLocalRing (O x) := R27Marked61.Extension.fromParameters (y.snc x)
    have eq := y.dim
    rw [dimStalk] at eq
    have dim : ringKrullDim (O x) ≤ 2 :=
      (le_iSup (fun z : y.G.X => ringKrullDim (O z)) x).trans eq.le
    obtain ⟨md,nd,wallGood⟩ := firstOrder y hy V x hx r hit
      (fun h => hr 0 (Set.mem_iUnion.mpr ⟨⟨V,inS⟩,h⟩))
      (fun h => hr 2 (Set.mem_iUnion.mpr ⟨⟨V,inS⟩,h⟩))
    obtain ⟨b,u,hb⟩ := onFinite y hy V r x hx
    let d := atO V.val.val x hx (q y hy V - r)
    have nz : d ≠ 0 := by
      intro h; apply nd; change d ∈ _; rw [h]; exact Ideal.zero_mem _
    refine ⟨b,?_⟩
    dsimp only
    rw [hb]
    refine ⟨mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero nz u.ne_zero),?_⟩
    erw [reducedAt y hy V x hx r,(primeParameter dim _ md nd).radical,
      ← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr u,Ideal.mul_top]
    by_cases inf : x ∈ infinitySet y
    · have pr := uniquePrime y x ((goodBoundary y hy r (fun h => avoid (.inl h))
        (fun h => avoid (.inr h))).2 x inf hit)
      exact transversalProduct _ pr d (fun h => wallGood inf ((show idealAt (vanishing (infinitySet y)) x ≤ _ ⊔ maximalIdeal (O x) ^ 2 from le_sup_left) h))
    rw [emptyInfinity y x inf,top_inf_eq,Ideal.top_mul]
  obtain ⟨b,u⟩ := off y hy r x hit
  refine ⟨b,show _ ∧ _ from ⟨mem_nonZeroDivisors_iff_ne_zero.mpr u.ne_zero,?_⟩⟩
  erw [offFibre y hy r x hit,Ideal.span_singleton_eq_top.mpr u,Ideal.mul_top]

abbrev wallLine := DivLine.L (vanishing (infinitySet y))
abbrev fixed := tensor (R27Canonical64.K y) (tensor (wallLine y) y.L)

open CategoryTheory.Limits in
theorem wallIsLine : LineOf (vanishing (infinitySet y)) (wallLine y) := by
  have := LocallyOfFiniteType.isLocallyNoetherian y.G.π
  have sep : IsSeparated (y.G.π ≫ terminal.from (sp ℚ)) := inferInstance
  rw [show y.G.π ≫ terminal.from _ = terminal.from y.G.X from Subsingleton.elim _ _] at sep
  exact DivLine.lineOf _ y.snc

theorem tensorDivisor {S : Scheme.{0}} (M L : S.Modules) (I J : S.IdealSheafData)
    (line : LineOf I M) (hl : IsLine L) (t : Γ(L,⊤))
    (hp : ∀ x : S, ∃ e : stalk L x ≃ₗ[O x] O x,
      let z := e (germ L t x trivial)
      z ∈ (O x)⁰ ∧ idealAt J x = idealAt I x * Ideal.span {z}) :
    LineOf J (tensor M L) := by
  obtain ⟨lm,s,hs⟩ := line
  obtain ⟨laws⟩ := lawsOfLine L hl
  refine ⟨R27Canonical64.tensorLine lm hl,pairSec M L s t,fun x => ?_⟩
  obtain ⟨b,hb,rb⟩ := hs x
  obtain ⟨e,re,he⟩ := hp x
  let l := (laws.pair M x).trans ((TensorProduct.congr b e).trans (TensorProduct.lid _ _))
  have eq : l (germ (tensor M L) (pairSec M L s t) x trivial) =
      b (germ M s x trivial) * e (germ L t x trivial) := by
    refine (congrArg ((TensorProduct.congr b e).trans (TensorProduct.lid _ _))
      (laws.onPair M ⊤ s t x trivial)).trans ?_
    rw [LinearEquiv.trans_apply,TensorProduct.congr_tmul,TensorProduct.lid_tmul,smul_eq_mul]
  refine ⟨l,?_⟩
  dsimp only
  rw [eq,he,hb,Ideal.span_singleton_mul_span_singleton]
  exact ⟨rfl,mul_mem rb re⟩

theorem levelDivisor (r : ℕ) (hr : ∀ i, r ∉ three y hy i) :
    @LineOf y.G.X (Seat59.divisor y.G.base f r) (tensor (wallLine y) y.L) :=
  tensorDivisor (wallLine y) y.L _ _ (wallIsLine y) y.line (sectionAt y r) (productAt y hy r hr)

/-- The actual selected line has a degree-one comparison independent of r. -/
theorem levelIso (t : Trace y) (r : ℕ) (hr : ∀ i, r ∉ exceptions y hy t i) (_ne : f-r ≠ 0) :
    Nonempty (logLine y.G f r ≅ fixed y) := by
  have k := R27Canonical64.canonical y
  have ok := EndCharts64.pass hy t r hr
  exact selectedIso (ξ y) (selectedLog y hy r ok _ k) k (levelDivisor y hy r ok)

end R27Line65
end

/-! Signs -/

noncomputable section
namespace R27Line65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

namespace Signs
variable {S : Scheme.{0}} (D : Net S) (i j : D.I) (x : S) (h : x ∈ D.U i ⊓ D.U j)

include h in
theorem inverse :
    atO _ x h (D.tr i j) * atO _ x (show x ∈ D.U j ⊓ D.U i from ⟨h.2,h.1⟩) (D.tr j i) = 1 := by
  apply (D.unit i x h.1).mul_left_inj.mp
  rw [mul_assoc,← D.tr_spec,← D.tr_spec,one_mul]

include h in
theorem dual :
    D.dual.f i x = atO _ x (show x ∈ D.U j ⊓ D.U i from ⟨h.2,h.1⟩) (D.tr j i) * D.dual.f j x := by
  change Ring.inverse (D.f i x) = _ * Ring.inverse (D.f j x)
  apply (D.unit j x h.2).mul_left_inj.mp
  rw [mul_assoc,Ring.inverse_mul_cancel _ (D.unit j x h.2),mul_one]
  rw [D.tr_spec j i x ⟨h.2,h.1⟩,mul_left_comm,Ring.inverse_mul_cancel _ (D.unit i x h.1),mul_one]

include h in
theorem twist (n : ℕ) :
    let T := (D.pow n).prod (D.dual.pow 2)
    let a := atO _ x h (D.tr i j)
    let b := atO _ x (show x ∈ D.U j ⊓ D.U i from ⟨h.2,h.1⟩) (D.tr j i)
    let H : x ∈ T.U (i,i) ⊓ T.U (j,j) := ⟨⟨h.1,h.1⟩,h.2,h.2⟩
    atO _ x H (T.tr (i,i) (j,j)) = a^n * b^2 ∧
      atO _ x H (T.tr (i,i) (j,j)) * a^2 = a^n := by
  intro T a b H
  have eq : atO _ x H (T.tr (i,i) (j,j)) = a^n * b^2 := by
    apply (T.unit (j,j) x H.2).mul_left_inj.mp
    erw [← T.tr_spec]
    change D.f i x ^ n * D.dual.f i x ^ 2 =
      a^n * b^2 * (D.f j x ^ n * D.dual.f j x ^ 2)
    rw [dual D i j x h,D.tr_spec i j x h,mul_pow,mul_pow,mul_mul_mul_comm]
  refine ⟨eq,?_⟩
  have ba : b*a = 1 := (mul_comm _ _).trans (inverse D i j x h)
  rw [eq,mul_assoc,← mul_pow,ba,one_pow,mul_one]

theorem integerStart (n : ℕ) (i j : IntegerPlane.seed.val.I) (x : IntegerPlane.S)
    (h : x ∈ IntegerPlane.seed.val.U i ⊓ IntegerPlane.seed.val.U j) :
    let T := IntegerPlane.twist n
    let H : x ∈ T.U (i,i) ⊓ T.U (j,j) := ⟨⟨h.1,h.1⟩,h.2,h.2⟩
    let a := atO _ x h (IntegerPlane.seed.val.tr i j)
    atO _ x H (T.tr (i,i) (j,j)) * a^2 = a^n :=
  (twist IntegerPlane.seed.val i j x h n).2

variable {f : BinaryPolynomial} {z y : State f} {a : Centre z} (m : Modification a y)
  (P : Net z.G.Y) (E : Net y.G.Y) {b : ℕ}
attribute [local instance] State.total

/-- A cleared equality on the integral surface. At a zero of the exceptional
equation the inverse transition is still defined by the reversed overlap. -/
theorem integralStep (hb : Incident a b) (he : Represents m E) :
    let n := b + a.k - 2
    let T := advance m P E b
    (-(n : ℤ)) = 2 - (b : ℤ) - (a.k : ℤ) ∧
    ∃ e : DivLine.Frame (exceptional m) ≃ E.I, (∀ i, E.U (e i) = i.U) ∧
    ∀ (i j : DivLine.Frame (exceptional m)) (p q : P.I) (x : y.G.Y)
      (hi : x ∈ i.U) (hj : x ∈ j.U) (h : x ∈ T.U (p,e i) ⊓ T.U (q,e j)),
      let w := atO _ x h (T.tr (p,e i) (q,e j))
      let c := atO _ x (show x ∈ (P.back m.p).U p ⊓ (P.back m.p).U q from ⟨h.1.1,h.2.1⟩)
        ((P.back m.p).tr p q)
      let v := atO _ x (show x ∈ E.U (e j) ⊓ E.U (e i) from ⟨h.2.2,h.1.2⟩) (E.tr (e j) (e i))
      w = c * v^n ∧ IsUnit v ∧ IsUnit w ∧
      w * atO _ x hj j.r ^ n = c * atO _ x hi i.r ^ n ∧
      w * atO _ x (show x ∈ T.U (q,e j) ⊓ T.U (p,e i) from ⟨h.2,h.1⟩)
        (T.tr (q,e j) (p,e i)) = 1 := by
  intro n T
  obtain ⟨e,hu,ht⟩ := he
  refine ⟨exponent hb,e,hu,?_⟩
  intro i j p q x hi hj h w c v
  have k : x ∈ E.U (e i) ⊓ E.U (e j) := ⟨h.1.2,h.2.2⟩
  have l : x ∈ (P.back m.p).U p ⊓ (P.back m.p).U q := ⟨h.1.1,h.2.1⟩
  have eq : w = c * v^n := by
    apply (T.unit (q,e j) x h.2).mul_left_inj.mp
    unfold w
    erw [← T.tr_spec]
    change (P.back m.p).f p x * E.dual.f (e i) x ^ n =
      c * v^n * ((P.back m.p).f q x * E.dual.f (e j) x ^ n)
    rw [dual E _ _ x k,(P.back m.p).tr_spec p q x l,mul_pow,mul_mul_mul_comm]
  have ev : v * atO _ x hj j.r = atO _ x hi i.r := ht j i x hj hi ⟨k.2,k.1⟩
  exact ⟨eq,(E.tr_unit (e j) (e i)).map (atO (E.U (e j) ⊓ E.U (e i)) x ⟨k.2,k.1⟩),(T.tr_unit _ _).map (atO _ x h),
    by rw [eq,mul_assoc,← mul_pow,ev],inverse T _ _ x h⟩

/-- Wedge, reduced wall and common division give a single sign on the
overlap. The ring may contain points of the exceptional divisor. -/
theorem saturated {A : Subring Kxy} (I : Ideal A) (u v : A)
    (hu : u ∈ I) (hv : v ∈ I) (nu : u.val ≠ 0) (nv : v.val ≠ 0)
    {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : A →+* R) (reg : φ u ∈ R⁰)
    (g : Rees.C I u →+* R) (l : Rees.C I v →+* R)
    (eg : g.comp (Rees.base I u) = φ) (el : l.comp (Rees.base I v) = φ)
    (d : R → M) (prod : ∀ x y, d (x*y) = x • d y + y • d x)
    (w : M →ₗ[R] M →ₗ[R] N) (alt : ∀ z, w z z = 0)
    (b k : ℕ) (hb : b = 1 ∨ b = 2) (hk : 0 < k) :
    let t := g (Rees.coeff I u v hv)
    let s := l (Rees.coeff I v u hu)
    let n := b+k-2
    t*s = 1 ∧ w (d (φ u)) (d (φ v)) = φ u • w (d (φ u)) (d t) ∧
    w (d (φ u)) (d (φ v)) = (-φ v) • w (d (φ v)) (d s) ∧
    w (d (φ v)) (d s) = (-s) • w (d (φ u)) (d t) ∧
    s^n * φ v^n = φ u^n ∧ s^n * t^n = 1 ∧
    w (d (φ u)) (d t) = (-t) • w (d (φ v)) (d s) ∧
    (-t) * (-1) * s^(b-1) * s^k = s^n := by
  intro t s n
  obtain ⟨inv,forward,reverse,change⟩ :=
    R27Canonical64.Jacobian.reciprocal I u v hu hv nu nv φ reg g l eg el d prod w alt
  have st : s*t = 1 := (mul_comm _ _).trans inv
  have c := congrArg l (Rees.clears I v nv u hu)
  have h (a : A) : l (Rees.base I v a) = φ a := DFunLike.congr_fun el a
  rw [map_mul,h,h] at c
  have sv : s * φ v = φ u := (mul_comm _ _).trans c
  refine ⟨inv,forward,reverse,change,by rw [← mul_pow,sv],by rw [← mul_pow,st,one_pow],?_⟩
  constructor
  · rw [change,smul_smul,neg_mul_neg,show t*s = 1 from inv,one_smul]
  have e : b-1+k = n+1 := by unfold n; omega
  rw [neg_mul_neg,mul_one,mul_assoc,← pow_add,e,pow_succ,
    mul_left_comm,show t*s = 1 from inv,mul_one]
end Signs
end R27Line65
end

/-! Assembly -/

noncomputable section
namespace R27Line65
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] IntegralPlane.integral IntegralPlane.proper IntegralPlane.op

/-- A test using just regular sections in degree one. -/
def Diagram {S : Scheme.{0}} (M : S.Modules) (D : Net S) : Prop :=
  ∃ s : ∀ i, Γ(M,D.U i), D.Compatible M s ∧ ∀ i x h, Generates M (s i) x h

theorem diagramIff {S : Scheme.{0}} (M : S.Modules) (D : Net S) (line : IsLine M) :
    Diagram M D ↔ Nonempty (M ≅ D.L) := by
  constructor
  · rintro ⟨s,compat,gen⟩
    obtain ⟨F,_⟩ := Frames.localFrames M line
    let b := F.basis
    have compareAt (x : S) : ∃ e : stalk M x ≃ₗ[O x] O x,
        ∀ i hx, e (germ M (s i) x hx) = D.f i x := by
      obtain ⟨k,hk⟩ := D.cover x
      let c := b x (germ M (s k) x hk)
      have hc : IsUnit c := (coordUnit b (s k) _ hk).mp (gen k x hk)
      let d := D.f k x * Ring.inverse c
      have hd : IsUnit d := (D.unit k x hk).mul
        (isUnit_iff_exists_inv.mpr ⟨c,Ring.inverse_mul_cancel _ hc⟩)
      let e := (b x).trans (LinearEquiv.smulOfUnit (M := O x) hd.unit)
      have eq : e (germ M (s k) x hk) = D.f k x := by
        change (D.f k x * Ring.inverse c) * c = _
        rw [mul_assoc,Ring.inverse_mul_cancel _ hc,mul_one]
      refine ⟨e,fun i hi => ?_⟩
      rw [D.coherent s compat i k x hi hk,map_smul,eq,smul_eq_mul]
      exact (D.tr_spec i k x ⟨hi,hk⟩).symm
    choose e he using compareAt
    exact ⟨pointIso M D e s (fun i x h => he x i h)⟩
  rintro ⟨u⟩
  exact ⟨_,D.images u.inv,splitGen D u⟩

/-- One generic vector, tested on one chart at each point. A generator
is only required at the test point. -/
def LocalTest {f : BinaryPolynomial} (y : State f) (M : y.G.X.Modules) (D : Net y.G.X) : Prop :=
  ∃ a : stalk M (ξ y), ∀ x : y.G.X, ∃ i : D.I, x ∈ D.U i ∧
    ∃ V : y.G.X.Opens, ∃ h : x ∈ V, ∃ s : Γ(M,V), Generates M s x h ∧
      ∀ p : ξ y ∈ V, germ M s (ξ y) p = D.f i (ξ y) • a

section Test
variable {g : BinaryPolynomial} (z : State g) (M : z.G.X.Modules) (line : IsLine M)
    (D : Net z.G.X)

include line in
theorem extendVector (U : z.G.X.Opens) (v : stalk M (ξ z))
    (a : ∀ x : ↥U, ∃ V : z.G.X.Opens, ∃ h : x.val ∈ V, ∃ s : Γ(M,V),
      Generates M s x.val h ∧ ∀ p : ξ z ∈ V, germ M s (ξ z) p = v) :
    ∃ s : Γ(M,U), (∀ x h, Generates M s x h) ∧ ∀ p : ξ z ∈ U, germ M s (ξ z) p = v := by
  choose V h s gen val using a
  let b := fun x : ↥U => germ M (s x) x.val (h x)
  have rep (x : ↥U) : ∃ W : z.G.X.Opens, ∃ k : W ≤ U, x.val ∈ W ∧
      ∃ r : Γ(M,W), ∀ y (p : y ∈ W), germ M r y p = b ⟨y,k p⟩ := by
    refine ⟨U ⊓ V x,inf_le_left,⟨x.property,h x⟩,cutM M inf_le_right (s x),fun y p => ?_⟩
    let t : ↥U := ⟨y,p.1⟩
    let W := V x ⊓ V t
    let i : W ≤ V x := inf_le_left
    let j : W ≤ V t := inf_le_right
    have hw : y ∈ W := ⟨p.2,h t⟩
    have eq : cutM M i (s x) = cutM M j (s t) := by
      apply denseLine z M line (inside z ⟨⟨y,hw⟩⟩)
      rw [gcut,gcut,val,val]
    exact (gcut M _ y p _).trans ((gcut M i y hw _).symm.trans
      ((congrArg (fun u => germ M u y hw) eq).trans (gcut M j y hw _)))
  obtain ⟨r,hr⟩ := realizeByGerms M b rep
  refine ⟨r,fun x hx => ?_,fun p => ?_⟩
  · unfold Generates
    rw [hr]
    exact gen ⟨x,hx⟩
  exact (hr _ p).trans (val ⟨_,p⟩ _)

include line in
theorem localTestIff : LocalTest z M D ↔ Diagram M D := by
  constructor
  · rintro ⟨a,localAt⟩
    have ok (i : D.I) : ∃ r : Γ(M,D.U i), (∀ x h, Generates M r x h) ∧
        ∀ p : ξ z ∈ D.U i, germ M r (ξ z) p = D.f i (ξ z) • a := by
      apply extendVector z M line
      intro x
      obtain ⟨j,hj,V,h,s,gen,val⟩ := localAt x
      let W := (D.U i ⊓ D.U j) ⊓ V
      let k : W ≤ D.U i ⊓ D.U j := inf_le_left
      let l : W ≤ V := inf_le_right
      have hw : x.val ∈ W := ⟨⟨x.property,hj⟩,h⟩
      refine ⟨W,hw,EndCharts64.res k (D.tr i j) • cutM M l s,?_,?_⟩
      · obtain ⟨F,_⟩ := Frames.localFrames M line
        apply (coordUnit F.basis _ _ _).mpr
        rw [gsmul,gcut,map_smul,smul_eq_mul,at_res]
        exact ((D.tr_unit i j).map _).mul ((coordUnit F.basis s _ h).mp gen)
      intro p
      rw [gsmul,gcut,at_res,val,smul_smul,← D.tr_spec]
    choose s gen val using ok
    refine ⟨s,fun i j => ?_,gen⟩
    apply germ_ext M
    intro x hx
    have h := inside z (show Nonempty ↥(D.U i ⊓ D.U j) from ⟨⟨x,hx⟩⟩)
    apply congrArg (fun w => germ M w x hx)
    apply denseLine z M line h
    change germ M (cutM M inf_le_left (s i)) (ξ z) h =
      germ M (D.tr i j • cutM M inf_le_right (s j)) (ξ z) h
    rw [gsmul,gcut,gcut,val,val,smul_smul,← D.tr_spec]
  rintro ⟨s,c,gen⟩
  refine ⟨D.imageAt s (ξ z),fun x => ?_⟩
  obtain ⟨i,h⟩ := D.cover x
  exact ⟨i,h,D.U i,h,s i,gen i x h,fun p => (D.imageAt_val s c i (ξ z) p).symm⟩
end Test

/-- The single remaining diagram has no level, tensor law, metric, chosen
log bundle, alternative surface or freely chosen extension as an input. -/
def Descent : Prop :=
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree) (y : State f), free y →
    ∀ p : Successor.valid f hn y, LocalTest y (fixed y) (realized y hn p).choose.C

variable {f : BinaryPolynomial} {hn : 0 < f.totalDegree} (y : State f) (hy : free y)
    (p : Successor.valid f hn y)

theorem fixedLine : IsLine (fixed y) :=
  R27Canonical64.tensorLine (R27Canonical64.canonical y).1
    (R27Canonical64.tensorLine (wallIsLine y).1 y.line)

theorem laws (t : Trace y) (r : ℕ) (hr : ∀ i, r ∉ exceptions y hy t i) :
    Nonempty (TensorLaws (logLine y.G f r)) :=
  lawsOfLine _ (R27Canonical64.logIsLine
    (selectedLog y hy r (EndCharts64.pass hy t r hr) _ (R27Canonical64.canonical y)))

theorem allPowers (t : Trace y) (r : ℕ) (hr : ∀ i, r ∉ exceptions y hy t i) :
    ∀ b : StalkCoordinates (logLine y.G f r), ∀ j : ℕ, Nonempty (PowerBasis b j) :=
  (Classical.choice (laws y hy t r hr)).powers

theorem geometric (d : Descent) : geometricWork := by
  intro g n z hz path t r hr ne sel
  obtain ⟨a⟩ := selectedIso (ξ z) sel (R27Canonical64.canonical z)
    (levelDivisor z hz r (EndCharts64.pass hz t r hr))
  obtain ⟨b⟩ := (diagramIff _ _ (fixedLine z)).mp
    ((localTestIff z _ (fixedLine z) _).mp (d g n z hz path))
  exact ⟨a ≪≫ b,Classical.choice (laws z hz t r hr)⟩

theorem exactReduction : geometricWork ↔ Descent := by
  refine ⟨?_,geometric⟩
  intro geo g n z hz path
  let t := Classical.choice (Trace.history n path)
  obtain ⟨r,_,hr,_⟩ := arbitrarilyLarge z hz t 0
  have ne := (everyLevel g n r).1
  obtain ⟨a⟩ := levelIso z hz t r hr ne
  obtain ⟨b⟩ := geo g n z hz path r hr ne
    (selectedLog z hz r (EndCharts64.pass hz t r hr) _ (R27Canonical64.canonical z))
  apply (localTestIff z _ (fixedLine z) _).mpr
  exact (diagramIff _ _ (fixedLine z)).mpr ⟨a.symm ≪≫ b.iso⟩

include p in
theorem uniform (d : Descent) :
    let A := (realized y hn p).choose
    let t := Classical.choice (Trace.history hn p)
    t.pt = eta y (oldIndex y t) ∧ A.a t (boundary y t).old ≠ 0 ∧
      ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
        Nonempty (pb y.G.j A.D.L ≅ logLine y.G f r) ∧
        Nonempty (ChartSystem y.G.π (logLine y.G f r) (boundary y t) (A.a t)) := by
  intro A t
  refine ⟨oldPoint y t,A.nz t _,fun r hr ne => ?_⟩
  obtain ⟨z⟩ := geometric d f hn y hy p r hr ne
    (selectedLog y hy r (EndCharts64.pass hy t r hr) _ (R27Canonical64.canonical y))
  exact z.matched t

include p in
theorem oneHistory (d : Descent) :
    let t := Classical.choice (Trace.history hn p)
    ∃ H : y.G.Y.Modules, IsLine H ∧
      (∃ s : Γ(H,y.G.u.opensRange), ∀ x h, Generates H s x h) ∧
      ∃ a : (boundary y t).I → Kxy, a (boundary y t).old ≠ 0 ∧
        ∀ r : ℕ, (∀ i, r ∉ exceptions y hy t i) → f-r ≠ 0 →
          Nonempty (pb y.G.j H ≅ logLine y.G f r) ∧
          Nonempty (ChartSystem y.G.π (logLine y.G f r) (boundary y t) a) := by
  intro t
  obtain ⟨H,line,plane,a,nz,all⟩ := EndCharts64.history (geometric d) hy p
  exact ⟨H,line,plane,a,nz,fun r hr ne => all r hr ne ⟨_,R27Canonical64.canonical y⟩⟩

/-- Two proofs of the actual path cannot change either chosen object. -/
theorem samePath (p' : Successor.valid f hn y) :
    (realized y hn p).choose = (realized y hn p').choose ∧
    Classical.choice (Trace.history hn p) = Classical.choice (Trace.history hn p') ∧
    oldIndex y (Classical.choice (Trace.history hn p)) =
      oldIndex y (Classical.choice (Trace.history hn p')) := ⟨rfl,rfl,rfl⟩

/-- Even an independently supplied trace cannot change admissibility.
No equality of its distinguished index is assumed. -/
theorem retrace (t u : Trace y) (r : ℕ) (ne : f-r ≠ 0)
    (hr : ∀ i, r ∉ exceptions y hy t i) : ∀ i, r ∉ exceptions y hy u i := by
  intro i
  fin_cases i
  · exact hr 0
  · have first : r ∉ excluded y t hy := hr 1
    rintro (bad|pos)
    · exact first (.inl bad)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp pos
    let v := (boundary y u).v j
    have a : (inc (f-r))⁻¹ ∈ v.R := by
      have e : ((boundary y u).v j).R = ((boundary y t).v j).R :=
        (alignment y u j).1.trans (alignment y t j).1.symm
      rw [show v.R = _ from e]
      exact ((family y hy t).2 r hr).2.1 j
    rw [← one_div,v.quotient one_ne_zero (inc_ne ne),v.one] at a
    exact a.not_gt (Or.resolve_left hj ne)
  exact hr 2

/-- The two analytic fields are deliberately left with the comparison assignment. -/
def Analysis (d : Descent) : Prop :=
  ∀ (g : BinaryPolynomial) (n : 0 < g.totalDegree) (z : State g) (hz : free z)
    (path : Successor.valid g n z),
    let t := Classical.choice (Trace.history n path)
    ∀ r : ℕ, ∀ hr : (∀ i, r ∉ exceptions z hz t i), ∀ ne : g-r ≠ 0,
      let q := Classical.choice (geometric d g n z hz path r hr ne
        (selectedLog z hz r (EndCharts64.pass hz t r hr) _ (R27Canonical64.canonical z)))
      Nonempty (Gauge z.G.π q.frames.basis) ∧
      Nonempty (Seat58.Archimedean z.G.π (logLine z.G g r))

theorem work (d : Descent) (a : Analysis d) : ChartWork := by
  intro g n z hz path t r hr ne
  let q := Classical.choice (geometric d g n z hz path r hr ne
    (selectedLog z hz r (EndCharts64.pass hz t r hr) _ (R27Canonical64.canonical z)))
  obtain ⟨⟨ga⟩,⟨pa⟩⟩ := a g n z hz path r hr ne
  exact supply (t := t) _ (R27Canonical64.canonical z)
    (show Comparison (realized z n path).choose r from ⟨q,ga,pa⟩)

theorem application (tv : Row27.TVSpec) (d : Descent) (a : Analysis d)
    (sectors : R27Smooth62.SectorWork target
      (sectorT R27Canonical64.further (endFromData (work d a))))
    (planes : R27Smooth62.PlaneWork target
      (planeT R27Canonical64.further (endFromData (work d a)))) :
    PolynomialValues.Statement :=
  applicationAtLine tv R27Canonical64.further (work d a) sectors planes
end R27Line65
end
