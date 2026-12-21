import R27Line65
import R27Tail65
import R27Sector65
import R27Plane65

/-! Initial comparison on the projective plane and its conditional propagation. -/
noncomputable section
namespace R27Initial66
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Seat58 Seat59 Origin62 R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open EndCharts64 R27Line65
open scoped TensorProduct nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] IntegralPlane.integral IntegralPlane.op IntegralPlane.proper
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5000

open R27Canonical64.Forms
attribute [local instance] MvPolynomial.gradedAlgebra

def I {f : BinaryPolynomial} (y : State f) (D : Net y.G.Y) : Prop :=
  LocalTest y (fixed y) (D.back y.G.j)

def Step : Prop :=
  ∀ {f : BinaryPolynomial} {hn : 0 < f.totalDegree} {x y : State f} {a : Centre x}
    (m : Modification a y) (_pres : Nonempty (Presentation a m))
    {D : Net x.G.Y} {E : Net y.G.Y} {b : ℕ} (_prior : Built hn x D)
    (_hb : Incident a b) (_he : Represents m E) (_plane : y.G.u.opensRange ≤ E.U E.o),
    I x D → I y (advance m D E b)

abbrev Q := plane ℚ
abbrev pi0 : Q ⟶ sp ℚ := groundMap ℚ
attribute [local instance] Origin62.integralPlane
abbrev patchOf (i : Fin 3) := (patch (std (R := ℚ) i).embed).val
abbrev varOf (i : Fin 3) (j : Fin 2) := onPatch (std (R := ℚ) i).embed (MvPolynomial.X j)
abbrev den (i : Fin 3) := onPatch (std (R := ℚ) i).embed ((std i).d (MvPolynomial.X 2))
abbrev vol (i : Fin 3) : Γ(det (Ω pi0),patchOf i) :=
  (elementary (Ω pi0)).app (patchOf i) (fun j =>
    embed (P pi0) (patchOf i) ((dP pi0).d (X := Opposite.op (patchOf i)) (varOf i j)))
abbrev V := patchOf 2
abbrev volume := vol 2

/-! A cleared equality at the generic point and a generating section at x.
The two scalars let us multiply the three factors without inverting a
boundary equation at x. -/

section Factors
variable {S : Scheme.{0}} (z : S) (M : S.Modules) (x : S) {U : S.Opens}

def Piece (s : Γ(M,U)) (hz : z ∈ U) (r t : O z) : Prop :=
  ∃ W : S.Opens, ∃ hx : x ∈ W, ∃ a : Γ(M,W), Generates M a x hx ∧
    ∀ h : z ∈ W, r • germ M s z hz = t • germ M a z h

theorem tensorPiece (L : S.Modules) (lm : IsLine M) (ll : IsLine L)
    {V' : S.Opens} (k : U ≤ V') (s : Γ(M,U)) (t : Γ(L,V')) (hz : z ∈ U)
    {a b c d : O z} (p : Piece z M x s hz a b) (q : Piece z L x t (k hz) c d) :
    Piece z (tensor M L) x (pairSec M L s (cutM L k t)) hz (a*c) (b*d) := by
  obtain ⟨A,ha,u,gu,hu⟩ := p
  obtain ⟨B,hb,v,gv,hv⟩ := q
  obtain ⟨F,_⟩ := Frames.localFrames M lm
  obtain ⟨G,_⟩ := Frames.localFrames L ll
  obtain ⟨T⟩ := lawsOfLine L ll
  let i : A ⊓ B ≤ A := inf_le_left
  let j : A ⊓ B ≤ B := inf_le_right
  refine ⟨A ⊓ B,⟨ha,hb⟩,pairSec M L (cutM M i u) (cutM L j v),?_,fun h => ?_⟩
  · apply (coordUnit (T.step F.basis G.basis) _ _ _).mpr
    erw [T.pairFormula F.basis G.basis,gcut,gcut]
    exact ((coordUnit F.basis u x ha).mp gu).mul ((coordUnit G.basis v x hb).mp gv)
  apply (T.step F.basis G.basis z).injective
  have e := congrArg (F.basis z) (hu (i h))
  have f := congrArg (G.basis z) (hv (j h))
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e f
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,T.pairFormula F.basis G.basis,T.pairFormula F.basis G.basis,
    gcut,gcut,gcut,mul_mul_mul_comm a c,e,f,mul_mul_mul_comm]

theorem equationPiece (dense : ∀ W : S.Opens, x ∈ W → z ∈ W)
    (s : Γ(M,⊤)) (u : Γ(S,U)) (hx : x ∈ U)
    (e : stalk M x ≃ₗ[O x] O x) (v : O x) (hv : IsUnit v)
    (eq : e (germ M s x trivial) = atO _ x hx u * v) :
    Piece z M x s trivial 1 (atO U z (dense U hx) u) := by
  obtain ⟨W,i,h,t,ht⟩ := R27Line65.near M x hx (e.symm v)
  have et : e (germ M t x h) = v := by rw [ht,LinearEquiv.apply_symm_apply]
  have same : germ M (cutM M (show W ≤ ⊤ from le_top) s) x h =
      germ M (EndCharts64.res i u • t) x h := by
    apply e.injective
    rw [gcut,gsmul,at_res,map_smul,smul_eq_mul,et,eq]
  obtain ⟨Z,k,hx',hz⟩ := spreadEq x h same
  refine ⟨W,h,t,?_,fun _ => ?_⟩
  · apply top_unique
    intro w _
    refine Submodule.mem_span_singleton.mpr ⟨e w * Ring.inverse v,e.injective ?_⟩
    rw [map_smul,smul_eq_mul,et,mul_assoc,Ring.inverse_mul_cancel _ hv,mul_one]
  have f := hz z (dense Z hx')
  rw [gcut,gsmul,at_res] at f
  rw [one_smul]
  exact f

theorem unchanged {s : Γ(M,U)} {W : S.Opens} {a b : Γ(M,W)} (hx : x ∈ W) (hz : z ∈ U)
    (hw : z ∈ W)
    (gen : Generates M a x hx) (eq : germ M b x hx = germ M a x hx ∨
      germ M b x hx = -germ M a x hx)
    (r : O z) (val : r • germ M s z hz = germ M b z hw) :
    Piece z M x s hz r 1 := by
  refine ⟨W,hx,b,?_,fun _ => by rw [val,one_smul]⟩
  unfold Generates at gen ⊢
  rcases eq with eq|eq
  · rw [eq,gen]
  rw [eq]
  apply top_unique
  intro w _
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (show w ∈ Submodule.span (O x) {germ M a x hx} by rw [gen]; trivial)
  exact Submodule.mem_span_singleton.mpr ⟨-c,by rw [neg_smul,smul_neg,neg_neg,hc]⟩

theorem clear {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (d o u : R) (unit : IsUnit u) (ho : IsUnit o) (n : ℕ)
    (trans : o * u^2 = d * u^n) (s g : N)
    (eq : u^3 • s = (u * u^n) • g) :
    g = d • Ring.inverse o • s := by
  apply ((ho.mul (unit.pow 3)).smul_left_cancel).mp
  have e : (o * u^3) * d * Ring.inverse o = d * u^3 := by
    calc
      _ = d * u^3 * (o * Ring.inverse o) := by ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ ho,mul_one]
  rw [smul_smul,smul_smul,e,← smul_smul d,eq,smul_smul]
  apply congrArg (· • g)
  calc
    _ = o * u^2 * u := by ring
    _ = _ := by rw [trans]; ring
end Factors

/-! The standard differentials and their oriented exterior products. -/
section Jacobian
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (b : M [⋀^Fin 2]→ₗ[R] N)

theorem swapPair (a c : M) : b ![c,a] = -b ![a,c] := by
  have h : ![c,a] = ![a,c] ∘ Equiv.swap 0 1 := by
    funext k
    fin_cases k <;> simp
  rw [h,b.map_swap _ (by decide : (0 : Fin 2) ≠ 1)]

theorem leftAdd (a c e : M) : b ![a+c,e] = b ![a,e] + b ![c,e] := by
  have h (v : M) : ![v,e] = Function.update ![a,e] 0 v := by
    funext k
    fin_cases k <;> simp
  exact (congrArg b (h _)).trans ((b.map_update_add _ _ _ _).trans
    (congrArg₂ (· + ·) (congrArg b (h _).symm) (congrArg b (h _).symm)))

theorem leftScale (r : R) (a e : M) : b ![r • a,e] = r • b ![a,e] := by
  have h (v : M) : ![v,e] = Function.update ![a,e] 0 v := by
    funext k
    fin_cases k <;> simp
  rw [h,b.map_update_smul,← h]

/-- On ux = 1, uy = t we have du = -u² dx. No localization in this identity. -/
theorem jacobian (d : R → M) (prod : ∀ r s, d (r*s) = r • d s + s • d r)
    (x y t u : R) (hx : u*x = 1) (hy : u*y = t) :
    u^3 • b ![d x,d y] = b ![d t,d u] := by
  have one : d 1 = 0 := by
    have h := prod 1 1
    rw [one_mul,one_smul] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  have du : d u = (-(u^2)) • d x := by
    have h := congrArg (u • ·) (prod u x).symm
    rw [hx,one,smul_zero,smul_add,smul_smul,smul_smul,hx,one_smul] at h
    rw [sq,neg_smul]
    exact eq_neg_of_add_eq_zero_right h
  have alt : b ![d u,d u] = 0 :=
    b.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  rw [← hy,prod,leftAdd,leftScale,leftScale,alt,smul_zero,add_zero,
    swapPair b (d u) (d y),du,leftScale,neg_smul,neg_neg,smul_smul]
  rw [show u*u^2 = u^3 by ring]
end Jacobian

section Differential
variable {S : Scheme.{0}} (π : S ⟶ sp ℚ) {U W : S.Opens}

abbrev diff (a : Γ(S,U)) : Γ(Ω π,U) :=
  embed (P π) U ((dP π).d (X := Opposite.op U) a)

theorem diffMul (a b : Γ(S,U)) :
    diff π (a*b) = a • diff π b + b • diff π a := by
  unfold diff
  rw [(dP π).d_mul,map_add,map_smul,map_smul]

theorem diffCut (i : W ≤ U) (a : Γ(S,U)) :
    cutM (Ω π) i (diff π a) = diff π (EndCharts64.res i a) := by
  refine (embedRes (P π) i ((dP π).d (X := Opposite.op U) a)).trans ?_
  exact congrArg (embed (P π) W) ((dP π).d_map (homOfLE i).op a).symm

theorem chartDifferentials (hU : IsAffineOpen U) (e : BinaryPolynomial ≃+* Γ(S,U)) :
    Strong (Ω π) U (fun j => diff π (e (MvPolynomial.X j))) := by
  let _ := alg π U
  let _ : Algebra BinaryPolynomial Γ(S,U) := e.toRingHom.toAlgebra
  have := rationalTower BinaryPolynomial Γ(S,U)
  have et : Algebra.Etale BinaryPolynomial Γ(S,U) := RingHom.etale_algebraMap.mp
    (RingHom.Etale.of_bijective e.bijective)
  let b := KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2)
  let bc := KaehlerDifferential.isBaseChange_of_formallyEtale ℚ BinaryPolynomial Γ(S,U)
  let B := IsBaseChange.basis b bc
  have eq (j : Fin 2) : (B j : Sec (P π) U) = (dP π).d (X := Opposite.op U) (e (MvPolynomial.X j)) := by
    refine (IsBaseChange.basis_apply b bc j).trans ?_
    refine (congrArg (KaehlerDifferential.map ℚ ℚ BinaryPolynomial Γ(S,U))
      (KaehlerDifferential.mvPolynomialBasis_apply ℚ (Fin 2) j)).trans ?_
    exact KaehlerDifferential.map_D ℚ ℚ BinaryPolynomial Γ(S,U) _
  intro W i
  obtain ⟨c,hc⟩ := coordinates (P π) _ (onBasic π hU B) i
  exact ⟨c,fun j => (hc j).trans (congrArg (cutM (Ω π) i)
    (congrArg (embed (P π) U) (eq j)))⟩

theorem wedgeGenerates (L : S.Modules) (v : Fin 2 → Γ(L,U)) (good : Strong L U v)
    (x : S) (hx : x ∈ U) : Generates (det L) ((elementary L).app U v) x hx := by
  apply top_unique
  intro w _
  obtain ⟨A,i,h,s,rfl⟩ := R27Line65.near (det L) x hx w
  obtain ⟨B,k,p,t,eq⟩ := locallyLift (wedgePre L) s x h
  obtain ⟨b,hb⟩ := good B (k.trans i)
  obtain ⟨a,ha⟩ := (topWedge b).surjective t
  have val : R27Canonical64.Forms.res (wedgePre L) (k.trans i) (wedge L U v) = wedge L B b :=
    (onWedge L (homOfLE (k.trans i)) v).trans (congrArg (wedge L B) (funext hb).symm)
  have col : cutM (det L) k s =
      a • cutM (det L) (k.trans i) ((elementary L).app U v) := by
    refine eq.symm.trans ?_
    erw [← ha,map_smul (embed (wedgePre L) B) a (wedge L B b)]
    exact congrArg (a • ·) ((congrArg (embed (wedgePre L) B) val.symm).trans
      (embedRes (wedgePre L) (k.trans i) (wedge L U v)).symm)
  refine Submodule.mem_span_singleton.mpr ⟨atO B x p a,?_⟩
  exact (gcut (det L) k x p s).symm.trans
    ((congrArg (fun r => germ (det L) r x p) col).trans
      ((gsmul _ _ _ _ _).trans (congrArg (_ • ·) (gcut _ _ _ _ _)))) |>.symm

abbrev twoForm (U : S.Opens) (a b : Γ(S,U)) :=
  (elementary (Ω π)).app U ![diff π a,diff π b]

theorem twoCut (i : W ≤ U) (a b : Γ(S,U)) :
    cutM (det (Ω π)) i (twoForm π U a b) =
    twoForm π W (EndCharts64.res i a) (EndCharts64.res i b) := by
  refine ((elementary (Ω π)).natural (homOfLE i) ![diff π a,diff π b]).trans ?_
  apply congrArg ((elementary (Ω π)).app W)
  funext k
  fin_cases k
  · exact diffCut π i a
  exact diffCut π i b
end Differential

theorem volumeGenerates (i : Fin 3) (x : Q) (hx : x ∈ patchOf i) :
    Generates (det (Ω pi0)) (vol i) x hx :=
  wedgeGenerates _ _ (chartDifferentials pi0 (patch (std i).embed).property
    (onPatch (std i).embed)) x hx

theorem volEq (i : Fin 3) :
    vol i = twoForm pi0 _ (varOf i 0) (varOf i 1) := by
  apply congrArg ((elementary (Ω pi0)).app (patchOf i))
  funext k
  fin_cases k <;> rfl

/-! The coordinate relations are identities of regular functions on the overlap. -/
abbrev coordOf (i k : Fin 3) :=
  onPatch (std (R := ℚ) i).embed ((std i).d (MvPolynomial.X k))

theorem coverEq (i : Fin 3) : patchOf i = (std (R := ℚ) i).U :=
  ((std (R := ℚ) i).embed.image_top_eq_opensRange).trans (std i).range

theorem inChart (i : Fin 3) {x : Q} (hx : x ∈ patchOf i) : x ∈ (std (R := ℚ) i).U :=
  (coverEq i).le hx

theorem readAtPatch (i : Fin 3) (x : Q) (h : x ∈ patchOf i)
    {n : ℕ} {p : Tri ℚ} (hp : p.IsHomogeneous n) :
    Twist.readAt n (std i) x (inChart i h) (Twist.atPt (U := ⊤) x trivial (Twist.global hp)) =
      atO _ x h (onPatch (std i).embed ((std i).d p)) := by
  obtain ⟨y,_,rfl⟩ := h
  exact patchRead (std i) y hp _

theorem coordinateValue (i k : Fin 3) (x : Q) (h : x ∈ patchOf i) :
    Twist.inc x (atO _ x h (coordOf i k)) * Twist.poly x (MvPolynomial.X i) =
      Twist.poly x (MvPolynomial.X k) := by
  have p := MvPolynomial.isHomogeneous_X ℚ k
  have e := Twist.ratio_val (std i) p x (inChart i h)
  rw [pow_one] at e
  unfold coordOf
  rw [← readAtPatch i x h p,Twist.read_global]
  exact e

theorem ratioOn (i k : Fin 3) :
    EndCharts64.res (inf_le_right : V ⊓ patchOf i ≤ patchOf i) (den i) *
      EndCharts64.res (inf_le_left : V ⊓ patchOf i ≤ V) (coordOf 2 k) =
      EndCharts64.res inf_le_right (coordOf i k) := by
  apply sections_ext
  intro x hx
  rw [map_mul,at_res,at_res,at_res]
  apply Twist.inj x
  apply (Twist.unit (std i) x (inChart i hx.2)).mul_left_inj.mp
  change _ * Twist.poly x (MvPolynomial.X i) = _ * Twist.poly x (MvPolynomial.X i)
  unfold den
  rw [map_mul,mul_comm (Twist.inc x _),mul_assoc]
  exact (congrArg (_ * ·) (coordinateValue i 2 x hx.2)).trans
    ((coordinateValue 2 k x hx.1).trans (coordinateValue i k x hx.2).symm)

theorem denomOne : den 2 = 1 := by
  unfold den
  rw [show (std (R := ℚ) 2).d (MvPolynomial.X 2) = 1 from (std 2).unit,map_one]

theorem chartJac (i : Fin 3) (k l : Fin 2)
    (ik : coordOf i ((2 : Fin 3).succAbove k) = 1)
    (il : coordOf i ((2 : Fin 3).succAbove l) = varOf i 0) (iu : den i = varOf i 1)
    (z : Q) (p : z ∈ V) (q : z ∈ patchOf i) :
    (atO _ z q (den i))^3 •
      germ (det (Ω pi0)) (twoForm pi0 V (varOf 2 k) (varOf 2 l)) z p =
        germ (det (Ω pi0)) (vol i) z q := by
  let W : Q.Opens := V ⊓ patchOf i
  let h : z ∈ W := ⟨p,q⟩
  let a : W ≤ V := inf_le_left
  let b : W ≤ patchOf i := inf_le_right
  let u := EndCharts64.res b (den i)
  let t := EndCharts64.res b (varOf i 0)
  let w := fun j => EndCharts64.res a (varOf 2 j)
  have e (j : Fin 2) : coordOf 2 ((2 : Fin 3).succAbove j) = varOf 2 j :=
    congrArg (onPatch (std (R := ℚ) 2).embed) ((std 2).var j)
  have hx : u * w k = 1 := by
    have E := ratioOn i ((2 : Fin 3).succAbove k)
    rw [e,ik,map_one] at E
    exact E
  have hy : u * w l = t := by
    have E := ratioOn i ((2 : Fin 3).succAbove l)
    rw [e,il] at E
    exact E
  have jac : u^3 • twoForm pi0 W (w k) (w l) = twoForm pi0 W t u :=
    jacobian ((elementary (Ω pi0)).app W) (diff pi0) (diffMul pi0) _ _ _ _ hx hy
  have eq : u^3 • cutM (det (Ω pi0)) a (twoForm pi0 V (varOf 2 k) (varOf 2 l)) =
      cutM (det (Ω pi0)) b (vol i) := by
    erw [volEq,twoCut pi0 a,twoCut pi0 b,← iu]
    exact jac
  have v := congrArg (fun s => germ (det (Ω pi0)) s z h) eq
  unfold u at v
  erw [gsmul,map_pow,at_res,gcut,gcut] at v
  exact v

theorem positiveChart (z : Q) (p : z ∈ V) (q : z ∈ patchOf 0) :
    (atO _ z q (den 0))^3 • germ (det (Ω pi0)) volume z p =
      germ (det (Ω pi0)) (vol 0) z q := by
  unfold volume
  rw [volEq 2]
  refine chartJac 0 0 1 ?_ ?_ ?_ z p q
  · exact (congrArg (onPatch (std (R := ℚ) 0).embed) (std 0).unit).trans (map_one _)
  · exact congrArg (onPatch (std (R := ℚ) 0).embed) ((std 0).var 0)
  exact congrArg (onPatch (std (R := ℚ) 0).embed) ((std 0).var 1)

theorem negativeChart (z : Q) (p : z ∈ V) (q : z ∈ patchOf 1) :
    (atO _ z q (den 1))^3 • germ (det (Ω pi0)) volume z p =
      -germ (det (Ω pi0)) (vol 1) z q := by
  have e := chartJac 1 1 0
    ((congrArg (onPatch (std (R := ℚ) 1).embed) (std 1).unit).trans (map_one _))
    (congrArg (onPatch (std (R := ℚ) 1).embed) ((std 1).var 0))
    (congrArg (onPatch (std (R := ℚ) 1).embed) ((std 1).var 1)) z p q
  have sign : twoForm pi0 V (varOf 2 1) (varOf 2 0) = -volume := by
    unfold volume
    rw [volEq 2]
    exact swapPair _ _ _
  rw [sign,show ∀ s : Γ(det (Ω pi0),V),
    germ (det (Ω pi0)) (-s) z p = -germ (det (Ω pi0)) s z p from
    fun s => map_neg ((det (Ω pi0)).presheaf.germ V z p).hom s,smul_neg] at e
  exact neg_eq_iff_eq_neg.mp e

/-! Compare the actual normalized integral net, before and after base change. -/
section NetComparison
open IntegerPlane
local instance qprime (x : Q) : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
local instance zprime (x : IntegerPlane.S) : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime

theorem overChart (i : Fin 3) (x : Q) (h : x ∈ patchOf i) : inclusion x ∈ IntegerPlane.U i := by
  obtain ⟨y,_,rfl⟩ := h
  change inclusion ((std (R := ℚ) i).embed y) ∈ IntegerPlane.U i
  rw [← Scheme.Hom.comp_apply,← (chartSquare i).w,Scheme.Hom.comp_apply,
    show IntegerPlane.U i = (std (R := ℤ) i).embed.opensRange from (std i).range.symm]
  exact Scheme.Hom.mem_opensRange.mpr ⟨_,rfl⟩

/-- The homogeneous-localization square for the given map of Proj. -/
theorem comparePoly (x : Q) (s : O (inclusion x)) (i k : Fin 3)
    (h : IntegerPlane.inc (inclusion x) s * IntegerPlane.poly (inclusion x) (MvPolynomial.X i) =
         IntegerPlane.poly (inclusion x) (MvPolynomial.X k)) :
    Twist.inc x ((inclusion.stalkMap x).hom s) * Twist.poly x (MvPolynomial.X i) =
      Twist.poly x (MvPolynomial.X k) := by
  let g := Origin62.extend (algebraMap ℤ ℚ)
  let J := (inclusion x).asHomogeneousIdeal.toIdeal
  let K := x.asHomogeneousIdeal.toIdeal
  have e : J = Ideal.comap (MvPolynomial.map (algebraMap ℤ ℚ)) K := rfl
  let L := Localization.localRingHom J K (MvPolynomial.map (algebraMap ℤ ℚ)) e
  have nat : Twist.inc x ((inclusion.stalkMap x).hom s) =
      L (IntegerPlane.inc (inclusion x) s) := by
    let H := HomogeneousLocalization.localRingHom g J K (show J = Ideal.comap g K from rfl)
    have c : (Proj.stalkIso' (gr ℚ) x).symm (H (Proj.stalkIso' (gr ℤ) (inclusion x) s)) =
        (inclusion.stalkMap x).hom s :=
      Proj.localRingHom_comp_stalkIso_apply g (relevant _) x s
    rw [← c]
    change HomogeneousLocalization.val ((Proj.stalkIso' (gr ℚ) x)
      ((Proj.stalkIso' (gr ℚ) x).symm _)) = _
    rw [RingEquiv.apply_symm_apply]
    unfold H
    erw [HomogeneousLocalization.val_localRingHom]
    rfl
  have onX (j : Fin 3) : L (IntegerPlane.poly (inclusion x) (MvPolynomial.X j)) =
      Twist.poly x (MvPolynomial.X j) := by
    unfold L IntegerPlane.poly Twist.poly
    erw [Localization.localRingHom_to_map,MvPolynomial.map_X]
  rw [nat,← onX i,← onX k,← map_mul,h]

abbrev Cnet (n : ℕ) := (IntegerPlane.twist n).back inclusion

theorem integralOverlap (N : ℕ) (i j : seed.val.I) (x : IntegerPlane.S)
    (h : x ∈ seed.val.U i ⊓ seed.val.U j) :
    let T := IntegerPlane.twist N
    let H : x ∈ T.U (i,i) ⊓ T.U (j,j) := ⟨⟨h.1,h.1⟩,h.2,h.2⟩
    let a := atO _ x h (seed.val.tr i j)
    atO _ x H (T.tr (i,i) (j,j)) * a^2 = a^N :=
  Signs.integerStart N i j x h

/-- The same two frames with the same normalization reference.
The anchor-to-i transition uses X₂/Xᵢ. -/
theorem compareNet (n : ℕ) :
    ∃ e : Fin 3 ≃ seed.val.I, seed.val.o = e 2 ∧
      (∀ i, patchOf i ≤ (Cnet n).U (e i,e i)) ∧
      ∀ (i : Fin 3) (x : Q) (_p : x ∈ V) (q : x ∈ patchOf i),
        let u := atO _ x q (den i)
        IsUnit u ∧ (Cnet n).f (Cnet n).o x * u^2 = (Cnet n).f (e i,e i) x * u^n := by
  obtain ⟨e,ho,hu,hf⟩ := seed.property
  have chart (j : Fin 3) (x : Q) (h : x ∈ patchOf j) : inclusion x ∈ seed.val.U (e j) := by
    rw [hu]
    exact overChart j x h
  refine ⟨e,ho,fun i x h => ⟨chart i x h,chart i x h⟩,?_⟩
  intro i x p q u
  let y := inclusion x
  let t := seed.val.tr (e 2) (e i)
  have h : y ∈ seed.val.U (e 2) ⊓ seed.val.U (e i) := ⟨chart 2 x p,chart i x q⟩
  let a := atO _ y h t
  have aux : IntegerPlane.inc y a * IntegerPlane.poly y (IntegerPlane.F i).H =
      IntegerPlane.poly y (IntegerPlane.F 2).H := by
    rw [← hf i y (overChart i x q),← hf 2 y (overChart 2 x p),← mul_assoc,← map_mul,
      ← seed.val.tr_spec (e 2) (e i) y h]
  let φ := (inclusion.stalkMap x).hom
  have mapped : φ a = u := by
    apply Twist.inj x
    apply (Twist.unit (std i) x (inChart i q)).mul_left_inj.mp
    exact (comparePoly x a i 2 aux).trans (coordinateValue i 2 x q).symm
  let T := IntegerPlane.twist n
  have H : y ∈ T.U (e 2,e 2) ⊓ T.U (e i,e i) := ⟨⟨h.1,h.1⟩,h.2,h.2⟩
  have eq : T.f (e 2,e 2) y * a^2 = T.f (e i,e i) y * a^n := by
    rw [T.tr_spec _ _ y H,mul_comm (atO _ _ _ _),mul_assoc]
    exact congrArg (T.f (e i,e i) y * ·) (integralOverlap n _ _ y h)
  rw [← mapped]
  refine ⟨((seed.val.tr_unit _ _).map (atO _ y h)).map φ,?_⟩
  change φ (T.f (seed.val.o,seed.val.o) y) * φ a ^ 2 = φ (T.f (e i,e i) y) * φ a ^ n
  have v := congrArg φ eq
  rw [map_mul,map_mul,map_pow,map_pow] at v
  rw [ho]
  exact v
end NetComparison

/-! The reduced wall, the ordered second pencil member, and the common vector. -/
abbrev Wall := vanishing (X := Q) (Set.range model.base.ι)ᶜ
abbrev K0 := det (Ω pi0)

theorem reduced (i : Fin 3) (x : Q) (hx : x ∈ patchOf i) :
    idealAt Wall x = Ideal.span {atO _ x hx (den i)} := by
  have ez : Set.range model.base.ι = (Zchart : Set Q) := by
    rw [actualOpen]
    exact congrArg (fun U : Q.Opens => (U : Set Q)) (Origin62.Frame.range (std 2))
  have rad : (Ideal.span {den i}).IsRadical := by
    have hz : (std (R := ℚ) i).d (MvPolynomial.X 2) = 1 ∨
        (std (R := ℚ) i).d (MvPolynomial.X 2) = MvPolynomial.X 1 := by
      fin_cases i
      · exact .inr ((std (R := ℚ) 0).var 1)
      · exact .inr ((std (R := ℚ) 1).var 1)
      exact .inl (std (R := ℚ) 2).unit
    unfold den
    rcases hz with h|h
    · rw [h,map_one,Ideal.span_singleton_one]
      exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)
    have hp : Prime (den i) := by
      unfold den
      rw [h,MulEquiv.prime_iff]
      exact MvPolynomial.X_prime
    exact ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isRadical
  unfold Wall
  erw [ez]
  exact principalBoundary (patch (std i).embed) Zchart (den i) rad (zOpen (std i)) x hx

theorem orderedSecond (f : BinaryPolynomial) (i : Fin 3) (x : Q) (hx : x ∈ patchOf i) :
    Twist.readAt f.totalDegree (std i) x (inChart i hx)
      (germ (Twist.L f.totalDegree) (Origin62.sections f 1) x trivial) =
        atO _ x hx (den i ^ f.totalDegree) := by
  refine (readAtPatch i x hx (MvPolynomial.isHomogeneous_X_pow 2 f.totalDegree)).trans ?_
  rw [map_pow,map_pow]

theorem genericChart (i : Fin 3) : genericPoint Q ∈ patchOf i := by
  let x := (std (R := ℚ) i).embed (⊥ : PrimeSpectrum BinaryPolynomial)
  have h : x ∈ patchOf i := ⟨_,trivial,rfl⟩
  exact (genericPoint_specializes x).mem_open (patchOf i).isOpen h

theorem oriented (z : Q) (p : z ∈ V) (i : Fin 3) (q : z ∈ patchOf i)
    (x : Q) (h : x ∈ patchOf i) :
    Piece z K0 x volume p (atO _ z q (den i) ^ 3) 1 := by
  fin_cases i
  · exact unchanged z K0 x h p q (volumeGenerates 0 x h)
      (a := vol 0) (b := vol 0) (.inl rfl) _ (positiveChart z p q)
  · refine unchanged z K0 x h p q (volumeGenerates 1 x h)
      (a := vol 1) (b := -vol 1) (.inr (map_neg (K0.presheaf.germ _ x h).hom _)) _ ?_
    exact (negativeChart z p q).trans (map_neg (K0.presheaf.germ _ z q).hom _).symm
  refine unchanged z K0 x h p q (volumeGenerates 2 x h)
    (a := vol 2) (b := vol 2) (.inl rfl) _ ?_
  change atO _ z q (den 2) ^ 3 • germ K0 volume z p = _
  rw [denomOne,map_one,one_pow,one_smul]

theorem tensorGlobal {S : Scheme.{0}} (z x : S) (M L : S.Modules) (lm : IsLine M) (ll : IsLine L)
    (s : Γ(M,⊤)) (t : Γ(L,⊤)) (u v : O z)
    (p : Piece z M x s trivial 1 u) (q : Piece z L x t trivial 1 v) :
    Piece z (tensor M L) x (pairSec M L s t) trivial 1 (u*v) := by
  have h := tensorPiece z M x L lm ll le_rfl s t trivial p q
  have idt : cutM L le_rfl (U := ⊤) t = t := by
    change L.presheaf.map (𝟙 (Opposite.op ⊤)) t = t
    rw [L.presheaf.map_id]
    rfl
  rw [idt,one_mul] at h
  exact h

def WallSection (B : Q.Modules) (w : Γ(B,⊤)) : Prop :=
  ∀ x, ∃ e : stalk B x ≃ₗ[O x] O x,
    let r := e (germ B w x trivial)
    idealAt Wall x = Ideal.span {r} ∧ r ∈ (O x)⁰

abbrev sigma (f : BinaryPolynomial) (B : Q.Modules) (w : Γ(B,⊤)) :=
  pairSec K0 (tensor B (Twist.L f.totalDegree)) volume
    (cutM _ (show V ≤ ⊤ from le_top) (pairSec B (Twist.L f.totalDegree) w (Origin62.sections f 1)))

theorem localProduct (f : BinaryPolynomial) (B : Q.Modules) (w : Γ(B,⊤))
    (hw : WallSection B w) (lb : IsLine B) (lk : IsLine K0)
    (z : Q) (p : z ∈ V) (i : Fin 3) (q : z ∈ patchOf i) (x : Q) (h : x ∈ patchOf i)
    (dense : ∀ W : Q.Opens, x ∈ W → z ∈ W) :
    let u := atO _ z q (den i)
    Piece z (tensor K0 (tensor B (Twist.L f.totalDegree))) x (sigma f B w) p
      (u^3) (u * u^f.totalDegree) := by
  intro u
  obtain ⟨e,he,reg⟩ := hw x
  obtain ⟨v,hv,ev⟩ := Division.generators reg (he.symm.trans (reduced i x h))
  have hw' : Piece z B x w trivial 1 u := by
    have inv : IsUnit (Ring.inverse v) := isUnit_iff_exists_inv.mpr
      ⟨v,Ring.inverse_mul_cancel _ hv⟩
    apply equationPiece z B x dense w (den i) h e _ inv
    rw [ev,mul_assoc,Ring.mul_inverse_cancel _ hv,mul_one]
  let L := Twist.L f.totalDegree
  have hp : Piece z L x (Origin62.sections f 1) trivial 1 (u^f.totalDegree) := by
    have h' := equationPiece z L x dense (Origin62.sections f 1) (den i ^ f.totalDegree) h
      (Twist.readAt f.totalDegree (std i) x (inChart i h)) 1 isUnit_one
      ((orderedSecond f i x h).trans (mul_one _).symm)
    erw [map_pow (atO _ z q) (den i)] at h'
    exact h'
  have hb := tensorGlobal z x B L lb (Twist.lineBundle _) _ _ _ _ hw' hp
  have r := tensorPiece z K0 x (tensor B L) lk (R27Canonical64.tensorLine lb (Twist.lineBundle _))
    le_top volume _ p (oriented z p i q x h) hb
  rw [mul_one,one_mul] at r
  exact r

theorem normalizedVector (f : BinaryPolynomial) (B : Q.Modules) (w : Γ(B,⊤))
    (hw : WallSection B w) (lb : IsLine B) (lk : IsLine K0) :
    let z : Q := genericPoint Q
    let C := Cnet f.totalDegree
    let M := tensor K0 (tensor B (Twist.L f.totalDegree))
    ∃ h : z ∈ V, ∃ a : stalk M z, IsUnit (C.f C.o z) ∧
      C.f C.o z • a = germ M (sigma f B w) z h ∧
      ∀ x : Q, ∃ i : C.I, x ∈ C.U i ∧ ∃ W : Q.Opens, ∃ k : x ∈ W,
        ∃ s : Γ(M,W), Generates M s x k ∧ ∀ p : z ∈ W, germ M s z p = C.f i z • a := by
  intro z C M
  obtain ⟨e,ho,cov,tr⟩ := compareNet f.totalDegree
  have p : z ∈ V := genericChart 2
  have ok : z ∈ C.U C.o := by
    change z ∈ C.U (IntegerPlane.seed.val.o,IntegerPlane.seed.val.o)
    rw [ho]
    exact cov 2 p
  have unit := C.unit C.o z ok
  let a := Ring.inverse (C.f C.o z) • germ M (sigma f B w) z p
  refine ⟨p,a,unit,?_,fun x => ?_⟩
  · unfold a
    rw [smul_smul,Ring.mul_inverse_cancel _ unit,one_smul]
  obtain ⟨i,y,rfl⟩ := (coordCover ℚ).exists_eq x
  change Fin 3 at i
  let x' : Q := (std (R := ℚ) i).embed y
  have h : x' ∈ patchOf i := ⟨y,trivial,rfl⟩
  have q : z ∈ patchOf i := genericChart i
  have dense (W : Q.Opens) (hx : x' ∈ W) : z ∈ W :=
    (genericPoint_specializes x').mem_open W.isOpen hx
  obtain ⟨W,k,s,gen,eq⟩ := localProduct f B w hw lb lk z p i q x' h dense
  obtain ⟨un,trans⟩ := tr i z p q
  exact ⟨(e i,e i),cov i h,W,k,s,gen,fun r =>
    clear _ _ _ un unit f.totalDegree trans _ _ (eq r)⟩

theorem infinityData :
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree),
    let y := (projective61 f hn).1
    let z : Q := ξ y
    let C := (IntegerPlane.twist f.totalDegree).back inclusion
    ∃ e : Fin 3 ≃ IntegerPlane.seed.val.I, IntegerPlane.seed.val.o = e 2 ∧
      ∃ h : ∀ i, z ∈ patchOf i,
        (∀ i, patchOf i ≤ C.U (e i,e i)) ∧
        (∀ i, ∀ x (k : x ∈ patchOf i), Generates (det (Ω pi0)) (vol i) x k) ∧
        (∀ i, let u := atO _ z (h i) (den i)
              IsUnit u ∧ C.f C.o z * u^2 = C.f (e i,e i) z * u^f.totalDegree) ∧
        (atO _ z (h 0) (den 0))^3 • germ (det (Ω pi0)) volume z (h 2) =
          germ (det (Ω pi0)) (vol 0) z (h 0) ∧
        (atO _ z (h 1) (den 1))^3 • germ (det (Ω pi0)) volume z (h 2) =
          -germ (det (Ω pi0)) (vol 1) z (h 1) := by
  intro f hn y z C
  obtain ⟨e,ho,cov,tr⟩ := compareNet f.totalDegree
  exact ⟨e,ho,genericChart,cov,volumeGenerates,fun i => tr i z (genericChart 2) (genericChart i),
    positiveChart z (genericChart 2) (genericChart 0),negativeChart z (genericChart 2) (genericChart 1)⟩

theorem normalized :
  ∀ (f : BinaryPolynomial) (hn : 0 < f.totalDegree),
    let y := (projective61 f hn).1
    let C := (IntegerPlane.twist f.totalDegree).back y.G.j
    let M := fixed y
    ∃ w : Γ(wallLine y,⊤),
      (∀ x, ∃ e : stalk (wallLine y) x ≃ₗ[O x] O x,
        let r := e (germ _ w x trivial)
        idealAt (vanishing (infinitySet y)) x = Ideal.span {r} ∧ r ∈ (O x)⁰) ∧
      ∃ h : ξ y ∈ V, ∃ a : stalk M (ξ y),
        IsUnit (C.f C.o (ξ y)) ∧
        C.f C.o (ξ y) • a = germ M (pairSec _ _ volume
          (cutM _ (show V ≤ ⊤ from le_top) (pairSec _ _ w (y.s 1)))) (ξ y) h ∧
        ∀ x : y.G.X, ∃ i : C.I, x ∈ C.U i ∧ ∃ W : y.G.X.Opens, ∃ k : x ∈ W,
          ∃ s : Γ(M,W), Generates M s x k ∧ ∀ p : ξ y ∈ W, germ M s (ξ y) p = C.f i (ξ y) • a := by
  intro f hn y C M
  obtain ⟨lb,w,hw⟩ := wallIsLine y
  exact ⟨w,hw,normalizedVector f (wallLine y) w hw lb (R27Canonical64.canonical y).1⟩

theorem initial (f : BinaryPolynomial) (hn : 0 < f.totalDegree) :
    I (projective61 f hn).1 (IntegerPlane.twist f.totalDegree) := by
  obtain ⟨_,_,_,a,_,_,test⟩ := normalized f hn
  exact ⟨a,test⟩

/-! Induction keeps the supplied previous derivation and all dependent witnesses. -/
theorem propagate (s : Step) {f : BinaryPolynomial} {hn : 0 < f.totalDegree}
    {y : State f} {D : Net y.G.Y} (built : Built hn y D) : I y D := by
  induction built with
  | start => exact initial f hn
  | next m pres prior hb he plane ih => exact s m pres prior hb he plane ih

theorem descend (s : Step) : Descent := by
  intro f hn y _hy path
  let A := (realized y hn path).choose
  exact propagate s A.built

theorem projection (d : Descent) (tv : Row27.TVSpec)
    (sector : R27Sector65.Remaining (R27Tail65.tails (exactReduction.mpr d)))
    (plane : R27Plane65.Remaining (R27Tail65.tails (exactReduction.mpr d))) :
    PolynomialValues.Statement :=
  R27Tail65.application tv (exactReduction.mpr d)
    (R27Sector65.sector (R27Tail65.tails (exactReduction.mpr d)) sector)
    (R27Plane65.planes (R27Tail65.tails (exactReduction.mpr d)) plane)

theorem endpoint (s : Step) (tv : Row27.TVSpec)
    (sector : R27Sector65.Remaining (R27Tail65.tails (exactReduction.mpr (descend s))))
    (plane : R27Plane65.Remaining (R27Tail65.tails (exactReduction.mpr (descend s)))) :
    PolynomialValues.Statement :=
  projection (descend s) tv sector plane

end R27Initial66
end
