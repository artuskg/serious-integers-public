import R31LiftSpec65

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Lift65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {l : Site} {τ : RingP K →+* F} {i : Patch F}

open R31Glue63.LocalRows Matrix

/- The finite localized equation algebra already has the right image before
   choosing a multiplier. This part specializes the construction in
   R31Glue63.Chart.reduced to LocalRows and exports the exact presentation. -/
open R31Model59 in
def Exact (a : LocalRows τ α q s v l i) : Prop :=
  letI : Algebra K F := (τ.comp C).toAlgebra
  ∃ f : (patch q s l).RingOn α →ₐ[K] F, Function.Injective f ∧
    f.toRingHom.range = i.R ∧
    (∀ p : Small K (widthQ q s), f ((patch q s l).incl α p) = a.ρ (inc p)) ∧
    f (algebraMap ((patch q s l).Base α) _ ((patch q s l).baseDen α)) = R31Resolve60.tag i i

open R31Model59 in
theorem presentation [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (a : LocalRows τ α q s v l i) : Exact a ∧ Reduced i.R a.E := by
  let hc := hi.isolated
  let : Algebra K F := (τ.comp C).toAlgebra
  let Q := patch q s l
  let m := Q.n
  let x : ℕ → F := fun t => if t < m then a.ρ (X t) else 0
  let z := Q.point α
  have hd : Fits m l.1.1 := a.frame.ambient _ List.mem_cons_self
  have eval (p : Poly) : a.ρ (readP α p) = ev α (fun t => a.ρ (X t)) p := by
    simp only [R31Atlas59.readP,ev,map_list_sum,List.map_map,Function.comp_def,word_eval,map_mul,
      map_list_prod,a.point.co]; rfl
  have between (p : Poly) (hp : Fits m p) : ev α x p = a.ρ (readP α p) :=
    (ev_bound (fits_clean hp) (fun t h => show x t = a.ρ (X t) by simp [x,h])).trans (eval p).symm
  have hz : ev α x Q.den = R31Resolve60.tag i i :=
    (between l.1.1 hd).trans a.principal.symm
  have hn : R31Resolve60.tag i i ≠ 0 := div_ne_zero i.hh (pow_ne_zero _ i.hu)
  have hQ : Q.Holds α x := by
    refine ⟨fun t h => by simp [x,Nat.not_lt.mpr (show m ≤ t from h)],?_,
      hz.symm ▸ isUnit_iff_ne_zero.mpr hn⟩
    intro p hp
    rw [between p (a.frame.ambient _
      (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))]
    exact RingHom.mem_ker.mp (a.site (Ideal.Quotient.eq_zero_iff_mem.mp (a.frame.restrict p hp)))
  obtain ⟨f,hf⟩ := Q.lift_point hQ
  have hmap (p : Small K m) : f (Q.incl α p) = a.ρ (inc p) := by
    induction p using MvPolynomial.induction_on with
    | C k =>
      rw [show inc (C k : Small K m) = C k by simp [inc],a.point.co]
      change (f.comp (Q.incl α)) (C k) = _
      rw [show (C k : Small K m) = algebraMap K (Small K m) k from rfl,AlgHom.commutes]; rfl
    | add p r hp hr => rw [show inc (p+r) = inc p + inc r by simp [inc],map_add,map_add,map_add,hp,hr]
    | mul_X p t hp =>
      rw [show inc (p*X t) = inc p * X t.val by simp [inc],map_mul,map_mul,map_mul,hp,
        ← Q.point_x]
      exact congrArg (a.ρ (inc p) * ·) ((congrFun hf t.val).trans (ite_eq_left t.isLt))
  let δ := (Q.generic α).2.2
  let r := (aeval (R := K) (fun t => if t = m then (↑δ.unit⁻¹ : Q.RingOn α) else z t)).toRingHom
  have fixed (p : Poly) (hp : Fits m p) : r (readP α p) = ev α z p := by
    change aeval _ _ = _
    rw [Ar.word_map]
    exact ev_bound (fits_clean hp) (fun _ h => ite_eq_right h.ne)
  have kill : ideal α (inverseEq (fieldQ q) l.1.1 m :: l.1.2) ≤ RingHom.ker r := by
    apply (below_ideal _ _ _).mpr
    intro p hp
    rw [RingHom.mem_ker]
    rcases List.mem_cons.mp hp with rfl|hp
    · rw [inverseEq,read_sub,read_mul hc,read_atom,read_one,map_sub,map_mul,map_one,
        fixed _ hd,sub_eq_zero]
      have hm : r (X m) = ↑δ.unit⁻¹ := by simp [r]
      rw [hm]; exact δ.mul_val_inv
    rw [fixed _ (a.frame.ambient _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))]
    exact (Q.generic α).2.1 _ hp
  have base : ideal α (baseI q s v) ≤ RingHom.ker r :=
    (below_ideal _ _ _).mpr fun p hp =>
      kill (Ideal.Quotient.eq_zero_iff_mem.mp (a.frame.defineChart p hp))
  have point (p : Small K m) : r (inc p) = Q.incl α p := by
    induction p using MvPolynomial.induction_on with
    | C k =>
      rw [show inc (C k : Small K m) = C k by simp [inc]]
      change aeval _ (C k) = _
      rw [aeval_C,show (C k : Small K m) = algebraMap K (Small K m) k from rfl,AlgHom.commutes]
    | add p s hp hs =>
      rw [show inc (p+s) = inc p + inc s by simp [inc],map_add,map_add,hp,hs]
    | mul_X p t hp =>
      rw [show inc (p*X t) = inc p * X t.val by simp [inc],map_mul,map_mul,hp,← Q.point_x]
      congr 1
      simp [r,t.isLt.ne,z]
  let g := algebraMap (Q.Base α) (Q.RingOn α)
  have lift_base (p : Q.Base α) : ∃ u : Small K m, g p = Q.incl α u := by
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective p
    exact ⟨u,rfl⟩
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro p hp
    obtain ⟨⟨u,t⟩,he⟩ := IsLocalization.surj (Submonoid.powers (Q.baseDen α)) p
    change p * g t = g u at he
    obtain ⟨u',hu'⟩ := lift_base u
    rw [hu'] at he
    have h0 : finiteMap a.ρ (widthQ q s) u' = 0 := by
      change a.ρ (inc u') = 0
      rw [← hmap,← he,map_mul,hp,zero_mul]
    have h1 := (saturated hi ht cl a.point.valid a.point.hu a.point.co a.point.norm).2 u' h0
    apply (IsLocalization.map_units (Q.RingOn α) t).mul_right_cancel
    rw [zero_mul]
    exact he.trans ((point _).symm.trans (RingHom.mem_ker.mp (base h1)))
  have den : f (g (Q.baseDen α)) = R31Resolve60.tag i i := by
    have e : ev α z Q.den = g (Q.baseDen α) := Q.coord_eval α _
    rw [← e,map_ev,show f ∘ z = x from hf,hz]
  have image (p : Q.RingOn α) : f p ∈ i.R := by
    obtain ⟨⟨u,⟨t,n,hn'⟩⟩,he⟩ := IsLocalization.surj (Submonoid.powers (Q.baseDen α)) p
    change Q.baseDen α ^ n = t at hn'
    subst t
    change p * g (Q.baseDen α ^ n) = g u at he
    obtain ⟨u',hu⟩ := lift_base u
    have e := congrArg f he
    rw [map_mul,map_pow,map_pow,den,hu,hmap] at e
    rw [← eq_div_iff (pow_ne_zero _ hn)] at e
    rw [e,div_eq_mul_inv,← inv_pow]
    apply i.R.mul_mem _ (i.R.pow_mem (a.selfInv hc) _)
    exact (reg_le a.ρ (fun k => by rw [a.point.co]; exact a.const k) a.atX)
      (show a.ρ (inc u') ∈ reg a.ρ (widthQ q s) from ⟨u',rfl⟩)
  have onto : i.R ≤ f.toRingHom.range := by
    apply a.generators hc
    · intro k; exact ⟨algebraMap K _ k,f.commutes k⟩
    · intro t ht'
      rw [← a.norm t ht']
      exact ⟨z t,(congrFun hf t).trans (ite_eq_left ht')⟩
    refine ⟨↑δ.unit⁻¹,?_⟩
    apply eq_inv_of_mul_eq_one_right
    rw [← den]
    change f (g (Q.baseDen α)) * f _ = _
    rw [← map_mul,show g (Q.baseDen α) = ev α z Q.den from (Q.coord_eval _ _).symm,
      δ.mul_val_inv,map_one]
  refine ⟨⟨f,inj,le_antisymm (by rintro _ ⟨t,rfl⟩; exact image t) onto,hmap,den⟩,?_⟩
  let ps := R31Proj60.ordered l
  let L := Q.eqs ++ ps
  have el : L = l.1.2 ++ l.2.1.1 ++ l.2.1.2 := (List.append_assoc _ _ _).symm
  have len : L.length = m := el.symm ▸ a.len
  have hj : f (R31Proj60.jacobian α z m L).det = a.M.det := by
    rw [R31Proj60.jac_map,show f ∘ z = x from hf]
    change (R31Proj60.jacobian α x (widthQ q s) L).det = a.M.det
    rw [← Matrix.det_submatrix_equiv_self (R31Lines60.Conormal.both (q := q) (l := l) a.frame.codim)]
    apply congrArg Matrix.det
    ext t u
    rw [M,a.row_entry,el]
    change ev α x (partialP _ _) = _
    rw [eval]
    exact ev_bound (R31Differentials61.clean_deriv (fits_clean (a.row_fit t)) _)
      (fun _ h => ite_eq_left h)
  have hu : IsUnit (R31Proj60.jacobian α z m L).det := by
    obtain ⟨y,hy⟩ := onto (a.etale hc cl).2
    change f y = _ at hy
    apply IsUnit.of_mul_eq_one y
    apply inj
    rw [map_mul,hj,hy,map_one,mul_inv_cancel₀ (a.etale hc cl).1.ne_zero]
  have H := R31Proj60.coordinates_radical (R31Proj60.parameters Q ps α).toRingHom
    (R31Proj60.parameter_etale Q ps α len hu) (Finset.univ.map (R31Proj60.dIndex l))
  rw [Finset.prod_map] at H
  let E := (l.2.1.1.map (ev α z)).prod
  have rad : (Ideal.span {E}).IsRadical := by
    unfold E z
    rw [R31Proj60.first_parameters]
    exact H
  have hE : f E = a.E := by
    unfold E
    rw [LocalRows.E,reducedP,read_prod hc,map_list_prod,map_list_prod,List.map_map,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp_apply,map_ev,show f ∘ z = x from hf]
    exact between _ (a.frame.ambient _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ hp))))
  intro t ht' n h
  obtain ⟨u,hu',he⟩ := h
  obtain ⟨t',h₁⟩ := onto ht'
  obtain ⟨u',h₂⟩ := onto hu'
  change f t' = t at h₁
  change f u' = u at h₂
  have h₃ : t'^n ∈ Ideal.span {E} := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨u',inj ?_⟩
    rw [map_pow,h₁,map_mul,h₂,hE,he,mul_comm]
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (rad ⟨n,h₃⟩)
  exact ⟨f w,image _,by rw [← h₁,hw,map_mul,hE,mul_comm]⟩


theorem normalized_rows (a : LocalRows τ α q s v l i) (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    Inside i.R (a.D * a.J⁻¹) := by
  obtain ⟨hu,hv⟩ := a.etale hc cl
  have eq : a.D * a.J⁻¹ = a.M⁻¹ * Matrix.fromRows 0 (1 : Matrix (Fin (dimQ q)) _ F) := by
    rw [← mul_nonsing_inv a.J (a.j_unit hc ht cl)]
    have e := congrArg (· * a.J⁻¹) (a.projected hc ht cl)
    rw [Matrix.fromRows_mul,Matrix.zero_mul] at e
    rw [← e]
    exact (by rw [Matrix.mul_assoc a.M a.D,← Matrix.mul_assoc a.M⁻¹ a.M,nonsing_inv_mul a.M hu,Matrix.one_mul] :
      a.D * a.J⁻¹ = a.M⁻¹ * ((a.M * a.D) * a.J⁻¹))
  rw [eq]
  apply (a.inM.inv hv).mul
  rintro (x|x) y
  · exact i.R.zero_mem
  change (1 : Matrix (Fin (dimQ q)) (Fin (dimQ q)) F) x y ∈ i.R
  rw [Matrix.one_apply]; split <;> simp

/- Polynomial Euler jets extend by the quotient rule. A value in F only
   needs a derivative on the subfield of rational expressions. No extension
   choice on transcendental elements of the ambient field is used. -/
section Flow
open TrivSqZeroExt
variable {n : ℕ} {x y : F} {u w : Fin n → F}

def Flow (τ : RingP K →+* F) (x : F) (u : Fin n → F) : Prop :=
  ∀ k, ∃ d p : RingP K, τ d ≠ 0 ∧ pair x (u k) * jet τ k d = jet τ k p

theorem Flow.poly (τ : RingP K →+* F) (p : RingP K) :
    Flow τ (τ p) (fun k : Fin n => τ (R31Glue63.euler k p)) := by
  intro k
  exact ⟨1,p,by simp,by rw [map_one,mul_one];rfl⟩

theorem Flow.unique {u w : Fin (dimQ q) → F}
    (hc : Isolates (fieldQ q) (σ α)) (ht : RingHom.ker τ = ideal α [torusEq q])
    (h : Flow τ x u) (g : Flow τ x w) : u = w := by
  funext k
  obtain ⟨d,p,hd,ep⟩ := h k
  obtain ⟨b,r,hb,er⟩ := g k
  have e : τ (p*b-r*d) = 0 := by
    have hp : x * τ d = τ p := congrArg TrivSqZeroExt.fst ep
    have hr : x * τ b = τ r := congrArg TrivSqZeroExt.fst er
    rw [map_sub,map_mul,map_mul,← hp,← hr]; ring
  have eq := RingHom.mem_ker.mp (jet_ker hc ht k (RingHom.mem_ker.mpr e))
  rw [map_sub,map_mul,map_mul,sub_eq_zero,← ep,← er,mul_assoc,mul_assoc,
    mul_comm (jet τ k b)] at eq
  have unit : IsUnit (jet τ k d * jet τ k b) :=
    isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero hd hb))
  exact congrArg TrivSqZeroExt.snd (unit.mul_right_cancel eq)

theorem Flow.add (h : Flow τ x u) (g : Flow τ y w) :
    Flow τ (x+y) (fun k => u k+w k) := by
  intro k
  obtain ⟨d,p,hd,ep⟩ := h k
  obtain ⟨b,r,hb,er⟩ := g k
  refine ⟨d*b,p*b+r*d,by rw [map_mul]; exact mul_ne_zero hd hb,?_⟩
  rw [show pair (x+y) (u k+w k) = pair x (u k) + pair y (w k) from rfl,
    map_add,map_mul,map_mul,map_mul,← ep,← er];ring

theorem Flow.neg (h : Flow τ x u) : Flow τ (-x) (fun k => -u k) := by
  intro k
  obtain ⟨d,p,hd,ep⟩ := h k
  exact ⟨d,-p,hd,by rw [show pair (-x) (-u k) = -pair x (u k) from rfl,
    neg_mul,ep,map_neg]⟩

theorem Flow.mul (h : Flow τ x u) (g : Flow τ y w) :
    Flow τ (x*y) (fun k => u k*y+x*w k) := by
  intro k
  obtain ⟨d,p,hd,ep⟩ := h k
  obtain ⟨b,r,hb,er⟩ := g k
  have H : pair (x*y) (u k*y+x*w k) = pair x (u k) * pair y (w k) := by
    refine TrivSqZeroExt.ext rfl ?_
    rw [snd_mul,op_smul_eq_mul,smul_eq_mul,add_comm]; rfl
  refine ⟨d*b,p*r,by rw [map_mul];exact mul_ne_zero hd hb,?_⟩
  rw [H,map_mul,map_mul,← ep,← er];ring

theorem Flow.inv (h : Flow τ x u) (hx : x ≠ 0) :
    Flow τ x⁻¹ (fun k => -(x⁻¹*x⁻¹)*u k) := by
  intro k
  obtain ⟨d,p,hd,ep⟩ := h k
  have hp : x * τ d = τ p := congrArg TrivSqZeroExt.fst ep
  have H : pair x⁻¹ (-(x⁻¹*x⁻¹)*u k) * pair x (u k) = 1 := by
    refine TrivSqZeroExt.ext (inv_mul_cancel₀ hx) ?_
    rw [snd_mul,op_smul_eq_mul,smul_eq_mul]
    change x⁻¹ * u k + -(x⁻¹*x⁻¹)*u k*x = 0
    field_simp
    ring
  exact ⟨p,d,hp ▸ mul_ne_zero hx hd,by rw [← ep,← mul_assoc,H,one_mul]⟩

def dot (u w : Fin n → F) := ∑ k, u k * w k

theorem dot_mul (x y : F) (u v w : Fin n → F) :
    dot (fun k => u k*y+x*v k) w = dot u w * y + x * dot v w := by
  rw [dot,dot,dot,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def stable (τ : RingP K →+* F) (R : Subring F) (w : Fin n → F) : Subring F where
  carrier := {x | x ∈ R ∧ ∃ u, Flow τ x u ∧ dot u w ∈ R}
  zero_mem' := by
    refine ⟨R.zero_mem,fun _ => 0,?_,by simp [dot]⟩
    simpa [R31Glue63.euler] using (Flow.poly (n := n) τ 0)
  one_mem' := by
    refine ⟨R.one_mem,fun _ => 0,?_,by simp [dot]⟩
    simpa [R31Glue63.euler] using (Flow.poly (n := n) τ 1)
  add_mem' := by
    rintro x y ⟨hx,u,hu,h⟩ ⟨hy,v,hv,g⟩
    exact ⟨R.add_mem hx hy,_,hu.add hv,by simpa only [dot,add_mul,Finset.sum_add_distrib] using R.add_mem h g⟩
  neg_mem' := by
    rintro x ⟨hx,u,hu,h⟩
    exact ⟨R.neg_mem hx,_,hu.neg,by simpa only [dot,neg_mul,Finset.sum_neg_distrib] using R.neg_mem h⟩
  mul_mem' := by
    rintro x y ⟨hx,u,hu,h⟩ ⟨hy,v,hv,g⟩
    exact ⟨R.mul_mem hx hy,_,hu.mul hv,by rw [dot_mul]; exact R.add_mem (R.mul_mem h hy) (R.mul_mem hx g)⟩

theorem inv_stable {R : Subring F} (h : x ∈ stable τ R w)
    (hx : x ≠ 0) (hr : x⁻¹ ∈ R) : x⁻¹ ∈ stable τ R w := by
  obtain ⟨_,u,hu,he⟩ := h
  refine ⟨hr,_,hu.inv hx,?_⟩
  simpa only [dot,Finset.mul_sum,mul_assoc] using R.mul_mem (R.neg_mem (R.mul_mem hr hr)) he

open Classical in
def vec (τ : RingP K →+* F) (n : ℕ) (x : F) : Fin n → F :=
  if h : ∃ u : Fin n → F, Flow τ x u then h.choose else 0

def act (τ : RingP K →+* F) (w : Fin n → F) (x : F) := dot (vec τ n x) w

theorem Flow.value {u : Fin (dimQ q) → F} (h : Flow τ x u)
    (hc : Isolates (fieldQ q) (σ α)) (ht : RingHom.ker τ = ideal α [torusEq q]) :
    vec τ (dimQ q) x = u := by
  have he : ∃ v, Flow τ x (n := dimQ q) v := ⟨u,h⟩
  rw [vec,dite_eq_left he]
  exact Flow.unique hc ht he.choose_spec h
end Flow

section Rows
open TrivSqZeroExt
variable (a : LocalRows τ α q s v l i)
include a

theorem slot_flow (t : ℕ) (h : t < widthQ q s) :
    Flow τ (a.ρ (X t)) (a.velocity t) := by
  intro k
  refine ⟨readP α (getP (embedP q s) (slot q v)),readP α (getP (embedP q s) t),a.point.hu,?_⟩
  rw [← a.liftX]
  exact a.liftNorm k t h

theorem word_flow {p : Poly} (h : Fits (widthQ q s) p) :
    Flow τ (a.ρ (readP α p)) (fun k : Fin (dimQ q) => (a.lift k (readP α p)).snd) := by
  obtain ⟨z,hz⟩ := on_width (α := α) h
  rw [← hz]
  have fst (k : Fin (dimQ q)) (w : RingP K) : (a.lift k w).fst = a.ρ w := by
    have eq : (fstHom F F F).toRingHom.comp (a.lift k) = a.ρ := by
      apply MvPolynomial.ringHom_ext
      · intro c; rw [RingHom.comp_apply,a.liftC,a.point.co]; rfl
      intro t; rw [RingHom.comp_apply,a.liftX]; rfl
    exact DFunLike.congr_fun eq w
  clear hz
  induction z using MvPolynomial.induction_on with
  | C c =>
    simp only [show inc (C c : Small K (widthQ q s)) = C c by simp [inc],a.point.co,a.liftC]
    exact Flow.poly τ _
  | add p r hp hr =>
    simp only [show inc (p+r) = inc p + inc r by simp [inc],map_add,snd_add]
    exact hp.add hr
  | mul_X p t hp =>
    simp only [show inc (p*X t) = inc p * X t.val by simp [inc],map_mul,
      snd_mul,op_smul_eq_mul,smul_eq_mul,fst,a.liftX]
    change Flow τ _ (fun k => a.ρ (inc p) * a.velocity t k + (a.lift k (inc p)).snd * a.ρ (X t.val))
    simpa only [add_comm] using hp.mul (slot_flow a t t.isLt)

def branch (a : LocalRows τ α q s v l i) (j : Fin (dimQ q)) : F :=
  if j.val < l.2.1.1.length then a.ρ (readP α (getP l.2.1.1 j.val)) else 1

def axes (a : LocalRows τ α q s v l i) := a.J⁻¹ * Matrix.diagonal (branch a)
def dir (a : LocalRows τ α q s v l i) (j : Fin (dimQ q)) := fun k => axes a k j

theorem branch_len : l.2.1.1.length ≤ dimQ q := by
  have h := a.frame.params
  rw [List.length_append] at h
  omega

theorem branch_mem (j : Fin (dimQ q)) : branch a j ∈ i.R := by
  unfold branch
  split
  · next hj =>
    have hp : getP l.2.1.1 j.val ∈ l.2.1.1 := by simp [getP,hj]
    rw [← a.cut_read (a.frame.ambient _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ hp))))]
    exact a.cut_mem _
  exact i.R.one_mem

theorem product (hc : Isolates (fieldQ q) (σ α)) : ∏ j, branch a j = a.E := by
  let f := fun t => if t < l.2.1.1.length then a.ρ (readP α (getP l.2.1.1 t)) else 1
  have e : l.2.1.1.map (a.ρ ∘ readP α) =
      List.ofFn (fun j : Fin l.2.1.1.length => f j.val) := by
    conv_lhs => rw [← List.ofFn_get l.2.1.1,List.map_ofFn]
    congr 1
    funext j
    simp [f,j.isLt,getP]
  rw [E,reducedP,read_prod hc,map_list_prod,List.map_map,e,List.prod_ofFn]
  change (∏ j : Fin (dimQ q), f j.val) = _
  rw [Fin.prod_univ_eq_prod_range,Fin.prod_univ_eq_prod_range]
  symm
  exact Finset.prod_subset (Finset.range_mono (branch_len a))
    (fun t _ h => ite_eq_right (fun ht => h (Finset.mem_range.mpr ht)))

theorem stable_all (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (j : Fin (dimQ q)) : i.R ≤ stable τ i.R (dir a j) := by
  let T := stable τ i.R (dir a j)
  have con (c : K) : τ (C c) ∈ T := by
    refine ⟨a.const _,_,Flow.poly τ (C c),?_⟩
    simp [dot,R31Glue63.euler]
  have good : Inside i.R (a.D * axes a) := by
    rw [axes,← Matrix.mul_assoc]
    apply (normalized_rows a hc ht cl).mul
    intro x y
    rw [diagonal_apply]
    split
    · exact branch_mem _ _
    exact i.R.zero_mem
  have gen (t : ℕ) (h : t < widthQ q s) : a.ρ (X t) ∈ T := by
    refine ⟨a.atX _ h,_,slot_flow a t h,?_⟩
    let e := R31Lines60.Conormal.both (l := l) (q := q) a.frame.codim
    obtain ⟨x,hx⟩ := e.surjective ⟨t,h⟩
    have he : (finSumFinEquiv x).val = t := congrArg Fin.val hx
    have hg := good x j
    simp only [Matrix.mul_apply,D,of_apply,he] at hg
    exact hg
  apply a.generators hc con
  · intro t h;rw [← a.norm t h];exact gen _ h
  apply inv_stable _ (div_ne_zero i.hh (pow_ne_zero _ i.hu)) (a.selfInv hc)
  change R31Resolve60.tag i i ∈ T
  rw [a.principal]
  exact (reg_le a.ρ (R := T) (fun k => by rw [a.point.co]; exact con _) gen)
    (of_fit a.ρ (a.frame.ambient _ List.mem_cons_self))

theorem branch_tangent (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (j r : Fin (dimQ q)) :
    ∃ c ∈ i.R, act τ (dir a j) (branch a r) = branch a r * c := by
  by_cases hr : r.val < l.2.1.1.length
  · let p := getP l.2.1.1 r.val
    have he : getP (l.1.2 ++ l.2.1.1 ++ l.2.1.2) (finSumFinEquiv (.inr r : Ix q l)).val = p := by
      simp [getP,List.append_assoc,finSumFinEquiv_apply_right,p]
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left hr]
    have hf := a.row_fit (.inr r)
    rw [he] at hf
    have h (k : Fin (dimQ q)) : (a.lift k (readP α p)).snd = a.J r k := by
      rw [a.chain_rule _ hf]
      change _ = (a.M * a.D) (.inr r) k
      rw [Matrix.mul_apply]
      simp only [M,a.row_entry,he]
    have eq : a.J * axes a = Matrix.diagonal (branch a) := by
      rw [axes,← Matrix.mul_assoc,mul_nonsing_inv a.J (a.j_unit hc ht cl),Matrix.one_mul]
    have e : act τ (dir a j) (branch a r) = (Matrix.diagonal (branch a)) r j := by
      rw [act,show branch a r = a.ρ (readP α p) from ite_eq_left hr,
        (word_flow a hf).value hc ht,← eq,Matrix.mul_apply]
      simp only [dot,h,dir]
    rw [e,Matrix.diagonal_apply]
    split
    · exact ⟨1,i.R.one_mem,(mul_one _).symm⟩
    exact ⟨0,i.R.zero_mem,(mul_zero _).symm⟩
  have one : Flow τ 1 (fun _ : Fin (dimQ q) => 0) := by
    simpa [R31Glue63.euler] using (Flow.poly (n := dimQ q) τ 1)
  exact ⟨0,i.R.zero_mem,by rw [branch,ite_eq_right hr,act,one.value hc ht];simp [dot]⟩

theorem preserves (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (j : Fin (dimQ q)) (x : F) (hx : x ∈ i.R) :
    Flow τ x (vec τ (dimQ q) x) ∧ act τ (dir a j) x ∈ i.R := by
  obtain ⟨_,u,hu,h⟩ := stable_all a hc ht cl j hx
  rw [act,hu.value hc ht]
  exact ⟨hu,h⟩

omit a in
theorem action_mul (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (w : Fin (dimQ q) → F) {x y : F}
    (hx : Flow τ x (vec τ (dimQ q) x)) (hy : Flow τ y (vec τ (dimQ q) y)) :
    act τ w (x*y) = act τ w x * y + x * act τ w y := by
  rw [act,(hx.mul hy).value hc ht,dot_mul];rfl

/-- The operators are defined on values, so every finite relation is killed.
    On the actual quotient localized at S they are K-derivations and the
    ordered parameter rows evaluate to the indicated diagonal. -/
theorem derivations (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (j : Fin (dimQ q)) :
    let D := act τ (dir a j)
    (∀ x ∈ i.R, D x ∈ i.R) ∧ (∀ c, D (τ (C c)) = 0) ∧
    (∀ x ∈ i.R, ∀ y ∈ i.R, D (x+y) = D x + D y ∧ D (x*y) = D x*y+x*D y) ∧
    (∀ p ∈ l.1.2, D (a.ρ (readP α p)) = 0) ∧
    (∀ t : Fin (dimQ q), D (a.ρ (readP α
      (getP (l.1.2 ++ l.2.1.1 ++ l.2.1.2) (finSumFinEquiv (.inr t : Ix q l)).val))) =
        (Matrix.diagonal (branch a)) t j) := by
  intro D
  have pre := preserves a hc ht cl j
  have const (c : K) : D (τ (C c)) = 0 := by
    unfold D
    rw [act,(Flow.poly τ _).value hc ht]
    simp [R31Glue63.euler,dot]
  refine ⟨fun x hx => (pre x hx).2,const,?_,?_,?_⟩
  · intro x hx y hy
    refine ⟨?_,action_mul hc ht _ (pre x hx).1 (pre y hy).1⟩
    unfold D
    rw [act,((pre x hx).1.add (pre y hy).1).value hc ht]
    simp only [dot,add_mul,Finset.sum_add_distrib,act]
  · intro p hp
    rw [RingHom.mem_ker.mp (a.site (Ideal.Quotient.eq_zero_iff_mem.mp (a.frame.restrict _ hp)))]
    simpa using const 0
  intro t
  have hf := a.row_fit (.inr t)
  have eq : a.J * axes a = Matrix.diagonal (branch a) := by
    rw [axes,← Matrix.mul_assoc,mul_nonsing_inv a.J (a.j_unit hc ht cl),Matrix.one_mul]
  unfold D
  rw [act,(word_flow a hf).value hc ht,← eq,Matrix.mul_apply,dot]
  apply Finset.sum_congr rfl
  intro k _
  rw [a.chain_rule _ hf]
  change _ * _ = (a.M * a.D) (.inr t) k * _
  rw [Matrix.mul_apply]
  simp only [M,a.row_entry,dir]

theorem tangent (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (j : Fin (dimQ q)) :
    ∃ c ∈ i.R, act τ (dir a j) a.E = a.E * c := by
  rw [← product a hc]
  let D := act τ (dir a j)
  have step (b : Finset (Fin (dimQ q))) :
      ∃ c ∈ i.R, D (∏ r ∈ b, branch a r) = (∏ r ∈ b, branch a r) * c := by
    induction b using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact ⟨D 1,(preserves a hc ht cl j _ i.R.one_mem).2,(one_mul _).symm⟩
    | @insert t b h ih =>
      obtain ⟨c,hc',ec⟩ := ih
      obtain ⟨d,hd,ed⟩ := branch_tangent a hc ht cl j t
      refine ⟨d+c,i.R.add_mem hd hc',?_⟩
      rw [Finset.prod_insert h]
      unfold D at *
      rw [action_mul hc ht _ (preserves a hc ht cl j _ (branch_mem a t)).1
        (preserves a hc ht cl j _ (i.R.prod_mem fun r _ => branch_mem a r)).1,ec,ed]
      ring
  exact step Finset.univ
end Rows

section Logs
variable (a : LocalRows τ α q s v l i)

def G (a : LocalRows τ α q s v l i) := a.ρ (readP α (graphHom q v))
def factors (a : LocalRows τ α q s v l i) : List F :=
  a.y :: G a :: (List.range (dimQ q)).map (fun t => a.ρ (X (slot q (v.1,t+1))))

include a
theorem splitB (hc : Isolates (fieldQ q) (σ α)) :
    a.B = (factors a).prod := by
  rw [B,boundary,read_mul hc,divisorP,read_prod hc,map_mul,map_list_prod,List.map_cons,
    List.map_cons,List.prod_cons,List.map_map,tailY,List.map_map]
  simp only [factors,G,List.prod_cons,Function.comp_def,y0,read_atom,y]
  ring

theorem nonzero [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) : a.E ≠ 0 := by
  have hp := a.point.tor
  rw [torus_read hi.isolated,map_sub,map_mul,map_one,sub_eq_zero] at hp
  have hn : a.B ≠ 0 := by
    rw [a.boundary_value hi]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (a.y_ne hi.isolated))
      (left_ne_zero_of_mul_eq_one hp)) (graph_ne hi ht)
  obtain ⟨z,_,he⟩ := (a.contact hi cl).1
  rw [he] at hn
  exact right_ne_zero_of_mul hn

theorem factors_mem [NumberField K] (hi : InputData σ α q) :
    ∀ x ∈ factors a, x ∈ i.R := by
  intro x hx
  have hb := (pivot_bound a.point.valid).1
  simp only [factors,List.mem_cons,List.mem_map,List.mem_range] at hx
  rcases hx with rfl|rfl|⟨t,h,rfl⟩
  · exact a.atX _ (slot_lt hb (Nat.zero_lt_succ _))
  · rw [G,a.graph hi a.point.co (fun _ _ => rfl),
      ← a.graph hi a.cutC (fun t ht => a.cutX t ht.le)]
    exact a.cut_mem _
  exact a.atX _ (slot_lt hb (Nat.succ_lt_succ h))

omit a in
theorem regular_prod {R : Subring F} (L : List F) (h : ∀ x ∈ L, x ∈ R) : L.prod ∈ R := by
  induction L with
  | nil => exact R.one_mem
  | cons x t ih =>
    exact R.mul_mem (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem log_factor [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (j : Fin (dimQ q)) {x : F} (hx : x ∈ factors a) :
    act τ (dir a j) x / x ∈ i.R := by
  have hc := hi.isolated
  have pre := preserves a hc ht cl j
  refine R31General64.radical_log (a.cutE hc ▸ a.cut_mem _) (nonzero a hi ht cl)
    (presentation hi ht cl a).2 (factors_mem a hi _ hx) ?_ _
    (fun t h => (pre t h).2)
    (fun t h z hz => action_mul hc ht _ (pre t h).1 (pre z hz).1)
    (tangent a hc ht cl j)
  obtain ⟨n,z,hz,he⟩ := (a.contact hi cl).2
  obtain ⟨b,c,h⟩ := List.mem_iff_append.mp hx
  have hm := factors_mem a hi
  rw [h] at hm
  have hb := regular_prod b (R := i.R) (fun y hy => hm y (List.mem_append_left _ hy))
  have hd := regular_prod c (R := i.R)
    (fun y hy => hm y (List.mem_append_right _ (List.mem_cons_of_mem _ hy)))
  refine ⟨n,z*(b.prod*c.prod),i.R.mul_mem hz (i.R.mul_mem hb hd),?_⟩
  rw [he,splitB a hc,h,List.prod_append,List.prod_cons]
  ring

omit a in
theorem log_mul (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (w : Fin (dimQ q) → F) {x y : F}
    (nx : x ≠ 0) (ny : y ≠ 0) (hx : Flow τ x (vec τ (dimQ q) x))
    (hy : Flow τ y (vec τ (dimQ q) y)) :
    act τ w (x*y) / (x*y) = act τ w x / x + act τ w y / y := by
  rw [action_mul hc ht w hx hy]
  field_simp

omit a in
theorem known (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (p : RingP K) :
    Flow τ (τ p) (vec τ (dimQ q) (τ p)) := by
  rw [(Flow.poly τ p).value hc ht]
  exact Flow.poly τ p

theorem in_axes [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    Inside i.R (axes a) := by
  intro t j
  have hc := hi.isolated
  have hy : a.y ∈ factors a := List.mem_cons_self
  have hx : a.ρ (X (slot q (v.1,t.val+1))) ∈ factors a :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨t.val,List.mem_range.mpr t.isLt,rfl⟩))
  have h := i.R.sub_mem (log_factor a hi ht cl j hx) (log_factor a hi ht cl j hy)
  have hn := tor_nonzero hc ht _ t.isLt
  rw [a.col hc _ (Nat.succ_lt_succ t.isLt),coordP,log_mul hc ht _ (a.y_ne hc) hn
    (preserves a hc ht cl j _ (factors_mem a hi _ hy)).1 (known hc ht _),
    add_sub_cancel_left,act,(Flow.poly τ _).value hc ht] at h
  have e (k : Fin (dimQ q)) : τ (R31Glue63.euler k (X t.val)) =
      if t = k then τ (X t.val) else 0 := by
    rw [R31Glue63.euler,pderiv_X_of_ne t.isLt.ne,mul_zero,sub_zero]
    by_cases he : t = k
    · subst k;rw [ite_eq_left rfl,pderiv_X_self,mul_one]
    rw [ite_eq_right he,pderiv_X_of_ne (fun h => he (Fin.ext h)),mul_zero,map_zero]
  simp only [dot,e,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,
    mul_div_cancel_left₀ _ hn] at h
  exact h

theorem power_log [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (j : Fin (dimQ q)) (d : ℕ) :
    act τ (dir a j) (a.y^d) / a.y^d ∈ i.R := by
  have hc := hi.isolated
  have hy : a.y ∈ factors a := List.mem_cons_self
  have hr := factors_mem a hi _ hy
  induction d with
  | zero =>
    rw [pow_zero,div_one]
    exact (preserves a hc ht cl j _ i.R.one_mem).2
  | succ d ih =>
    rw [pow_succ,log_mul hc ht _ (pow_ne_zero _ (a.y_ne hc)) (a.y_ne hc)
      (preserves a hc ht cl j _ (i.R.pow_mem hr _)).1 (preserves a hc ht cl j _ hr).1]
    exact i.R.add_mem ih (log_factor a hi ht cl j hy)

def gRow (τ : RingP K →+* F) (α : K) (q : Request) (k : Fin (dimQ q)) :=
  τ (R31Glue63.euler k (readP α (graphP q))) / atT τ α (graphP q)

theorem graph_row [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (j : Fin (dimQ q)) : dot (gRow τ α q) (dir a j) ∈ i.R := by
  have hc := hi.isolated
  have hr := factors_mem a hi a.y List.mem_cons_self
  have h := i.R.sub_mem (log_factor a hi ht cl j
    (show G a ∈ factors a from List.mem_cons_of_mem _ List.mem_cons_self))
    (power_log a hi ht cl j (degreeP (graphP q)))
  rw [G,a.graph hi a.point.co (fun _ _ => rfl),
    log_mul hc ht _ (pow_ne_zero _ (a.y_ne hc)) (graph_ne hi ht)
      (preserves a hc ht cl j _ (i.R.pow_mem hr _)).1 (known hc ht _),
    add_sub_cancel_left,act,atT,(Flow.poly τ _).value hc ht,dot,Finset.sum_div] at h
  simpa only [dot,gRow,atT,div_mul_eq_mul_div] using h
end Logs

/-- Literal in-place replacement. All off-index terms have repeated rows. -/
theorem replacement {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (w : Fin n → F) (t : Fin n) :
    (A.updateRow t (fun j => dot w (fun k => A k j))).det = w t * A.det := by
  let T : (Fin n → F) →ₗ[F] F := {
    toFun := fun r => (A.updateRow t r).det
    map_add' := fun _ _ => det_updateRow_add _ _ _ _
    map_smul' := fun c r => by simp only [det_updateRow_smul,RingHom.id_apply,smul_eq_mul] }
  have h : (fun j => dot w (fun k => A k j)) = ∑ k, w k • A k := by
    funext j
    simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change T _ = _
  rw [h,map_sum,Finset.sum_eq_single t]
  · rw [map_smul,smul_eq_mul]
    have he : A.updateRow t (A t) = A := by
      ext x y
      by_cases hh : x = t <;> simp [updateRow_apply,hh]
    change w t * (A.updateRow t (A t)).det = _
    rw [he]
  · intro k _ hk
    rw [map_smul,smul_eq_mul]
    have hz : (A.updateRow t (A k)).det = 0 :=
      det_zero_of_row_eq (i := t) (j := k) hk.symm (by rw [updateRow_self,updateRow_ne hk])
    exact mul_eq_zero_of_right _ hz
  simp

section Signed
variable (a : LocalRows τ α q s v l i)
include a

theorem regular_inverse (hc : Isolates (fieldQ q) (σ α)) (cl : Closure α q s) :
    Inside i.R a.M⁻¹ ∧ a.M * a.M⁻¹ = 1 ∧ a.M⁻¹ * a.M = 1 :=
  ⟨a.inM.inv (a.etale hc cl).2,mul_nonsing_inv _ (a.etale hc cl).1,
    nonsing_inv_mul _ (a.etale hc cl).1⟩

theorem orientation (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    a.J.det * (axes a).det = a.E := by
  rw [axes,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,
    Matrix.det_diagonal,product a hc,← mul_assoc,mul_inv_cancel₀ (a.j_unit hc ht cl).ne_zero,one_mul]

def mult (a : LocalRows τ α q s v l i) : F := (axes a).det / atT τ α (graphP q)

theorem minor [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) (t : Fin (dimQ q)) :
    mult a * τ (R31Glue63.euler t (readP α (graphP q))) ∈ i.R := by
  have h : Inside i.R ((axes a).updateRow t (fun j => dot (gRow τ α q) (dir a j))) := by
    intro x y
    by_cases e : x = t
    · subst x; rw [updateRow_self];exact graph_row a hi ht cl y
    rw [updateRow_ne e]; exact in_axes a hi ht cl _ _
  have g := h.det
  unfold dir at g
  rw [replacement] at g
  unfold gRow at g
  rw [mult,div_mul_eq_mul_div,mul_comm (axes a).det]
  rwa [div_mul_eq_mul_div] at g

omit a in
theorem basic_euler [NumberField K] (hi : InputData σ α q) {p : Poly}
    (hp : p ∈ basics q) :
    p = graphP q ∨ ∃ j : Fin (dimQ q), readP α p = R31Glue63.euler j (readP α (graphP q)) := by
  obtain ⟨_,r,_,_,_,_,_,_,_,hd,_,_,_,_,he,j,hj,hj'⟩ := hi.basis
  have hz : pderiv (dimQ q) (readP α (graphP q)) = 0 := by
    obtain ⟨x,hx⟩ := on_width (α := α) hi.boundedGraph
    rw [← hx]
    clear hx
    induction x using MvPolynomial.induction_on with
    | C c => simp [inc]
    | add a b ha hb => rw [show inc (a+b) = inc a + inc b by simp [inc],map_add,ha,hb,add_zero]
    | mul_X a i ha =>
      rw [show inc (a*X i) = inc a * X i.val by simp [inc],pderiv_mul,
        pderiv_X_of_ne i.isLt.ne,ha,zero_mul,mul_zero,add_zero]
  simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact Or.inl rfl
  · refine Or.inr ⟨⟨r+1,by omega⟩,?_⟩
    rw [R31Glue63.euler,hz,he,mul_zero,mul_one,sub_zero,shiftP,read_atom,show dimQ q - 1 = r+1 by omega]
  refine Or.inr ⟨⟨j+1,by omega⟩,?_⟩
  rw [R31Glue63.euler,hz,mul_zero,sub_zero,hj',graphP,read_append,shiftP,read_atom,map_add,
    pderiv_X_of_ne (show dimQ q - 1 ≠ j+1 by omega),add_zero]

theorem sections [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    ∀ p ∈ basics q, mult a * atT τ α p ∈ i.R := by
  intro p hp
  rcases basic_euler hi hp with rfl|⟨j,e⟩
  · rw [mult,div_mul_cancel₀ _ (graph_ne hi ht)]
    exact (in_axes a hi ht cl).det
  rw [atT,e]
  exact minor a hi ht cl j

theorem cleared [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    a.ρ (readP α (factorLeft q s v l)) = a.ρ (readP α (denom q s v l)) * mult a := by
  have hc := hi.isolated
  have h : a.E = a.J.det * atT τ α (graphP q) * mult a := by
    rw [← orientation a hc ht cl,mult,mul_assoc,mul_div_cancel₀ _ (graph_ne hi ht)]
  have e : a.E * a.P.det * a.y ^ degreeP (graphP q) =
      a.M.det * a.W.det * (a.y ^ degreeP (graphP q) * atT τ α (graphP q)) * mult a := by
    rw [h,← a.quotient hc ht cl];ring
  rw [a.detW hc,E] at e
  rw [factorLeft,denom,read_prod hc,read_prod hc]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,read_pow hc,map_mul,
    map_pow,mul_one,a.evalP hc,a.evalM hc,a.graph hi a.point.co (fun _ _ => rfl),y0,read_atom]
  simpa only [mul_assoc,y] using e

theorem complete_chart [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s) :
    ∃ j : Patch F, j.R = i.R ∧ j.u = i.u ∧ j.h = i.h ∧ j.d = i.d ∧ j.δ = mult a ∧
      ∃ b : Chart τ α q s v l j, b.ρ = a.ρ := by
  have nz : mult a ≠ 0 := by
    have hn := a.numerator hi ht cl
    rw [cleared a hi ht cl] at hn
    exact right_ne_zero_of_mul hn
  let j : Patch F := {i with δ := mult a, hδ := nz}
  exact ⟨j,rfl,rfl,rfl,rfl,rfl,
    ⟨⟨a.ρ,a.point,a.frame,a.coord,a.ringEq,a.principal,a.kernel,a.pad⟩,
      cleared a hi ht cl,sections a hi ht cl⟩,rfl⟩

theorem padded_inverse [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) (n : ℕ) :
    (mult a)⁻¹ ∈ away (reg τ (dimQ q+1)) (i.h*i.u^n) ∧
      ∃ j : Patch F, j.R = i.R ∧ j.d = i.d+n ∧ j.h = i.h*i.u^n ∧ j.δ = mult a ∧
        R31Resolve60.tag j j = R31Resolve60.tag i i ∧ Nonempty (Chart τ α q s v l j) := by
  obtain ⟨j,r,u,h,d,g,b,_⟩ := complete_chart a hi ht cl
  obtain ⟨c⟩ := repad b.toLocalFrame b.kernel n (by have := b.pad; omega)
  have hc := c.tor hi ht cl fit
  change j.δ⁻¹ ∈ away _ (j.h*j.u^n) at hc
  rw [g,h,u] at hc
  exact ⟨hc,padPatch j n,r,by simp [padPatch,d],by simp [padPatch,h,u],g,
    (pad_self j n).trans (by rw [R31Resolve60.tag,R31Resolve60.tag,h,d,u]),⟨c⟩⟩
end Signed

theorem same_site : SameSite := by
  intro K inst nf α σ q s v l hi fit cl hv J hj sub hn d
  obtain ⟨F,k,t,ht,av⟩ := pivot_fields hi
  obtain ⟨i,⟨a⟩⟩ := R31General64.lift_rows hi ht cl (av s fit cl v hv) d hj sub hn
  obtain ⟨_,_,_,_,_,_,b,_⟩ := complete_chart a hi ht cl
  exact b.test hi

/-- No nonempty-site assumption is needed for the literal equivalence.
    If a Test failed, every prime over both would give a contradiction.
    In the resulting unit ideal the zero representatives already suffice. -/
theorem pointwise [NumberField K] (hi : InputData σ α q)
    (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) (cl : Closure α q s) (hv : v ∈ pivots q s) :
    Frame α q s v l ↔ Test α q s v l := by
  refine ⟨fun d => ?_,fun t => t.frame⟩
  by_contra hn
  have one : (1 : RingP K) ∈ ideal α (both q s v l) := by
    apply unit_of_avoid
    intro J hj sub
    have base : ideal α (baseI q s v) ≤ J :=
      (below_ideal _ _ _).mpr fun p hp => sub (gen _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hp)))
    apply hn
    apply same_site hi fit cl hv J hj base _ d
    intro hs
    have he : readP α (inverseEq (fieldQ q) l.1.1 (widthQ q s)) ∈ J :=
      sub (gen _ List.mem_cons_self)
    rw [inverseEq,read_sub,read_mul hi.isolated,read_one,read_atom] at he
    have h := J.sub_mem (J.mul_mem_right (X (widthQ q s)) hs) he
    exact (Ideal.ne_top_iff_one J).mp hj.ne_top (by simpa only [sub_sub_cancel] using h)
  apply hn
  refine ⟨d,fun _ _ => ⟨0,?_⟩⟩
  rw [(Ideal.eq_top_iff_one _).mpr one]
  trivial

theorem local_iff [NumberField K] (hi : InputData σ α q) :
    R31General64.FramesOnly α q ↔ LocalProblem α q := by
  constructor
  · rintro ⟨H,hn,span,h,fit,enc,e,cl,sites⟩
    refine ⟨H,hn,span,h,fit,enc,e,cl,?_⟩
    intro v hv J hj sub
    obtain ⟨l,d,hl⟩ := sites v hv J hj sub
    exact ⟨l,same_site hi fit cl hv J hj sub hl d,hl⟩
  rintro ⟨H,hn,span,h,fit,enc,e,cl,sites⟩
  refine ⟨H,hn,span,h,fit,enc,e,cl,?_⟩
  intro v hv J hj sub
  obtain ⟨l,d,hl⟩ := sites v hv J hj sub
  exact ⟨l,d.frame,hl⟩

theorem equivalence : R31General64.AllFrames ↔ Uniform := by
  constructor
  · intro H f hf hp a req
    let r := observed req
    let := r.fld
    let := r.nf
    exact (local_iff r.input).mp (H f hf hp a req)
  intro H f hf hp a req
  let r := observed req
  let := r.fld
  let := r.nf
  exact (local_iff r.input).mpr (H f hf hp a req)

/-- All pivots share the given encoding, one finite cover and a single twist.
    The field of fractions and its kernel are fixed before any prime is used. -/
theorem simultaneous [NumberField K] (hi : InputData σ α q)
    (fit : ∀ p ∈ s.1.1, Fits (dimQ q+1) p) (cl : Closure α q s)
    (sites : ∀ v ∈ pivots q s, Avoid α (baseI q s v) (Frame α q s v)) :
    ∃ (L : Type) (_ : Field L) (t : RingP K →+* L),
      RingHom.ker t = ideal α [torusEq q] ∧
      ∃ P : List (Patch L), (∀ v ∈ pivots q s, Covers t α q s (· ∈ P) v) ∧
        R31Assembly64.Common (reg t (dimQ q+1)) P := by
  obtain ⟨L,k,t,ht,av⟩ := pivot_fields hi
  have tests (v) (hv : v ∈ pivots q s) : Avoid α (baseI q s v) (Test α q s v) := by
    intro J hj sub
    obtain ⟨l,d,hl⟩ := sites v hv J hj sub
    obtain ⟨i,⟨a⟩⟩ := R31General64.lift_rows hi ht cl (av s fit cl v hv) d hj sub hl
    obtain ⟨_,_,_,_,_,_,b,_⟩ := complete_chart a hi ht cl
    exact ⟨l,b.test hi,hl⟩
  obtain ⟨P,cov,com⟩ := R31Glue63.simultaneous hi ht cl fit (av s fit cl) tests
  exact ⟨L,k,t,ht,P,cov,com⟩

/-- Conversely the geometry on every presentation in Relative supplies
    the finite rows on a particular nonempty presentation. -/
theorem construct_iff : R31General64.AllFrames ↔ R31Resolve60.Construct := by
  refine ⟨fun h => R31Glue63.construct (equivalence.mp h),?_⟩
  intro g f hf hp a req
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨F,k,t,H,_,hn,hs,geom⟩ := g f hf hp a req
  obtain ⟨h,fit,enc,e,cl⟩ := one_encoding r.input H
  obtain ⟨G⟩ := geom h fit enc e cl
  refine ⟨H,hn,hs,h,fit,enc,e,cl,?_⟩
  intro v hv J hj sub
  obtain ⟨l,⟨_,_,⟨b⟩⟩,hl⟩ := G.cover v hv J hj sub
  exact ⟨l,b.frame,hl⟩

theorem endpoint (h : R31General64.AllFrames) (hs : solveSpec) : SkolemPositivity.Statement :=
  R31Glue63.endpoint (equivalence.mp h) hs

theorem consume : EndUse := by
  intro h hs
  let u := equivalence.mp h
  exact ⟨u,R31Glue63.selected u,R31Glue63.strict u hs,endpoint h hs⟩

end R31Lift65
end
